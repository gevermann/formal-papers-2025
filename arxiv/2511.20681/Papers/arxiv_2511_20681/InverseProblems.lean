module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Mindrinos, Nikolaos Pallikarakis,
   Nikolaos L Tsitsas, "Inverse Electromagnetic Scattering for Doubly-Connected Cylinders using
   Convolutional Neural Networks", arXiv:2511.20681v2, https://arxiv.org/abs/2511.20681v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20681.Scattering
public import Papers.arxiv_2511_20681.CircularCNN
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inverse Scattering Formulation, StandardScaler, Metrics, and Divide-and-Conquer Pipeline

Formalizes the inverse problem formulation, non-identifiability under verbatim boundary
parametrizations, data standardization, regression and classification metrics, divide-and-conquer
classification-to-regression pipeline, boundary grid error metric, experimental tables, and joint
intended-domain witness for *Inverse Electromagnetic Scattering for Doubly-Connected Cylinders using
Convolutional Neural Networks* (`arxiv-2511.20681`).

## Main declarations

* **Open uniqueness problem and verbatim non-identifiability** (Sections 2.2--2.3):
  `Papers.arxiv_2511_20681.HasFarFieldPattern2D`,
  `Papers.arxiv_2511_20681.hasFarFieldPattern2D_unique`,
  `Papers.arxiv_2511_20681.InverseScatteringUniqueness`,
  `Papers.arxiv_2511_20681.inverseScatteringUniqueness_distinguishes_obstacles`,
  `Papers.arxiv_2511_20681.kite_verbatim_nonidentifiable`,
  `Papers.arxiv_2511_20681.exists_kite_verbatim_nonidentifiable`,
  `Papers.arxiv_2511_20681.star_verbatim_nonidentifiable`,
  `Papers.arxiv_2511_20681.exists_star_verbatim_nonidentifiable`.
* **StandardScaler, dataset splits, and regression metrics** (Section 4):
  `Papers.arxiv_2511_20681.sampleStdDev_eq_centeredL2Norm_div_sqrt`,
  `Papers.arxiv_2511_20681.standardScaleCol`, `Papers.arxiv_2511_20681.standardScaleDataset`,
  `Papers.arxiv_2511_20681.inverseStandardScaleVal`,
  `Papers.arxiv_2511_20681.farFieldReshape_standardScaleDataset`,
  `Papers.arxiv_2511_20681.IsEightyTenTenSplit`, `Papers.arxiv_2511_20681.sampleMeanVec`,
  `Papers.arxiv_2511_20681.vecRMSE`, `Papers.arxiv_2511_20681.vecRMSE_eq_sqrt_mul_overallRMSE`,
  `Papers.arxiv_2511_20681.vecRMSE_sq_eq_sum_perCoeff_rmse_sq`,
  `Papers.arxiv_2511_20681.totalVecVariation`, `Papers.arxiv_2511_20681.multiOutputR2`,
  `Papers.arxiv_2511_20681.multiOutputR2_eq_weighted_vaf`.
* **Classification metrics, Voronoi bridges, and confusion witnesses** (Sections 4.1 and 4.5):
  `Papers.arxiv_2511_20681.confusionRowSum`, `Papers.arxiv_2511_20681.confusionTotal`,
  `Papers.arxiv_2511_20681.confusionCorrect`, `Papers.arxiv_2511_20681.confusionAccuracy`,
  `Papers.arxiv_2511_20681.confusionRecall`, `Papers.arxiv_2511_20681.confusionFromPredictions`,
  `Papers.arxiv_2511_20681.confusionAccuracy_confusionFromPredictions_eq_weighted_voronoi`,
  `Papers.arxiv_2511_20681.testConfusionWitness`,
  `Papers.arxiv_2511_20681.testConfusionWitness_metrics`.
* **Divide-and-conquer pipeline, curve metric, tables, and joint witness** (Sections 3--4,
  Appendix A): `Papers.arxiv_2511_20681.argmaxClass`,
  `Papers.arxiv_2511_20681.decodePeanutParams`--
  `Papers.arxiv_2511_20681.decodeStarParamsVarLam`,
  `Papers.arxiv_2511_20681.evalDivideAndConquer`, `Papers.arxiv_2511_20681.curveGridRmse`,
  `Papers.arxiv_2511_20681.classificationTaskSpec`--
  `Papers.arxiv_2511_20681.starVarLamTaskSpec`,
  `Papers.arxiv_2511_20681.paper_taskSpecs_match_tabAp`,
  `Papers.arxiv_2511_20681.paperClsNoiseTable`, `Papers.arxiv_2511_20681.paperNoiseTables`,
  `Papers.arxiv_2511_20681.paper_experimental_tables_verified`,
  `Papers.arxiv_2511_20681.paper_coeff_rmse_reconciled`,
  `Papers.arxiv_2511_20681.paper_domain_joint_nonvacuity_witness`.

## Source correspondence

Corresponds to `main_v2.tex`:
* Sections 2.2--2.3 (`direct`, Eqs. (4)--(6)):
  `HasFarFieldPattern2D`, `hasFarFieldPattern2D_unique`, `InverseScatteringUniqueness`,
  `inverseScatteringUniqueness_distinguishes_obstacles`, `kite_verbatim_nonidentifiable`,
  `exists_kite_verbatim_nonidentifiable`, `star_verbatim_nonidentifiable`,
  `exists_star_verbatim_nonidentifiable`.
* Section 4, Tables 1--10, Section 4.5, and Appendix A (`inverse`, `class`, `A`):
  `standardScaleCol`, `standardScaleDataset`, `inverseStandardScaleVal`,
  `farFieldReshape_standardScaleDataset`, `IsEightyTenTenSplit`, `vecRMSE`, `multiOutputR2`,
  `confusionAccuracy`, `confusionRecall`, `confusionFromPredictions`, `testConfusionWitness`,
  `argmaxClass`, `evalDivideAndConquer`, `curveGridRmse`, `paper_taskSpecs_match_tabAp`,
  `paperClsNoiseTable`, `paperNoiseTables`, `paper_experimental_tables_verified`,
  `paper_coeff_rmse_reconciled`.
-/

@[expose] public section

namespace Papers.arxiv_2511_20681

/-! ### Section 1: Open Inverse Problem Uniqueness and Verbatim Non-Identifiability -/

section UniquenessAndNonIdentifiability

/-- Two-dimensional outgoing radiating far-field limit on the unit circle `‖x̂‖ = 1`:
`√R * exp(-i κ R) * uScat(R • x̂) → uInf(x̂)` as `R → ∞`. -/
def HasFarFieldPattern2D (κ : ℝ) (uScat uInf : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 →
    Filter.Tendsto
      (fun R : ℝ ↦ ((Real.sqrt R : ℂ) * Complex.exp (-(Complex.I * (κ : ℂ) * (R : ℂ)))) *
        uScat (R • xhat))
      Filter.atTop (nhds (uInf xhat))

lemma hasFarFieldPattern2D_def (κ : ℝ) (uScat uInf : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasFarFieldPattern2D κ uScat uInf ↔
      ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 →
        Filter.Tendsto
          (fun R : ℝ ↦ ((Real.sqrt R : ℂ) * Complex.exp (-(Complex.I * (κ : ℂ) * (R : ℂ)))) *
            uScat (R • xhat))
          Filter.atTop (nhds (uInf xhat)) := Iff.rfl

/-- Uniqueness of the outgoing far-field pattern on the unit circle `‖x̂‖ = 1`. -/
theorem hasFarFieldPattern2D_unique {κ : ℝ} {uScat uInf₁ uInf₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h₁ : HasFarFieldPattern2D κ uScat uInf₁) (h₂ : HasFarFieldPattern2D κ uScat uInf₂)
    {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1) : uInf₁ xhat = uInf₂ xhat :=
  tendsto_nhds_unique (h₁ xhat hx) (h₂ xhat hx)

/-- Uniqueness of the inverse electromagnetic scattering problem for a doubly-connected
impedance-coated magneto-dielectric cylinder (`IsAdmissibleScatteringBVP`) under a single oblique
TM incident wave `(r, φ)` in a physical non-degenerate interior-wavenumber regime
(`IsPhysicalRegime r`, `intWavenumberSq r ≠ 0`) — the open theoretical uniqueness problem for
inverse obstacle and impedance recovery. -/
def InverseScatteringUniqueness (r : ScatteringRegime) (φ : ℝ) : Prop :=
  IsPhysicalRegime r → intWavenumberSq r ≠ 0 →
  ∀ (U₁ U₂ : Set (EuclideanSpace ℝ (Fin 2))) (Γ₁₁ Γ₁₂ : Set Electromagnetism.Vec3R)
    (ν₁ ν₂ : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (lam₁ lam₂ : Electromagnetism.Vec3R → ℝ)
    (eExt₁ hExt₁ eInt₁ hInt₁ eExt₂ hExt₂ eInt₂ hInt₂ :
      EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C)
    (eInf hInf : EuclideanSpace ℝ (Fin 2) → ℂ),
    IsAdmissibleScatteringBVP r U₁ Γ₁₁ ν₁ lam₁ eExt₁ hExt₁ eInt₁ hInt₁ →
    IsAdmissibleScatteringBVP r U₂ Γ₁₂ ν₂ lam₂ eExt₂ hExt₂ eInt₂ hInt₂ →
    HasFarFieldPattern2D (extWavenumber r)
      (fun z ↦ eExt₁ z 2 - scalarIncidentWave r φ z) eInf →
    HasFarFieldPattern2D (extWavenumber r)
      (fun z ↦ hExt₁ z 2 - scalarIncidentMagWave z) hInf →
    HasFarFieldPattern2D (extWavenumber r)
      (fun z ↦ eExt₂ z 2 - scalarIncidentWave r φ z) eInf →
    HasFarFieldPattern2D (extWavenumber r)
      (fun z ↦ hExt₂ z 2 - scalarIncidentMagWave z) hInf →
    U₁ = U₂ ∧ Γ₁₁ = Γ₁₂ ∧ ∀ x ∈ Γ₁₁, lam₁ x = lam₂ x

/-- Contrapositive distinguishability consequence of `InverseScatteringUniqueness r φ`: two
admissible scattering solutions (`IsAdmissibleScatteringBVP`) in a physical non-degenerate regime
(`intWavenumberSq r ≠ 0`) with distinct obstacle geometry or distinct boundary impedance must
differ on at least one electric or magnetic far-field direction `x̂` with `‖x̂‖ = 1`. -/
theorem inverseScatteringUniqueness_distinguishes_obstacles {r : ScatteringRegime} {φ : ℝ}
    (hUniq : InverseScatteringUniqueness r φ) (hReg : IsPhysicalRegime r)
    (hIntK : intWavenumberSq r ≠ 0)
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin 2))} {Γ₁₁ Γ₁₂ : Set Electromagnetism.Vec3R}
    {ν₁ ν₂ : Electromagnetism.Vec3R → Electromagnetism.Vec3R}
    {lam₁ lam₂ : Electromagnetism.Vec3R → ℝ}
    {eExt₁ hExt₁ eInt₁ hInt₁ eExt₂ hExt₂ eInt₂ hInt₂ :
      EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C}
    {eInf₁ hInf₁ eInf₂ hInf₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hAdm₁ : IsAdmissibleScatteringBVP r U₁ Γ₁₁ ν₁ lam₁ eExt₁ hExt₁ eInt₁ hInt₁)
    (hAdm₂ : IsAdmissibleScatteringBVP r U₂ Γ₁₂ ν₂ lam₂ eExt₂ hExt₂ eInt₂ hInt₂)
    (hfE₁ : HasFarFieldPattern2D (extWavenumber r)
      (fun z ↦ eExt₁ z 2 - scalarIncidentWave r φ z) eInf₁)
    (hfH₁ : HasFarFieldPattern2D (extWavenumber r)
      (fun z ↦ hExt₁ z 2 - scalarIncidentMagWave z) hInf₁)
    (hfE₂ : HasFarFieldPattern2D (extWavenumber r)
      (fun z ↦ eExt₂ z 2 - scalarIncidentWave r φ z) eInf₂)
    (hfH₂ : HasFarFieldPattern2D (extWavenumber r)
      (fun z ↦ hExt₂ z 2 - scalarIncidentMagWave z) hInf₂)
    (hDiff : U₁ ≠ U₂ ∨ Γ₁₁ ≠ Γ₁₂ ∨ ∃ x ∈ Γ₁₁, lam₁ x ≠ lam₂ x) :
    (∃ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 ∧ eInf₁ xhat ≠ eInf₂ xhat) ∨
      (∃ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 ∧ hInf₁ xhat ≠ hInf₂ xhat) := by
  by_contra hSame; push Not at hSame
  have hfE₂' : HasFarFieldPattern2D (extWavenumber r)
      (fun z ↦ eExt₂ z 2 - scalarIncidentWave r φ z) eInf₁ := fun xhat hx ↦ by
    rw [hSame.1 xhat hx]; exact hfE₂ xhat hx
  have hfH₂' : HasFarFieldPattern2D (extWavenumber r)
      (fun z ↦ hExt₂ z 2 - scalarIncidentMagWave z) hInf₁ := fun xhat hx ↦ by
    rw [hSame.2 xhat hx]; exact hfH₂ xhat hx
  have hEq := hUniq hReg hIntK U₁ U₂ Γ₁₁ Γ₁₂ ν₁ ν₂ lam₁ lam₂ eExt₁ hExt₁ eInt₁ hInt₁
    eExt₂ hExt₂ eInt₂ hInt₂ eInf₁ hInf₁ hAdm₁ hAdm₂ hfE₁ hfH₁ hfE₂' hfH₂'
  rcases hDiff with h | h | ⟨x, hx, hlam⟩
  · exact h hEq.1
  · exact h hEq.2.1
  · exact hlam (hEq.2.2 x hx)

/-- Verbatim non-identifiability for `kiteCurve`: shifting `(α, β)` by `(c, -c)` (`c ≠ 0`)
produces distinct `KiteParams` (with distinct parameter vectors `kiteParamVec`) that yield the
exact same boundary curve `kiteCurve`, cylinder surface `cylinderSurface`, and 3D scattering BVP
satisfaction predicate. -/
theorem kite_verbatim_nonidentifiable (k : KiteParams) {c : ℝ} (hc : c ≠ 0) :
    let k' : KiteParams := ⟨k.alpha + c, k.beta - c, k.gamma, k.x0, k.y0, k.lam⟩
    k' ≠ k ∧ kiteParamVec k' ≠ kiteParamVec k ∧ kiteCurve k' = kiteCurve k ∧
    cylinderSurface (kiteCurve k') = cylinderSurface (kiteCurve k) ∧
    (∀ (r : ScatteringRegime) (Uimp : Set (EuclideanSpace ℝ (Fin 2)))
      (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (lam : Electromagnetism.Vec3R → ℝ)
      (Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C),
      Solves3DScatteringBVP r Uimp (cylinderSurface (kiteCurve k'))
        (cylinderSurface exteriorCircle) ν lam Eext Hext Eint Hint ↔
      Solves3DScatteringBVP r Uimp (cylinderSurface (kiteCurve k))
        (cylinderSurface exteriorCircle) ν lam Eext Hext Eint Hint) := by
  intro k'
  have hne : k' ≠ k := fun h ↦ hc (by linarith [congrArg KiteParams.alpha h])
  have hvec : kiteParamVec k' ≠ kiteParamVec k := fun h ↦ by
    have h0 := congrFun h 0; simp only [kiteParamVec_apply, Matrix.cons_val_zero] at h0
    exact hc (by linarith)
  have hcurve : kiteCurve k' = kiteCurve k := funext fun τ ↦ kiteCurve_param_shift k c τ
  have hsurf : cylinderSurface (kiteCurve k') = cylinderSurface (kiteCurve k) := by rw [hcurve]
  exact ⟨hne, hvec, hcurve, hsurf, fun _ _ _ _ _ _ _ _ ↦ by rw [hsurf]⟩

private lemma norm_fin2_axis_point_one (x y : ℝ) (hx : x = 0 ∧ y = 0.1 ∨ x = 0.1 ∧ y = 0) :
    ‖!₂[x, y]‖ = 0.1 := by
  have hsq : ‖!₂[x, y]‖ ^ 2 = (0.1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]

/-- Concrete intended-domain witness of verbatim kite non-identifiability inside
`diskOpen2D exteriorCircleRadius`, with simple closed boundary curves disjoint from the exterior
cylinder and fixed impedance `paperFixedImpedance`. -/
theorem exists_kite_verbatim_nonidentifiable :
    ∃ k₁ k₂ : KiteParams,
      k₁ ≠ k₂ ∧ kiteParamVec k₁ ≠ kiteParamVec k₂ ∧
      k₁.lam = paperFixedImpedance ∧ k₂.lam = paperFixedImpedance ∧
      BoundaryElement.IsClosedCurve (kiteCurve k₁) 0 (2 * Real.pi) ∧
      BoundaryElement.IsClosedCurve (kiteCurve k₂) 0 (2 * Real.pi) ∧
      (∀ τ, ‖kiteCurve k₁ τ‖ < exteriorCircleRadius) ∧
      Disjoint (cylinderSurface (kiteCurve k₁)) (cylinderSurface exteriorCircle) ∧
      kiteCurve k₁ = kiteCurve k₂ ∧
      cylinderSurface (kiteCurve k₁) = cylinderSurface (kiteCurve k₂) := by
  let k : KiteParams := ⟨0.15, 0.10, 0.25, 0, 0.1, paperFixedImpedance⟩
  let k' : KiteParams := ⟨k.alpha + 0.05, k.beta - 0.05, k.gamma, k.x0, k.y0, k.lam⟩
  have hni := kite_verbatim_nonidentifiable k (c := 0.05) (by norm_num)
  have hab : k.alpha + k.beta ≠ 0 := by dsimp [k]; norm_num
  have hg : k.gamma ≠ 0 := by dsimp [k]; norm_num
  have hbound : max |k.alpha + k.beta| |k.gamma| + ‖!₂[k.x0, k.y0]‖ < exteriorCircleRadius := by
    rw [norm_fin2_axis_point_one k.x0 k.y0 (Or.inl ⟨rfl, rfl⟩), exteriorCircleRadius_eq_four_fifths]
    dsimp [k]; norm_num
  have hlt : ∀ τ, ‖kiteCurve k τ‖ < exteriorCircleRadius :=
    norm_kiteCurve_lt_exteriorCircleRadius hbound
  have hc₁ : BoundaryElement.IsClosedCurve (kiteCurve k') 0 (2 * Real.pi) := by
    rw [hni.2.2.1]; exact isClosedCurve_kiteCurve hab hg
  have hlt' : ∀ τ, ‖kiteCurve k' τ‖ < exteriorCircleRadius := fun τ ↦ by
    rw [hni.2.2.1]; exact hlt τ
  exact ⟨k', k, hni.1, hni.2.1, rfl, rfl, hc₁, isClosedCurve_kiteCurve hab hg, hlt',
    disjoint_cylinderSurface_of_norm_lt fun τ _ ↦ hlt' τ, hni.2.2.1, hni.2.2.2.1⟩

/-- Verbatim non-identifiability for `starCurve`: any two `StarParams Q` sharing `α₀`, `α`,
`(x₀, y₀)`, `λ`, and total sine coefficient `∑ q, β_q` generate the exact same `starCurve`,
`cylinderSurface`, and 3D scattering BVP satisfaction predicate even when `s₁ ≠ s₂`. -/
theorem star_verbatim_nonidentifiable {Q : ℕ} {s₁ s₂ : StarParams Q}
    (hne : s₁ ≠ s₂) (hα₀ : s₁.alpha0 = s₂.alpha0) (hα : s₁.alpha = s₂.alpha)
    (hβ : ∑ q : Fin Q, s₁.beta q = ∑ q : Fin Q, s₂.beta q)
    (hx₀ : s₁.x0 = s₂.x0) (hy₀ : s₁.y0 = s₂.y0) :
    s₁ ≠ s₂ ∧ starCurve s₁ = starCurve s₂ ∧
    cylinderSurface (starCurve s₁) = cylinderSurface (starCurve s₂) ∧
    (∀ (r : ScatteringRegime) (Uimp : Set (EuclideanSpace ℝ (Fin 2)))
      (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (lam : Electromagnetism.Vec3R → ℝ)
      (Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C),
      Solves3DScatteringBVP r Uimp (cylinderSurface (starCurve s₁))
        (cylinderSurface exteriorCircle) ν lam Eext Hext Eint Hint ↔
      Solves3DScatteringBVP r Uimp (cylinderSurface (starCurve s₂))
        (cylinderSurface exteriorCircle) ν lam Eext Hext Eint Hint) := by
  have hcurve : starCurve s₁ = starCurve s₂ :=
    funext fun τ ↦ starCurve_param_shift_beta hα₀ hα hβ hx₀ hy₀ τ
  have hsurf : cylinderSurface (starCurve s₁) = cylinderSurface (starCurve s₂) := by rw [hcurve]
  exact ⟨hne, hcurve, hsurf, fun _ _ _ _ _ _ _ _ ↦ by rw [hsurf]⟩

/-- Concrete intended-domain witness of verbatim star non-identifiability for `Q = 5`
(`paperStarModeCount`) inside `diskOpen2D exteriorCircleRadius`, with distinct `13`- and
`14`-dimensional regression vectors yet identical simple closed curves and cylinder surfaces. -/
theorem exists_star_verbatim_nonidentifiable :
    ∃ s₁ s₂ : StarParams 5,
      s₁ ≠ s₂ ∧ starParamVecFixedLam s₁ ≠ starParamVecFixedLam s₂ ∧
      starParamVecVarLam s₁ ≠ starParamVecVarLam s₂ ∧
      s₁.lam = paperFixedImpedance ∧ s₂.lam = paperFixedImpedance ∧
      BoundaryElement.IsClosedCurve (starCurve s₁) 0 (2 * Real.pi) ∧
      BoundaryElement.IsClosedCurve (starCurve s₂) 0 (2 * Real.pi) ∧
      (∀ τ, ‖starCurve s₁ τ‖ < exteriorCircleRadius) ∧
      Disjoint (cylinderSurface (starCurve s₁)) (cylinderSurface exteriorCircle) ∧
      starCurve s₁ = starCurve s₂ ∧
      cylinderSurface (starCurve s₁) = cylinderSurface (starCurve s₂) := by
  let s₁ : StarParams 5 := ⟨0.3, fun _ ↦ 0.1, ![0.2, 0, 0, 0, 0], 0.05, -0.05, paperFixedImpedance⟩
  let s₂ : StarParams 5 := ⟨0.3, fun _ ↦ 0.1, ![0, 0.2, 0, 0, 0], 0.05, -0.05, paperFixedImpedance⟩
  have hne : s₁ ≠ s₂ := fun h ↦ by
    have h0 := congrFun (congrArg StarParams.beta h) 0; norm_num [s₁, s₂] at h0
  have hfix : starParamVecFixedLam s₁ ≠ starParamVecFixedLam s₂ := fun h ↦ by
    have h6 := congrFun h 6; simp only [starParamVecFixedLam_apply, Matrix.cons_val] at h6
    norm_num [s₁, s₂] at h6
  have hvar : starParamVecVarLam s₁ ≠ starParamVecVarLam s₂ := fun h ↦ by
    have h6 := congrFun h 6; simp only [starParamVecVarLam_apply, Matrix.cons_val] at h6
    norm_num [s₁, s₂] at h6
  have hβsum : ∑ q : Fin 5, s₁.beta q = ∑ q : Fin 5, s₂.beta q := by
    simp only [Fin.sum_univ_five]; norm_num [s₁, s₂]
  have hni := star_verbatim_nonidentifiable hne rfl rfl hβsum rfl rfl
  have hsum_abs : ∑ q : Fin 5, (|s₁.alpha q| + |s₁.beta q|) = 0.7 := by
    simp only [Fin.sum_univ_five]; norm_num [s₁]
  have hcenter : ‖!₂[s₁.x0, s₁.y0]‖ < 0.1 := by
    have hsq : ‖!₂[s₁.x0, s₁.y0]‖ ^ 2 < (0.1 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [s₁]; norm_num
    nlinarith [norm_nonneg !₂[s₁.x0, s₁.y0]]
  have hbound : s₁.alpha0 * (1 + (1 / (2 * ((5 : ℕ) : ℝ))) *
      ∑ q : Fin 5, (|s₁.alpha q| + |s₁.beta q|)) + ‖!₂[s₁.x0, s₁.y0]‖ <
      exteriorCircleRadius := by
    rw [hsum_abs, exteriorCircleRadius_eq_four_fifths]; dsimp [s₁]; linarith
  have hc₁ : BoundaryElement.IsClosedCurve (starCurve s₁) 0 (2 * Real.pi) :=
    isClosedCurve_starCurve (by norm_num) (by dsimp [s₁]; norm_num) (by rw [hsum_abs]; norm_num)
  have hc₂ : BoundaryElement.IsClosedCurve (starCurve s₂) 0 (2 * Real.pi) := by
    rw [← hni.2.1]; exact hc₁
  have hlt : ∀ τ, ‖starCurve s₁ τ‖ < exteriorCircleRadius :=
    norm_starCurve_lt_exteriorCircleRadius (by norm_num) (by dsimp [s₁]; norm_num) hbound
  exact ⟨s₁, s₂, hne, hfix, hvar, rfl, rfl, hc₁, hc₂, hlt,
    disjoint_cylinderSurface_of_norm_lt fun τ _ ↦ hlt τ, hni.2.1, hni.2.2.1⟩

end UniquenessAndNonIdentifiability

/-! ### Section 2: StandardScaler Preprocessing, Splits, and Regression Metrics -/

section StandardScalerAndRegressionMetrics

section StandardScaler

variable {ι : Type*} [Fintype ι]

/-- Exact bridge relating `ProbabilityTheory.sampleStdDev` to
`ProbabilityTheory.centeredL2Norm / √|ι|`. -/
theorem sampleStdDev_eq_centeredL2Norm_div_sqrt (x : ι → ℝ) :
    ProbabilityTheory.sampleStdDev x =
      ProbabilityTheory.centeredL2Norm x / Real.sqrt (Fintype.card ι : ℝ) := by
  rw [ProbabilityTheory.sampleStdDev_def, ProbabilityTheory.sampleVariance_eq_centeredL2Norm_sq_div,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (ProbabilityTheory.centeredL2Norm_nonneg x)]
/-- `StandardScaler` feature-column transform `i ↦ (x i - sampleMean x) / sampleStdDev x`,
totalized to `0` on constant columns via division by `0`. -/
noncomputable def standardScaleCol (x : ι → ℝ) (i : ι) : ℝ :=
  ProbabilityTheory.centerVec x i / ProbabilityTheory.sampleStdDev x
lemma standardScaleCol_def (x : ι → ℝ) : standardScaleCol x =
    fun i ↦ ProbabilityTheory.centerVec x i / ProbabilityTheory.sampleStdDev x := rfl
@[simp, grind =] lemma standardScaleCol_apply (x : ι → ℝ) (i : ι) :
    standardScaleCol x i = ProbabilityTheory.centerVec x i / ProbabilityTheory.sampleStdDev x := rfl
/-- Columnwise `StandardScaler` applied across all feature columns of a dataset matrix
`X : ι → κ → ℝ`. -/
noncomputable def standardScaleDataset {κ : Type*} (X : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  standardScaleCol (fun n ↦ X n j) i
lemma standardScaleDataset_def {κ : Type*} (X : ι → κ → ℝ) (i : ι) (j : κ) :
    standardScaleDataset X i j = standardScaleCol (fun n ↦ X n j) i := rfl
/-- Inverse `StandardScaler` transform `z ↦ sampleMean x + sampleStdDev x * z`. -/
noncomputable def inverseStandardScaleVal (x : ι → ℝ) (z : ℝ) : ℝ :=
  ProbabilityTheory.sampleMean x + ProbabilityTheory.sampleStdDev x * z
lemma inverseStandardScaleVal_def (x : ι → ℝ) (z : ℝ) :
    inverseStandardScaleVal x z =
      ProbabilityTheory.sampleMean x + ProbabilityTheory.sampleStdDev x * z := rfl
/-- Exact bridge relating `standardScaleCol x` to `√|ι| • ProbabilityTheory.standardizeVec x`. -/
theorem standardScaleCol_eq_sqrt_card_smul_standardizeVec (x : ι → ℝ) (i : ι) :
    standardScaleCol x i =
      Real.sqrt (Fintype.card ι : ℝ) * ProbabilityTheory.standardizeVec x i := by
  by_cases hx : ∃ a b : ι, x a ≠ x b
  · have hnorm_ne := (ProbabilityTheory.centeredL2Norm_ne_zero_iff_exists_ne x).mpr hx
    rcases hx with ⟨a, _⟩
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (@Fintype.card_pos ι _ ⟨a⟩)
    have hsqrt_ne : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
    rw [standardScaleCol_apply, sampleStdDev_eq_centeredL2Norm_div_sqrt,
      ProbabilityTheory.standardizeVec_apply]
    field_simp [hnorm_ne, hsqrt_ne]
  · push Not at hx
    have hnorm0 := (ProbabilityTheory.centeredL2Norm_eq_zero_iff_const x).mpr hx
    have hstd0 : ProbabilityTheory.sampleStdDev x = 0 := by
      rw [sampleStdDev_eq_centeredL2Norm_div_sqrt, hnorm0, zero_div]
    rw [standardScaleCol_apply, hstd0, div_zero, ProbabilityTheory.standardizeVec_apply, hnorm0,
      div_zero, mul_zero]
/-- Any `StandardScaler`-transformed column has empirical mean `0`. -/
theorem sampleMean_standardScaleCol (x : ι → ℝ) :
    ProbabilityTheory.sampleMean (standardScaleCol x) = 0 := by
  have hfun : standardScaleCol x =
      fun i ↦ Real.sqrt (Fintype.card ι : ℝ) * ProbabilityTheory.standardizeVec x i :=
    funext (standardScaleCol_eq_sqrt_card_smul_standardizeVec x)
  rw [hfun, ProbabilityTheory.sampleMean_const_mul, ProbabilityTheory.sampleMean_standardizeVec,
    mul_zero]
/-- On any nonconstant column, `standardScaleCol x` has unit sample variance. -/
theorem sampleVariance_standardScaleCol {x : ι → ℝ} (hx : ∃ a b : ι, x a ≠ x b) :
    ProbabilityTheory.sampleVariance (standardScaleCol x) = 1 := by
  rcases hx with ⟨a, b, hab⟩
  have hne : ∃ a b : ι, x a ≠ x b := ⟨a, b, hab⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (@Fintype.card_pos ι _ ⟨a⟩)
  have hfun : ProbabilityTheory.centerVec (standardScaleCol x) =
      fun i ↦ Real.sqrt (Fintype.card ι : ℝ) * ProbabilityTheory.standardizeVec x i := by
    ext i; rw [ProbabilityTheory.centerVec_apply, sampleMean_standardScaleCol, sub_zero,
      standardScaleCol_eq_sqrt_card_smul_standardizeVec]
  rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec]
  have hsum : ∑ i : ι, ProbabilityTheory.centerVec (standardScaleCol x) i ^ 2 =
      (Fintype.card ι : ℝ) := by
    simp_rw [hfun, mul_pow, Real.sq_sqrt hcard_pos.le, ← Finset.mul_sum,
      ProbabilityTheory.sum_sq_standardizeVec_of_exists_ne hne, mul_one]
  rw [hsum, div_self hcard_pos.ne']
/-- `ProbabilityTheory.sampleStdDev (standardScaleCol x) = 1` holds iff `x` is nonconstant. -/
theorem sampleStdDev_standardScaleCol_eq_one_iff (x : ι → ℝ) :
    ProbabilityTheory.sampleStdDev (standardScaleCol x) = 1 ↔ ∃ a b : ι, x a ≠ x b := by
  constructor
  · intro h1; by_contra hconst; push Not at hconst
    have hzero : standardScaleCol x = 0 := by
      ext i; rw [standardScaleCol_apply, (ProbabilityTheory.sampleStdDev_eq_zero_iff x).mpr hconst,
        div_zero, Pi.zero_apply]
    have hvar0 : ProbabilityTheory.sampleVariance (standardScaleCol x) = 0 := by
      rw [hzero]; exact ProbabilityTheory.sampleVariance_const 0
    rw [ProbabilityTheory.sampleStdDev_def, hvar0, Real.sqrt_zero] at h1; exact zero_ne_one h1
  · intro hx; rw [ProbabilityTheory.sampleStdDev_def, sampleVariance_standardScaleCol hx,
      Real.sqrt_one]
/-- Exact round-trip inversion of `standardScaleCol` on any nonconstant column. -/
theorem inverseStandardScaleVal_standardScaleCol {x : ι → ℝ} (hx : ∃ a b : ι, x a ≠ x b)
    (i : ι) : inverseStandardScaleVal x (standardScaleCol x i) = x i := by
  have hstd_ne : ProbabilityTheory.sampleStdDev x ≠ 0 :=
    ((ProbabilityTheory.sampleStdDev_pos_iff x).mpr hx).ne'
  rw [inverseStandardScaleVal_def, standardScaleCol_apply, ProbabilityTheory.centerVec_apply,
    mul_div_cancel₀ _ hstd_ne]; ring
/-- Shift invariance of `standardScaleCol`. -/
theorem standardScaleCol_add_const (x : ι → ℝ) (c : ℝ) :
    standardScaleCol (fun i ↦ x i + c) = standardScaleCol x := by
  ext i; rw [standardScaleCol_eq_sqrt_card_smul_standardizeVec,
    ProbabilityTheory.standardizeVec_add_const, ← standardScaleCol_eq_sqrt_card_smul_standardizeVec]
/-- Positive scaling invariance of `standardScaleCol`. -/
theorem standardScaleCol_const_mul_pos {c : ℝ} (hc : 0 < c) (x : ι → ℝ) :
    standardScaleCol (fun i ↦ c * x i) = standardScaleCol x := by
  ext i; rw [standardScaleCol_eq_sqrt_card_smul_standardizeVec,
    ProbabilityTheory.standardizeVec_const_mul_pos hc,
    ← standardScaleCol_eq_sqrt_card_smul_standardizeVec]
end StandardScaler
/-- Channel-major `farFieldReshape C₀ T₀` commutes with columnwise `standardScaleDataset`:
standardizing flattened far-field columns coincides entrywise with standardizing each reshaped
`(angle i, channel c)` feature across samples. -/
theorem farFieldReshape_standardScaleDataset {N C₀ T₀ : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin (C₀ * T₀))) (n : Fin N) (i : Fin T₀) (c : Fin C₀) :
    farFieldReshape C₀ T₀ (WithLp.toLp 2 (standardScaleDataset (fun m k ↦ X m k) n)) i c =
      standardScaleCol (fun m ↦ farFieldReshape C₀ T₀ (X m) i c) n := by
  rw [farFieldReshape_apply]
  change standardScaleDataset (fun m k ↦ (X m).ofLp k) n (finProdFinEquiv (c, i)) = _
  rw [standardScaleDataset_def]; simp only [farFieldReshape_apply]
/-- Exact `80% / 10% / 10%` integer dataset partition into training, validation, and test splits. -/
def IsEightyTenTenSplit (nTrain nValid nTest N : ℕ) : Prop :=
  nTrain + nValid + nTest = N ∧ 10 * nTrain = 8 * N ∧ 10 * nValid = N ∧ 10 * nTest = N
lemma isEightyTenTenSplit_iff (nTrain nValid nTest N : ℕ) :
    IsEightyTenTenSplit nTrain nValid nTest N ↔
      nTrain + nValid + nTest = N ∧ 10 * nTrain = 8 * N ∧ 10 * nValid = N ∧ 10 * nTest = N :=
  Iff.rfl
section MultiOutputMetrics
/-- Sample mean vector `s̄` across `N` ground-truth vectors `s : Fin N → Fin P → ℝ`. -/
noncomputable def sampleMeanVec {N P : ℕ} (s : Fin N → Fin P → ℝ) : Fin P → ℝ :=
  fun j ↦ Statistics.sampleMean (fun n ↦ s n j)
lemma sampleMeanVec_def {N P : ℕ} (s : Fin N → Fin P → ℝ) (j : Fin P) :
    sampleMeanVec s j = Statistics.sampleMean (fun n ↦ s n j) := rfl
/-- Multi-output regression RMSE `√(N⁻¹ ∑ n, ‖ŝ_n - s_n‖₂²)` (`= √(mseLoss sPred sTrue)`). -/
noncomputable def vecRMSE {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) : ℝ :=
  Real.sqrt (mseLoss sPred sTrue)
lemma vecRMSE_def {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    vecRMSE sPred sTrue = Real.sqrt (mseLoss sPred sTrue) := rfl
/-- Multi-output regression RMSE `vecRMSE sPred sTrue` is always nonnegative. -/
theorem vecRMSE_nonneg {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    0 ≤ vecRMSE sPred sTrue := Real.sqrt_nonneg _
/-- Squared `vecRMSE` equals `mseLoss`. -/
theorem vecRMSE_sq_eq_mseLoss {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    vecRMSE sPred sTrue ^ 2 = mseLoss sPred sTrue := Real.sq_sqrt (mseLoss_nonneg sPred sTrue)
/-- Explicit coordinatewise double-sum square-root expansion of `vecRMSE`. -/
theorem vecRMSE_eq_sqrt_sum_sq {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    vecRMSE sPred sTrue =
      Real.sqrt ((1 / (N : ℝ)) * ∑ n : Fin N, ∑ j : Fin P, (sPred n j - sTrue n j) ^ 2) := by
  rw [vecRMSE_def, mseLoss_eq_sum_sq]
/-- Exact bridge relating `vecRMSE` to `NeuralNetwork.overallRootMeanSquareError`. -/
theorem vecRMSE_eq_sqrt_mul_overallRMSE {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    vecRMSE sPred sTrue =
      Real.sqrt (P : ℝ) * NeuralNetwork.overallRootMeanSquareError sPred sTrue := by
  rw [vecRMSE_eq_sqrt_sum_sq, NeuralNetwork.overallRootMeanSquareError_eq_sqrt_double_sum]
  by_cases hP : P = 0
  · subst hP; simp
  · have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP)
    rw [← Real.sqrt_mul (Nat.cast_nonneg P)]; congr 1; simp only [Fintype.card_fin]
    field_simp [hP_pos.ne']
/-- Relation between `vecRMSE` and the sum of squared per-coefficient RMSEs. -/
theorem vecRMSE_sq_eq_sum_perCoeff_rmse_sq {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    vecRMSE sPred sTrue ^ 2 =
      ∑ j : Fin P,
        NumericalAnalysis.rootMeanSquareError (fun n ↦ sPred n j) (fun n ↦ sTrue n j) ^ 2 := by
  by_cases hP : P = 0
  · subst hP; simp [vecRMSE_eq_sqrt_sum_sq]
  · have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP)
    rw [vecRMSE_eq_sqrt_mul_overallRMSE, mul_pow, Real.sq_sqrt hP_pos.le,
      NeuralNetwork.overallRootMeanSquareError_sq_eq_mean_sq, Fintype.card_fin]
    field_simp [hP_pos.ne']
/-- For `0 < N`, `vecRMSE sPred sTrue = 0` holds if and only if `sPred = sTrue`. -/
theorem vecRMSE_eq_zero_iff {N P : ℕ} (hN : 0 < N) (sPred sTrue : Fin N → Fin P → ℝ) :
    vecRMSE sPred sTrue = 0 ↔ sPred = sTrue := by
  rw [vecRMSE_def, Real.sqrt_eq_zero (mseLoss_nonneg sPred sTrue), mseLoss_eq_zero_iff hN]
/-- Total Euclidean vector variation `∑ n, ‖s_n - s̄‖₂²` appearing in the denominator of `R²`. -/
noncomputable def totalVecVariation {N P : ℕ} (sTrue : Fin N → Fin P → ℝ) : ℝ :=
  ∑ n : Fin N, ‖WithLp.toLp 2 (sTrue n) - WithLp.toLp 2 (sampleMeanVec sTrue)‖ ^ 2
lemma totalVecVariation_def {N P : ℕ} (sTrue : Fin N → Fin P → ℝ) :
    totalVecVariation sTrue =
      ∑ n : Fin N, ‖WithLp.toLp 2 (sTrue n) - WithLp.toLp 2 (sampleMeanVec sTrue)‖ ^ 2 := rfl
/-- Total Euclidean vector variation `totalVecVariation sTrue` is always nonnegative. -/
theorem totalVecVariation_nonneg {N P : ℕ} (sTrue : Fin N → Fin P → ℝ) :
    0 ≤ totalVecVariation sTrue := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Multi-output coefficient of determination
`R² = 1 - (∑ n, ‖ŝ_n - s_n‖₂²) / (∑ n, ‖s_n - s̄‖₂²)`. -/
noncomputable def multiOutputR2 {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) : ℝ :=
  1 - (∑ n : Fin N, ‖WithLp.toLp 2 (sPred n) - WithLp.toLp 2 (sTrue n)‖ ^ 2) /
    totalVecVariation sTrue
lemma multiOutputR2_def {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    multiOutputR2 sPred sTrue =
      1 - (∑ n : Fin N, ‖WithLp.toLp 2 (sPred n) - WithLp.toLp 2 (sTrue n)‖ ^ 2) /
        totalVecVariation sTrue := rfl
/-- Coordinate sum identity for the numerator of `multiOutputR2` via
`Statistics.residualSumSquares`. -/
theorem sum_residual_sq_eq_sum_residualSumSquares {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    ∑ n : Fin N, ‖WithLp.toLp 2 (sPred n) - WithLp.toLp 2 (sTrue n)‖ ^ 2 =
      ∑ j : Fin P, Statistics.residualSumSquares (fun n ↦ sPred n j) (fun n ↦ sTrue n j) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Statistics.residualSumSquares_def]
  exact Finset.sum_comm
/-- Coordinate sum identity for `totalVecVariation` via `Statistics.totalSumSquares`. -/
theorem totalVecVariation_eq_sum_totalSumSquares {N P : ℕ} (sTrue : Fin N → Fin P → ℝ) :
    totalVecVariation sTrue =
      ∑ j : Fin P, Statistics.totalSumSquares (fun n ↦ sTrue n j) := by
  rw [totalVecVariation_def]
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Statistics.totalSumSquares_def,
    sampleMeanVec_def]
  exact Finset.sum_comm
/-- Exact coordinatewise RSS/TSS formula for `multiOutputR2`. -/
theorem multiOutputR2_eq_one_sub_sum_rss_div_sum_tss {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    multiOutputR2 sPred sTrue =
      1 - (∑ j : Fin P, Statistics.residualSumSquares (fun n ↦ sPred n j) (fun n ↦ sTrue n j)) /
        (∑ j : Fin P, Statistics.totalSumSquares (fun n ↦ sTrue n j)) := by
  rw [multiOutputR2_def, sum_residual_sq_eq_sum_residualSumSquares,
    totalVecVariation_eq_sum_totalSumSquares]
/-- Exact RMSE expression for `multiOutputR2` when `0 < N`. -/
theorem multiOutputR2_eq_one_sub_card_mul_vecRMSE_sq {N P : ℕ} (hN : 0 < N)
    (sPred sTrue : Fin N → Fin P → ℝ) :
    multiOutputR2 sPred sTrue =
      1 - ((N : ℝ) * vecRMSE sPred sTrue ^ 2) / totalVecVariation sTrue := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [multiOutputR2_def, vecRMSE_sq_eq_mseLoss, mseLoss_def]; congr 2; field_simp [hN_ne]
/-- For `P = 1`, `multiOutputR2` reduces directly to `Statistics.varianceAccountedFor`. -/
theorem multiOutputR2_finOne_eq_varianceAccountedFor {N : ℕ} (sPred sTrue : Fin N → Fin 1 → ℝ) :
    multiOutputR2 sPred sTrue =
      Statistics.varianceAccountedFor (fun n ↦ sPred n 0) (fun n ↦ sTrue n 0) := by
  rw [multiOutputR2_eq_one_sub_sum_rss_div_sum_tss, Fin.sum_univ_one, Fin.sum_univ_one,
    Statistics.varianceAccountedFor_def]
/-- `multiOutputR2` is always bounded above by `1`. -/
theorem multiOutputR2_le_one {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    multiOutputR2 sPred sTrue ≤ 1 := by
  rw [multiOutputR2_def]
  have hnum : 0 ≤ ∑ n : Fin N, ‖WithLp.toLp 2 (sPred n) - WithLp.toLp 2 (sTrue n)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [div_nonneg hnum (totalVecVariation_nonneg sTrue)]
/-- On a nonconstant target dataset (`0 < totalVecVariation sTrue`), `multiOutputR2 sPred sTrue = 1`
holds if and only if `sPred = sTrue`. -/
theorem multiOutputR2_eq_one_iff {N P : ℕ} {sPred sTrue : Fin N → Fin P → ℝ}
    (htot : 0 < totalVecVariation sTrue) :
    multiOutputR2 sPred sTrue = 1 ↔ sPred = sTrue := by
  rw [multiOutputR2_def, sub_eq_self, div_eq_zero_iff, or_iff_left htot.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ ?_, fun h n _ ↦ by rw [h, sub_self, norm_zero, zero_pow two_ne_zero]⟩
  ext n j
  have hn : ‖WithLp.toLp 2 (sPred n) - WithLp.toLp 2 (sTrue n)‖ = 0 :=
    sq_eq_zero_iff.mp (h n (Finset.mem_univ n))
  exact congrArg (fun v : EuclideanSpace ℝ (Fin P) ↦ v j) (sub_eq_zero.mp (norm_eq_zero.mp hn))
/-- On a nonconstant target dataset, predicting `sampleMeanVec sTrue` gives `multiOutputR2 = 0`. -/
theorem multiOutputR2_const_mean {N P : ℕ} {sTrue : Fin N → Fin P → ℝ}
    (htot : 0 < totalVecVariation sTrue) :
    multiOutputR2 (fun _ ↦ sampleMeanVec sTrue) sTrue = 0 := by
  have hsymm : ∑ n : Fin N, ‖WithLp.toLp 2 (sampleMeanVec sTrue) - WithLp.toLp 2 (sTrue n)‖ ^ 2 =
      totalVecVariation sTrue := by
    rw [totalVecVariation_def]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [norm_sub_rev (WithLp.toLp 2 (sampleMeanVec sTrue))]
  rw [multiOutputR2_def, hsymm, div_self htot.ne', sub_self]
/-- On a dataset where every coordinate is nonconstant (`∀ j, 0 < totalSumSquares`),
`multiOutputR2` equals the TSS-weighted average of the coordinatewise `Statistics.vecVAF`
scores. -/
theorem multiOutputR2_eq_weighted_vaf {N P : ℕ} {sPred sTrue : Fin N → Fin P → ℝ}
    (htot : 0 < totalVecVariation sTrue)
    (htss : ∀ j : Fin P, 0 < Statistics.totalSumSquares (fun n ↦ sTrue n j)) :
    multiOutputR2 sPred sTrue =
      (∑ j : Fin P,
        Statistics.totalSumSquares (fun n ↦ sTrue n j) * Statistics.vecVAF sPred sTrue j) /
      totalVecVariation sTrue := by
  have hterm : ∀ j : Fin P,
      Statistics.totalSumSquares (fun n ↦ sTrue n j) * Statistics.vecVAF sPred sTrue j =
        Statistics.totalSumSquares (fun n ↦ sTrue n j) -
          Statistics.residualSumSquares (fun n ↦ sPred n j) (fun n ↦ sTrue n j) := fun j ↦ by
    rw [Statistics.vecVAF_apply, Statistics.varianceAccountedFor_def, mul_sub, mul_one,
      mul_div_cancel₀ _ (htss j).ne']
  simp_rw [hterm, Finset.sum_sub_distrib, ← totalVecVariation_eq_sum_totalSumSquares, sub_div,
    div_self htot.ne', multiOutputR2_eq_one_sub_sum_rss_div_sum_tss,
    totalVecVariation_eq_sum_totalSumSquares]
end MultiOutputMetrics

end StandardScalerAndRegressionMetrics

/-! ### Section 3: Classification Metrics, Voronoi Bridges, and Confusion Matrices -/

section ClassificationMetrics

/-- Row sum `∑ j, c.counts k j` (total true samples of class `k`) in a `ConfusionCounts`. -/
def confusionRowSum (c : ConfusionCounts) (k : Fin 3) : ℕ := ∑ j : Fin 3, c.counts k j
lemma confusionRowSum_def (c : ConfusionCounts) (k : Fin 3) :
    confusionRowSum c k = ∑ j : Fin 3, c.counts k j := rfl
/-- Total sample count `∑ i, ∑ j, c.counts i j` in a `ConfusionCounts`. -/
def confusionTotal (c : ConfusionCounts) : ℕ := ∑ i : Fin 3, ∑ j : Fin 3, c.counts i j
lemma confusionTotal_def (c : ConfusionCounts) :
    confusionTotal c = ∑ i : Fin 3, ∑ j : Fin 3, c.counts i j := rfl
/-- Total sample count equals the sum of per-class row totals. -/
theorem confusionTotal_eq_sum_rowSum (c : ConfusionCounts) :
    confusionTotal c = ∑ k : Fin 3, confusionRowSum c k := rfl
/-- Total correctly classified samples `∑ i, c.counts i i` along the confusion diagonal. -/
def confusionCorrect (c : ConfusionCounts) : ℕ := ∑ i : Fin 3, c.counts i i
lemma confusionCorrect_def (c : ConfusionCounts) :
    confusionCorrect c = ∑ i : Fin 3, c.counts i i := rfl
/-- Overall classification accuracy `(∑ i, c.counts i i) / (∑ i, ∑ j, c.counts i j)`. -/
noncomputable def confusionAccuracy (c : ConfusionCounts) : ℝ :=
  (confusionCorrect c : ℝ) / (confusionTotal c : ℝ)
lemma confusionAccuracy_def (c : ConfusionCounts) :
    confusionAccuracy c = (confusionCorrect c : ℝ) / (confusionTotal c : ℝ) := rfl
/-- Per-class recall `c.counts k k / ∑ j, c.counts k j` for class `k`. -/
noncomputable def confusionRecall (c : ConfusionCounts) (k : Fin 3) : ℝ :=
  (c.counts k k : ℝ) / (confusionRowSum c k : ℝ)
lemma confusionRecall_def (c : ConfusionCounts) (k : Fin 3) :
    confusionRecall c k = (c.counts k k : ℝ) / (confusionRowSum c k : ℝ) := rfl
/-- Total correctly classified samples never exceeds the confusion matrix total. -/
theorem confusionCorrect_le_confusionTotal (c : ConfusionCounts) :
    confusionCorrect c ≤ confusionTotal c :=
  Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
/-- Overall classification accuracy `confusionAccuracy c` is always nonnegative. -/
theorem confusionAccuracy_nonneg (c : ConfusionCounts) : 0 ≤ confusionAccuracy c := by
  rw [confusionAccuracy_def]; positivity
/-- Overall classification accuracy `confusionAccuracy c` never exceeds `1`. -/
theorem confusionAccuracy_le_one (c : ConfusionCounts) : confusionAccuracy c ≤ 1 := by
  rw [confusionAccuracy_def]
  by_cases htot : confusionTotal c = 0
  · simp [htot]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero htot))]
    exact Nat.cast_le.mpr (confusionCorrect_le_confusionTotal c)
/-- Per-class recall `confusionRecall c k` is always nonnegative. -/
theorem confusionRecall_nonneg (c : ConfusionCounts) (k : Fin 3) : 0 ≤ confusionRecall c k := by
  rw [confusionRecall_def]; positivity
/-- Per-class recall `confusionRecall c k` never exceeds `1`. -/
theorem confusionRecall_le_one (c : ConfusionCounts) (k : Fin 3) : confusionRecall c k ≤ 1 := by
  rw [confusionRecall_def]
  by_cases hrow : confusionRowSum c k = 0
  · simp [hrow]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrow)), confusionRowSum_def]
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
/-- On a nonempty confusion matrix (`0 < confusionTotal c`), accuracy equals `1` if and only if
all off-diagonal confusion entries vanish. -/
theorem confusionAccuracy_eq_one_iff {c : ConfusionCounts} (htot : 0 < confusionTotal c) :
    confusionAccuracy c = 1 ↔ ∀ i j : Fin 3, i ≠ j → c.counts i j = 0 := by
  have hpos : (0 : ℝ) < (confusionTotal c : ℝ) := Nat.cast_pos.mpr htot
  rw [confusionAccuracy_def, div_eq_one_iff_eq hpos.ne', Nat.cast_inj]
  have hsum_split : confusionTotal c =
      confusionCorrect c + ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, c.counts i j := by
    rw [confusionTotal_eq_sum_rowSum, confusionCorrect_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [confusionRowSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  constructor
  · intro heq i j hij
    have hrem0 : ∑ i' : Fin 3, ∑ j' ∈ Finset.univ.erase i', c.counts i' j' = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hrem0 i (Finset.mem_univ i))
      j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  · intro hoff
    have hrem0 : ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, c.counts i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
        hoff i j (Finset.mem_erase.mp hj).1.symm
    omega
/-- On a nonempty class row (`0 < confusionRowSum c k`), per-class recall equals `1` if and only
if all off-diagonal entries in row `k` vanish. -/
theorem confusionRecall_eq_one_iff {c : ConfusionCounts} {k : Fin 3}
    (hrow : 0 < confusionRowSum c k) :
    confusionRecall c k = 1 ↔ ∀ j : Fin 3, j ≠ k → c.counts k j = 0 := by
  have hpos : (0 : ℝ) < (confusionRowSum c k : ℝ) := Nat.cast_pos.mpr hrow
  rw [confusionRecall_def, div_eq_one_iff_eq hpos.ne', Nat.cast_inj]
  have hsplit : confusionRowSum c k =
      c.counts k k + ∑ j ∈ Finset.univ.erase k, c.counts k j := by
    rw [confusionRowSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  constructor
  · intro heq j hjk
    have hrem0 : ∑ j' ∈ Finset.univ.erase k, c.counts k j' = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp hrem0 j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
  · intro hoff
    have hrem0 : ∑ j ∈ Finset.univ.erase k, c.counts k j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hoff j (Finset.mem_erase.mp hj).1
    omega
/-- Exact weighted-average identity: overall `confusionAccuracy c` equals the class-size-weighted
average of `confusionRecall c k` across `k : Fin 3`. -/
theorem confusionAccuracy_eq_weighted_recall (c : ConfusionCounts) :
    confusionAccuracy c =
      (∑ k : Fin 3, (confusionRowSum c k : ℝ) * confusionRecall c k) / (confusionTotal c : ℝ) := by
  rw [confusionAccuracy_def, confusionCorrect_def, Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [confusionRecall_def]
  by_cases hrow : confusionRowSum c k = 0
  · have hkk : c.counts k k = 0 := by
      have hle : c.counts k k ≤ confusionRowSum c k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      omega
    simp [hrow, hkk]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hrow)]
/-- Construct the `3 × 3` confusion matrix from `N` ground-truth/prediction pairs
`(yTrue, yPred)`. -/
def confusionFromPredictions {N : ℕ} (yTrue yPred : Fin N → ObstacleClass) : ConfusionCounts where
  counts i j := Finset.card (Finset.univ.filter fun n : Fin N ↦
    yTrue n = ofClassIndex i ∧ yPred n = ofClassIndex j)
lemma confusionFromPredictions_apply {N : ℕ} (yTrue yPred : Fin N → ObstacleClass) (i j : Fin 3) :
    (confusionFromPredictions yTrue yPred).counts i j =
      Finset.card (Finset.univ.filter fun n : Fin N ↦
        yTrue n = ofClassIndex i ∧ yPred n = ofClassIndex j) := rfl
private lemma card_filter_biUnion_fin3 {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (f : Fin N → Fin 3) :
    Finset.card (Finset.univ.filter P) =
      ∑ k : Fin 3, Finset.card (Finset.univ.filter fun n : Fin N ↦ P n ∧ f n = k) := by
  classical
  have hpart : Finset.univ.filter P =
      Finset.univ.biUnion fun k : Fin 3 ↦ Finset.univ.filter fun n : Fin N ↦ P n ∧ f n = k := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h ↦ ⟨f n, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3)) fun k ↦
      Finset.univ.filter fun n : Fin N ↦ P n ∧ f n = k := by
    intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro n hna hnb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hna hnb
    exact hab (hna.2.symm.trans hnb.2)
  rw [hpart, Finset.card_biUnion hdisj]
/-- Row sum `confusionRowSum (confusionFromPredictions yTrue yPred) k` counts samples with
ground-truth class `ofClassIndex k`. -/
theorem confusionRowSum_confusionFromPredictions {N : ℕ} (yTrue yPred : Fin N → ObstacleClass)
    (k : Fin 3) :
    confusionRowSum (confusionFromPredictions yTrue yPred) k =
      Finset.card (Finset.univ.filter fun n : Fin N ↦ yTrue n = ofClassIndex k) := by
  classical
  rw [confusionRowSum_def]; simp_rw [confusionFromPredictions_apply]
  rw [card_filter_biUnion_fin3 (fun n : Fin N ↦ yTrue n = ofClassIndex k)
    (fun n ↦ classIndex (yPred n))]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
  ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  exact fun _ ↦ ⟨fun hj ↦ by rw [hj, classIndex_ofClassIndex],
    fun hy ↦ by rw [← hy, ofClassIndex_classIndex]⟩
/-- Total sample count of `confusionFromPredictions yTrue yPred` equals `N`. -/
theorem confusionTotal_confusionFromPredictions {N : ℕ} (yTrue yPred : Fin N → ObstacleClass) :
    confusionTotal (confusionFromPredictions yTrue yPred) = N := by
  classical
  rw [confusionTotal_eq_sum_rowSum]; simp_rw [confusionRowSum_confusionFromPredictions]
  have h := card_filter_biUnion_fin3 (fun _ : Fin N ↦ True) (fun n ↦ classIndex (yTrue n))
  calc ∑ k : Fin 3, Finset.card (Finset.univ.filter fun n : Fin N ↦ yTrue n = ofClassIndex k)
      = ∑ k : Fin 3, Finset.card
          (Finset.univ.filter fun n : Fin N ↦ True ∧ classIndex (yTrue n) = k) := by
        refine Finset.sum_congr rfl fun k _ ↦ congrArg Finset.card ?_
        ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hy ↦ by rw [hy, classIndex_ofClassIndex],
          fun hk ↦ by rw [← hk, ofClassIndex_classIndex]⟩
    _ = Finset.card (Finset.univ.filter fun _ : Fin N ↦ True) := h.symm
    _ = N := by simp
/-- Empirical accuracy of `confusionFromPredictions yTrue yPred` equals the fraction of
correctly predicted indices `n : Fin N`. -/
theorem confusionAccuracy_confusionFromPredictions {N : ℕ} (yTrue yPred : Fin N → ObstacleClass) :
    confusionAccuracy (confusionFromPredictions yTrue yPred) =
      (Finset.card (Finset.univ.filter fun n : Fin N ↦ yPred n = yTrue n) : ℝ) / (N : ℝ) := by
  classical
  rw [confusionAccuracy_def, confusionTotal_confusionFromPredictions, confusionCorrect_def]
  congr 2; simp_rw [confusionFromPredictions_apply]
  rw [card_filter_biUnion_fin3 (fun n : Fin N ↦ yPred n = yTrue n) (fun n ↦ classIndex (yTrue n))]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
  ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.trans h1.symm, by rw [h1, classIndex_ofClassIndex]⟩,
    fun ⟨hpred, hi⟩ ↦ let hy : yTrue n = ofClassIndex i := by rw [← hi, ofClassIndex_classIndex]
      ⟨hy, hpred.trans hy⟩⟩
/-- Exact bridge equating `confusionAccuracy (confusionFromPredictions yTrue yPred)` with
`ProbabilityTheory.classificationAccuracy Finset.univ yPred yTrue`. -/
theorem confusionAccuracy_confusionFromPredictions_eq_classificationAccuracy {N : ℕ}
    (yTrue yPred : Fin N → ObstacleClass) :
    confusionAccuracy (confusionFromPredictions yTrue yPred) =
      ProbabilityTheory.classificationAccuracy Finset.univ yPred yTrue := by
  rw [confusionAccuracy_confusionFromPredictions, ProbabilityTheory.classificationAccuracy_apply,
    Finset.card_univ, Fintype.card_fin]
/-- Exact bridge equating per-class confusion recall with
`ProbabilityTheory.classificationAccuracy` restricted to the true-class Voronoi cluster
`ProbabilityTheory.voronoiCluster Finset.univ yTrue (ofClassIndex k)`. -/
theorem confusionRecall_confusionFromPredictions_eq_classificationAccuracy {N : ℕ}
    (yTrue yPred : Fin N → ObstacleClass) (k : Fin 3) :
    confusionRecall (confusionFromPredictions yTrue yPred) k =
      ProbabilityTheory.classificationAccuracy
        (ProbabilityTheory.voronoiCluster Finset.univ yTrue (ofClassIndex k)) yPred yTrue := by
  rw [confusionRecall_def, confusionRowSum_confusionFromPredictions,
    confusionFromPredictions_apply, ProbabilityTheory.classificationAccuracy_apply,
    ProbabilityTheory.voronoiCluster_apply]
  have hsub : (Finset.univ.filter fun n : Fin N ↦
        yTrue n = ofClassIndex k ∧ yPred n = ofClassIndex k) =
      ((Finset.univ.filter fun n : Fin N ↦ yTrue n = ofClassIndex k).filter fun n ↦
        yPred n = yTrue n) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans h1⟩⟩
  rw [hsub]
/-- Cluster-partition decomposition via `ProbabilityTheory.isClusterPartition_voronoiCluster` and
`ProbabilityTheory.classificationAccuracy_eq_sum_of_isClusterPartition`. -/
theorem confusionAccuracy_confusionFromPredictions_eq_weighted_voronoi {N : ℕ}
    (yTrue yPred : Fin N → ObstacleClass) :
    confusionAccuracy (confusionFromPredictions yTrue yPred) =
      ∑ c : ObstacleClass,
        ((ProbabilityTheory.voronoiCluster Finset.univ yTrue c).card : ℝ) / (N : ℝ) *
          ProbabilityTheory.classificationAccuracy
            (ProbabilityTheory.voronoiCluster Finset.univ yTrue c) yPred yTrue := by
  rw [confusionAccuracy_confusionFromPredictions_eq_classificationAccuracy]
  have hpart := ProbabilityTheory.isClusterPartition_voronoiCluster
    (S := (Finset.univ : Finset (Fin N))) (C := (Finset.univ : Finset ObstacleClass))
    (fun n _ ↦ Finset.mem_univ (yTrue n))
  simpa only [Finset.card_univ, Fintype.card_fin] using
    ProbabilityTheory.classificationAccuracy_eq_sum_of_isClusterPartition hpart yPred yTrue
/-- Witness confusion matrix for a 9000-sample three-class test evaluation:
3000 samples per class, 18 peanuts misclassified as kites, 85 kites misclassified as peanuts,
and zero star-class misclassifications. -/
def testConfusionWitness : ConfusionCounts where
  counts := ![![2982, 18, 0], ![85, 2915, 0], ![0, 0, 3000]]
/-- Quantitative verification of `testConfusionWitness` on the `9000`-sample confusion matrix
(`3000` per class, `85` kites as peanuts, `18` peanuts as kites): exact accuracy `8897 / 9000`,
exact recalls `0.994` and `1`, and `< 0.001` rounding bounds around `(0.988, 0.994, 0.972, 1.0)`. -/
theorem testConfusionWitness_metrics :
    confusionTotal testConfusionWitness = 9000 ∧
    testConfusionWitness.counts 0 1 = 18 ∧
    testConfusionWitness.counts 1 0 = 85 ∧
    confusionAccuracy testConfusionWitness = 8897 / 9000 ∧
    |confusionAccuracy testConfusionWitness - 0.988| < 0.001 ∧
    confusionRecall testConfusionWitness 0 = 0.994 ∧
    |confusionRecall testConfusionWitness 1 - 0.972| < 0.001 ∧
    confusionRecall testConfusionWitness 2 = 1 := by
  have hrow : ∀ k : Fin 3, confusionRowSum testConfusionWitness k = 3000 := fun k ↦ by
    fin_cases k <;> norm_num [confusionRowSum, testConfusionWitness, Fin.sum_univ_three]
  have htot : confusionTotal testConfusionWitness = 9000 := by
    rw [confusionTotal_eq_sum_rowSum, Fin.sum_univ_three, hrow 0, hrow 1, hrow 2]
  have hcorr : confusionCorrect testConfusionWitness = 8897 := by
    norm_num [confusionCorrect, testConfusionWitness, Fin.sum_univ_three]
  have hacc : confusionAccuracy testConfusionWitness = 8897 / 9000 := by
    rw [confusionAccuracy_def, hcorr, htot]; norm_num
  have hrec0 : confusionRecall testConfusionWitness 0 = 0.994 := by
    rw [confusionRecall_def, hrow 0]; change ((2982 : ℝ) / 3000) = 0.994; norm_num
  have hrec1 : confusionRecall testConfusionWitness 1 = 2915 / 3000 := by
    rw [confusionRecall_def, hrow 1]; change ((2915 : ℝ) / 3000) = 2915 / 3000; norm_num
  have hrec2 : confusionRecall testConfusionWitness 2 = 1 := by
    rw [confusionRecall_def, hrow 2]; change ((3000 : ℝ) / 3000) = 1; norm_num
  refine ⟨htot, rfl, rfl, hacc, ?_, hrec0, ?_, hrec2⟩
  · rw [hacc, abs_lt]; constructor <;> norm_num
  · rw [hrec1, abs_lt]; constructor <;> norm_num

end ClassificationMetrics

/-! ### Section 4: Divide-and-Conquer Pipeline, Curve Metric, and Experimental Tables -/

section DivideAndConquerAndTables

/-- Canonical argmax decoder mapping class-probability scores `p : Fin 3 → ℝ` to an
`ObstacleClass`, breaking ties in favor of `peanut`, then `kite`, then `star`. -/
noncomputable def argmaxClass (p : Fin 3 → ℝ) : ObstacleClass :=
  if p 0 ≥ p 1 ∧ p 0 ≥ p 2 then .peanut else if p 1 ≥ p 2 then .kite else .star
lemma argmaxClass_def (p : Fin 3 → ℝ) : argmaxClass p =
    if p 0 ≥ p 1 ∧ p 0 ≥ p 2 then .peanut else if p 1 ≥ p 2 then .kite else .star := rfl
/-- `argmaxClass p` always achieves the maximum probability score across all three classes. -/
theorem argmaxClass_le (p : Fin 3 → ℝ) (c : ObstacleClass) :
    p (classIndex c) ≤ p (classIndex (argmaxClass p)) := by
  rw [argmaxClass_def]
  split_ifs with h0 h1
  · cases c <;> first | exact le_rfl | exact h0.1 | exact h0.2
  · cases c
    · push Not at h0
      rcases le_or_gt (p 1) (p 0) with h10 | h01
      · exact le_trans (h0 h10).le h1
      · exact h01.le
    · exact le_rfl
    · exact h1
  · cases c
    · push Not at h0 h1
      rcases le_or_gt (p 1) (p 0) with h10 | h01
      · exact (h0 h10).le
      · exact h01.le.trans h1.le
    · push Not at h1; exact h1.le
    · exact le_rfl
/-- Strict-maximum characterization: if class `c` has strictly higher score than every other
class, then `argmaxClass p = c`. -/
theorem argmaxClass_eq_of_strict_max {p : Fin 3 → ℝ} {c : ObstacleClass}
    (hmax : ∀ c' : ObstacleClass, c' ≠ c → p (classIndex c') < p (classIndex c)) :
    argmaxClass p = c := by
  by_contra hne; linarith [hmax (argmaxClass p) hne, argmaxClass_le p c]
/-- If `p` is a simplex probability distribution on `Fin 3` and class `c` has probability
strictly greater than `1 / 2`, then `argmaxClass p = c`. -/
theorem argmaxClass_eq_of_gt_half {p : Fin 3 → ℝ} (hp : Finset.univ.IsSimplexWeightOn p)
    {c : ObstacleClass} (hgt : 1 / 2 < p (classIndex c)) : argmaxClass p = c := by
  refine argmaxClass_eq_of_strict_max fun c' hne ↦ ?_
  have hp' := Finset.isSimplexWeightOn_iff.mp hp
  have hidx_ne : classIndex c' ≠ classIndex c := fun heq ↦
    hne (by simpa using congrArg ofClassIndex heq)
  have hsum2 : p (classIndex c) + p (classIndex c') ≤ ∑ i : Fin 3, p i := by
    have h1 : p (classIndex c') ≤ ∑ i ∈ Finset.univ.erase (classIndex c), p i :=
      Finset.single_le_sum (fun i _ ↦ hp'.1 i (Finset.mem_univ i))
        (Finset.mem_erase.mpr ⟨hidx_ne, Finset.mem_univ _⟩)
    rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ (classIndex c))]; linarith
  rw [hp'.2] at hsum2; linarith
/-- Inverse decoder from `Fin 5 → ℝ` back to `PeanutParams`. -/
def decodePeanutParams (v : Fin 5 → ℝ) : PeanutParams := ⟨v 0, v 1, v 2, v 3, v 4⟩
/-- Inverse decoder from `Fin 6 → ℝ` back to `KiteParams`. -/
def decodeKiteParams (v : Fin 6 → ℝ) : KiteParams := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
/-- Inverse decoder from `Fin 13 → ℝ` (with fixed impedance `lam`) back to `StarParams 5`. -/
def decodeStarParamsFixedLam (lam : ℝ) (v : Fin 13 → ℝ) : StarParams 5 :=
  ⟨v 0, ![v 1, v 2, v 3, v 4, v 5], ![v 6, v 7, v 8, v 9, v 10], v 11, v 12, lam⟩
/-- Inverse decoder from `Fin 14 → ℝ` back to `StarParams 5`. -/
def decodeStarParamsVarLam (v : Fin 14 → ℝ) : StarParams 5 :=
  ⟨v 0, ![v 1, v 2, v 3, v 4, v 5], ![v 6, v 7, v 8, v 9, v 10], v 11, v 12, v 13⟩
@[simp] theorem decodePeanutParams_peanutParamVec (p : PeanutParams) :
    decodePeanutParams (peanutParamVec p) = p := by ext <;> simp [decodePeanutParams]
@[simp] theorem peanutParamVec_decodePeanutParams (v : Fin 5 → ℝ) :
    peanutParamVec (decodePeanutParams v) = v := by ext i; fin_cases i <;> rfl
@[simp] theorem decodeKiteParams_kiteParamVec (k : KiteParams) :
    decodeKiteParams (kiteParamVec k) = k := by ext <;> simp [decodeKiteParams]
@[simp] theorem kiteParamVec_decodeKiteParams (v : Fin 6 → ℝ) :
    kiteParamVec (decodeKiteParams v) = v := by ext i; fin_cases i <;> rfl
@[simp] theorem decodeStarParamsFixedLam_starParamVecFixedLam (s : StarParams 5) :
    decodeStarParamsFixedLam s.lam (starParamVecFixedLam s) = s := by
  ext i <;> first | rfl | (fin_cases i <;> rfl)
@[simp] theorem starParamVecFixedLam_decodeStarParamsFixedLam (lam : ℝ) (v : Fin 13 → ℝ) :
    starParamVecFixedLam (decodeStarParamsFixedLam lam v) = v := by ext i; fin_cases i <;> rfl
@[simp] theorem decodeStarParamsVarLam_starParamVecVarLam (s : StarParams 5) :
    decodeStarParamsVarLam (starParamVecVarLam s) = s := by
  ext i <;> first | rfl | (fin_cases i <;> rfl)
@[simp] theorem starParamVecVarLam_decodeStarParamsVarLam (v : Fin 14 → ℝ) :
    starParamVecVarLam (decodeStarParamsVarLam v) = v := by ext i; fin_cases i <;> rfl

/-- Branch output dimension selected by the divide-and-conquer classifier output. -/
def classBranchOutDim (specP specK specS : CircularCNNSpec) : ObstacleClass → ℕ
  | .peanut => specP.outDim
  | .kite => specK.outDim
  | .star => specS.outDim

section DivideAndConquerEval

variable
  (specCls : CircularCNNSpec) (wCls : CircularCNNWeights specCls)
  (mCls : DropoutMasks specCls.denseLayers) (hOutCls : specCls.outDim = 3)
  (hTCls : 0 < specCls.inTime)
  (hConvCls : ∀ l ∈ specCls.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
  (hKCls : 0 < specCls.attnMixKernelSize)
  (specP : CircularCNNSpec) (wP : CircularCNNWeights specP)
  (mP : DropoutMasks specP.denseLayers) (hTP : 0 < specP.inTime)
  (hConvP : ∀ l ∈ specP.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
  (hKP : 0 < specP.attnMixKernelSize)
  (specK : CircularCNNSpec) (wK : CircularCNNWeights specK)
  (mK : DropoutMasks specK.denseLayers) (hTK : 0 < specK.inTime)
  (hConvK : ∀ l ∈ specK.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
  (hKK : 0 < specK.attnMixKernelSize)
  (specS : CircularCNNSpec) (wS : CircularCNNWeights specS)
  (mS : DropoutMasks specS.denseLayers) (hTS : 0 < specS.inTime)
  (hConvS : ∀ l ∈ specS.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
  (hKS : 0 < specS.attnMixKernelSize)
  (Xcls : Matrix (Fin specCls.inTime) (Fin specCls.inChannels) ℝ)
  (XP : Matrix (Fin specP.inTime) (Fin specP.inChannels) ℝ)
  (XK : Matrix (Fin specK.inTime) (Fin specK.inChannels) ℝ)
  (XS : Matrix (Fin specS.inTime) (Fin specS.inChannels) ℝ)

/-- End-to-end divide-and-conquer pipeline: evaluates the classification Circular CNN on `Xcls`,
selects `cHat = argmaxClass p`, and evaluates the corresponding per-class regression Circular CNN
branch in `.eval` mode. -/
noncomputable def evalDivideAndConquer :
    (c : ObstacleClass) × (Fin (classBranchOutDim specP specK specS c) → ℝ) :=
  let pRaw := evalCircularCNN specCls wCls .eval mCls hTCls hConvCls hKCls Xcls
  let p : Fin 3 → ℝ := fun i ↦ pRaw (i.cast hOutCls.symm)
  match argmaxClass p with
  | .peanut => ⟨.peanut, evalCircularCNN specP wP .eval mP hTP hConvP hKP XP⟩
  | .kite => ⟨.kite, evalCircularCNN specK wK .eval mK hTK hConvK hKK XK⟩
  | .star => ⟨.star, evalCircularCNN specS wS .eval mS hTS hConvS hKS XS⟩

/-- The first component of `evalDivideAndConquer` equals `argmaxClass` of the classifier
probabilities. -/
theorem evalDivideAndConquer_fst :
    (evalDivideAndConquer specCls wCls mCls hOutCls hTCls hConvCls hKCls
      specP wP mP hTP hConvP hKP specK wK mK hTK hConvK hKK
      specS wS mS hTS hConvS hKS Xcls XP XK XS).1 =
      argmaxClass (fun i : Fin 3 ↦
        evalCircularCNN specCls wCls .eval mCls hTCls hConvCls hKCls Xcls
          (i.cast hOutCls.symm)) := by
  dsimp only [evalDivideAndConquer]
  cases argmaxClass (fun i : Fin 3 ↦
    evalCircularCNN specCls wCls .eval mCls hTCls hConvCls hKCls Xcls (i.cast hOutCls.symm)) <;> rfl

/-- When the classifier selects `.peanut`, `evalDivideAndConquer` routes to `wP`. -/
theorem evalDivideAndConquer_eq_peanut
    (hPick : argmaxClass (fun i : Fin 3 ↦ evalCircularCNN specCls wCls .eval mCls hTCls hConvCls
      hKCls Xcls (i.cast hOutCls.symm)) = .peanut) :
    evalDivideAndConquer specCls wCls mCls hOutCls hTCls hConvCls hKCls specP wP mP hTP hConvP hKP
      specK wK mK hTK hConvK hKK specS wS mS hTS hConvS hKS Xcls XP XK XS =
      ⟨.peanut, evalCircularCNN specP wP .eval mP hTP hConvP hKP XP⟩ := by
  dsimp only [evalDivideAndConquer]; rw [hPick]

/-- When the classifier selects `.kite`, `evalDivideAndConquer` routes to `wK`. -/
theorem evalDivideAndConquer_eq_kite
    (hPick : argmaxClass (fun i : Fin 3 ↦ evalCircularCNN specCls wCls .eval mCls hTCls hConvCls
      hKCls Xcls (i.cast hOutCls.symm)) = .kite) :
    evalDivideAndConquer specCls wCls mCls hOutCls hTCls hConvCls hKCls specP wP mP hTP hConvP hKP
      specK wK mK hTK hConvK hKK specS wS mS hTS hConvS hKS Xcls XP XK XS =
      ⟨.kite, evalCircularCNN specK wK .eval mK hTK hConvK hKK XK⟩ := by
  dsimp only [evalDivideAndConquer]; rw [hPick]

/-- When the classifier selects `.star`, `evalDivideAndConquer` routes to `wS`. -/
theorem evalDivideAndConquer_eq_star
    (hPick : argmaxClass (fun i : Fin 3 ↦ evalCircularCNN specCls wCls .eval mCls hTCls hConvCls
      hKCls Xcls (i.cast hOutCls.symm)) = .star) :
    evalDivideAndConquer specCls wCls mCls hOutCls hTCls hConvCls hKCls specP wP mP hTP hConvP hKP
      specK wK mK hTK hConvK hKK specS wS mS hTS hConvS hKS Xcls XP XK XS =
      ⟨.star, evalCircularCNN specS wS .eval mS hTS hConvS hKS XS⟩ := by
  dsimp only [evalDivideAndConquer]; rw [hPick]

/-- Confidence guarantee: when the classification network assigns probability strictly greater
than `1 / 2` to class `c`, `evalDivideAndConquer` accurately selects branch `c`. -/
theorem evalDivideAndConquer_fst_eq_of_prob_gt_half
    (hClsTrue : specCls.isClassification = true) {c : ObstacleClass}
    (hgt : 1 / 2 < evalCircularCNN specCls wCls .eval mCls hTCls hConvCls hKCls Xcls
      ((classIndex c).cast hOutCls.symm)) :
    (evalDivideAndConquer specCls wCls mCls hOutCls hTCls hConvCls hKCls specP wP mP hTP hConvP hKP
      specK wK mK hTK hConvK hKK specS wS mS hTS hConvS hKS Xcls XP XK XS).1 = c := by
  rw [evalDivideAndConquer_fst]
  have hSimpRaw' := Finset.isSimplexWeightOn_iff.mp (evalCircularCNN_isSimplexWeightOn specCls wCls
    .eval mCls hTCls hConvCls hKCls hClsTrue (by omega) Xcls)
  let e : Fin 3 ≃ Fin specCls.outDim := Fin.castOrderIso hOutCls.symm |>.toEquiv
  have hSimp : Finset.univ.IsSimplexWeightOn (fun i : Fin 3 ↦
      evalCircularCNN specCls wCls .eval mCls hTCls hConvCls hKCls Xcls (i.cast hOutCls.symm)) :=
    Finset.isSimplexWeightOn_iff.mpr
      ⟨fun i _ ↦ hSimpRaw'.1 _ (Finset.mem_univ _),
        (Fintype.sum_equiv e _ _ fun _ ↦ rfl).trans hSimpRaw'.2⟩
  exact argmaxClass_eq_of_gt_half hSimp hgt

end DivideAndConquerEval

section CurveGridMetric

/-- Discrete L² RMSE between two planar boundary curves `γ₁, γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)`
evaluated on the `N`-point equidistant angular grid `equidistantAngle N`. -/
noncomputable def curveGridRmse (N : ℕ) (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((∑ k : Fin N, ‖γ₁ (equidistantAngle N k) - γ₂ (equidistantAngle N k)‖ ^ 2) /
    (N : ℝ))

lemma curveGridRmse_def (N : ℕ) (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveGridRmse N γ₁ γ₂ =
      Real.sqrt ((∑ k : Fin N, ‖γ₁ (equidistantAngle N k) - γ₂ (equidistantAngle N k)‖ ^ 2) /
        (N : ℝ)) := rfl

/-- Exact bridge relating `curveGridRmse` to `√2 * NeuralNetwork.overallRootMeanSquareError`
on sampled planar coordinates. -/
theorem curveGridRmse_eq_sqrt_two_mul_overallRMSE (N : ℕ)
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveGridRmse N γ₁ γ₂ =
      Real.sqrt 2 * NeuralNetwork.overallRootMeanSquareError
        (fun k : Fin N ↦ fun j : Fin 2 ↦ γ₁ (equidistantAngle N k) j)
        (fun k : Fin N ↦ fun j : Fin 2 ↦ γ₂ (equidistantAngle N k) j) := by
  rw [curveGridRmse_def, NeuralNetwork.overallRootMeanSquareError_eq_sqrt_double_sum,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.card_fin]
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    simp only [Fin.sum_univ_two, PiLp.sub_apply]; field_simp [hN_pos.ne']; ring

/-- Equidistant boundary-curve grid RMSE `curveGridRmse N γ₁ γ₂` is always nonnegative. -/
theorem curveGridRmse_nonneg (N : ℕ) (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ curveGridRmse N γ₁ γ₂ := Real.sqrt_nonneg _

@[simp, grind =]
theorem curveGridRmse_self (N : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveGridRmse N γ γ = 0 := by simp [curveGridRmse_def]

/-- Symmetry of the equidistant boundary-curve grid RMSE:
`curveGridRmse N γ₁ γ₂ = curveGridRmse N γ₂ γ₁`. -/
theorem curveGridRmse_comm (N : ℕ) (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveGridRmse N γ₁ γ₂ = curveGridRmse N γ₂ γ₁ := by
  rw [curveGridRmse_eq_sqrt_two_mul_overallRMSE, NeuralNetwork.overallRootMeanSquareError_comm,
    ← curveGridRmse_eq_sqrt_two_mul_overallRMSE]

/-- Triangle inequality for the equidistant boundary-curve grid RMSE `curveGridRmse`. -/
theorem curveGridRmse_triangle (N : ℕ) (γ₁ γ₂ γ₃ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveGridRmse N γ₁ γ₃ ≤ curveGridRmse N γ₁ γ₂ + curveGridRmse N γ₂ γ₃ := by
  simp only [curveGridRmse_eq_sqrt_two_mul_overallRMSE]; rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (NeuralNetwork.overallRootMeanSquareError_triangle _ _ _) (Real.sqrt_nonneg 2)

/-- `curveGridRmse N γ₁ γ₂ = 0` holds iff `γ₁` and `γ₂` agree on all `N` grid angles. -/
theorem curveGridRmse_eq_zero_iff (N : ℕ) (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveGridRmse N γ₁ γ₂ = 0 ↔
      ∀ k : Fin N, γ₁ (equidistantAngle N k) = γ₂ (equidistantAngle N k) := by
  rw [curveGridRmse_eq_sqrt_two_mul_overallRMSE, mul_eq_zero,
    or_iff_right (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
    NeuralNetwork.overallRootMeanSquareError_eq_zero_iff]
  exact ⟨fun h k ↦ by ext j; exact congrArg (fun f : Fin N → Fin 2 → ℝ ↦ f k j) h,
    fun h ↦ by ext k j; exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) (h k)⟩

/-- Verbatim shifted `KiteParams` (`c ≠ 0`) yield zero boundary curve RMSE on `boundaryGridCount`
despite distinct parameter vectors. -/
theorem curveGridRmse_kite_shift (k : KiteParams) (c : ℝ) :
    curveGridRmse boundaryGridCount
      (kiteCurve ⟨k.alpha + c, k.beta - c, k.gamma, k.x0, k.y0, k.lam⟩) (kiteCurve k) = 0 :=
  (curveGridRmse_eq_zero_iff _ _ _).mpr fun _ ↦ kiteCurve_param_shift k c _

/-- Verbatim `StarParams Q` sharing `(α₀, α, ∑ β_q, x₀, y₀)` yield zero boundary curve RMSE on
`boundaryGridCount`. -/
theorem curveGridRmse_star_shift {Q : ℕ} {s₁ s₂ : StarParams Q}
    (hα₀ : s₁.alpha0 = s₂.alpha0) (hα : s₁.alpha = s₂.alpha)
    (hβ : ∑ q : Fin Q, s₁.beta q = ∑ q : Fin Q, s₂.beta q)
    (hx₀ : s₁.x0 = s₂.x0) (hy₀ : s₁.y0 = s₂.y0) :
    curveGridRmse boundaryGridCount (starCurve s₁) (starCurve s₂) = 0 :=
  (curveGridRmse_eq_zero_iff _ _ _).mpr fun _ ↦ starCurve_param_shift_beta hα₀ hα hβ hx₀ hy₀ _

end CurveGridMetric

/-- Obstacle classification task specification. -/
def classificationTaskSpec : ExperimentTaskSpec := ⟨2, sparseFarFieldCount, 90000, classCount, true⟩
/-- Peanut-shaped obstacle regression task specification. -/
def peanutTaskSpec : ExperimentTaskSpec := ⟨2, sparseFarFieldCount, 30000, 5, false⟩
/-- Kite-shaped obstacle regression task specification. -/
def kiteTaskSpec : ExperimentTaskSpec := ⟨2, sparseFarFieldCount, 30000, 6, false⟩
/-- Fixed-`λ` star-shaped regression task specification. -/
def starFixedLamTaskSpec : ExperimentTaskSpec := ⟨4, denseFarFieldCount, 80000, 13, false⟩
/-- Variable-`λ` star-shaped regression task specification. -/
def starVarLamTaskSpec : ExperimentTaskSpec := ⟨8, denseFarFieldCount, 120000, 14, false⟩

/-- Exact alignment between the `ExperimentTaskSpec` task definitions, Circular CNN
architectures (`tabAp1Spec`--`tabAp10Spec`), flattened dimensions (`64`, `512`, `1024`), and
`80% / 10% / 10%` train/validation/test dataset splits. -/
theorem paper_taskSpecs_match_tabAp :
    (classificationTaskSpec.channels = tabAp1Spec.inChannels ∧
      classificationTaskSpec.timeSteps = tabAp1Spec.inTime ∧
      classificationTaskSpec.outDim = tabAp1Spec.outDim ∧
      classificationTaskSpec.isClassification = tabAp1Spec.isClassification ∧
      classificationTaskSpec.channels * classificationTaskSpec.timeSteps = 64 ∧
      IsEightyTenTenSplit 72000 9000 9000 classificationTaskSpec.datasetSize) ∧
    (peanutTaskSpec.channels = tabAp2Spec.inChannels ∧
      peanutTaskSpec.timeSteps = tabAp2Spec.inTime ∧
      peanutTaskSpec.outDim = tabAp2Spec.outDim ∧
      peanutTaskSpec.isClassification = tabAp2Spec.isClassification ∧
      peanutTaskSpec.channels * peanutTaskSpec.timeSteps = 64 ∧
      IsEightyTenTenSplit 24000 3000 3000 peanutTaskSpec.datasetSize) ∧
    (kiteTaskSpec.channels = tabAp4Spec.inChannels ∧
      kiteTaskSpec.timeSteps = tabAp4Spec.inTime ∧
      kiteTaskSpec.outDim = tabAp4Spec.outDim ∧
      kiteTaskSpec.isClassification = tabAp4Spec.isClassification ∧
      kiteTaskSpec.channels * kiteTaskSpec.timeSteps = 64 ∧
      IsEightyTenTenSplit 24000 3000 3000 kiteTaskSpec.datasetSize) ∧
    (starFixedLamTaskSpec.channels = tabAp7Spec.inChannels ∧
      starFixedLamTaskSpec.timeSteps = tabAp7Spec.inTime ∧
      starFixedLamTaskSpec.outDim = tabAp7Spec.outDim ∧
      starFixedLamTaskSpec.isClassification = tabAp7Spec.isClassification ∧
      starFixedLamTaskSpec.channels * starFixedLamTaskSpec.timeSteps = 512 ∧
      IsEightyTenTenSplit 64000 8000 8000 starFixedLamTaskSpec.datasetSize) ∧
    (starVarLamTaskSpec.channels = tabAp10Spec.inChannels ∧
      starVarLamTaskSpec.timeSteps = tabAp10Spec.inTime ∧
      starVarLamTaskSpec.outDim = tabAp10Spec.outDim ∧
      starVarLamTaskSpec.isClassification = tabAp10Spec.isClassification ∧
      starVarLamTaskSpec.channels * starVarLamTaskSpec.timeSteps = 1024 ∧
      IsEightyTenTenSplit 96000 12000 12000 starVarLamTaskSpec.datasetSize) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩⟩

/-- Classification performance metrics on noisy test data:
`(noiseLevel, accuracy, recallPeanut, recallKite, recallStar)`. -/
def paperClsNoiseTable : List (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  [ (0.005, 0.986, 0.984, 0.974, 1.000), (0.01, 0.967, 0.931, 0.971, 1.000),
    (0.02, 0.926, 0.813, 0.967, 1.000), (0.05, 0.842, 0.580, 0.948, 1.000) ]
lemma paperClsNoiseTable_def : paperClsNoiseTable =
    [ (0.005, 0.986, 0.984, 0.974, 1.000), (0.01, 0.967, 0.931, 0.971, 1.000),
      (0.02, 0.926, 0.813, 0.967, 1.000), (0.05, 0.842, 0.580, 0.948, 1.000) ] := rfl

/-- Regression noise robustness metrics for peanut, kite, fixed-`λ` star, and variable-`λ` star
tasks: noise fractions `(0.005, 0.01, 0.02, 0.05)` paired with `R² (%)` and `RMSE`. -/
def paperNoiseTables : List (List NoiseMetricsRow) :=
  [ [⟨0.005, 99.90, 0.0631⟩, ⟨0.01, 99.86, 0.0726⟩, ⟨0.02, 99.69, 0.1013⟩, ⟨0.05, 98.51, 0.2128⟩],
    [⟨0.005, 99.63, 0.1045⟩, ⟨0.01, 99.44, 0.1245⟩, ⟨0.02, 98.65, 0.1832⟩, ⟨0.05, 92.94, 0.4195⟩],
    [⟨0.005, 98.66, 0.0199⟩, ⟨0.01, 97.26, 0.0285⟩, ⟨0.02, 92.02, 0.0488⟩, ⟨0.05, 65.06, 0.1021⟩],
    [⟨0.005, 95.25, 0.0643⟩, ⟨0.01, 93.15, 0.0722⟩, ⟨0.02, 86.93, 0.1071⟩, ⟨0.05, 64.83, 0.2541⟩] ]
lemma paperNoiseTables_def : paperNoiseTables =
    [ [⟨0.005, 99.90, 0.0631⟩, ⟨0.01, 99.86, 0.0726⟩,
        ⟨0.02, 99.69, 0.1013⟩, ⟨0.05, 98.51, 0.2128⟩],
      [⟨0.005, 99.63, 0.1045⟩, ⟨0.01, 99.44, 0.1245⟩,
        ⟨0.02, 98.65, 0.1832⟩, ⟨0.05, 92.94, 0.4195⟩],
      [⟨0.005, 98.66, 0.0199⟩, ⟨0.01, 97.26, 0.0285⟩,
        ⟨0.02, 92.02, 0.0488⟩, ⟨0.05, 65.06, 0.1021⟩],
      [⟨0.005, 95.25, 0.0643⟩, ⟨0.01, 93.15, 0.0722⟩,
        ⟨0.02, 86.93, 0.1071⟩, ⟨0.05, 64.83, 0.2541⟩] ] := rfl

/-- Verification of reported train/validation/test split metrics (classification, peanut, kite,
fixed-`λ` star, and variable-`λ` star, including baseline vs. tuned star architectures) and
monotone noise degradation properties across increasing noise levels in `paperClsNoiseTable` and
`paperNoiseTables`. -/
theorem paper_experimental_tables_verified :
    let clsAcc : SplitMetricsRow := ⟨0.992, 0.988, 0.988⟩
    let peanutR2 : SplitMetricsRow := ⟨99.93, 99.91, 99.92⟩
    let peanutRMSE : SplitMetricsRow := ⟨0.0528, 0.0615, 0.0594⟩
    let kiteR2 : SplitMetricsRow := ⟨99.79, 99.70, 99.70⟩
    let kiteRMSE : SplitMetricsRow := ⟨0.0826, 0.0988, 0.0970⟩
    let starFixPoorR2 : SplitMetricsRow := ⟨87.18, 85.21, 85.63⟩
    let starFixPoorRMSE : SplitMetricsRow := ⟨0.0617, 0.0667, 0.0657⟩
    let starFixR2 : SplitMetricsRow := ⟨99.62, 99.15, 99.14⟩
    let starFixRMSE : SplitMetricsRow := ⟨0.0105, 0.0159, 0.0159⟩
    let starVarPoorR2 : SplitMetricsRow := ⟨98.71, 90.05, 90.05⟩
    let starVarPoorRMSE : SplitMetricsRow := ⟨0.0531, 0.0922, 0.0915⟩
    let starVarR2 : SplitMetricsRow := ⟨99.05, 96.32, 96.02⟩
    let starVarRMSE : SplitMetricsRow := ⟨0.0469, 0.0618, 0.0617⟩
    (clsAcc.testScore ≤ 1 ∧ 0.98 < clsAcc.testScore) ∧
    (peanutR2.testScore ≤ 100 ∧ 0 < peanutRMSE.testScore ∧
      kiteR2.testScore ≤ 100 ∧ 0 < kiteRMSE.testScore ∧
      starFixPoorR2.testScore < starFixR2.testScore ∧ starFixR2.testScore ≤ 100 ∧
      starFixRMSE.testScore < starFixPoorRMSE.testScore ∧ 0 < starFixRMSE.testScore ∧
      starVarPoorR2.testScore < starVarR2.testScore ∧ starVarR2.testScore ≤ 100 ∧
      starVarRMSE.testScore < starVarPoorRMSE.testScore ∧ 0 < starVarRMSE.testScore ∧
      starVarR2.testScore < starFixR2.testScore) ∧
    (paperClsNoiseTable.length = 4 ∧ (∀ row ∈ paperClsNoiseTable, row.2.2.2.2 = 1) ∧
      paperClsNoiseTable.Pairwise (fun a b ↦
        a.1 < b.1 ∧ b.2.1 < a.2.1 ∧ b.2.2.1 < a.2.2.1 ∧ b.2.2.2.1 < a.2.2.2.1)) ∧
    (∀ tbl ∈ paperNoiseTables, tbl.length = 4 ∧
      tbl.Pairwise (fun a b ↦ a.noiseLevel < b.noiseLevel ∧ b.r2Pct < a.r2Pct ∧
        a.rmse < b.rmse)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, ?_, fun tbl htbl ↦ ?_⟩
  · rw [paperClsNoiseTable_def]; refine ⟨rfl, fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> norm_num
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true]; norm_num
  · rw [paperNoiseTables_def] at htbl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htbl
    rcases htbl with rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true] <;> norm_num

private lemma abs_sqrt_sub_lt_of_sq_bounds {m r tol : ℝ} (hnn : 0 ≤ m) (hadd : 0 ≤ r + tol)
    (hlo : (r - tol) ^ 2 < m) (hhi : m < (r + tol) ^ 2) : |Real.sqrt m - r| < tol := by
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hnn
  have hsnn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  rw [abs_lt]; constructor <;>
    · rcases le_or_gt (r - tol) 0 with hneg | hpos <;> nlinarith

/-- Reconciliation of per-coefficient RMSEs with the overall test RMSEs for peanut, kite,
fixed-`λ` star, and variable-`λ` star regression via
`overallRootMeanSquareError = √(P⁻¹ ∑ j, rmse_j²)`, plus verification that `α₁` and `β₁` have
the strictly largest boundary-mode RMSEs among all geometric coefficients in both star models. -/
theorem paper_coeff_rmse_reconciled :
    let peanutCoeff : List ℝ := [0.0012, 0.0012, 0.0022, 0.0020, 0.1329]
    let kiteCoeff : List ℝ := [0.0037, 0.0042, 0.0032, 0.0043, 0.0032, 0.2375]
    let starFixCoeff : List ℝ :=
      [0.0019, 0.0230, 0.0146, 0.0136, 0.0149, 0.0172,
       0.0292, 0.0143, 0.0138, 0.0150, 0.0181, 0.0039, 0.0041]
    let starVarGeom : List ℝ :=
      [0.0034, 0.0506, 0.0337, 0.0309, 0.0341, 0.0452,
       0.0560, 0.0343, 0.0310, 0.0332, 0.0449, 0.0072, 0.0076]
    let starVarCoeff : List ℝ := starVarGeom ++ [0.1923]
    let meanSq (xs : List ℝ) : ℝ := (xs.map (· ^ 2)).sum / (xs.length : ℝ)
    |Real.sqrt (meanSq peanutCoeff) - 0.0594| < 1e-4 ∧
    |Real.sqrt (meanSq kiteCoeff) - 0.0970| < 1e-4 ∧
    |Real.sqrt (meanSq starFixCoeff) - 0.0159| < 1e-4 ∧
    |Real.sqrt (meanSq starVarCoeff) - 0.0617| < 1e-4 ∧
    (∀ x ∈ starFixCoeff, x ≠ 0.0230 → x ≠ 0.0292 → x < 0.0230 ∧ x < 0.0292) ∧
    (∀ x ∈ starVarGeom, x ≠ 0.0506 → x ≠ 0.0560 → x < 0.0506 ∧ x < 0.0560) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_sqrt_sub_lt_of_sq_bounds (by norm_num [List.map, List.sum]) (by norm_num)
      (by norm_num [List.map, List.sum]) (by norm_num [List.map, List.sum])
  · exact abs_sqrt_sub_lt_of_sq_bounds (by norm_num [List.map, List.sum]) (by norm_num)
      (by norm_num [List.map, List.sum]) (by norm_num [List.map, List.sum])
  · exact abs_sqrt_sub_lt_of_sq_bounds (by norm_num [List.map, List.sum]) (by norm_num)
      (by norm_num [List.map, List.sum]) (by norm_num [List.map, List.sum])
  · exact abs_sqrt_sub_lt_of_sq_bounds (by norm_num [List.map, List.sum]) (by norm_num)
      (by norm_num [List.map, List.sum]) (by norm_num [List.map, List.sum])
  · intro x hx h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | constructor <;> norm_num
  · intro x hx h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | constructor <;> norm_num

end DivideAndConquerAndTables

/-! ### Section 5: Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

private def jointUnitConvKernel (N_f K C : ℕ) : NeuralNetwork.ConvKernel N_f K C :=
  { weight := fun _ _ _ ↦ 1, bias := fun _ ↦ 0 }

private def jointUnitAffineLayer (m n : ℕ) (b : Fin n → ℝ) : NeuralNetwork.AffineLayer m n :=
  { weight := Matrix.of fun _ _ ↦ 1, bias := b }

private def jointSmallConvStack :
    ConvStack 2 64
      [{ filters := 64, kernelSize := 5, stride := 1 },
       { filters := 64, kernelSize := 5, stride := 2 }] :=
  ConvStack.cons { filters := 64, kernelSize := 5, stride := 1 } (jointUnitConvKernel 64 5 2)
    (ConvStack.cons { filters := 64, kernelSize := 5, stride := 2 }
      (jointUnitConvKernel 64 5 64) ConvStack.nil)

private def jointSmallDenseStack :
    DenseStack 256 [{ nodes := 64, dropoutRate := 0, l2Reg := 0 }] :=
  DenseStack.cons
    { affine := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 0 }
      normScale := fun _ ↦ 1, normShift := fun _ ↦ 0 } DenseStack.nil

/-- Joint intended-domain non-vacuity witness demonstrating that the physical scattering regime,
regular domain and connected annulus (`IsOutwardUnitNormal2D`), geometry containment inside
`diskOpen2D exteriorCircleRadius`, 3D Maxwell incident waves, 2D radiating Helmholtz fundamental
solution, `StandardScaler` preprocessing, multi-output regression metrics (`vecRMSE`,
`overallRootMeanSquareError`, `multiOutputR2`), and the full divide-and-conquer
Circular CNN pipeline (`tabAp1Spec`, `tabAp2Spec`, `tabAp4Spec`, `tabAp10Spec`) are jointly
consistent and non-vacuous on the paper's actual domain. -/
theorem paper_domain_joint_nonvacuity_witness :
    ∃ (p₀ : PeanutParams) (k₀ : KiteParams) (s₀ : StarParams 5) (sPred sTrue : Fin 2 → Fin 5 → ℝ)
      (wCls : CircularCNNWeights tabAp1Spec) (mCls : DropoutMasks tabAp1Spec.denseLayers)
      (hTCls : 0 < tabAp1Spec.inTime)
      (hCCls : ∀ l ∈ tabAp1Spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
      (hKCls : 0 < tabAp1Spec.attnMixKernelSize) (wP : CircularCNNWeights tabAp2Spec)
      (mP : DropoutMasks tabAp2Spec.denseLayers) (hTP : 0 < tabAp2Spec.inTime)
      (hCP : ∀ l ∈ tabAp2Spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
      (hKP : 0 < tabAp2Spec.attnMixKernelSize) (wK : CircularCNNWeights tabAp4Spec)
      (mK : DropoutMasks tabAp4Spec.denseLayers) (hTK : 0 < tabAp4Spec.inTime)
      (hCK : ∀ l ∈ tabAp4Spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
      (hKK : 0 < tabAp4Spec.attnMixKernelSize) (wS : CircularCNNWeights tabAp10Spec)
      (mS : DropoutMasks tabAp10Spec.denseLayers) (hTS : 0 < tabAp10Spec.inTime)
      (hCS : ∀ l ∈ tabAp10Spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
      (hKS : 0 < tabAp10Spec.attnMixKernelSize)
      (Xcls : Matrix (Fin tabAp1Spec.inTime) (Fin tabAp1Spec.inChannels) ℝ)
      (XP : Matrix (Fin tabAp2Spec.inTime) (Fin tabAp2Spec.inChannels) ℝ)
      (XK : Matrix (Fin tabAp4Spec.inTime) (Fin tabAp4Spec.inChannels) ℝ)
      (XS : Matrix (Fin tabAp10Spec.inTime) (Fin tabAp10Spec.inChannels) ℝ),
      IsPhysicalRegime paperRegime ∧ exteriorCircleRadius = 0.8 ∧
      extWavenumber paperRegime = 5 / 2 ∧ 0 < intWavenumberSq paperRegime ∧
      interior (closure (diskOpen2D (1 / 2))) = diskOpen2D (1 / 2) ∧
      IsConnected (annulus2D (diskOpen2D (1 / 2))) ∧
      IsOutwardUnitNormal2D (diskOpen2D (1 / 2)) !₂[1 / 2, 0]
        ((1 / (1 / 2 : ℝ)) • !₂[1 / 2, 0]) ∧
      BoundaryElement.IsClosedCurve (peanutCurve p₀) 0 (2 * Real.pi) ∧
      BoundaryElement.IsClosedCurve (kiteCurve k₀) 0 (2 * Real.pi) ∧
      BoundaryElement.IsClosedCurve (starCurve s₀) 0 (2 * Real.pi) ∧
      (∀ τ, peanutCurve p₀ τ ∈ diskOpen2D exteriorCircleRadius ∧
        kiteCurve k₀ τ ∈ diskOpen2D exteriorCircleRadius ∧
        starCurve s₀ τ ∈ diskOpen2D exteriorCircleRadius) ∧
      paperImpedanceLow < s₀.lam ∧ s₀.lam < paperImpedanceHigh ∧
      SatisfiesScalarMaxwell Set.univ paperRegime.omega paperRegime.eps0 paperRegime.mu0
        (incidentField3D paperRegime 0) (incidentMagField3D paperRegime 0) ∧
      laplacian2DC (fun z ↦ helmholtzFundSol2D (extWavenumber paperRegime) z 0) !₂[1, 0] +
        ((extWavenumber paperRegime ^ 2 : ℝ) : ℂ) *
          helmholtzFundSol2D (extWavenumber paperRegime) !₂[1, 0] 0 = 0 ∧
      ProbabilityTheory.sampleMean (standardScaleCol fun n : Fin 2 ↦ sTrue n 0) = 0 ∧
      ProbabilityTheory.sampleStdDev (standardScaleCol fun n : Fin 2 ↦ sTrue n 0) = 1 ∧
      0 < vecRMSE sPred sTrue ∧
      vecRMSE sPred sTrue = Real.sqrt 5 * NeuralNetwork.overallRootMeanSquareError sPred sTrue ∧
      0 < multiOutputR2 sPred sTrue ∧ multiOutputR2 sPred sTrue < 1 ∧
      vecRMSE sTrue sTrue = 0 ∧ multiOutputR2 sTrue sTrue = 1 ∧
      evalDivideAndConquer tabAp1Spec wCls mCls rfl hTCls hCCls hKCls
        tabAp2Spec wP mP hTP hCP hKP tabAp4Spec wK mK hTK hCK hKK
        tabAp10Spec wS mS hTS hCS hKS Xcls XP XK XS =
        ⟨.star, evalCircularCNN tabAp10Spec wS .eval mS hTS hCS hKS XS⟩ := by
  let p₀ : PeanutParams := ⟨0.04, 0.09, 0.1, 0, paperFixedImpedance⟩
  let k₀ : KiteParams := ⟨0.15, 0.10, 0.25, 0, 0.1, paperFixedImpedance⟩
  let s₀ : StarParams 5 := ⟨0.3, fun _ ↦ 0.1, fun _ ↦ 0.1, 0.05, -0.05, 5⟩
  let sTrue : Fin 2 → Fin 5 → ℝ := ![peanutParamVec p₀, fun i ↦ peanutParamVec p₀ i + 2]
  let sPred : Fin 2 → Fin 5 → ℝ :=
    ![fun i ↦ peanutParamVec p₀ i + 1, fun i ↦ peanutParamVec p₀ i + 2]
  rcases tabAp_weights_nonempty_and_eval_witness with
    ⟨w1, m1, X1, hT1, hC1, hK1, w10, m10, X10, hT10, hC10, hK10, _⟩
  let wCls : CircularCNNWeights tabAp1Spec :=
    { w1 with outputLayer := jointUnitAffineLayer 64 3 ![0, 0, 10] }
  let wP : CircularCNNWeights tabAp2Spec :=
    { convStack := jointSmallConvStack, attention := none
      bottleneck := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 0 }
      denseStack := jointSmallDenseStack, outputLayer := jointUnitAffineLayer 64 5 0 }
  let wK : CircularCNNWeights tabAp4Spec :=
    { convStack := jointSmallConvStack, attention := none
      bottleneck := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 0 }
      denseStack := jointSmallDenseStack, outputLayer := jointUnitAffineLayer 64 6 0 }
  let mPK : DropoutMasks tabAp2Spec.denseLayers := DropoutMasks.cons (fun _ ↦ true) DropoutMasks.nil
  have hTP : 0 < tabAp2Spec.inTime := by change 0 < (32 : ℕ); norm_num
  have hCP : ∀ l ∈ tabAp2Spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride := by
    intro l hl
    change l ∈ [{ filters := 64, kernelSize := 5, stride := 1 },
      { filters := 64, kernelSize := 5, stride := 2 }] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> norm_num
  have hKP : 0 < tabAp2Spec.attnMixKernelSize := by change 0 < (3 : ℕ); norm_num
  refine ⟨p₀, k₀, s₀, sPred, sTrue, wCls, m1, hT1, hC1, hK1, wP, mPK, hTP, hCP, hKP,
    wK, mPK, hTP, hCP, hKP, w10, m10, hT10, hC10, hK10, X1, X1, X1, X10, ?_⟩
  have hdisp := paperRegime_dispersion_and_normal 0
  have hp_lt : ∀ τ, ‖peanutCurve p₀ τ‖ < exteriorCircleRadius := by
    refine norm_peanutCurve_lt_exteriorCircleRadius (by dsimp [p₀]; norm_num)
      (by dsimp [p₀]; norm_num) ?_
    rw [norm_fin2_axis_point_one p₀.x0 p₀.y0 (Or.inr ⟨rfl, rfl⟩),
      exteriorCircleRadius_eq_four_fifths]
    have hmax : Real.sqrt (max p₀.alpha p₀.beta) = 0.3 := by
      dsimp [p₀]; rw [max_eq_right (by norm_num), show (0.09 : ℝ) = (0.3 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith
  have hk_lt : ∀ τ, ‖kiteCurve k₀ τ‖ < exteriorCircleRadius := by
    refine norm_kiteCurve_lt_exteriorCircleRadius ?_
    rw [norm_fin2_axis_point_one k₀.x0 k₀.y0 (Or.inl ⟨rfl, rfl⟩),
      exteriorCircleRadius_eq_four_fifths]; dsimp [k₀]; norm_num
  have hs_sum : ∑ q : Fin 5, (|s₀.alpha q| + |s₀.beta q|) = 1 := by
    simp only [Fin.sum_univ_five]; dsimp [s₀]; norm_num
  have hs_lt : ∀ τ, ‖starCurve s₀ τ‖ < exteriorCircleRadius := by
    have hs_norm : ‖!₂[s₀.x0, s₀.y0]‖ < 0.1 := by
      have hsq : ‖!₂[s₀.x0, s₀.y0]‖ ^ 2 < (0.1 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [s₀]; norm_num
      nlinarith [norm_nonneg !₂[s₀.x0, s₀.y0]]
    refine norm_starCurve_lt_exteriorCircleRadius (by norm_num) (by dsimp [s₀]; norm_num) ?_
    rw [hs_sum, exteriorCircleRadius_eq_four_fifths]; dsimp [s₀]; linarith
  have hx1_ne : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  have hs_mean : ∀ j : Fin 5, sampleMeanVec sTrue j = peanutParamVec p₀ j + 1 := fun j ↦ by
    rw [sampleMeanVec_def, Statistics.sampleMean_def, Fin.sum_univ_two]
    dsimp [sTrue]; norm_num; ring
  have hmse : mseLoss sPred sTrue = 5 / 2 := by
    rw [mseLoss_eq_sum_sq, Fin.sum_univ_two]; dsimp [sPred, sTrue]; norm_num
  have htot : totalVecVariation sTrue = 10 := by
    rw [totalVecVariation_eq_sum_totalSumSquares]
    have hterm : ∀ j : Fin 5, Statistics.totalSumSquares (fun n : Fin 2 ↦ sTrue n j) = 2 :=
      fun j ↦ by rw [Statistics.totalSumSquares_def, Fin.sum_univ_two, ← sampleMeanVec_def,
        hs_mean j]; dsimp [sTrue]; norm_num
    simp_rw [hterm]; norm_num
  have hr2 : multiOutputR2 sPred sTrue = 1 / 2 := by
    rw [multiOutputR2_eq_one_sub_card_mul_vecRMSE_sq (by norm_num), vecRMSE_sq_eq_mseLoss,
      hmse, htot]; norm_num
  have hcol_ne : ∃ a b : Fin 2, sTrue a 0 ≠ sTrue b 0 := ⟨0, 1, by dsimp [sTrue]; norm_num⟩
  have hprob_gt : 1 / 2 < evalCircularCNN tabAp1Spec wCls .eval m1 hT1 hC1 hK1 X1
      ((classIndex .star).cast rfl) := by
    have hClsTrue : tabAp1Spec.isClassification = true := tabAp1Spec_dims.2.2.2.2.2
    rw [evalCircularCNN_classification_eq tabAp1Spec wCls .eval m1 hT1 hC1 hK1 hClsTrue X1,
      Finset.softmax_apply]
    let logits := evalCircularCNNLogits tabAp1Spec wCls .eval m1 hT1 hC1 hK1 X1
    let z : Fin tabAp1Spec.mlpOutDim → ℝ := evalDenseStack .eval tabAp1Spec.layerNormEps
      wCls.denseStack m1 (NeuralNetwork.flattenSeq tabAp1Spec.convOutTime
        tabAp1Spec.bottleneckChannels (evalFeatureMap tabAp1Spec wCls hT1 hC1 hK1 X1)).ofLp
    let C : ℝ := ∑ j : Fin tabAp1Spec.mlpOutDim, z j
    have hlog : ∀ i : Fin 3, logits (i.cast rfl) = C + (![0, 0, 10] : Fin 3 → ℝ) i := fun i ↦ by
      dsimp only [logits]; rw [evalCircularCNNLogits_def]
      change (wCls.outputLayer.eval z) (i.cast rfl) = C + (![0, 0, 10] : Fin 3 → ℝ) i
      rw [NeuralNetwork.AffineLayer.eval_apply]
      have hmul : (wCls.outputLayer.weight.mulVec z) (i.cast rfl) = C := by
        change (∑ j : Fin tabAp1Spec.mlpOutDim, (1 : ℝ) * z j) = C; simp [C]
      rw [hmul]; rfl
    have hsum_exp : ∑ j : Fin tabAp1Spec.outDim, Real.exp (logits j) =
        ∑ j : Fin 3, Real.exp (logits (j.cast rfl)) := rfl
    change 1 / 2 < Real.exp (logits ((2 : Fin 3).cast rfl)) /
        ∑ j : Fin tabAp1Spec.outDim, Real.exp (logits j)
    rw [hsum_exp, Fin.sum_univ_three, hlog 0, hlog 1, hlog 2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, add_zero, Real.exp_add]
    have hexpC : 0 < Real.exp C := Real.exp_pos C
    have hexp10 : (2 : ℝ) < Real.exp 10 := by
      have h := Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0); linarith
    have hden : 0 < Real.exp C + Real.exp C + Real.exp C * Real.exp 10 := by positivity
    rw [lt_div_iff₀ hden]; nlinarith
  have hfst := evalDivideAndConquer_fst_eq_of_prob_gt_half tabAp1Spec wCls m1 rfl hT1 hC1 hK1
    tabAp2Spec wP mPK hTP hCP hKP tabAp4Spec wK mPK hTP hCP hKP
    tabAp10Spec w10 m10 hT10 hC10 hK10 X1 X1 X1 X10 tabAp1Spec_dims.2.2.2.2.2 hprob_gt
  have hpick : argmaxClass (fun i : Fin 3 ↦
      evalCircularCNN tabAp1Spec wCls .eval m1 hT1 hC1 hK1 X1 (i.cast rfl)) = .star :=
    (evalDivideAndConquer_fst tabAp1Spec wCls m1 rfl hT1 hC1 hK1
      tabAp2Spec wP mPK hTP hCP hKP tabAp4Spec wK mPK hTP hCP hKP
      tabAp10Spec w10 m10 hT10 hC10 hK10 X1 X1 X1 X10).symm.trans hfst
  have hhalf : (1 / 2 : ℝ) < exteriorCircleRadius := by
    rw [exteriorCircleRadius_eq_four_fifths]; norm_num
  have hreg_conn := diskOpen2D_regular_and_annulus_connected (by norm_num) hhalf
  have hhalf_norm : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
    have hsq : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))]
  refine ⟨isPhysicalRegime_paperRegime, exteriorCircleRadius_eq_four_fifths.trans (by norm_num),
    hdisp.2.2.1, hdisp.2.2.2.2.1, hreg_conn.1, hreg_conn.2,
    isOutwardUnitNormal2D_diskOpen2D (by norm_num) hhalf hhalf_norm,
    isClosedCurve_peanutCurve (by dsimp [p₀]; norm_num) (by dsimp [p₀]; norm_num),
    isClosedCurve_kiteCurve (by dsimp [k₀]; norm_num) (by dsimp [k₀]; norm_num),
    isClosedCurve_starCurve (by norm_num) (by dsimp [s₀]; norm_num) (by rw [hs_sum]; norm_num),
    fun τ ↦ ⟨by rw [mem_diskOpen2D]; exact hp_lt τ, by rw [mem_diskOpen2D]; exact hk_lt τ,
      by rw [mem_diskOpen2D]; exact hs_lt τ⟩,
    by rw [paperImpedanceLow_def]; dsimp [s₀]; norm_num,
    by rw [paperImpedanceHigh_def]; dsimp [s₀]; norm_num,
    satisfiesScalarMaxwell_incidentField3D isPhysicalRegime_paperRegime 0,
    laplacian2DC_helmholtzFundSol2D_add (by rw [hdisp.2.2.1]; norm_num) hx1_ne,
    sampleMean_standardScaleCol _, (sampleStdDev_standardScaleCol_eq_one_iff _).mpr hcol_ne,
    by rw [vecRMSE_def, hmse]; positivity, vecRMSE_eq_sqrt_mul_overallRMSE sPred sTrue,
    by rw [hr2]; norm_num, by rw [hr2]; norm_num,
    (vecRMSE_eq_zero_iff (by norm_num) sTrue sTrue).mpr rfl,
    (multiOutputR2_eq_one_iff (by rw [htot]; norm_num)).mpr rfl,
    evalDivideAndConquer_eq_star tabAp1Spec wCls m1 rfl hT1 hC1 hK1
      tabAp2Spec wP mPK hTP hCP hKP tabAp4Spec wK mPK hTP hCP hKP
      tabAp10Spec w10 m10 hT10 hC10 hK10 X1 X1 X1 X10 hpick⟩

end JointWitness

end Papers.arxiv_2511_20681
