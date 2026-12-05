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

public import Papers.arxiv_2501_17520.GaussianOlsMoments
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite-Sample Bias Formulas and Asymptotic Rates for OLS LOCO and CPI (`arXiv:2501.17520`)

Exact finite-sample conditional-null expectations, `O(1 / nTrain)` vs. `O(1 / nTrain^2)` asymptotic
bias decay rates for ordinary least-squares (OLS) LOCO and CPI estimators in Gaussian linear models,
and concrete bivariate Gaussian witnesses (`arXiv:2501.17520`).

## Main declarations

- **OLS LOCO & CPI finite-sample expectations and asymptotic rates**:
  `integral_locoEstimator_ols_of_null`, `isBigO_integral_locoEstimator_ols_of_null`,
  `integral_cpiEstimator_ols_of_null`, `isBigO_integral_cpiEstimator_ols_of_null`.
- **Concrete bivariate Gaussian witnesses**:
  `loco_ols_bias_formula_discrepancy_witness`, `bivariateGaussian_ols_rates_witness`.

## Source correspondence & errata

- `aistat_sobol-CPI.tex`: Section 3.2 (`\label{lemm:doubl-rob-LM}`,
  lines 448–450; `\label{lemma:bias-LOCO-linear}`, lines 458–461), Appendix D.5.1 (lines 1082–1116),
  and Appendix D.5.2 (lines 1173–1184).
- In Appendix D.5.1 (lines 1095–1113), scaling `Σ^{1/2} Δβ / σ^2` instead of `/ σ` and writing
  `nTrain - p - 2` instead of `nTrain - (p - 1) - 1 = nTrain - p` gives
  `σ^4 * ((p - 1)/(nTrain - p - 2) - p/(nTrain - p - 1))` rather than
  `-σ^2 * (nTrain - 1)/((nTrain - p)*(nTrain - p - 1))` (`loco_ols_bias_formula_discrepancy_witness`
  gives `0` vs. `-4 / 3` at `p = 2, σ^2 = 2, nTrain = 5`). In Appendix D.5.2 (line 1183),
  `S⁻¹ j j * gaussianCoordCondVar j S = 1` simplifies the CPI null expectation to
  `2 * σ^2 * (p - 1) / ((nTrain - p - 1) * (nTrain - p))`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory Asymptotics
open scoped NNReal RealInnerProductSpace Matrix

/-! ### 1. Finite-sample expectations and asymptotic rates for OLS LOCO and CPI -/

section LocoAndCpiRates

private lemma comap_pi_le_generateFrom {n : ℕ} {Ω α : Type*} [MeasurableSpace α]
    (U : Fin n → Ω → α) : MeasurableSpace.comap (fun ω r ↦ U r ω) inferInstance ≤
      MeasurableSpace.generateFrom
        {E | ∃ s : Fin n → Set α, (∀ r, MeasurableSet (s r)) ∧ E = ⋂ r, U r ⁻¹' s r} := by
  let _ : MeasurableSpace Ω := MeasurableSpace.generateFrom
    {E | ∃ s : Fin n → Set α, (∀ r, MeasurableSet (s r)) ∧ E = ⋂ r, U r ⁻¹' s r}
  refine (measurable_pi_iff.mpr fun r A hA ↦
    MeasurableSpace.measurableSet_generateFrom ?_).comap_le
  refine ⟨fun r' ↦ if r' = r then A else Set.univ,
    fun r' ↦ by dsimp only; split_ifs; exacts [hA, .univ], ?_⟩
  ext ω; simp only [Set.mem_preimage, Set.mem_iInter]
  exact ⟨fun h r' ↦ by split_ifs with h' <;> simp [h', h], fun h ↦ by simpa using h r⟩

private lemma indepFun_pi_of_iIndepFun_prod {n : ℕ} {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → α} {V : Fin n → Ω → β} (hU : ∀ r, Measurable (U r))
    (hV : ∀ r, Measurable (V r)) (hPair : iIndepFun (fun r ω ↦ (U r ω, V r ω)) P)
    (hUV : ∀ r, IndepFun (U r) (V r) P) : IndepFun (fun ω r ↦ U r ω) (fun ω r ↦ V r ω) P := by
  let p1 := {E | ∃ s : Fin n → Set α, (∀ r, MeasurableSet (s r)) ∧ E = ⋂ r, U r ⁻¹' s r}
  let p2 := {F | ∃ t : Fin n → Set β, (∀ r, MeasurableSet (t r)) ∧ F = ⋂ r, V r ⁻¹' t r}
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le (IndepSets.indep' (p1 := p1) (p2 := p2) ?_ ?_ ?_ ?_ ?_)
    (comap_pi_le_generateFrom U) (comap_pi_le_generateFrom V)
  · rintro _ ⟨s, hs, rfl⟩; exact MeasurableSet.iInter fun r ↦ hU r (hs r)
  · rintro _ ⟨t, ht, rfl⟩; exact MeasurableSet.iInter fun r ↦ hV r (ht r)
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ _
    exact ⟨fun r ↦ s₁ r ∩ s₂ r, fun r ↦ (hs₁ r).inter (hs₂ r),
      by ext ω; simp [Set.mem_iInter, ← forall_and]⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _
    exact ⟨fun r ↦ t₁ r ∩ t₂ r, fun r ↦ (ht₁ r).inter (ht₂ r),
      by ext ω; simp [Set.mem_iInter, ← forall_and]⟩
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; refine ae_of_all _ fun _ ↦ ?_
    simp only [Kernel.const_apply, show (⋂ r, U r ⁻¹' s r) ∩ (⋂ r, V r ⁻¹' t r) =
      ⋂ r : Fin n, (fun ω ↦ (U r ω, V r ω)) ⁻¹' (s r ×ˢ t r) by
        ext ω; simp [Set.mem_iInter, ← forall_and]]
    have hP := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hPair) Finset.univ
      (sets := fun r ↦ s r ×ˢ t r) (fun r _ ↦ (hs r).prod (ht r))
    have hUP := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (hPair.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst))) Finset.univ
      (sets := s) (fun r _ ↦ hs r)
    have hVP := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (hPair.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))) Finset.univ
      (sets := t) (fun r _ ↦ ht r)
    simp only [Finset.mem_univ, Set.iInter_true, Function.comp_def] at hP hUP hVP
    rw [hP, hUP, hVP, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦
      indepFun_iff_measure_inter_preimage_eq_mul.mp (hUV r) (s r) (t r) (hs r) (ht r)

private lemma unpack_iid_gaussian_sample {n : ℕ} {κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Matrix κ κ ℝ} {v : ℝ≥0}
    {X : Fin n → Ω → EuclideanSpace ℝ κ} {ε : Fin n → Ω → ℝ}
    (hXM : ∀ r, Measurable (X r)) (hεM : ∀ r, Measurable (ε r))
    (hLaw : ∀ r, HasLaw (fun ω ↦ (X r ω, ε r ω))
      ((multivariateGaussian 0 S).prod (gaussianReal 0 v)) P)
    (hInd : iIndepFun (fun r ω ↦ (X r ω, ε r ω)) P) :
    (∀ r, HasLaw (X r) (multivariateGaussian 0 S) P) ∧ iIndepFun X P ∧
      (∀ r, ∫ ω, ε r ω ∂P = 0) ∧ (∀ r, MemLp (ε r) 2 P) ∧
      (∀ r, ∫ ω, (ε r ω) ^ 2 ∂P = (v : ℝ)) ∧ iIndepFun ε P ∧
      IndepFun (fun ω r ↦ X r ω) (fun ω r ↦ ε r ω) P := by
  let _ : IsProbabilityMeasure (multivariateGaussian 0 S) := inferInstance
  have hU := fun r ↦ unpack_hasLaw_prod (hXM r) (hεM r) (hLaw r)
  exact ⟨fun r ↦ (hU r).1, hInd.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst),
    fun r ↦ (gaussianReal_zero_moments (hU r).2.1).1,
    fun r ↦ (gaussianReal_zero_moments (hU r).2.1).2.1,
    fun r ↦ (gaussianReal_zero_moments (hU r).2.1).2.2,
    hInd.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd),
    indepFun_pi_of_iIndepFun_prod hXM hεM hInd fun r ↦ (hU r).2.2⟩

private lemma meas_ols_lin {n : ℕ} {κ α : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace α]
    (b : EuclideanSpace ℝ κ) {x : α → Fin n → EuclideanSpace ℝ κ} {e : α → Fin n → ℝ}
    (hx : Measurable x) (he : Measurable e) :
    Measurable fun a ↦ olsCoeffHat (x a) (fun r ↦ ⟪x a r, b⟫ + e a r) :=
  measurable_olsCoeffHat_comp hx (measurable_pi_iff.mpr fun r ↦
    (((measurable_inner_euclideanSpace b).comp ((measurable_pi_apply r).comp hx)).add
      ((measurable_pi_apply r).comp he)))

private lemma measurable_stream_prefix_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n : ℕ) :
    Measurable fun s : ℕ → α × β ↦ (fun r : Fin n ↦ (s r).1, fun r : Fin n ↦ (s r).2) :=
  (measurable_pi_iff.mpr fun r ↦ measurable_fst.comp (measurable_pi_apply r.1)).prodMk
    (measurable_pi_iff.mpr fun r ↦ measurable_snd.comp (measurable_pi_apply r.1))

private lemma ols_den_pos_and_sq_le {p nTrain : ℕ} (hp : 1 ≤ p) (hn : 2 * (p + 1) ≤ nTrain) :
    0 < (nTrain : ℝ) ∧ 0 < ((nTrain : ℝ) - (p : ℝ)) * ((nTrain : ℝ) - (p : ℝ) - 1) ∧
      (nTrain : ℝ) ^ 2 / 4 ≤ ((nTrain : ℝ) - (p : ℝ)) * ((nTrain : ℝ) - (p : ℝ) - 1) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hnR : 2 * ((p : ℝ) + 1) ≤ (nTrain : ℝ) := by exact_mod_cast hn
  have hd1 : (nTrain : ℝ) / 2 ≤ (nTrain : ℝ) - (p : ℝ) - 1 := by linarith
  have hd2 : (nTrain : ℝ) / 2 ≤ (nTrain : ℝ) - (p : ℝ) := by linarith
  exact ⟨by linarith, by nlinarith, by nlinarith⟩

/-- Exact finite-sample conditional-null expectation of `locoEstimator` under OLS training samples
of size `Fintype.card ι + 1 < nTrain` (allowing shared or distinct training draws):
`∫ ω, locoEstimator ... ∂P = -v * (nTrain - 1) / ((nTrain - card ι) * (nTrain - card ι - 1))`. -/
theorem integral_locoEstimator_ols_of_null {nTrain nTest : ℕ} {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} (hnTest : 0 < nTest)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hn : Fintype.card ι + 1 < nTrain)
    (j : ι) {β : EuclideanSpace ℝ ι} (hNull : β j = 0) {v : ℝ≥0}
    {XTr₁ XTr₂ : Fin nTrain → Ω → EuclideanSpace ℝ ι} {εTr₁ εTr₂ : Fin nTrain → Ω → ℝ}
    (hXTr₁Meas : ∀ r, Measurable (XTr₁ r)) (hεTr₁Meas : ∀ r, Measurable (εTr₁ r))
    (hTr₁ : ∀ r, HasLaw (fun ω ↦ (XTr₁ r ω, εTr₁ r ω))
      ((multivariateGaussian 0 S).prod (gaussianReal 0 v)) P)
    (hTr₁Indep : iIndepFun (fun r ω ↦ (XTr₁ r ω, εTr₁ r ω)) P)
    (hXTr₂Meas : ∀ r, Measurable (XTr₂ r)) (hεTr₂Meas : ∀ r, Measurable (εTr₂ r))
    (hTr₂ : ∀ r, HasLaw (fun ω ↦ (XTr₂ r ω, εTr₂ r ω))
      ((multivariateGaussian 0 S).prod (gaussianReal 0 v)) P)
    (hTr₂Indep : iIndepFun (fun r ω ↦ (XTr₂ r ω, εTr₂ r ω)) P)
    {XTest : Fin nTest → Ω → EuclideanSpace ℝ ι} {εTest : Fin nTest → Ω → ℝ}
    (hXTeMeas : ∀ k, Measurable (XTest k)) (hεTeMeas : ∀ k, Measurable (εTest k))
    (hTe : ∀ k, HasLaw (fun ω ↦ (XTest k ω, εTest k ω))
      ((multivariateGaussian 0 S).prod (gaussianReal 0 v)) P)
    (hTrTeIndep : IndepFun
      (fun ω ↦ ((fun r ↦ XTr₁ r ω, fun r ↦ εTr₁ r ω), (fun r ↦ XTr₂ r ω, fun r ↦ εTr₂ r ω)))
      (fun ω ↦ (fun k ↦ XTest k ω, fun k ↦ εTest k ω)) P) :
    ∫ ω, locoEstimator j (fun a b ↦ (a - b) ^ 2)
        (fun x ↦ ⟪x, olsCoeffHat (fun r ↦ XTr₁ r ω) (fun r ↦ ⟪XTr₁ r ω, β⟫ + εTr₁ r ω)⟫)
        (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r ↦ dropCoord j (XTr₂ r ω))
          (fun r ↦ ⟪XTr₂ r ω, β⟫ + εTr₂ r ω)⟫)
        (fun k ↦ XTest k ω) (fun k ↦ ⟪XTest k ω, β⟫ + εTest k ω) ∂P =
      -(v : ℝ) * ((nTrain : ℝ) - 1) /
        (((nTrain : ℝ) - (Fintype.card ι : ℝ)) * ((nTrain : ℝ) - (Fintype.card ι : ℝ) - 1)) := by
  let _ : IsProbabilityMeasure (multivariateGaussian 0 S) := inferInstance
  have hTeU := fun k ↦ unpack_hasLaw_prod (hXTeMeas k) (hεTeMeas k) (hTe k)
  let _ : IsProbabilityMeasure P := (hTeU ⟨0, hnTest⟩).1.isProbabilityMeasure
  obtain ⟨hX₁Law, hX₁Ind, hε₁Mean, hε₁L2, hε₁Sq, hε₁Ind, hXε₁⟩ :=
    unpack_iid_gaussian_sample hXTr₁Meas hεTr₁Meas hTr₁ hTr₁Indep
  obtain ⟨hX₂Law, hX₂Ind, hε₂Mean, hε₂L2, hε₂Sq, hε₂Ind, hXε₂⟩ :=
    unpack_iid_gaussian_sample hXTr₂Meas hεTr₂Meas hTr₂ hTr₂Indep
  obtain ⟨hCardNat, hCardReal⟩ := card_compl_singleton_eq j
  let β' : EuclideanSpace ℝ {l : ι // l ≠ j} :=
    WithLp.toLp 2 fun l ↦ β l.1 + β j * gaussianCoordRegSlope j S l
  have hInnerNull : ∀ x : EuclideanSpace ℝ ι, ⟪x, β⟫ = ⟪dropCoord j x, β'⟫ := fun x ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      dropCoord_apply, β', hNull, zero_mul, add_zero]
    rw [← sum_compl_add_self j fun i ↦ β i * x i, hNull, zero_mul, add_zero]
  let βHat : Ω → EuclideanSpace ℝ ι :=
    fun ω ↦ olsCoeffHat (fun r ↦ XTr₁ r ω) (fun r ↦ ⟪XTr₁ r ω, β⟫ + εTr₁ r ω)
  let ZTr₂ : Fin nTrain → Ω → EuclideanSpace ℝ {l : ι // l ≠ j} :=
    fun r ω ↦ dropCoord j (XTr₂ r ω)
  let β'Hat : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} :=
    fun ω ↦ olsCoeffHat (fun r ↦ ZTr₂ r ω) (fun r ↦ ⟪ZTr₂ r ω, β'⟫ + εTr₂ r ω)
  have hZMeas : ∀ r, Measurable (ZTr₂ r) := fun r ↦ (measurable_dropCoord j).comp (hXTr₂Meas r)
  have hZLaw : ∀ r, HasLaw (ZTr₂ r)
      (multivariateGaussian 0 (S.submatrix Subtype.val Subtype.val)) P := fun r ↦ by
    simpa [ZTr₂] using hasLaw_dropCoord_multivariateGaussian j (hX₂Law r) hS.posSemidef
  have hZInd := hX₂Ind.comp (fun _ ↦ dropCoord j) (fun _ ↦ measurable_dropCoord j)
  have hZε₂ : IndepFun (fun ω r ↦ ZTr₂ r ω) (fun ω r ↦ εTr₂ r ω) P :=
    hXε₂.comp (measurable_pi_iff.mpr fun r ↦
      (measurable_dropCoord j).comp (measurable_pi_apply r)) measurable_id
  have hgTr : Measurable fun q : ((Fin nTrain → EuclideanSpace ℝ ι) × (Fin nTrain → ℝ)) ×
        ((Fin nTrain → EuclideanSpace ℝ ι) × (Fin nTrain → ℝ)) ↦
      (olsCoeffHat q.1.1 (fun r ↦ ⟪q.1.1 r, β⟫ + q.1.2 r),
        olsCoeffHat (fun r ↦ dropCoord j (q.2.1 r))
          (fun r ↦ ⟪dropCoord j (q.2.1 r), β'⟫ + q.2.2 r)) :=
    (meas_ols_lin β measurable_fst.fst measurable_fst.snd).prodMk
      (meas_ols_lin β' (measurable_pi_iff.mpr fun r ↦
        (measurable_dropCoord j).comp ((measurable_pi_apply r).comp measurable_snd.fst))
        measurable_snd.snd)
  have hPairTe : ∀ k, IndepFun (fun ω ↦ (βHat ω, β'Hat ω)) (fun ω ↦ (XTest k ω, εTest k ω)) P :=
    fun k ↦ (hTrTeIndep.comp hgTr (((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd))).congr
      (.of_forall fun _ ↦ Prod.ext (congrArg₂ olsCoeffHat rfl rfl)
        (congrArg₂ olsCoeffHat rfl rfl)) (.of_forall fun _ ↦ rfl)
  simp_rw [show ∀ ω, olsCoeffHat (fun r ↦ dropCoord j (XTr₂ r ω))
      (fun r ↦ ⟪XTr₂ r ω, β⟫ + εTr₂ r ω) = β'Hat ω from fun ω ↦ by simp [β'Hat, ZTr₂, hInnerNull]]
  rw [integral_locoEstimator_of_indepFun hnTest hS.posSemidef j β
    (meas_ols_lin β (measurable_pi_iff.mpr hXTr₁Meas) (measurable_pi_iff.mpr hεTr₁Meas))
    (meas_ols_lin β' (measurable_pi_iff.mpr hZMeas) (measurable_pi_iff.mpr hεTr₂Meas))
    (memLp_olsCoeffHat_of_gaussian hXTr₁Meas hS hn hX₁Law hX₁Ind β hε₁L2 hXε₁)
    (memLp_olsCoeffHat_of_gaussian hZMeas (hS.submatrix Subtype.val_injective) (by omega) hZLaw
      hZInd β' hε₂L2 hZε₂)
    hXTeMeas hεTeMeas (fun k ↦ (hTeU k).1) (fun k ↦ (hTeU k).2.2.symm)
    (fun k ↦ (gaussianReal_zero_moments (hTeU k).2.1).1)
    (fun k ↦ (gaussianReal_zero_moments (hTeU k).2.1).2.1) hPairTe]
  change (β j) ^ 2 * gaussianCoordCondVar j S +
      (∫ ω, covMatrixQuadForm (S.submatrix Subtype.val Subtype.val)
        (β'.ofLp - (β'Hat ω).ofLp) ∂P) -
      ∫ ω, covMatrixQuadForm S (β.ofLp - (βHat ω).ofLp) ∂P = _
  have hnReal : (Fintype.card ι : ℝ) + 1 < (nTrain : ℝ) := by exact_mod_cast hn
  rw [integral_covMatrixQuadForm_olsError hZMeas (hS.submatrix Subtype.val_injective) (by omega)
      hZLaw hZInd β' hε₂Mean hε₂L2 hε₂Sq hε₂Ind hZε₂,
    integral_covMatrixQuadForm_olsError hXTr₁Meas hS hn hX₁Law hX₁Ind β hε₁Mean hε₁L2
      hε₁Sq hε₁Ind hXε₁, hCardReal, hNull,
    show (nTrain : ℝ) - ((Fintype.card ι : ℝ) - 1) - 1 = (nTrain : ℝ) - (Fintype.card ι : ℝ) by
      ring]
  field_simp [show (nTrain : ℝ) - (Fintype.card ι : ℝ) ≠ 0 by linarith,
    show (nTrain : ℝ) - (Fintype.card ι : ℝ) - 1 ≠ 0 by linarith]; ring

/-- Asymptotic `O(1 / nTrain)` decay of the expected OLS LOCO estimator under the conditional null
hypothesis `β j = 0` on i.i.d. Gaussian linear training streams. -/
theorem isBigO_integral_locoEstimator_ols_of_null {nTest : ℕ} {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} (hnTest : 0 < nTest)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (j : ι) {β : EuclideanSpace ℝ ι} (hNull : β j = 0)
    {v : ℝ≥0} {XStream : ℕ → Ω → EuclideanSpace ℝ ι} {εStream : ℕ → Ω → ℝ}
    (hXStMeas : ∀ m, Measurable (XStream m)) (hεStMeas : ∀ m, Measurable (εStream m))
    (hSt : ∀ m, HasLaw (fun ω ↦ (XStream m ω, εStream m ω))
      ((multivariateGaussian 0 S).prod (gaussianReal 0 v)) P)
    (hStIndep : iIndepFun (fun m ω ↦ (XStream m ω, εStream m ω)) P)
    {XTest : Fin nTest → Ω → EuclideanSpace ℝ ι} {εTest : Fin nTest → Ω → ℝ}
    (hXTeMeas : ∀ k, Measurable (XTest k)) (hεTeMeas : ∀ k, Measurable (εTest k))
    (hTe : ∀ k, HasLaw (fun ω ↦ (XTest k ω, εTest k ω))
      ((multivariateGaussian 0 S).prod (gaussianReal 0 v)) P)
    (hStTeIndep : IndepFun (fun ω m ↦ (XStream m ω, εStream m ω))
      (fun ω ↦ (fun k ↦ XTest k ω, fun k ↦ εTest k ω)) P) :
    (fun nTrain : ℕ ↦ ∫ ω, locoEstimator j (fun a b ↦ (a - b) ^ 2)
        (fun x ↦ ⟪x, olsCoeffHat (fun r : Fin nTrain ↦ XStream r ω)
          (fun r : Fin nTrain ↦ ⟪XStream r ω, β⟫ + εStream r ω)⟫)
        (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r : Fin nTrain ↦ dropCoord j (XStream r ω))
          (fun r : Fin nTrain ↦ ⟪XStream r ω, β⟫ + εStream r ω)⟫)
        (fun k ↦ XTest k ω) (fun k ↦ ⟪XTest k ω, β⟫ + εTest k ω) ∂P) =O[atTop]
      fun nTrain : ℕ ↦ 1 / (nTrain : ℝ) := by
  rw [isBigO_iff]
  refine ⟨4 * (v : ℝ), eventually_atTop.mpr ⟨2 * (Fintype.card ι + 1), fun nTrain hn ↦ ?_⟩⟩
  have hpNat : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have hPre := hStIndep.precomp (g := fun r : Fin nTrain ↦ r.1) Fin.val_injective
  have hproj := measurable_stream_prefix_pair (α := EuclideanSpace ℝ ι) (β := ℝ) nTrain
  rw [integral_locoEstimator_ols_of_null hnTest hS (by omega) j hNull
    (fun r ↦ hXStMeas r) (fun r ↦ hεStMeas r) (fun r ↦ hSt r) hPre
    (fun r ↦ hXStMeas r) (fun r ↦ hεStMeas r) (fun r ↦ hSt r) hPre hXTeMeas hεTeMeas hTe
    ((hStTeIndep.comp (hproj.prodMk hproj) measurable_id).congr
      (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl))]
  obtain ⟨hnPos, hDenPos, hprod⟩ := ols_den_pos_and_sq_le hpNat hn
  have hv0 : (0 : ℝ) ≤ (v : ℝ) := v.coe_nonneg
  have hnGe4 : (4 : ℝ) ≤ (nTrain : ℝ) := by exact_mod_cast (by omega : 4 ≤ nTrain)
  rw [Real.norm_eq_abs, neg_mul, neg_div, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg hv0 (by linarith)) hDenPos.le),
    Real.norm_of_nonneg (one_div_nonneg.mpr hnPos.le), div_le_iff₀ hDenPos]
  calc (v : ℝ) * ((nTrain : ℝ) - 1) ≤ (v : ℝ) * (nTrain : ℝ) := by nlinarith
    _ = (4 * (v : ℝ) * (1 / (nTrain : ℝ))) * ((nTrain : ℝ) ^ 2 / 4) := by field_simp [hnPos.ne']
    _ ≤ (4 * (v : ℝ) * (1 / (nTrain : ℝ))) *
          (((nTrain : ℝ) - (Fintype.card ι : ℝ)) * ((nTrain : ℝ) - (Fintype.card ι : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hprod
          (mul_nonneg (mul_nonneg (by norm_num) hv0) (one_div_nonneg.mpr hnPos.le))

/-- Exact finite-sample conditional-null expectation of `cpiEstimator` under independent OLS
training samples (`βHat` trained on `(XTr₁, εTr₁)` and `γHat` trained by regressing `X^j` on
`X^{-j}` in `XTr₂`) when `Fintype.card ι + 1 < nTrain`:
`∫ ω, cpiEstimator ... ∂P = 2 * v * (card ι - 1) / ((nTrain - card ι - 1) * (nTrain - card ι))`. -/
theorem integral_cpiEstimator_ols_of_null {nTrain nTest : ℕ} {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} (hnTest : 0 < nTest)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hn : Fintype.card ι + 1 < nTrain)
    (j : ι) {β : EuclideanSpace ℝ ι} (hNull : β j = 0) {v : ℝ≥0}
    {XTr₁ XTr₂ : Fin nTrain → Ω → EuclideanSpace ℝ ι} {εTr₁ : Fin nTrain → Ω → ℝ}
    (hXTr₁Meas : ∀ r, Measurable (XTr₁ r)) (hεTr₁Meas : ∀ r, Measurable (εTr₁ r))
    (hTr₁ : ∀ r, HasLaw (fun ω ↦ (XTr₁ r ω, εTr₁ r ω))
      ((multivariateGaussian 0 S).prod (gaussianReal 0 v)) P)
    (hTr₁Indep : iIndepFun (fun r ω ↦ (XTr₁ r ω, εTr₁ r ω)) P)
    (hXTr₂Meas : ∀ r, Measurable (XTr₂ r))
    (hXTr₂ : ∀ r, HasLaw (XTr₂ r) (multivariateGaussian 0 S) P) (hXTr₂Indep : iIndepFun XTr₂ P)
    (hTr₁Tr₂Indep : IndepFun (fun ω ↦ (fun r ↦ XTr₁ r ω, fun r ↦ εTr₁ r ω))
      (fun ω r ↦ XTr₂ r ω) P)
    {XTest X'Test : Fin nTest → Ω → EuclideanSpace ℝ ι} {εTest : Fin nTest → Ω → ℝ}
    (hXTeMeas : ∀ k, Measurable (XTest k)) (hX'TeMeas : ∀ k, Measurable (X'Test k))
    (hεTeMeas : ∀ k, Measurable (εTest k))
    (hTe : ∀ k, HasLaw (fun ω ↦ ((XTest k ω, εTest k ω), X'Test k ω))
      (((multivariateGaussian 0 S).prod (gaussianReal 0 v)).prod (multivariateGaussian 0 S)) P)
    (hTrTeIndep : IndepFun
      (fun ω ↦ ((fun r ↦ XTr₁ r ω, fun r ↦ εTr₁ r ω), fun r ↦ XTr₂ r ω))
      (fun ω ↦ ((fun k ↦ XTest k ω, fun k ↦ X'Test k ω), fun k ↦ εTest k ω)) P) :
    ∫ ω, cpiEstimator j (fun a b ↦ (a - b) ^ 2)
        (fun x ↦ ⟪x, olsCoeffHat (fun r ↦ XTr₁ r ω) (fun r ↦ ⟪XTr₁ r ω, β⟫ + εTr₁ r ω)⟫)
        (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r ↦ dropCoord j (XTr₂ r ω))
          (fun r ↦ XTr₂ r ω j)⟫)
        (fun k ↦ XTest k ω) (fun k ↦ X'Test k ω) (fun k ↦ ⟪XTest k ω, β⟫ + εTest k ω) ∂P =
      2 * (v : ℝ) * ((Fintype.card ι : ℝ) - 1) /
        (((nTrain : ℝ) - (Fintype.card ι : ℝ) - 1) * ((nTrain : ℝ) - (Fintype.card ι : ℝ))) := by
  let _ : IsProbabilityMeasure (multivariateGaussian 0 S) := inferInstance
  have hTeOuter := fun k ↦
    unpack_hasLaw_prod ((hXTeMeas k).prodMk (hεTeMeas k)) (hX'TeMeas k) (hTe k)
  have hTeInner := fun k ↦ unpack_hasLaw_prod (hXTeMeas k) (hεTeMeas k) (hTeOuter k).1
  let _ : IsProbabilityMeasure P := (hTeInner ⟨0, hnTest⟩).1.isProbabilityMeasure
  obtain ⟨hX₁Law, hX₁Ind, hε₁Mean, hε₁L2, hε₁Sq, hε₁Ind, hXε₁⟩ :=
    unpack_iid_gaussian_sample hXTr₁Meas hεTr₁Meas hTr₁ hTr₁Indep
  obtain ⟨hCardNat, hCardReal⟩ := card_compl_singleton_eq j
  let γ : EuclideanSpace ℝ {l : ι // l ≠ j} := WithLp.toLp 2 (gaussianCoordRegSlope j S)
  let ZTr₂ : Fin nTrain → Ω → EuclideanSpace ℝ {l : ι // l ≠ j} :=
    fun r ω ↦ dropCoord j (XTr₂ r ω)
  let rTr₂ : Fin nTrain → Ω → ℝ := fun r ω ↦ XTr₂ r ω j - gaussianCoordRegMean j 0 S (ZTr₂ r ω)
  have hInn₂ := fun r ↦ hasAdditiveInnovation_of_hasLaw_multivariateGaussian j (hXTr₂ r)
    hS.posSemidef
  have hXj_decomp : ∀ r ω, XTr₂ r ω j = ⟪ZTr₂ r ω, γ⟫ + rTr₂ r ω := fun r ω ↦ by
    dsimp [rTr₂, γ]; rw [gaussianCoordRegMean_zero_eq_dotProduct, PiLp.inner_apply]
    simp only [dotProduct, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    linarith [show ∑ l : {l : ι // l ≠ j}, ZTr₂ r ω l * gaussianCoordRegSlope j S l =
      ∑ l : {l : ι // l ≠ j}, gaussianCoordRegSlope j S l * ZTr₂ r ω l from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  let βHat : Ω → EuclideanSpace ℝ ι :=
    fun ω ↦ olsCoeffHat (fun r ↦ XTr₁ r ω) (fun r ↦ ⟪XTr₁ r ω, β⟫ + εTr₁ r ω)
  let γHat : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} :=
    fun ω ↦ olsCoeffHat (fun r ↦ ZTr₂ r ω) (fun r ↦ ⟪ZTr₂ r ω, γ⟫ + rTr₂ r ω)
  have hZMeas : ∀ r, Measurable (ZTr₂ r) := fun r ↦ (measurable_dropCoord j).comp (hXTr₂Meas r)
  have hrMeas : ∀ r, Measurable (rTr₂ r) := fun r ↦
    ((measurable_eval_euclideanSpace j).comp (hXTr₂Meas r)).sub ((hInn₂ r).1.comp (hZMeas r))
  have hZLaw : ∀ r, HasLaw (ZTr₂ r)
      (multivariateGaussian 0 (S.submatrix Subtype.val Subtype.val)) P := fun r ↦ by
    simpa [ZTr₂] using hasLaw_dropCoord_multivariateGaussian j (hXTr₂ r) hS.posSemidef
  let zrMap : EuclideanSpace ℝ ι → EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ :=
    fun x ↦ (dropCoord j x, x j - gaussianCoordRegMean j 0 S (dropCoord j x))
  have hzrMeas : Measurable zrMap := (measurable_dropCoord j).prodMk
    ((measurable_eval_euclideanSpace j).sub ((hInn₂ ⟨0, by omega⟩).1.comp (measurable_dropCoord j)))
  have hZrPair := hXTr₂Indep.comp (fun _ ↦ zrMap) (fun _ ↦ hzrMeas)
  have hZInd := hZrPair.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hrInd := hZrPair.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hIndepZr := indepFun_pi_of_iIndepFun_prod hZMeas hrMeas hZrPair fun r ↦ (hInn₂ r).2.1.symm
  have hrL2 : ∀ r, MemLp (rTr₂ r) 2 P := fun r ↦
    (hasLaw_gaussianResidual j (hXTr₂ r) hS.posSemidef).memLp (memLp_id_gaussianReal 2)
  have hg₁ : Measurable fun p : (Fin nTrain → EuclideanSpace ℝ ι) × (Fin nTrain → ℝ) ↦
      olsCoeffHat p.1 (fun r ↦ ⟪p.1 r, β⟫ + p.2 r) := meas_ols_lin β measurable_fst measurable_snd
  have hg₂ : Measurable fun x : Fin nTrain → EuclideanSpace ℝ ι ↦
      olsCoeffHat (fun r ↦ dropCoord j (x r))
        (fun r ↦ ⟪dropCoord j (x r), γ⟫ + (zrMap (x r)).2) :=
    meas_ols_lin γ (measurable_pi_iff.mpr fun r ↦
      (measurable_dropCoord j).comp (measurable_pi_apply r))
      (measurable_pi_iff.mpr fun r ↦ measurable_snd.comp (hzrMeas.comp (measurable_pi_apply r)))
  have hIndepβγ : IndepFun βHat γHat P := (hTr₁Tr₂Indep.comp hg₁ hg₂).congr
    (.of_forall fun _ ↦ congrArg₂ olsCoeffHat rfl rfl)
    (.of_forall fun _ ↦ congrArg₂ olsCoeffHat rfl rfl)
  have hPairTe : ∀ k, IndepFun (fun ω ↦ (βHat ω, γHat ω))
      (fun ω ↦ ((XTest k ω, εTest k ω), X'Test k ω)) P := fun k ↦
    (hTrTeIndep.comp ((hg₁.comp measurable_fst).prodMk (hg₂.comp measurable_snd))
      ((((measurable_pi_apply k).comp measurable_fst.fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)).prodMk
        ((measurable_pi_apply k).comp measurable_fst.snd))).congr
      (.of_forall fun _ ↦ Prod.ext (congrArg₂ olsCoeffHat rfl rfl)
        (congrArg₂ olsCoeffHat rfl rfl)) (.of_forall fun _ ↦ rfl)
  simp_rw [show ∀ ω, olsCoeffHat (fun r ↦ dropCoord j (XTr₂ r ω)) (fun r ↦ XTr₂ r ω j) = γHat ω
      from fun ω ↦ by simp [γHat, ZTr₂, hXj_decomp]]
  rw [integral_cpiEstimator_of_indepFun_of_null hnTest hS.posSemidef j hNull
    (meas_ols_lin β (measurable_pi_iff.mpr hXTr₁Meas) (measurable_pi_iff.mpr hεTr₁Meas))
    (meas_ols_lin γ (measurable_pi_iff.mpr hZMeas) (measurable_pi_iff.mpr hrMeas))
    hIndepβγ
    (memLp_olsCoeffHat_of_gaussian hXTr₁Meas hS hn hX₁Law hX₁Ind β hε₁L2 hXε₁)
    (memLp_olsCoeffHat_of_gaussian hZMeas (hS.submatrix Subtype.val_injective) (by omega)
      hZLaw hZInd γ hrL2 hIndepZr)
    (fun l ↦ integral_olsError_eq_zero hZMeas (hS.submatrix Subtype.val_injective) (by omega)
      hZLaw hZInd γ (fun r ↦ (hInn₂ r).2.2) hrL2 hIndepZr l)
    hXTeMeas hX'TeMeas hεTeMeas (fun k ↦ (hTeInner k).1) (fun k ↦ (hTeOuter k).2.1)
    (fun k ↦ (hTeInner k).2.2.symm) (fun k ↦ (hTeOuter k).2.2)
    (fun k ↦ (gaussianReal_zero_moments (hTeInner k).2.1).1)
    (fun k ↦ (gaussianReal_zero_moments (hTeInner k).2.1).2.1) hPairTe]
  change 2 * ((∫ ω, (βHat ω j) ^ 2 ∂P) *
    ∫ ω, covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) (γ.ofLp - (γHat ω).ofLp) ∂P) = _
  have hβjSq : ∫ ω, (βHat ω j) ^ 2 ∂P =
      (v : ℝ) * S⁻¹ j j / ((nTrain : ℝ) - (Fintype.card ι : ℝ) - 1) := by
    rw [show (fun ω ↦ (βHat ω j) ^ 2) = fun ω ↦ (βHat ω j - β j) * (βHat ω j - β j) by
      ext ω; rw [hNull]; ring]
    exact integral_olsError_mul_olsError hXTr₁Meas hS hn hX₁Law hX₁Ind β
      hε₁Mean hε₁L2 hε₁Sq hε₁Ind hXε₁ j j
  rw [hβjSq, integral_covMatrixQuadForm_olsError hZMeas (hS.submatrix Subtype.val_injective)
    (by omega) hZLaw hZInd γ (fun r ↦ (hInn₂ r).2.2) hrL2
    (fun r ↦ integral_gaussianResidual_sq j (hXTr₂ r) hS.posSemidef) hrInd hIndepZr, hCardReal,
    show (nTrain : ℝ) - ((Fintype.card ι : ℝ) - 1) - 1 = (nTrain : ℝ) - (Fintype.card ι : ℝ) by
      ring, div_mul_div_comm,
    show (v : ℝ) * S⁻¹ j j * (gaussianCoordCondVar j S * ((Fintype.card ι : ℝ) - 1)) =
      (v : ℝ) * (S⁻¹ j j * gaussianCoordCondVar j S) * ((Fintype.card ι : ℝ) - 1) by ring,
    inv_diag_mul_gaussianCoordCondVar j hS, mul_one, mul_div_assoc']
  ring

/-- Double-robustness `O(1 / nTrain^2)` decay of the expected OLS CPI estimator under the
conditional null hypothesis `β j = 0` on independent i.i.d. Gaussian training streams. -/
theorem isBigO_integral_cpiEstimator_ols_of_null {nTest : ℕ} {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} (hnTest : 0 < nTest)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (j : ι) {β : EuclideanSpace ℝ ι} (hNull : β j = 0)
    {v : ℝ≥0} {XStream₁ XStream₂ : ℕ → Ω → EuclideanSpace ℝ ι} {εStream₁ : ℕ → Ω → ℝ}
    (hXSt₁Meas : ∀ m, Measurable (XStream₁ m)) (hεSt₁Meas : ∀ m, Measurable (εStream₁ m))
    (hSt₁ : ∀ m, HasLaw (fun ω ↦ (XStream₁ m ω, εStream₁ m ω))
      ((multivariateGaussian 0 S).prod (gaussianReal 0 v)) P)
    (hSt₁Indep : iIndepFun (fun m ω ↦ (XStream₁ m ω, εStream₁ m ω)) P)
    (hXSt₂Meas : ∀ m, Measurable (XStream₂ m))
    (hXSt₂ : ∀ m, HasLaw (XStream₂ m) (multivariateGaussian 0 S) P)
    (hSt₂Indep : iIndepFun XStream₂ P)
    (hSt₁St₂Indep : IndepFun (fun ω m ↦ (XStream₁ m ω, εStream₁ m ω)) (fun ω m ↦ XStream₂ m ω) P)
    {XTest X'Test : Fin nTest → Ω → EuclideanSpace ℝ ι} {εTest : Fin nTest → Ω → ℝ}
    (hXTeMeas : ∀ k, Measurable (XTest k)) (hX'TeMeas : ∀ k, Measurable (X'Test k))
    (hεTeMeas : ∀ k, Measurable (εTest k))
    (hTe : ∀ k, HasLaw (fun ω ↦ ((XTest k ω, εTest k ω), X'Test k ω))
      (((multivariateGaussian 0 S).prod (gaussianReal 0 v)).prod (multivariateGaussian 0 S)) P)
    (hStTeIndep : IndepFun
      (fun ω ↦ (fun m ↦ (XStream₁ m ω, εStream₁ m ω), fun m ↦ XStream₂ m ω))
      (fun ω ↦ ((fun k ↦ XTest k ω, fun k ↦ X'Test k ω), fun k ↦ εTest k ω)) P) :
    (fun nTrain : ℕ ↦ ∫ ω, cpiEstimator j (fun a b ↦ (a - b) ^ 2)
        (fun x ↦ ⟪x, olsCoeffHat (fun r : Fin nTrain ↦ XStream₁ r ω)
          (fun r : Fin nTrain ↦ ⟪XStream₁ r ω, β⟫ + εStream₁ r ω)⟫)
        (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r : Fin nTrain ↦ dropCoord j (XStream₂ r ω))
          (fun r : Fin nTrain ↦ XStream₂ r ω j)⟫)
        (fun k ↦ XTest k ω) (fun k ↦ X'Test k ω)
        (fun k ↦ ⟪XTest k ω, β⟫ + εTest k ω) ∂P) =O[atTop]
      fun nTrain : ℕ ↦ 1 / ((nTrain : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨8 * (v : ℝ) * (Fintype.card ι : ℝ),
    eventually_atTop.mpr ⟨2 * (Fintype.card ι + 1), fun nTrain hn ↦ ?_⟩⟩
  have hpNat : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have hpPos : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hpNat
  have hproj₁ := measurable_stream_prefix_pair (α := EuclideanSpace ℝ ι) (β := ℝ) nTrain
  have hproj₂ : Measurable fun s : ℕ → EuclideanSpace ℝ ι ↦ fun r : Fin nTrain ↦ s r :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  rw [integral_cpiEstimator_ols_of_null hnTest hS (by omega) j hNull
    (fun r ↦ hXSt₁Meas r) (fun r ↦ hεSt₁Meas r) (fun r ↦ hSt₁ r)
    (hSt₁Indep.precomp Fin.val_injective) (fun r ↦ hXSt₂Meas r) (fun r ↦ hXSt₂ r)
    (hSt₂Indep.precomp Fin.val_injective)
    ((hSt₁St₂Indep.comp hproj₁ hproj₂).congr (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl))
    hXTeMeas hX'TeMeas hεTeMeas hTe
    ((hStTeIndep.comp ((hproj₁.comp measurable_fst).prodMk (hproj₂.comp measurable_snd))
      measurable_id).congr (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl))]
  obtain ⟨hnPos, hDenPos', hprod'⟩ := ols_den_pos_and_sq_le hpNat hn
  have hDenPos : 0 < ((nTrain : ℝ) - (Fintype.card ι : ℝ) - 1) *
      ((nTrain : ℝ) - (Fintype.card ι : ℝ)) := by linarith
  have hprod : (nTrain : ℝ) ^ 2 / 4 ≤ ((nTrain : ℝ) - (Fintype.card ι : ℝ) - 1) *
      ((nTrain : ℝ) - (Fintype.card ι : ℝ)) := by linarith
  have hv0 : (0 : ℝ) ≤ (v : ℝ) := v.coe_nonneg
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hv0) (by linarith))
      hDenPos.le), Real.norm_of_nonneg (one_div_nonneg.mpr (sq_nonneg _)), div_le_iff₀ hDenPos]
  calc 2 * (v : ℝ) * ((Fintype.card ι : ℝ) - 1) ≤ 2 * (v : ℝ) * (Fintype.card ι : ℝ) := by nlinarith
    _ = (8 * (v : ℝ) * (Fintype.card ι : ℝ) * (1 / (nTrain : ℝ) ^ 2)) *
          ((nTrain : ℝ) ^ 2 / 4) := by field_simp [hnPos.ne']; ring
    _ ≤ (8 * (v : ℝ) * (Fintype.card ι : ℝ) * (1 / (nTrain : ℝ) ^ 2)) *
          (((nTrain : ℝ) - (Fintype.card ι : ℝ) - 1) * ((nTrain : ℝ) - (Fintype.card ι : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) hv0) (by linarith))
          (one_div_nonneg.mpr (sq_nonneg _)))

end LocoAndCpiRates

/-! ### 2. Concrete bivariate Gaussian OLS witnesses and formula discrepancy -/

section BivariateOlsWitnesses

private abbrev BivOlsSpace :=
  ((ℕ → EuclideanSpace ℝ (Fin 2) × ℝ) × (ℕ → EuclideanSpace ℝ (Fin 2))) ×
    ((EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2))

private noncomputable def bivOlsMeasure (v : ℝ≥0) : Measure BivOlsSpace :=
  let μX := multivariateGaussian 0 bivariateGaussianCov
  let μPair := μX.prod (gaussianReal 0 v)
  ((Measure.infinitePi fun _ : ℕ ↦ μPair).prod (Measure.infinitePi fun _ : ℕ ↦ μX)).prod
    (μPair.prod μX)

private lemma bivOlsMeasure_all (v : ℝ≥0) :
    let P := bivOlsMeasure v
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let μPair := (multivariateGaussian 0 bivariateGaussianCov).prod (gaussianReal 0 v)
    IsProbabilityMeasure P ∧
      (∀ m, HasLaw (fun ω : BivOlsSpace ↦ ω.1.1 m) μPair P) ∧
      iIndepFun (fun m (ω : BivOlsSpace) ↦ ω.1.1 m) P ∧
      HasLaw (fun ω : BivOlsSpace ↦ ω.2.1) μPair P ∧
      (∀ (n : ℕ), 3 < n →
        ∫ ω : BivOlsSpace, locoEstimator 0 (fun a b ↦ (a - b) ^ 2)
            (fun x ↦ ⟪x, olsCoeffHat (fun r : Fin n ↦ (ω.1.1 r).1)
              (fun r : Fin n ↦ ⟪(ω.1.1 r).1, β⟫ + (ω.1.1 r).2)⟫)
            (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r : Fin n ↦ dropCoord 0 (ω.1.1 r).1)
              (fun r : Fin n ↦ ⟪(ω.1.1 r).1, β⟫ + (ω.1.1 r).2)⟫)
            (fun _ : Fin 1 ↦ ω.2.1.1) (fun _ : Fin 1 ↦ ⟪ω.2.1.1, β⟫ + ω.2.1.2) ∂P =
          -(v : ℝ) * ((n : ℝ) - 1) / (((n : ℝ) - 2) * ((n : ℝ) - 2 - 1))) ∧
      (∀ (n : ℕ), 3 < n →
        ∫ ω : BivOlsSpace, cpiEstimator 0 (fun a b ↦ (a - b) ^ 2)
            (fun x ↦ ⟪x, olsCoeffHat (fun r : Fin n ↦ (ω.1.1 r).1)
              (fun r : Fin n ↦ ⟪(ω.1.1 r).1, β⟫ + (ω.1.1 r).2)⟫)
            (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r : Fin n ↦ dropCoord 0 (ω.1.2 r))
              (fun r : Fin n ↦ ω.1.2 r 0)⟫)
            (fun _ : Fin 1 ↦ ω.2.1.1) (fun _ : Fin 1 ↦ ω.2.2)
            (fun _ : Fin 1 ↦ ⟪ω.2.1.1, β⟫ + ω.2.1.2) ∂P =
          2 * (v : ℝ) * (2 - 1) / (((n : ℝ) - 2 - 1) * ((n : ℝ) - 2))) ∧
      ((fun nTrain : ℕ ↦ ∫ ω : BivOlsSpace, locoEstimator 0 (fun a b ↦ (a - b) ^ 2)
          (fun x ↦ ⟪x, olsCoeffHat (fun r : Fin nTrain ↦ (ω.1.1 r).1)
            (fun r : Fin nTrain ↦ ⟪(ω.1.1 r).1, β⟫ + (ω.1.1 r).2)⟫)
          (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r : Fin nTrain ↦ dropCoord 0 (ω.1.1 r).1)
            (fun r : Fin nTrain ↦ ⟪(ω.1.1 r).1, β⟫ + (ω.1.1 r).2)⟫)
          (fun _ : Fin 1 ↦ ω.2.1.1) (fun _ : Fin 1 ↦ ⟪ω.2.1.1, β⟫ + ω.2.1.2) ∂P) =O[atTop]
        fun nTrain : ℕ ↦ 1 / (nTrain : ℝ)) ∧
      ((fun nTrain : ℕ ↦ ∫ ω : BivOlsSpace, cpiEstimator 0 (fun a b ↦ (a - b) ^ 2)
          (fun x ↦ ⟪x, olsCoeffHat (fun r : Fin nTrain ↦ (ω.1.1 r).1)
            (fun r : Fin nTrain ↦ ⟪(ω.1.1 r).1, β⟫ + (ω.1.1 r).2)⟫)
          (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r : Fin nTrain ↦ dropCoord 0 (ω.1.2 r))
            (fun r : Fin nTrain ↦ ω.1.2 r 0)⟫)
          (fun _ : Fin 1 ↦ ω.2.1.1) (fun _ : Fin 1 ↦ ω.2.2)
          (fun _ : Fin 1 ↦ ⟪ω.2.1.1, β⟫ + ω.2.1.2) ∂P) =O[atTop]
        fun nTrain : ℕ ↦ 1 / ((nTrain : ℝ) ^ 2)) := by
  intro P β μPair
  let μX := multivariateGaussian 0 bivariateGaussianCov
  let _ : IsProbabilityMeasure μX := inferInstance
  let _ : IsProbabilityMeasure P := by dsimp [P, bivOlsMeasure]; infer_instance
  have hTrU := unpack_hasLaw_prod measurable_fst.fst measurable_fst.snd
    (⟨measurable_fst.aemeasurable, Measure.fst_prod⟩ : HasLaw Prod.fst _ P)
  have hSt₁ : ∀ m, HasLaw (fun ω : BivOlsSpace ↦ ω.1.1 m) μPair P := fun m ↦
    (HasLaw.mk (measurable_pi_apply m).aemeasurable
      (Measure.infinitePi_map_eval _ m)).fun_comp hTrU.1
  have hSt₂ : ∀ m, HasLaw (fun ω : BivOlsSpace ↦ ω.1.2 m) μX P := fun m ↦
    (HasLaw.mk (measurable_pi_apply m).aemeasurable
      (Measure.infinitePi_map_eval _ m)).fun_comp hTrU.2.1
  have hSt₁Ind := (iIndepFun_iff_hasLaw_Pi_infinitePi hSt₁ hTrU.1.aemeasurable).mpr hTrU.1
  have hSt₂Ind := (iIndepFun_iff_hasLaw_Pi_infinitePi hSt₂ hTrU.2.1.aemeasurable).mpr hTrU.2.1
  have hTe₂ : HasLaw (fun ω : BivOlsSpace ↦ ω.2) (μPair.prod μX) P :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hTe₁ := (unpack_hasLaw_prod measurable_snd.fst measurable_snd.snd hTe₂).1
  have hTrTeBase : IndepFun (Prod.fst : BivOlsSpace → _) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hX₁M : ∀ m, Measurable fun ω : BivOlsSpace ↦ (ω.1.1 m).1 := fun m ↦
    measurable_fst.comp ((measurable_pi_apply m).comp measurable_fst.fst)
  have hε₁M : ∀ m, Measurable fun ω : BivOlsSpace ↦ (ω.1.1 m).2 := fun m ↦
    measurable_snd.comp ((measurable_pi_apply m).comp measurable_fst.fst)
  have hX₂M : ∀ m, Measurable fun ω : BivOlsSpace ↦ ω.1.2 m := fun m ↦
    (measurable_pi_apply m).comp measurable_fst.snd
  have hmTeLoco : Measurable fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      (fun _ : Fin 1 ↦ q.1.1, fun _ : Fin 1 ↦ q.1.2) :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_fst.fst).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_fst.snd)
  have hmTeCpi : Measurable fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      ((fun _ : Fin 1 ↦ q.1.1, fun _ : Fin 1 ↦ q.2), fun _ : Fin 1 ↦ q.1.2) :=
    ((measurable_pi_iff.mpr fun _ ↦ measurable_fst.fst).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_fst.snd)
  refine ⟨inferInstance, hSt₁, hSt₁Ind, hTe₁, fun n hn ↦ ?_, fun n hn ↦ ?_, ?_, ?_⟩
  · have hPre := hSt₁Ind.precomp (g := fun r : Fin n ↦ r.1) Fin.val_injective
    have hproj := measurable_stream_prefix_pair (α := EuclideanSpace ℝ (Fin 2)) (β := ℝ) n
    simpa [Fintype.card_fin] using integral_locoEstimator_ols_of_null Nat.one_pos
      bivariateGaussianCov_posDef (by simp [Fintype.card_fin]; omega) 0 (show β 0 = 0 from rfl)
      (fun r ↦ hX₁M r) (fun r ↦ hε₁M r) (fun r ↦ hSt₁ r) hPre
      (fun r ↦ hX₁M r) (fun r ↦ hε₁M r) (fun r ↦ hSt₁ r) hPre
      (fun _ ↦ measurable_snd.fst.fst) (fun _ ↦ measurable_snd.fst.snd) (fun _ ↦ hTe₁)
      ((hTrTeBase.comp ((hproj.comp measurable_fst).prodMk (hproj.comp measurable_fst))
        hmTeLoco).congr (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl))
  · have hproj₁ := measurable_stream_prefix_pair (α := EuclideanSpace ℝ (Fin 2)) (β := ℝ) n
    have hproj₂ : Measurable fun s : ℕ → EuclideanSpace ℝ (Fin 2) ↦ fun r : Fin n ↦ s r :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
    simpa [Fintype.card_fin] using integral_cpiEstimator_ols_of_null Nat.one_pos
      bivariateGaussianCov_posDef (by simp [Fintype.card_fin]; omega) 0 (show β 0 = 0 from rfl)
      (fun r ↦ hX₁M r) (fun r ↦ hε₁M r) (fun r ↦ hSt₁ r) (hSt₁Ind.precomp Fin.val_injective)
      (fun r ↦ hX₂M r) (fun r ↦ hSt₂ r) (hSt₂Ind.precomp Fin.val_injective)
      ((hTrU.2.2.comp hproj₁ hproj₂).congr (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl))
      (fun _ ↦ measurable_snd.fst.fst) (fun _ ↦ measurable_snd.snd)
      (fun _ ↦ measurable_snd.fst.snd) (fun _ ↦ hTe₂)
      ((hTrTeBase.comp ((hproj₁.comp measurable_fst).prodMk (hproj₂.comp measurable_snd))
        hmTeCpi).congr (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl))
  · exact isBigO_integral_locoEstimator_ols_of_null Nat.one_pos bivariateGaussianCov_posDef 0
      (show β 0 = 0 from rfl) hX₁M hε₁M hSt₁ hSt₁Ind
      (fun _ ↦ measurable_snd.fst.fst) (fun _ ↦ measurable_snd.fst.snd) (fun _ ↦ hTe₁)
      ((hTrTeBase.comp measurable_fst hmTeLoco).congr
        (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl))
  · exact isBigO_integral_cpiEstimator_ols_of_null Nat.one_pos bivariateGaussianCov_posDef 0
      (show β 0 = 0 from rfl) hX₁M hε₁M hSt₁ hSt₁Ind hX₂M hSt₂ hSt₂Ind hTrU.2.2
      (fun _ ↦ measurable_snd.fst.fst) (fun _ ↦ measurable_snd.snd)
      (fun _ ↦ measurable_snd.fst.snd) (fun _ ↦ hTe₂)
      ((hTrTeBase.comp measurable_id hmTeCpi).congr
        (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl))

/-- Concrete discrepancy witness on `bivariateGaussianCov` (`p = 2`, `v = 2`, `nTrain = 5`,
`β = ![0, 1]`): the exact OLS LOCO expectation equals `-4 / 3`, whereas the intermediate proof
formula `(v : ℝ)^2 * ((p - 1)/(nTrain - p - 2) - p/(nTrain - p - 1))` evaluates to `0`. -/
theorem loco_ols_bias_formula_discrepancy_witness :
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (XTr : Fin 5 → Ω → EuclideanSpace ℝ (Fin 2)) (εTr : Fin 5 → Ω → ℝ)
      (XTe : Fin 1 → Ω → EuclideanSpace ℝ (Fin 2)) (εTe : Fin 1 → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ r, HasLaw (fun ω ↦ (XTr r ω, εTr r ω))
        ((multivariateGaussian 0 bivariateGaussianCov).prod (gaussianReal 0 2)) P) ∧
      iIndepFun (fun r ω ↦ (XTr r ω, εTr r ω)) P ∧
      (∀ k, HasLaw (fun ω ↦ (XTe k ω, εTe k ω))
        ((multivariateGaussian 0 bivariateGaussianCov).prod (gaussianReal 0 2)) P) ∧
      (∫ ω, locoEstimator 0 (fun a b ↦ (a - b) ^ 2)
          (fun x ↦ ⟪x, olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω)⟫)
          (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r ↦ dropCoord 0 (XTr r ω))
            (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω)⟫)
          (fun k ↦ XTe k ω) (fun k ↦ ⟪XTe k ω, β⟫ + εTe k ω) ∂P = -4 / 3) ∧
      (((2 : ℝ) ^ 2 * (((2 : ℝ) - 1) / ((5 : ℝ) - 2 - 2) - (2 : ℝ) / ((5 : ℝ) - 2 - 1)) = 0) ∧
        (-4 / 3 : ℝ) ≠ 0) := by
  intro β; obtain ⟨hProb, hSt₁, hSt₁Ind, hTe₁, hLoco, _, _, _⟩ := bivOlsMeasure_all 2
  refine ⟨BivOlsSpace, inferInstance, bivOlsMeasure 2,
    fun r ω ↦ (ω.1.1 r).1, fun r ω ↦ (ω.1.1 r).2, fun _ ω ↦ ω.2.1.1, fun _ ω ↦ ω.2.1.2,
    hProb, fun r ↦ hSt₁ r, hSt₁Ind.precomp (g := fun r : Fin 5 ↦ r.1) Fin.val_injective,
    fun _ ↦ hTe₁, (hLoco 5 (by decide)).trans (by norm_num), by norm_num, by norm_num⟩

/-- Concrete joint witness on `bivariateGaussianCov` with `β = ![0, 1]` and `v = 1` instantiating
both the finite-sample (`nTrain = 4`) exact expectations (`-3 / 2` for LOCO and `1` for CPI) and
the asymptotic `O(1 / nTrain)` and `O(1 / nTrain^2)` bias decay rates. -/
theorem bivariateGaussian_ols_rates_witness :
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (XSt₁ XSt₂ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (εSt₁ : ℕ → Ω → ℝ)
      (XTe X'Te : Fin 1 → Ω → EuclideanSpace ℝ (Fin 2)) (εTe : Fin 1 → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∫ ω, locoEstimator 0 (fun a b ↦ (a - b) ^ 2)
          (fun x ↦ ⟪x, olsCoeffHat (fun r : Fin 4 ↦ XSt₁ r ω)
            (fun r : Fin 4 ↦ ⟪XSt₁ r ω, β⟫ + εSt₁ r ω)⟫)
          (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r : Fin 4 ↦ dropCoord 0 (XSt₁ r ω))
            (fun r : Fin 4 ↦ ⟪XSt₁ r ω, β⟫ + εSt₁ r ω)⟫)
          (fun k ↦ XTe k ω) (fun k ↦ ⟪XTe k ω, β⟫ + εTe k ω) ∂P = -3 / 2) ∧
      (∫ ω, cpiEstimator 0 (fun a b ↦ (a - b) ^ 2)
          (fun x ↦ ⟪x, olsCoeffHat (fun r : Fin 4 ↦ XSt₁ r ω)
            (fun r : Fin 4 ↦ ⟪XSt₁ r ω, β⟫ + εSt₁ r ω)⟫)
          (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r : Fin 4 ↦ dropCoord 0 (XSt₂ r ω))
            (fun r : Fin 4 ↦ XSt₂ r ω 0)⟫)
          (fun k ↦ XTe k ω) (fun k ↦ X'Te k ω) (fun k ↦ ⟪XTe k ω, β⟫ + εTe k ω) ∂P = 1) ∧
      ((fun nTrain : ℕ ↦ ∫ ω, locoEstimator 0 (fun a b ↦ (a - b) ^ 2)
          (fun x ↦ ⟪x, olsCoeffHat (fun r : Fin nTrain ↦ XSt₁ r ω)
            (fun r : Fin nTrain ↦ ⟪XSt₁ r ω, β⟫ + εSt₁ r ω)⟫)
          (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r : Fin nTrain ↦ dropCoord 0 (XSt₁ r ω))
            (fun r : Fin nTrain ↦ ⟪XSt₁ r ω, β⟫ + εSt₁ r ω)⟫)
          (fun k ↦ XTe k ω) (fun k ↦ ⟪XTe k ω, β⟫ + εTe k ω) ∂P) =O[atTop]
        fun nTrain : ℕ ↦ 1 / (nTrain : ℝ)) ∧
      ((fun nTrain : ℕ ↦ ∫ ω, cpiEstimator 0 (fun a b ↦ (a - b) ^ 2)
          (fun x ↦ ⟪x, olsCoeffHat (fun r : Fin nTrain ↦ XSt₁ r ω)
            (fun r : Fin nTrain ↦ ⟪XSt₁ r ω, β⟫ + εSt₁ r ω)⟫)
          (fun xMinus ↦ ⟪xMinus, olsCoeffHat (fun r : Fin nTrain ↦ dropCoord 0 (XSt₂ r ω))
            (fun r : Fin nTrain ↦ XSt₂ r ω 0)⟫)
          (fun k ↦ XTe k ω) (fun k ↦ X'Te k ω) (fun k ↦ ⟪XTe k ω, β⟫ + εTe k ω) ∂P) =O[atTop]
        fun nTrain : ℕ ↦ 1 / ((nTrain : ℝ) ^ 2)) := by
  intro β; obtain ⟨hProb, _, _, _, hLoco, hCpi, hOLoco, hOCpi⟩ := bivOlsMeasure_all 1
  exact ⟨BivOlsSpace, inferInstance, bivOlsMeasure 1,
    fun m ω ↦ (ω.1.1 m).1, fun m ω ↦ ω.1.2 m, fun m ω ↦ (ω.1.1 m).2,
    fun _ ω ↦ ω.2.1.1, fun _ ω ↦ ω.2.2, fun _ ω ↦ ω.2.1.2, hProb,
    (hLoco 4 (by decide)).trans (by norm_num), (hCpi 4 (by decide)).trans (by norm_num),
    hOLoco, hOCpi⟩

end BivariateOlsWitnesses

end Papers.arxiv_2501_17520

end
