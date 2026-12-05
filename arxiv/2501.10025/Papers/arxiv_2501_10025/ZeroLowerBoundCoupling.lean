module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.MinimaxRate
public import Papers.arxiv_2501_10025.ZeroLowerBoundReduction

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Coin-Flip Coupling Kernel for Half-Lifted Sieve Estimation (`arxiv-2501.10025`)

Constructs the randomized coin-flip coupling estimator `coinFlipSieveKernel` used in the repaired
upper-bound half of Proposition `Extending results to zero lower bound` (`main.tex:605-607`)
via Proposition 13 of Shrotriya–Neykov (2023): given an i.i.d. sample `X` (possibly `ε`-corrupted
to `Y`), the estimator draws independent `Bernoulli(1/2)` coin flips `b` and an auxiliary sample
`W ~ P_{f_α}^N`, evaluates the sieve estimator on the half-lifted class `G` at the mixed vector
`(if b_i = 1 then W_i else Y_i)`, and rescales `u ↦ 2 u - f_α`.

## Main declarations

- `coinFlipSieveKernel`: randomized Markov kernel estimator from `(Fin N → B)` to `L2Member μ`.
- `isMarkovKernel_coinFlipSieveKernel`: `IsMarkovKernel` instance proof for `coinFlipSieveKernel`.
- `corruptedKernelRisk_coinFlipSieveKernel_le_diam_sq`: worst-case diameter bound
  `corruptedKernelRisk ≤ ENNReal.ofReal (4 * l2Diam μ G ^ 2)`.
- `halfEstKernel_sieve_risk_bound`: integrated tail risk bound matching
  `sieve_expected_sq_error_bound` on `G` up to the sharp half-lift scaling factor `4`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_10025

section CouplingPrimitives

variable {B : Type*} [MeasurableSpace B]

private noncomputable def pHalf : unitInterval := ⟨1 / 2, by norm_num⟩

private noncomputable def coinFlipBaseMeasure (μ : Measure B) (f_α : B → ℝ) (N : ℕ) :
    Measure ((Fin N → ℕ) × (Fin N → B)) :=
  (Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, pHalf)).prod (iidDensityProduct μ f_α N)

private lemma isProbabilityMeasure_coinFlipBaseMeasure {μ : Measure B} {β : ℝ} {f_α : B → ℝ}
    (hf_α : f_α ∈ ambientDensityClass μ 0 β) (N : ℕ) :
    IsProbabilityMeasure (coinFlipBaseMeasure μ f_α N) := by
  have : IsProbabilityMeasure (iidDensityProduct μ f_α N) :=
    isProbabilityMeasure_iidDensityProduct le_rfl hf_α N
  unfold coinFlipBaseMeasure
  infer_instance

private def coinMixVec {N : ℕ} (b : Fin N → ℕ) (w y : Fin N → B) : Fin N → B :=
  fun i ↦ if b i = 1 then w i else y i

omit [MeasurableSpace B] in
private lemma coinMixVec_apply {N : ℕ} (b : Fin N → ℕ) (w y : Fin N → B) (i : Fin N) :
    coinMixVec b w y i = if b i = 1 then w i else y i := rfl

private lemma measurable_coinMixVec (N : ℕ) :
    Measurable (fun t : ((Fin N → ℕ) × (Fin N → B)) × (Fin N → B) ↦
      coinMixVec t.1.1 t.1.2 t.2) :=
  Measurable.of_eval fun i ↦ Measurable.ite
    (measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
      measurable_const)
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    ((measurable_pi_apply i).comp measurable_snd)

omit [MeasurableSpace B] in
private lemma ncard_coinMixVec_ne_le {N : ℕ} (b : Fin N → ℕ) (w y x : Fin N → B) :
    {i : Fin N | coinMixVec b w y i ≠ coinMixVec b w x i}.ncard ≤
      {i : Fin N | y i ≠ x i}.ncard := by
  refine Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite _)
  change coinMixVec b w y i ≠ coinMixVec b w x i at hi
  change y i ≠ x i
  intro hyx
  apply hi
  dsimp only [coinMixVec]
  split_ifs <;> simp [hyx]

private lemma map_corruptCoord_eq_halfLift {μ : Measure B} {β : ℝ} {f_α f : B → ℝ}
    (hf_α : f_α ∈ ambientDensityClass μ 0 β) (hf : f ∈ ambientDensityClass μ 0 β) :
    (Ber((1 : ℕ), 0, pHalf).prod ((densityMeasure μ f_α).prod (densityMeasure μ f))).map
        (fun t : ℕ × B × B ↦ if t.1 = 1 then t.2.1 else t.2.2) =
      densityMeasure μ (halfLiftMap f_α f) := by
  let P := densityMeasure μ f
  let Q := densityMeasure μ f_α
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_densityMeasure le_rfl hf
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_densityMeasure le_rfl hf_α
  let φ : ℕ × B × B → B := fun t ↦ if t.1 = 1 then t.2.1 else t.2.2
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply hφ hA, Measure.prod_apply (hφ hA)]
  have hinner : ∀ n : ℕ,
      (Q.prod P) (Prod.mk n ⁻¹' (φ ⁻¹' A)) = if n = 1 then Q A else P A := fun n ↦ by
    by_cases hn : n = 1
    · have hpre : Prod.mk n ⁻¹' (φ ⁻¹' A) = A ×ˢ Set.univ := by ext ⟨z, x⟩; simp [φ, hn]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hn).elim), hpre, Measure.prod_prod, measure_univ,
        mul_one]
    · have hpre : Prod.mk n ⁻¹' (φ ⁻¹' A) = Set.univ ×ˢ A := by ext ⟨z, x⟩; simp [φ, hn]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), hpre, Measure.prod_prod, measure_univ,
        one_mul]
  rw [lintegral_congr hinner, bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [↓reduceIte, zero_ne_one]
  rw [densityMeasure_def, withDensity_apply _ hA,
    show Q A = ∫⁻ x in A, ENNReal.ofReal (f_α x) ∂μ by
      change densityMeasure μ f_α A = _; rw [densityMeasure_def, withDensity_apply _ hA],
    show P A = ∫⁻ x in A, ENNReal.ofReal (f x) ∂μ by
      change densityMeasure μ f A = _; rw [densityMeasure_def, withDensity_apply _ hA]]
  change (unitInterval.toNNReal pHalf : ℝ≥0∞) * ∫⁻ x in A, ENNReal.ofReal (f_α x) ∂μ +
      (unitInterval.toNNReal (unitInterval.symm pHalf) : ℝ≥0∞) *
        ∫⁻ x in A, ENNReal.ofReal (f x) ∂μ = _
  rw [← lintegral_const_mul' (unitInterval.toNNReal pHalf : ℝ≥0∞) _ ENNReal.coe_ne_top,
    ← lintegral_const_mul' (unitInterval.toNNReal (unitInterval.symm pHalf) : ℝ≥0∞) _
      ENNReal.coe_ne_top,
    ← lintegral_add_left (hf_α.1.ennreal_ofReal.const_mul _)]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  have hp0 : 0 ≤ (pHalf : ℝ) := pHalf.2.1
  have h1p0 : 0 ≤ 1 - (pHalf : ℝ) := sub_nonneg.mpr pHalf.2.2
  have hsum : (1 - (pHalf : ℝ)) • f + (pHalf : ℝ) • f_α = halfLiftMap f_α f := by
    ext z; simp only [halfLiftMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pHalf]; ring
  rw [← hsum]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_add (mul_nonneg h1p0 (hf.2.1 x).1) (mul_nonneg hp0 (hf_α.2.1 x).1),
    ENNReal.ofReal_mul h1p0, ENNReal.ofReal_mul hp0,
    add_comm (ENNReal.ofReal (1 - (pHalf : ℝ)) * _)]
  congr 2
  · rw [ENNReal.ofReal_eq_coe_nnreal hp0]; congr 1
  · rw [ENNReal.ofReal_eq_coe_nnreal h1p0]; congr 1

private lemma map_coinMixVec_eq_iidHalfLift {μ : Measure B} {β : ℝ} {f_α f : B → ℝ}
    (hf_α : f_α ∈ ambientDensityClass μ 0 β) (hf : f ∈ ambientDensityClass μ 0 β) (N : ℕ) :
    ((coinFlipBaseMeasure μ f_α N).prod (iidDensityProduct μ f N)).map
        (fun t : ((Fin N → ℕ) × (Fin N → B)) × (Fin N → B) ↦ coinMixVec t.1.1 t.1.2 t.2) =
      iidDensityProduct μ (halfLiftMap f_α f) N := by
  let νB : Measure (Fin N → ℕ) := Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, pHalf)
  let νQ : Measure (Fin N → B) := iidDensityProduct μ f_α N
  let νP : Measure (Fin N → B) := iidDensityProduct μ f N
  have _ : IsProbabilityMeasure (densityMeasure μ f_α) :=
    isProbabilityMeasure_densityMeasure le_rfl hf_α
  have _ : IsProbabilityMeasure (densityMeasure μ f) :=
    isProbabilityMeasure_densityMeasure le_rfl hf
  have _ : IsProbabilityMeasure νQ := isProbabilityMeasure_iidDensityProduct le_rfl hf_α N
  have _ : IsProbabilityMeasure νP := isProbabilityMeasure_iidDensityProduct le_rfl hf N
  let ψ : (Fin N → ℕ) × (Fin N → B) × (Fin N → B) → (Fin N → B) :=
    fun t i ↦ if t.1 i = 1 then t.2.1 i else t.2.2 i
  have hψ : Measurable ψ := Measurable.of_eval fun i ↦
    Measurable.ite
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const)
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hassoc : ((νB.prod νQ).prod νP).map
      (fun t : ((Fin N → ℕ) × (Fin N → B)) × (Fin N → B) ↦ coinMixVec t.1.1 t.1.2 t.2) =
      (νB.prod (νQ.prod νP)).map ψ := by
    rw [show (fun t : ((Fin N → ℕ) × (Fin N → B)) × (Fin N → B) ↦ coinMixVec t.1.1 t.1.2 t.2) =
        ψ ∘ MeasurableEquiv.prodAssoc from rfl,
      ← Measure.map_map hψ MeasurableEquiv.prodAssoc.measurable,
      (measurePreserving_prodAssoc νB νQ νP).map_eq]
  change ((νB.prod νQ).prod νP).map _ = _
  rw [hassoc]
  let μ0 : Measure (ℕ × B × B) :=
    Ber((1 : ℕ), 0, pHalf).prod ((densityMeasure μ f_α).prod (densityMeasure μ f))
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow B B (Fin N)
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow ℕ (B × B) (Fin N)
  let e := e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e1)
  have hmp1 := measurePreserving_arrowProdEquivProdArrow B B (Fin N)
    (fun _ ↦ densityMeasure μ f_α) (fun _ ↦ densityMeasure μ f)
  have hmp2 := measurePreserving_arrowProdEquivProdArrow ℕ (B × B) (Fin N)
    (fun _ ↦ Ber((1 : ℕ), 0, pHalf)) (fun _ ↦ (densityMeasure μ f_α).prod (densityMeasure μ f))
  have hmpe : MeasurePreserving e (Measure.pi fun _ : Fin N ↦ μ0) (νB.prod (νQ.prod νP)) :=
    ((MeasurePreserving.id νB).prod hmp1).comp hmp2
  let φ : ℕ × B × B → B := fun t ↦ if t.1 = 1 then t.2.1 else t.2.2
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  rw [← hmpe.map_eq, Measure.map_map hψ e.measurable, show ψ ∘ e = fun w i ↦ φ (w i) from rfl,
    Measure.pi_map_pi fun _ ↦ hφ.aemeasurable, iidDensityProduct_def]
  exact congrArg Measure.pi (funext fun _ ↦ map_corruptCoord_eq_halfLift hf_α hf)

private noncomputable def halfRescale (μ : Measure B) (f_αL2 u : L2Member μ) : L2Member μ :=
  (2 : ℝ) • u - f_αL2

private lemma continuous_halfRescale (μ : Measure B) (f_αL2 : L2Member μ) :
    Continuous (halfRescale μ f_αL2) :=
  (continuous_const_smul (2 : ℝ)).sub continuous_const

private lemma measurable_halfRescale (μ : Measure B) (f_αL2 : L2Member μ) :
    Measurable (halfRescale μ f_αL2) :=
  (continuous_halfRescale μ f_αL2).measurable

private lemma dist_halfRescale_eq_two_mul (μ : Measure B) {f_α f : B → ℝ}
    (hf_αL2 : MemLp f_α 2 μ) (hfL2 : MemLp f 2 μ) (hgL2 : MemLp (halfLiftMap f_α f) 2 μ)
    (u : L2Member μ) :
    dist (halfRescale μ (toL2Member μ f_α hf_αL2) u) (toL2Member μ f hfL2) =
      2 * dist u (toL2Member μ (halfLiftMap f_α f) hgL2) := by
  rw [dist_l2Member_eq, dist_l2Member_eq]
  have hsub : (halfRescale μ (toL2Member μ f_α hf_αL2) u).toFun - (toL2Member μ f hfL2).toFun =
      (2 : ℝ) • (u.toFun - (toL2Member μ (halfLiftMap f_α f) hgL2).toFun) := by
    ext x
    simp only [halfRescale, l2Member_toFun_sub, l2Member_toFun_smul, toL2Member_toFun,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, halfLiftMap_apply]
    ring
  rw [hsub, l2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

end CouplingPrimitives

/-! ### 2. Coin-Flip Sieve Estimator Kernel and Tail Risk Bound -/

section CoinFlipSieve

variable {B : Type*} [MeasurableSpace B]

/-- Randomized Markov-kernel estimator obtained by coupling the corrupted sample `Y` with an
independent `Bernoulli(1/2)` mask and auxiliary clean sample `W ~ P_{f_α}^N`, evaluating the sieve
estimator `sieveEstimatorL2` on the half-lifted class `G`, and rescaling `u ↦ 2 u - f_α`. -/
noncomputable def coinFlipSieveKernel {μ : Measure B} [IsProbabilityMeasure μ] {αG β C : ℝ}
    (hαG : 0 ≤ αG) {G : Set (B → ℝ)} (hG : G ⊆ ambientDensityClass μ αG β)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ G ν₁ (2 * (C + 1)) J_max)
    (N : ℕ) (ε : ℝ) (f_α : B → ℝ) (hf_α : f_α ∈ ambientDensityClass μ 0 β) :
    Kernel (Fin N → B) (L2Member μ) :=
  let f_αL2 := toL2Member μ f_α (memLp_two_of_mem_ambientDensityClass le_rfl hf_α)
  let Φ : ((Fin N → ℕ) × (Fin N → B)) × (Fin N → B) → L2Member μ :=
    fun t ↦ halfRescale μ f_αL2 (sieveEstimatorL2 hαG hG T N ε (coinMixVec t.1.1 t.1.2 t.2))
  ((Kernel.const (Fin N → B) (coinFlipBaseMeasure μ f_α N)) ×ₖ Kernel.id).map Φ

theorem isMarkovKernel_coinFlipSieveKernel {μ : Measure B} [IsProbabilityMeasure μ] {αG β C : ℝ}
    (hαG : 0 ≤ αG) {G : Set (B → ℝ)} (hG : G ⊆ ambientDensityClass μ αG β)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ G ν₁ (2 * (C + 1)) J_max)
    (N : ℕ) (ε : ℝ) (f_α : B → ℝ) (hf_α : f_α ∈ ambientDensityClass μ 0 β) :
    IsMarkovKernel (coinFlipSieveKernel hαG hG T N ε f_α hf_α) := by
  unfold coinFlipSieveKernel
  have _ : IsProbabilityMeasure (coinFlipBaseMeasure μ f_α N) :=
    isProbabilityMeasure_coinFlipBaseMeasure hf_α N
  have hΦ : Measurable (fun t : ((Fin N → ℕ) × (Fin N → B)) × (Fin N → B) ↦
      halfRescale μ (toL2Member μ f_α (memLp_two_of_mem_ambientDensityClass le_rfl hf_α))
        (sieveEstimatorL2 hαG hG T N ε (coinMixVec t.1.1 t.1.2 t.2))) :=
    (measurable_halfRescale μ _).comp
      ((measurable_sieveEstimatorL2 hαG hG T N ε).comp (measurable_coinMixVec N))
  have _ :
      IsMarkovKernel ((Kernel.const (Fin N → B) (coinFlipBaseMeasure μ f_α N)) ×ₖ Kernel.id) :=
    Kernel.IsMarkovKernel.prod _ _
  exact Kernel.IsMarkovKernel.map _ hΦ

/-- Uniform worst-case diameter bound `4 * l2Diam μ G ^ 2` for `coinFlipSieveKernel` whenever
`halfLiftMap f_α f ∈ G`. -/
theorem corruptedKernelRisk_coinFlipSieveKernel_le_diam_sq {μ : Measure B} [IsProbabilityMeasure μ]
    {αG αF β C : ℝ} (hαG : 0 ≤ αG) (hαF : 0 ≤ αF) {G F : Set (B → ℝ)}
    (hG : G ⊆ ambientDensityClass μ αG β) (hF : F ⊆ ambientDensityClass μ αF β)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ G ν₁ (2 * (C + 1)) J_max)
    (N : ℕ) (ε : ℝ) {f_α : B → ℝ} (hf_α : f_α ∈ ambientDensityClass μ 0 β)
    {f : B → ℝ} (hf : f ∈ F) (hg : halfLiftMap f_α f ∈ G)
    (κ_c : Kernel (Fin N → B) (Fin N → B)) (hκc : IsRandCorrupt N ε κ_c) :
    corruptedKernelRisk μ hαF F hF N (coinFlipSieveKernel hαG hG T N ε f_α hf_α) κ_c ⟨f, hf⟩ ≤
      ENNReal.ofReal (4 * l2Diam μ G ^ 2) := by
  let hf_m := hF hf
  have hf0 : f ∈ ambientDensityClass μ 0 β :=
    ⟨hf_m.1, fun x ↦ ⟨hαF.trans (hf_m.2.1 x).1, (hf_m.2.1 x).2⟩, hf_m.2.2⟩
  have hf_αL2 := memLp_two_of_mem_ambientDensityClass le_rfl hf_α
  have hfL2 := memLp_two_of_mem_ambientDensityClass hαF hf_m
  have hgL2 := memLp_two_of_mem_ambientDensityClass hαG (hG hg)
  let fL2 := toL2Member μ f hfL2
  let f_αL2 := toL2Member μ f_α hf_αL2
  let Φ : ((Fin N → ℕ) × (Fin N → B)) × (Fin N → B) → L2Member μ :=
    fun t ↦ halfRescale μ f_αL2 (sieveEstimatorL2 hαG hG T N ε (coinMixVec t.1.1 t.1.2 t.2))
  have hΦ : Measurable Φ :=
    (measurable_halfRescale μ _).comp
      ((measurable_sieveEstimatorL2 hαG hG T N ε).comp (measurable_coinMixVec N))
  have hpt : ∀ t, l2SqLoss μ fL2 (Φ t) ≤ ENNReal.ofReal (4 * l2Diam μ G ^ 2) := fun t ↦ by
    rw [l2SqLoss_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdist : dist (Φ t) fL2 ≤ 2 * l2Diam μ G := by
      dsimp only [Φ, fL2, f_αL2]
      rw [dist_halfRescale_eq_two_mul μ hf_αL2 hfL2 hgL2, dist_l2Member_eq,
        sieveEstimatorL2_toFun, toL2Member_toFun, sieveEstimatorFun_def, sieveLevelDensity_def]
      exact mul_le_mul_of_nonneg_left
        (l2Norm_sub_le_l2Diam hG (T.levelNode_mem J_max T.depth_pos le_rfl _) hg) (by norm_num)
    calc dist (Φ t) fL2 ^ 2
        ≤ (2 * l2Diam μ G) ^ 2 := pow_le_pow_left₀ dist_nonneg hdist 2
      _ = 4 * l2Diam μ G ^ 2 := by ring
  have _ := isProbabilityMeasure_iidDensityProduct hαF hf_m N
  have _ := isProbabilityMeasure_coinFlipBaseMeasure hf_α N
  have _ := hκc.1
  let κ_base := (Kernel.const (Fin N → B) (coinFlipBaseMeasure μ f_α N)) ×ₖ Kernel.id
  have _ : IsMarkovKernel κ_base := Kernel.IsMarkovKernel.prod _ _
  have hmap_eq : (coinFlipSieveKernel hαG hG T N ε f_α hf_α ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f N =
      ((κ_base ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f N).map Φ := by
    have hkc : coinFlipSieveKernel hαG hG T N ε f_α hf_α = κ_base.map Φ := rfl
    rw [hkc, ← Kernel.map_comp, Measure.map_comp _ _ hΦ]
  have _ : IsProbabilityMeasure ((κ_base ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f N) :=
    isProbabilityMeasure_bind (Kernel.aemeasurable _) (ae_of_all _ fun _ ↦ inferInstance)
  rw [corruptedKernelRisk_def]
  change (∫⁻ y : L2Member μ, l2SqLoss μ fL2 y
      ∂((coinFlipSieveKernel hαG hG T N ε f_α hf_α ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f N)) ≤ _
  rw [hmap_eq, lintegral_map (measurable_l2SqLoss μ fL2) hΦ]
  exact (lintegral_mono hpt).trans_eq (by simp)

private lemma memLp_sieveLevelDensity' {μ : Measure B} [IsProbabilityMeasure μ]
    {G : Set (B → ℝ)} {α β C : ℝ} (hα : 0 ≤ α)
    (hG : G ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ} {J_max : ℕ}
    (T : PrunedSieveTree μ G ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (j : ℕ) (hj1 : 1 ≤ j) (hjJ : j ≤ J_max) (y : Fin N → B) :
    MemLp (sieveLevelDensity T N ε j hj1 hjJ y) 2 μ := by
  rw [sieveLevelDensity_def]
  exact memLp_two_of_mem_ambientDensityClass hα (hG (T.levelNode_mem j hj1 hjJ _))

private lemma memLp_sieveEstimatorFun' {μ : Measure B} [IsProbabilityMeasure μ]
    {G : Set (B → ℝ)} {α β C : ℝ} (hα : 0 ≤ α)
    (hG : G ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ} {J_max : ℕ}
    (T : PrunedSieveTree μ G ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ) (y : Fin N → B) :
    MemLp (sieveEstimatorFun T N ε y) 2 μ := by
  rw [sieveEstimatorFun_def]
  exact memLp_sieveLevelDensity' hα hG T N ε J_max T.depth_pos le_rfl y

private lemma sieveLevelDensity_path_dist_le' {μ : Measure B} [IsProbabilityMeasure μ]
    {G : Set (B → ℝ)} {α β C : ℝ} (hα : 0 ≤ α)
    (hG : G ⊆ ambientDensityClass μ α β) (hC : -1 < C) {ν₁ : B → ℝ} {J_max : ℕ}
    (T : PrunedSieveTree μ G ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ) (y : Fin N → B)
    {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (hmJ : m ≤ J_max) :
    l2Norm μ (sieveLevelDensity T N ε m (by omega) hmJ y -
        sieveLevelDensity T N ε j hj1 (hjm.trans hmJ) y) ≤
      l2Diam μ G * (8 * (C + 1) + 2) / ((2 * (C + 1)) * 2 ^ j) := by
  have hc0 : 0 < 2 * (C + 1) := by linarith
  have hstep : ∀ s (hs2 : 2 ≤ s) (hsJ : s ≤ J_max),
      ∃ k : Fin (T.offspringCard s (sieveTraverseIdx T N ε (s - 1) (by omega) (by omega) y)),
        sieveTraverseIdx T N ε s (by omega) hsJ y =
          T.offspringIdx s (sieveTraverseIdx T N ε (s - 1) (by omega) (by omega) y) k := by
    intro s hs2 hsJ
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    exact ⟨_, sieveTraverseIdx_succ T N ε (by omega : 1 ≤ m) hsJ y⟩
  have hpath := prunedTree_indexPath_dist_le hα hG hc0 T
    (fun s hs1 hsJ ↦ sieveTraverseIdx T N ε s hs1 hsJ y) hstep hj1 hjm hmJ
  simpa [sieveLevelDensity_def, show (4 : ℝ) * (2 * (C + 1)) + 2 = 8 * (C + 1) + 2 by ring]
    using hpath

private lemma sieve_tail_event_on_class {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {G : Set (B → ℝ)} (hG : G ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ G) (hstarG : StarConvex ℝ f₀ G)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ G ν₁ (2 * (C + 1)) J_max)
    {N : ℕ} (hN : 1 ≤ N) {g : B → ℝ} (hg : g ∈ G) {J_tilde J_bar : ℕ}
    (hJt1 : 1 ≤ J_tilde) (hJtJb : J_tilde ≤ J_bar) (hJbM : J_bar ≤ J_max)
    (hcond : sieveCondProp μ G α β C φ N (4 * (C + 1)) J_bar)
    (hdelta : corruptDeltaConst α β C φ * Real.sqrt ε ≤ sieveStepDelta μ G C J_tilde)
    (hd_pos : 0 < l2Diam μ G) (t : ℝ)
    (ht : sieveRateThreshold μ G α β C φ J_tilde ≤ t) :
    ∃ Et : Set (Fin N → B), MeasurableSet Et ∧
      (iidDensityProduct μ g N).real Et ≤
        (if 1 < J_bar then 2 * Real.exp (-(N : ℝ) * t ^ 2 / 2) else 0) ∧
      ∀ z y : Fin N → B, {i : Fin N | y i ≠ z i}.ncard ≤ Nat.floor (ε * N) →
        z ∉ Et →
        l2Norm μ (sieveEstimatorFun T N ε y - g) ≤
          ((10 * C + 12) / Real.sqrt (corruptRate α β C φ)) * t := by
  classical
  have hc_pos : 0 < 4 * (C + 1) := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hC1 : -1 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hC0 : 0 < C + 1 := by linarith
  have hrate := corruptRate_pos hα hαβ hC hφ32
  have hmem_g := memLp_two_of_mem_ambientDensityClass hα.le (hG hg)
  have hcond_Jt := sieveCondProp_mono_down hα hαβ hG hf₀ hstarG hC hφ32 hc_pos hd_pos
    hJt1 hJtJb hcond
  let c : ℝ := 2 * (C + 1)
  let η : ℝ := (1 + 3 * c) / (2 * Real.sqrt (corruptRate α β C φ))
  let ω : ℝ := (10 * C + 12) / Real.sqrt (corruptRate α β C φ)
  have hsqrt_pos : 0 < Real.sqrt (corruptRate α β C φ) := Real.sqrt_pos.mpr hrate
  have hη_pos : 0 < η := by dsimp [η, c]; positivity
  have hω_pos : 0 < ω := div_pos (by linarith) hsqrt_pos
  have hω_eq : (2 + (4 * c + 2) / (3 * c + 1)) * η = ω := by
    have hc1_ne : (3 * c + 1 : ℝ) ≠ 0 := by dsimp [c]; linarith
    have h1 : (2 + (4 * c + 2) / (3 * c + 1)) * (1 + 3 * c) = 2 * (10 * C + 12) := by
      have heq1 : 1 + 3 * c = 3 * c + 1 := by ring
      rw [heq1, add_mul, div_mul_cancel₀ _ hc1_ne]
      dsimp [c]; ring
    dsimp [η, ω]
    rw [← mul_div_assoc, h1]
    ring
  have hpath_Jb : ∀ y : Fin N → B,
      l2Norm μ (sieveEstimatorFun T N ε y - sieveLevelDensity T N ε J_bar (by omega) hJbM y) ≤
        ((4 * c + 2) / (3 * c + 1)) * η * sieveRateThreshold μ G α β C φ J_bar := by
    intro y
    have h1 := sieveLevelDensity_path_dist_le' hα.le hG hC1 T N ε y
      (by omega : 1 ≤ J_bar) hJbM le_rfl
    have hle2 : l2Diam μ G * (8 * (C + 1) + 2) / ((2 * (C + 1)) * 2 ^ J_bar) ≤
        l2Diam μ G * (8 * (C + 1) + 2) / ((2 * (C + 1)) * 2 ^ (J_bar - 1)) := by
      refine div_le_div_of_nonneg_left
        (mul_nonneg (l2Diam_nonneg μ G) (by linarith)) (by positivity)
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le J_bar 1))
          (by positivity))
    refine (h1.trans hle2).trans_eq ?_
    have hc_ne : c ≠ 0 := by dsimp [c]; linarith
    have hc1_ne : 3 * c + 1 ≠ 0 := by dsimp [c]; linarith
    have hrate_ne : Real.sqrt (corruptRate α β C φ) ≠ 0 := hsqrt_pos.ne'
    dsimp [η, c]
    rw [sieveRateThreshold_def]
    field_simp [hc_ne, hc1_ne, hrate_ne]
    ring
  have htail_level : ∀ j : ℕ, 1 ≤ j → j ≤ J_tilde →
      ∃ Ej : Set (Fin N → B), MeasurableSet Ej ∧
        (iidDensityProduct μ g N).real Ej ≤
          (if 1 < J_bar then
            2 * Real.exp (-(N : ℝ) * sieveRateThreshold μ G α β C φ j ^ 2 / 2)
          else 0) ∧
        ∀ x y : Fin N → B, {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) →
          x ∉ Ej →
          l2Norm μ (sieveLevelDensity T N ε J_bar (by omega) hJbM y - g) ≤
            η * sieveRateThreshold μ G α β C φ j := by
    intro j hj1 hjJt
    obtain ⟨Ej, hEj_meas, hEj_prob, hEj_imp⟩ :=
      sieve_level_concentration_clean_event hα hαβ hC hφ1 hφ32 hε0 hε1 hG hf₀ hstarG T hN hg
        hJt1 (hJtJb.trans hJbM) hcond_Jt hdelta hj1 hjJt
    refine ⟨Ej, hEj_meas, ?_, fun x y hcorr hxE ↦ ?_⟩
    · refine hEj_prob.trans ?_
      split_ifs with h1j h1Jb
      · exact le_rfl
      · omega
      · exact mul_nonneg (by norm_num) (Real.exp_pos _).le
      · exact le_rfl
    · have hy_j := hEj_imp x y hcorr hxE
      have hy_Jb := sieveLevelDensity_path_dist_le' hα.le hG hC1 T N ε y
        hj1 (hjJt.trans hJtJb) hJbM
      have htri := l2Norm_add_le
        ((memLp_sieveLevelDensity' hα.le hG T N ε J_bar (by omega) hJbM y).sub
          (memLp_sieveLevelDensity' hα.le hG T N ε j hj1 ((hjJt.trans hJtJb).trans hJbM) y))
        ((memLp_sieveLevelDensity' hα.le hG T N ε j hj1 ((hjJt.trans hJtJb).trans hJbM) y).sub
          hmem_g)
      rw [show (sieveLevelDensity T N ε J_bar (by omega) hJbM y -
            sieveLevelDensity T N ε j hj1 _ y) +
          (sieveLevelDensity T N ε j hj1 _ y - g) =
          sieveLevelDensity T N ε J_bar (by omega) hJbM y - g by ext z; simp] at htri
      have hsum_eq : l2Diam μ G * (8 * (C + 1) + 2) / ((2 * (C + 1)) * 2 ^ j) +
          l2Diam μ G / 2 ^ (j - 1) = η * sieveRateThreshold μ G α β C φ j := by
        have hexp2 : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
        dsimp [η, c]
        rw [sieveRateThreshold_def, hexp2]
        field_simp [hC0.ne', hsqrt_pos.ne']
        ring
      linarith
  have ht_pos : 0 < t :=
    lt_of_lt_of_le (sieveRateThreshold_pos μ G hα hαβ hC hφ32 hd_pos J_tilde) ht
  by_cases ht_ge_tau1 : sieveRateThreshold μ G α β C φ 1 ≤ t
  · refine ⟨∅, MeasurableSet.empty,
      by simp only [measureReal_empty, neg_mul]; split_ifs <;> positivity, fun x y _ _ ↦ ?_⟩
    have htri := l2Norm_add_le
      ((memLp_sieveEstimatorFun' hα.le hG T N ε y).sub
        (memLp_sieveLevelDensity' hα.le hG T N ε J_bar (by omega) hJbM y))
      ((memLp_sieveLevelDensity' hα.le hG T N ε J_bar (by omega) hJbM y).sub hmem_g)
    rw [show (sieveEstimatorFun T N ε y - sieveLevelDensity T N ε J_bar (by omega) hJbM y) +
        (sieveLevelDensity T N ε J_bar (by omega) hJbM y - g) =
        sieveEstimatorFun T N ε y - g by ext z; simp] at htri
    have hJb_le : l2Norm μ (sieveLevelDensity T N ε J_bar (by omega) hJbM y - g) ≤
        l2Diam μ G := by
      rw [sieveLevelDensity_def]
      exact l2Norm_sub_le_l2Diam hG (T.levelNode_mem J_bar (by omega) hJbM _) hg
    have hη1 : l2Diam μ G ≤ η * sieveRateThreshold μ G α β C φ 1 := by
      dsimp [η, c]
      rw [sieveRateThreshold_def, Nat.sub_self, pow_zero, one_mul]
      have h1 : l2Diam μ G * (2 * (C + 1)) ≤ l2Diam μ G * (1 + 6 * (C + 1)) := by
        nlinarith [l2Diam_nonneg μ G]
      have h2 : (l2Diam μ G * (2 * (C + 1))) / (2 * (C + 1)) ≤
          (l2Diam μ G * (1 + 6 * (C + 1))) / (2 * (C + 1)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have hL : (l2Diam μ G * (2 * (C + 1))) / (2 * (C + 1)) = l2Diam μ G := by
        field_simp [hC0.ne']
      have hR : (l2Diam μ G * (1 + 6 * (C + 1))) / (2 * (C + 1)) =
          (1 + 3 * (2 * (C + 1))) / (2 * Real.sqrt (corruptRate α β C φ)) *
            (Real.sqrt (corruptRate α β C φ) * l2Diam μ G / (C + 1)) := by
        field_simp [hC0.ne', hsqrt_pos.ne']; ring
      linarith
    have hpath1 : l2Norm μ (sieveEstimatorFun T N ε y -
        sieveLevelDensity T N ε J_bar (by omega) hJbM y) ≤
        ((4 * c + 2) / (3 * c + 1)) * η * sieveRateThreshold μ G α β C φ 1 :=
      (hpath_Jb y).trans (mul_le_mul_of_nonneg_left
        (sieveRateThreshold_anti hC1 le_rfl (by omega)) (by positivity))
    have hsum : l2Norm μ (sieveEstimatorFun T N ε y - g) ≤
        (1 + (4 * c + 2) / (3 * c + 1)) * η * sieveRateThreshold μ G α β C φ 1 := by
      linarith [htri, hJb_le, hη1, hpath1]
    have hle_2 : 1 + (4 * c + 2) / (3 * c + 1) ≤ 2 + (4 * c + 2) / (3 * c + 1) := by linarith
    calc l2Norm μ (sieveEstimatorFun T N ε y - g)
        ≤ (1 + (4 * c + 2) / (3 * c + 1)) * η * sieveRateThreshold μ G α β C φ 1 := hsum
      _ ≤ (2 + (4 * c + 2) / (3 * c + 1)) * η * sieveRateThreshold μ G α β C φ 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_2 hη_pos.le)
            (sieveRateThreshold_nonneg μ G hC1 1)
      _ = ω * sieveRateThreshold μ G α β C φ 1 := by rw [hω_eq]
      _ ≤ ω * t := mul_le_mul_of_nonneg_left ht_ge_tau1 hω_pos.le
  · push Not at ht_ge_tau1
    have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ J_tilde ∧
        sieveRateThreshold μ G α β C φ j ≤ t ∧
        (j = 1 ∨ t < sieveRateThreshold μ G α β C φ (j - 1)) := by
      let A := (Finset.Icc 1 J_tilde).filter fun j ↦ sieveRateThreshold μ G α β C φ j ≤ t
      have hAne : A.Nonempty :=
        ⟨J_tilde, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hJt1, le_rfl⟩, ht⟩⟩
      let j₀ := A.min' hAne
      have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem A hAne)
      have hj₀_Icc := Finset.mem_Icc.mp hj₀_mem.1
      refine ⟨j₀, hj₀_Icc.1, hj₀_Icc.2, hj₀_mem.2, ?_⟩
      rcases eq_or_lt_of_le hj₀_Icc.1 with h1 | h2
      · exact Or.inl h1.symm
      · right
        by_contra! hle
        have hpred : j₀ - 1 ∈ A := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
        have := Finset.min'_le A (j₀ - 1) hpred
        omega
    obtain ⟨j, hj1, hjJt, hj_le_t, hj_prev⟩ := hex
    rcases hj_prev with rfl | hj_gt
    · exfalso; exact ht_ge_tau1.not_ge hj_le_t
    · have hj2 : 2 ≤ j := by
        by_contra! hle
        obtain rfl : j = 1 := by omega
        exact ht_ge_tau1.not_ge hj_le_t
      obtain ⟨Ej, hEj_meas, hEj_prob, hEj_imp⟩ := htail_level (j - 1) (by omega) (by omega)
      have hτ_double : sieveRateThreshold μ G α β C φ (j - 1) =
          2 * sieveRateThreshold μ G α β C φ j := by
        have := sieveRateThreshold_succ (μ := μ) (F := G) (α := α) (β := β) (C := C) (φ := φ)
          (j := j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this
      have hτ_le_2t : sieveRateThreshold μ G α β C φ (j - 1) ≤ 2 * t := by
        rw [hτ_double]; linarith
      have ht_le_prev : t ≤ sieveRateThreshold μ G α β C φ (j - 1) := hj_gt.le
      refine ⟨Ej, hEj_meas, hEj_prob.trans ?_, fun x y hcorr hxE ↦ ?_⟩
      · split_ifs with h1Jb
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hsq : t ^ 2 ≤ sieveRateThreshold μ G α β C φ (j - 1) ^ 2 :=
            pow_le_pow_left₀ ht_pos.le ht_le_prev 2
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        · exact le_rfl
      · have hJb_f := hEj_imp x y hcorr hxE
        have htri := l2Norm_add_le
          ((memLp_sieveEstimatorFun' hα.le hG T N ε y).sub
            (memLp_sieveLevelDensity' hα.le hG T N ε J_bar (by omega) hJbM y))
          ((memLp_sieveLevelDensity' hα.le hG T N ε J_bar (by omega) hJbM y).sub hmem_g)
        rw [show (sieveEstimatorFun T N ε y - sieveLevelDensity T N ε J_bar (by omega) hJbM y) +
            (sieveLevelDensity T N ε J_bar (by omega) hJbM y - g) =
            sieveEstimatorFun T N ε y - g by ext z; simp] at htri
        have hpath_t : l2Norm μ (sieveEstimatorFun T N ε y -
            sieveLevelDensity T N ε J_bar (by omega) hJbM y) ≤
            ((4 * c + 2) / (3 * c + 1)) * η * t :=
          (hpath_Jb y).trans (mul_le_mul_of_nonneg_left
            ((sieveRateThreshold_anti hC1 hJt1 hJtJb).trans ht) (by positivity))
        have hJb_t :
            l2Norm μ (sieveLevelDensity T N ε J_bar (by omega) hJbM y - g) ≤ 2 * η * t := by
          calc l2Norm μ (sieveLevelDensity T N ε J_bar (by omega) hJbM y - g)
              ≤ η * sieveRateThreshold μ G α β C φ (j - 1) := hJb_f
            _ ≤ η * (2 * t) := mul_le_mul_of_nonneg_left hτ_le_2t hη_pos.le
            _ = 2 * η * t := by ring
        calc l2Norm μ (sieveEstimatorFun T N ε y - g)
            ≤ ((4 * c + 2) / (3 * c + 1)) * η * t + 2 * η * t := by linarith
          _ = (2 + (4 * c + 2) / (3 * c + 1)) * η * t := by ring
          _ = ω * t := by rw [hω_eq]

private lemma lintegral_dist_sq_le_of_tail {μ : Measure B}
    {Pout : Measure (L2Member μ)} [IsProbabilityMeasure Pout] (fL2 : L2Member μ)
    {ω t0 : ℝ} (hω : 0 < ω) (ht0 : 0 < t0) {N : ℕ} (hN : 1 ≤ N) {J_bar : ℕ}
    (htail : ∀ u : ℝ, 0 < u →
      Pout.real {z : L2Member μ | u < dist z fL2} ≤
        (if ω * t0 < u then
          (if 1 < J_bar then 2 * Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2) else 0)
        else 1)) :
    (∫⁻ z : L2Member μ, l2SqLoss μ fL2 z ∂Pout) ≤
      ENNReal.ofReal (ω ^ 2 * t0 ^ 2 +
        (if 1 < J_bar then 4 * ω ^ 2 * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * t0 ^ 2 / 2)
        else 0)) := by
  have hlayer_u : ∀ z : L2Member μ,
      ENNReal.ofReal (dist z fL2 ^ 2) =
        ENNReal.ofReal (∫ u in 0..dist z fL2, 2 * u) := fun z ↦ by
    congr 1
    rw [intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
    ring
  have hZ_norm_nn : 0 ≤ᵐ[Pout] fun z : L2Member μ ↦ dist z fL2 :=
    ae_of_all _ fun _ ↦ dist_nonneg
  have hZ_norm_meas : AEMeasurable (fun z : L2Member μ ↦ dist z fL2) Pout :=
    (continuous_id.dist continuous_const).measurable.aemeasurable
  have hlayer2 : (∫⁻ z : L2Member μ, ENNReal.ofReal (dist z fL2 ^ 2) ∂Pout) =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u) := by
    simp_rw [hlayer_u]
    refine lintegral_comp_eq_lintegral_meas_lt_mul Pout hZ_norm_nn hZ_norm_meas
      (fun t _ ↦ (continuous_const.mul continuous_id).intervalIntegrable 0 t) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg zero_le_two hu.le
  have hlayer_cut : (∫⁻ u in Set.Ioi (0 : ℝ),
        Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u)) =
      (∫⁻ u in Set.Ioc (0 : ℝ) (ω * t0),
          Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u)) +
        ∫⁻ u in Set.Ioi (ω * t0),
          Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (ω * t0)) (Set.Ioi (ω * t0)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (ω * t0) ∪ Set.Ioi (ω * t0) := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hu ↦ (le_or_gt u (ω * t0)).imp (fun h ↦ ⟨hu, h⟩) id,
        fun h ↦ h.elim And.left ((mul_pos hω ht0).trans)⟩
    rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  have hpart1 : (∫⁻ u in Set.Ioc (0 : ℝ) (ω * t0),
        Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u)) ≤
      ENNReal.ofReal (ω ^ 2 * t0 ^ 2) := by
    have hint_2u : IntegrableOn (fun u : ℝ ↦ 2 * u) (Set.Ioc 0 (ω * t0)) :=
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have h2u_nn : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) (ω * t0)), 0 ≤ 2 * u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg zero_le_two hu.1.le
    calc (∫⁻ u in Set.Ioc (0 : ℝ) (ω * t0),
          Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u))
        ≤ ∫⁻ u in Set.Ioc (0 : ℝ) (ω * t0), 1 * ENNReal.ofReal (2 * u) :=
          lintegral_mono fun _ ↦ mul_le_mul_of_nonneg_right prob_le_one bot_le
      _ = ∫⁻ u in Set.Ioc (0 : ℝ) (ω * t0), ENNReal.ofReal (2 * u) := by simp
      _ = ENNReal.ofReal (∫ u in Set.Ioc (0 : ℝ) (ω * t0), 2 * u) :=
          (ofReal_integral_eq_lintegral_ofReal hint_2u h2u_nn).symm
      _ = ENNReal.ofReal (ω ^ 2 * t0 ^ 2) := by
          rw [← intervalIntegral.integral_of_le (mul_pos hω ht0).le,
            intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
          congr 1; ring
  have hpart2 : (∫⁻ u in Set.Ioi (ω * t0),
        Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u)) ≤
      ENNReal.ofReal (if 1 < J_bar then
        4 * ω ^ 2 * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * t0 ^ 2 / 2) else 0) := by
    by_cases h1Jb : 1 < J_bar
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1Jb h]
      let F_u : ℝ → ℝ := fun u ↦
        -(4 * ω ^ 2 / (N : ℝ)) * Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2)
      let F_u' : ℝ → ℝ := fun u ↦ 4 * u * Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2)
      have hNpos : (0 : ℝ) < N := by positivity
      have hderiv_u : ∀ u ∈ Set.Ici (ω * t0), HasDerivAt F_u (F_u' u) u := fun u _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ t / ω) (1 / ω) u := (hasDerivAt_id' u).div_const ω
        have hsq : HasDerivAt (fun t : ℝ ↦ (t / ω) ^ 2) (2 * (u / ω) * (1 / ω)) u := by
          simpa [Function.comp_def] using (hasDerivAt_pow 2 (u / ω)).comp u hlin
        have harg : HasDerivAt (fun t : ℝ ↦ -(N : ℝ) * (t / ω) ^ 2 / 2)
            (-(N : ℝ) * u / ω ^ 2) u := by
          refine ((hsq.const_mul (-(N : ℝ))).div_const 2).congr_deriv ?_
          field_simp [hω.ne']
        refine (harg.exp.const_mul (-(4 * ω ^ 2 / (N : ℝ)))).congr_deriv ?_
        dsimp only [F_u']; field_simp [hNpos.ne', hω.ne']
      have htend_u : Tendsto F_u atTop (𝓝 0) := by
        have hdiv_top : Tendsto (fun u : ℝ ↦ u / ω) atTop atTop :=
          tendsto_id.atTop_div_const hω
        have hpoly : Tendsto (fun u : ℝ ↦ (N : ℝ) * (u / ω) ^ 2 / 2) atTop atTop :=
          (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hdiv_top).const_mul_atTop
            hNpos).atTop_div_const (by norm_num)
        have hneg : Tendsto (fun u : ℝ ↦ -((N : ℝ) * (u / ω) ^ 2 / 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hpoly
        have he := Real.tendsto_exp_atBot.comp hneg
        have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2)) atTop (𝓝 0) := by
          refine he.congr fun u ↦ ?_
          dsimp only [Function.comp_def]
          ring_nf
        simpa [F_u] using hexp.const_mul (-(4 * ω ^ 2 / (N : ℝ)))
      have hnonneg_u : ∀ u ∈ Set.Ioi (ω * t0), 0 ≤ F_u' u := fun u hu ↦ by
        have hu_pos : 0 < u := (mul_pos hω ht0).trans hu
        dsimp only [F_u']; positivity
      have hF_u'_int : IntegrableOn F_u' (Set.Ioi (ω * t0)) :=
        integrableOn_Ioi_deriv_of_nonneg' hderiv_u hnonneg_u htend_u
      have hF_u'_val : ∫ u in Set.Ioi (ω * t0), F_u' u =
          4 * ω ^ 2 * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * t0 ^ 2 / 2) := by
        have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv_u hnonneg_u htend_u
        rw [hval]
        dsimp only [F_u]
        rw [mul_div_cancel_left₀ _ hω.ne']
        ring
      have hmono_lint : (∫⁻ u in Set.Ioi (ω * t0),
            Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u)) ≤
          ∫⁻ u in Set.Ioi (ω * t0), ENNReal.ofReal (F_u' u) := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun u hu ↦ ?_)
        have hu_pos : 0 < u := (mul_pos hω ht0).trans hu
        have hu_gt : ω * t0 < u := hu
        have hprob := htail u hu_pos
        simp only [hu_gt, h1Jb, ↓reduceIte] at hprob
        calc Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u)
            ≤ ENNReal.ofReal (2 * Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2)) *
                ENNReal.ofReal (2 * u) := by
              refine mul_le_mul_of_nonneg_right ?_ bot_le
              rw [← ofReal_measureReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal hprob
          _ = ENNReal.ofReal (F_u' u) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp only [F_u']; ring
      have hF_u'_ae : ∀ᵐ u ∂volume.restrict (Set.Ioi (ω * t0)), 0 ≤ F_u' u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact hnonneg_u u hu
      refine hmono_lint.trans_eq ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hF_u'_int hF_u'_ae, hF_u'_val]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1Jb, ENNReal.ofReal_zero]
      have hzero : ∀ u ∈ Set.Ioi (ω * t0),
          Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u) = 0 := fun u hu ↦ by
        have hu_pos : 0 < u := (mul_pos hω ht0).trans hu
        have hu_gt : ω * t0 < u := hu
        have hprob := htail u hu_pos
        simp only [hu_gt, h1Jb, ↓reduceIte] at hprob
        have hzero_real : Pout.real {z : L2Member μ | u < dist z fL2} = 0 :=
          le_antisymm hprob measureReal_nonneg
        have hzero_m : Pout {z : L2Member μ | u < dist z fL2} = 0 := by
          rw [← ofReal_measureReal (measure_ne_top _ _), hzero_real, ENNReal.ofReal_zero]
        change Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u) = 0
        rw [hzero_m, zero_mul]
      have hzero_int : (∫⁻ u in Set.Ioi (ω * t0),
            Pout {z : L2Member μ | u < dist z fL2} * ENNReal.ofReal (2 * u)) = 0 :=
        (setLIntegral_congr_fun measurableSet_Ioi hzero).trans (by simp)
      rw [hzero_int]
  change (∫⁻ z : L2Member μ, ENNReal.ofReal (dist z fL2 ^ 2) ∂Pout) ≤ _
  rw [hlayer2, hlayer_cut]
  have hnn1 : 0 ≤ ω ^ 2 * t0 ^ 2 := by positivity
  have hnn2 : 0 ≤ (if 1 < J_bar then
      4 * ω ^ 2 * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * t0 ^ 2 / 2) else 0) := by
    split_ifs <;> positivity
  exact (add_le_add hpart1 hpart2).trans_eq (ENNReal.ofReal_add hnn1 hnn2).symm

/-- **Coupled tail risk bound on half-lifted star-shaped classes**: for any
`G ⊆ ambientDensityClass μ αG β` (`0 < αG < β`), `f ∈ F` with `halfLiftMap f_α f ∈ G`, and any
randomized `ε`-corruption `κ_c`, `coinFlipSieveKernel` achieves the `sieve_expected_sq_error_bound`
risk bound on `G` scaled by `4`. -/
theorem halfEstKernel_sieve_risk_bound {μ : Measure B} [IsProbabilityMeasure μ]
    {αG αF β C φ ε : ℝ} (hαG : 0 < αG) (hαβG : αG < β) (hαF : 0 ≤ αF)
    (hC : 1 + Real.sqrt (1 / (αG * klLowerConst αG β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {G F : Set (B → ℝ)}
    (hG : G ⊆ ambientDensityClass μ αG β) (hF : F ⊆ ambientDensityClass μ αF β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ G) (hstarG : StarConvex ℝ f₀ G)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ G ν₁ (2 * (C + 1)) J_max)
    {N : ℕ} (hN : 1 ≤ N) {f_α : B → ℝ} (hf_α : f_α ∈ ambientDensityClass μ 0 β)
    {f : B → ℝ} (hf : f ∈ F) (hg : halfLiftMap f_α f ∈ G) {J_tilde J_bar : ℕ}
    (hJt1 : 1 ≤ J_tilde) (hJtJb : J_tilde ≤ J_bar) (hJbM : J_bar ≤ J_max)
    (hcond : sieveCondProp μ G αG β C φ N (4 * (C + 1)) J_bar)
    (hdelta : corruptDeltaConst αG β C φ * Real.sqrt ε ≤ sieveStepDelta μ G C J_tilde)
    (κ_c : Kernel (Fin N → B) (Fin N → B)) (hκc : IsRandCorrupt N ε κ_c) :
    corruptedKernelRisk μ hαF F hF N (coinFlipSieveKernel hαG.le hG T N ε f_α hf_α) κ_c
        ⟨f, hf⟩ ≤
      ENNReal.ofReal (4 *
        (((10 * C + 12) ^ 2 / corruptRate αG β C φ) *
            sieveRateThreshold μ G αG β C φ J_tilde ^ 2 +
          (if 1 < J_bar then
            (4 * (10 * C + 12) ^ 2 / corruptRate αG β C φ) * (1 / (N : ℝ)) *
              Real.exp (-(N : ℝ) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 / 2)
          else 0))) := by
  have hrate := corruptRate_pos hαG hαβG hC hφ32
  rcases eq_or_lt_of_le (l2Diam_nonneg μ G) with hd0 | hd_pos
  · refine (corruptedKernelRisk_coinFlipSieveKernel_le_diam_sq hαG.le hαF hG hF T N ε hf_α hf hg
      κ_c hκc).trans ?_
    rw [← hd0, zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · let hf_m := hF hf
    have hf0 : f ∈ ambientDensityClass μ 0 β :=
      ⟨hf_m.1, fun x ↦ ⟨hαF.trans (hf_m.2.1 x).1, (hf_m.2.1 x).2⟩, hf_m.2.2⟩
    have hf_αL2 := memLp_two_of_mem_ambientDensityClass le_rfl hf_α
    have hfL2 := memLp_two_of_mem_ambientDensityClass hαF hf_m
    have hgL2 := memLp_two_of_mem_ambientDensityClass hαG.le (hG hg)
    let fL2 := toL2Member μ f hfL2
    let f_αL2 := toL2Member μ f_α hf_αL2
    let g := halfLiftMap f_α f
    let gL2 := toL2Member μ g hgL2
    let κ_est := coinFlipSieveKernel hαG.le hG T N ε f_α hf_α
    let νBase := coinFlipBaseMeasure μ f_α N
    let Pf := iidDensityProduct μ f N
    let Pg := iidDensityProduct μ g N
    let Φ : ((Fin N → ℕ) × (Fin N → B)) × (Fin N → B) → L2Member μ :=
      fun t ↦ halfRescale μ f_αL2 (sieveEstimatorL2 hαG.le hG T N ε (coinMixVec t.1.1 t.1.2 t.2))
    have hΦ : Measurable Φ :=
      (measurable_halfRescale μ _).comp
        ((measurable_sieveEstimatorL2 hαG.le hG T N ε).comp (measurable_coinMixVec N))
    have _ : IsProbabilityMeasure νBase := isProbabilityMeasure_coinFlipBaseMeasure hf_α N
    have _ : IsProbabilityMeasure Pf := isProbabilityMeasure_iidDensityProduct hαF hf_m N
    have _ : IsProbabilityMeasure Pg := isProbabilityMeasure_iidDensityProduct hαG.le (hG hg) N
    have _ := hκc.1
    have _ : IsMarkovKernel κ_est := isMarkovKernel_coinFlipSieveKernel hαG.le hG T N ε f_α hf_α
    have _ : IsMarkovKernel (κ_est ∘ₖ κ_c) := inferInstance
    let Pout := (κ_est ∘ₖ κ_c) ∘ₘ Pf
    have _ : IsProbabilityMeasure Pout :=
      isProbabilityMeasure_bind (Kernel.aemeasurable _) (ae_of_all _ fun _ ↦ inferInstance)
    let ω_G : ℝ := (10 * C + 12) / Real.sqrt (corruptRate αG β C φ)
    let ω : ℝ := 2 * ω_G
    have hsqrt_pos : 0 < Real.sqrt (corruptRate αG β C φ) := Real.sqrt_pos.mpr hrate
    have hC_pos : 0 < 10 * C + 12 := by linarith [Real.sqrt_nonneg (1 / (αG * klLowerConst αG β))]
    have hωG_pos : 0 < ω_G := div_pos hC_pos hsqrt_pos
    have hω_pos : 0 < ω := mul_pos zero_lt_two hωG_pos
    have hω_sq : ω ^ 2 = 4 * ((10 * C + 12) ^ 2 / corruptRate αG β C φ) := by
      dsimp [ω, ω_G]; rw [mul_pow, div_pow, Real.sq_sqrt hrate.le]; ring
    let t0 : ℝ := sieveRateThreshold μ G αG β C φ J_tilde
    have ht0_pos : 0 < t0 := sieveRateThreshold_pos μ G hαG hαβG hC hφ32 hd_pos J_tilde
    have hrisk_prob : ∀ u : ℝ, 0 < u →
        Pout.real {z : L2Member μ | u < dist z fL2} ≤
          (if ω * t0 < u then
            (if 1 < J_bar then 2 * Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2) else 0)
          else 1) := fun u hu ↦ by
      by_cases hu_big : ω * t0 < u
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_big h]
        have hu_div : t0 ≤ u / ω := (le_div_iff₀ hω_pos).mpr (by linarith)
        obtain ⟨Eu, hEu_meas, hEu_prob, hEu_imp⟩ :=
          sieve_tail_event_on_class hαG hαβG hC hφ1 hφ32 hε0 hε1 hG hf₀ hstarG T hN hg
            hJt1 hJtJb hJbM hcond hdelta hd_pos (u / ω) hu_div
        let S : Set (L2Member μ) := {z : L2Member μ | u < dist z fL2}
        have hS_meas : MeasurableSet S :=
          measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
        have hΦS_meas : MeasurableSet (Φ ⁻¹' S) := hΦ hS_meas
        let ψ : ((Fin N → ℕ) × (Fin N → B)) → (Fin N → B) → ℝ≥0∞ :=
          fun bw y ↦ (Φ ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (bw, y)
        have hψ_meas : Measurable (Function.uncurry ψ) := by
          change Measurable ((Φ ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)))
          exact measurable_const.indicator hΦS_meas
        have hPout_S : Pout S ≤ Pg Eu := by
          rw [show Pout S = ∫⁻ x, (κ_est ∘ₖ κ_c) x S ∂Pf from
            Measure.bind_apply hS_meas (Kernel.aemeasurable _)]
          have hcomp_eq : ∀ x : Fin N → B,
              (κ_est ∘ₖ κ_c) x S = ∫⁻ bw, (∫⁻ y, ψ bw y ∂(κ_c x)) ∂νBase := fun x ↦ by
            rw [Kernel.comp_apply' _ _ _ hS_meas]
            have hker_eq : ∀ y : Fin N → B, κ_est y S = ∫⁻ bw, ψ bw y ∂νBase := fun y ↦ by
              change (((Kernel.const (Fin N → B) νBase ×ₖ Kernel.id).map Φ) y) S = _
              rw [Kernel.map_apply' _ hΦ y hS_meas, Kernel.prod_apply, Kernel.const_apply,
                Kernel.id_apply, Measure.prod_apply hΦS_meas]
              refine lintegral_congr fun bw ↦ ?_
              rw [Measure.dirac_apply' y (hΦS_meas.preimage measurable_prodMk_left)]
              rfl
            simp_rw [hker_eq]
            exact lintegral_lintegral_swap (hψ_meas.comp measurable_swap).aemeasurable
          simp_rw [hcomp_eq]
          have hinner_le : ∀ x : Fin N → B, ∀ bw : (Fin N → ℕ) × (Fin N → B),
              (∫⁻ y, ψ bw y ∂(κ_c x)) ≤
                Eu.indicator (fun _ ↦ (1 : ℝ≥0∞)) (coinMixVec bw.1 bw.2 x) := fun x bw ↦ by
            by_cases hmem : coinMixVec bw.1 bw.2 x ∈ Eu
            · rw [Set.indicator_of_mem hmem]
              have hle1 : ∀ y, ψ bw y ≤ 1 := fun y ↦ by
                dsimp only [ψ]
                by_cases hy : (bw, y) ∈ Φ ⁻¹' S <;> simp [hy]
              exact (lintegral_mono hle1).trans_eq (by simp)
            · rw [Set.indicator_of_notMem hmem]
              have hcompl_zero := hκc.2 x
              have hae : ∀ᵐ y ∂(κ_c x), {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) := by
                rw [ae_iff]; simpa [not_le] using hcompl_zero
              refine le_of_eq (lintegral_eq_zero_iff'
                ((hψ_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable) |>.mpr ?_)
              filter_upwards [hae] with y hy_corr
              have hmix_corr :
                  {i : Fin N | coinMixVec bw.1 bw.2 y i ≠ coinMixVec bw.1 bw.2 x i}.ncard ≤
                    Nat.floor (ε * N) :=
                (ncard_coinMixVec_ne_le bw.1 bw.2 y x).trans hy_corr
              have hnorm_le := hEu_imp (coinMixVec bw.1 bw.2 x) (coinMixVec bw.1 bw.2 y)
                hmix_corr hmem
              have hdist_le : dist (Φ (bw, y)) fL2 ≤ u := by
                dsimp only [Φ, fL2, f_αL2]
                rw [dist_halfRescale_eq_two_mul μ hf_αL2 hfL2 hgL2, dist_l2Member_eq,
                  sieveEstimatorL2_toFun, toL2Member_toFun]
                have hmul_le : 2 * l2Norm μ (sieveEstimatorFun T N ε (coinMixVec bw.1 bw.2 y) - g) ≤
                    2 * (ω_G * (u / ω)) :=
                  mul_le_mul_of_nonneg_left hnorm_le (by norm_num)
                have hsimp : 2 * (ω_G * (u / ω)) = u := by
                  dsimp only [ω]; field_simp [hωG_pos.ne']
                exact hmul_le.trans_eq hsimp
              have hnot : (bw, y) ∉ Φ ⁻¹' S := fun hmemS ↦ hdist_le.not_gt hmemS
              change (Φ ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (bw, y) = 0
              rw [Set.indicator_of_notMem hnot]
          calc ∫⁻ x, (∫⁻ bw, (∫⁻ y, ψ bw y ∂(κ_c x)) ∂νBase) ∂Pf
              ≤ ∫⁻ x, (∫⁻ bw, Eu.indicator (fun _ ↦ (1 : ℝ≥0∞))
                  (coinMixVec bw.1 bw.2 x) ∂νBase) ∂Pf :=
                lintegral_mono fun x ↦ lintegral_mono fun bw ↦ hinner_le x bw
            _ = ∫⁻ t, Eu.indicator (fun _ ↦ (1 : ℝ≥0∞)) (coinMixVec t.1.1 t.1.2 t.2)
                  ∂(νBase.prod Pf) :=
                (lintegral_prod_symm' _
                  ((measurable_const.indicator hEu_meas).comp (measurable_coinMixVec N))).symm
            _ = ∫⁻ w, Eu.indicator (fun _ ↦ (1 : ℝ≥0∞)) w
                  ∂((νBase.prod Pf).map fun t ↦ coinMixVec t.1.1 t.1.2 t.2) :=
                (lintegral_map (measurable_const.indicator hEu_meas)
                  (measurable_coinMixVec N)).symm
            _ = ((νBase.prod Pf).map fun t ↦ coinMixVec t.1.1 t.1.2 t.2) Eu :=
                lintegral_indicator_one hEu_meas
            _ = Pg Eu := by
                rw [map_coinMixVec_eq_iidHalfLift hf_α hf0 N]
        refine (ENNReal.toReal_mono (measure_ne_top _ _) hPout_S).trans ?_
        simpa [Pg, g, measureReal_def] using hEu_prob
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_big]
        exact measureReal_le_one
    rw [corruptedKernelRisk_def]
    refine (lintegral_dist_sq_le_of_tail fL2 hω_pos ht0_pos hN hrisk_prob).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hω_sq]
    dsimp only [t0]
    split_ifs <;> ring

end CoinFlipSieve

end Papers.arxiv_2501_10025
