module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.StochasticSafeEFRates

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.EuclideanSpace
import PaperLib.Optimization.Compression.Unbiased

/-!
# Joint Intended-Domain Non-Vacuity Witness for Stochastic Safe-EF

Intended-domain joint non-vacuity witness for `stochSafeEF_explicit_corollary`,
`stochSafeEF_stochastic_convergence`, and `stochSafeEF_semi_stochastic_convergence`
(`arXiv:2505.06053v1`, Section 5 and Appendix F), building on `StochasticSafeEFRates`,
`Defs.measurable_topKCompressor`, and `Optimization.fairCoinMeasure`:

- `exists_stochSafeEF_stochastic_and_semi_stochastic_convergence`: $n = 2$ heterogeneous nonsmooth
  workers on `EuclideanSpace ℝ (Fin 2)`, strictly contractive Top-$1$ compression
  ($\delta = 1/2 < 1$), $x^0 = (2, 0) \ne (0, 0) = x^*$, genuinely noisy $\pm 1$ Rademacher
  subgradient perturbations, and genuinely noisy sub-Gaussian constraint evaluations
  ($\sigma_{\mathrm{fv}} = 1 > 0$) on an infinite-product fair-coin probability space.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`, Section 5 & Appendix F):

- Joint intended-domain witness for `\label{thm:stochastic}` and Remark 5.3:
  `exists_stochSafeEF_stochastic_and_semi_stochastic_convergence`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Finset BigOperators Optimization
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2505_06053

/-! ### Joint intended-domain non-vacuity witnesses on $\mathbb{R}^2$ -/

section StochasticNonVacuityWitnesses

private abbrev StochWitnessIdx := ℕ × Fin 2 × Fin 3

private abbrev StochWitnessSpace := StochWitnessIdx → Bool

private def stochWitnessRank : StochWitnessIdx → ℕ
  | (t, i, s) => 6 * t + (if s.val = 0 then i.val else 2 + 2 * i.val + (s.val - 1))

@[instance_reducible]
private def stochWitnessSigma (k : ℕ) : MeasurableSpace StochWitnessSpace :=
  ⨆ q ∈ {q : StochWitnessIdx | stochWitnessRank q < k},
    MeasurableSpace.comap (fun ω : StochWitnessSpace ↦ ω q) inferInstance

private lemma stochWitnessSigma_le (k : ℕ) :
    stochWitnessSigma k ≤ (inferInstance : MeasurableSpace StochWitnessSpace) :=
  iSup₂_le fun q _ ↦ (measurable_pi_apply q).comap_le

private lemma stochWitnessSigma_mono : Monotone stochWitnessSigma := fun _ _ hkl ↦
  biSup_mono fun _ hq ↦ lt_of_lt_of_le hq hkl

private lemma measurable_eval_stochWitnessSigma {q : StochWitnessIdx} {k : ℕ}
    (hq : stochWitnessRank q < k) :
    @Measurable StochWitnessSpace Bool (stochWitnessSigma k) inferInstance (fun ω ↦ ω q) :=
  Measurable.mono
    (@comap_measurable StochWitnessSpace Bool inferInstance (fun ω : StochWitnessSpace ↦ ω q))
    (le_biSup (fun p ↦
      MeasurableSpace.comap (fun ω : StochWitnessSpace ↦ ω p) inferInstance) hq)
    le_rfl

private lemma measurable_bool_ite (x y : ℝ) :
    Measurable (fun b : Bool ↦ if b then x else y) :=
  Measurable.of_discrete

@[instance_reducible]
private def stochWitnessSingletonSigma (q : StochWitnessIdx) :
    MeasurableSpace StochWitnessSpace :=
  ⨆ p ∈ ({q} : Set StochWitnessIdx),
    MeasurableSpace.comap (fun ω : StochWitnessSpace ↦ ω p) inferInstance

private lemma indep_singleton_stochWitnessSigma (q : StochWitnessIdx) {k : ℕ}
    (hkq : k ≤ stochWitnessRank q) :
    let P : Measure StochWitnessSpace := Measure.infinitePi (fun _ ↦ Optimization.fairCoinMeasure)
    stochWitnessSingletonSigma q ≤ (inferInstance : MeasurableSpace StochWitnessSpace) ∧
      @Measurable StochWitnessSpace Bool (stochWitnessSingletonSigma q) inferInstance
        (fun ω ↦ ω q) ∧
      ProbabilityTheory.Indep (stochWitnessSingletonSigma q) (stochWitnessSigma k) P := by
  intro P
  have h_iIndep : ProbabilityTheory.iIndep (fun p : StochWitnessIdx ↦
      MeasurableSpace.comap (fun ω : StochWitnessSpace ↦ ω p) inferInstance) P :=
    (ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : StochWitnessIdx ↦ Optimization.fairCoinMeasure)
      (X := fun (_ : StochWitnessIdx) (b : Bool) ↦ b) (fun _ ↦ measurable_id)).iIndep
  have hdisj : Disjoint ({q} : Set StochWitnessIdx)
      {p : StochWitnessIdx | stochWitnessRank p < k} :=
    Set.disjoint_singleton_left.mpr (not_lt.mpr hkq)
  exact ⟨iSup₂_le fun p _ ↦ (measurable_pi_apply p).comap_le,
    Measurable.mono
      (@comap_measurable StochWitnessSpace Bool inferInstance (fun ω : StochWitnessSpace ↦ ω q))
      (le_biSup (fun p ↦
        MeasurableSpace.comap (fun ω : StochWitnessSpace ↦ ω p) inferInstance) rfl)
      le_rfl,
    ProbabilityTheory.indep_iSup_of_disjoint (fun p ↦ (measurable_pi_apply p).comap_le)
      h_iIndep hdisj⟩

private lemma measurable_rademacher_singletonSigma (q : StochWitnessIdx) (a b : ℝ) :
    @Measurable StochWitnessSpace ℝ (stochWitnessSingletonSigma q) _
      (fun ω ↦ if ω q then a else b) := by
  obtain ⟨_, hq_m1, _⟩ := indep_singleton_stochWitnessSigma q (Nat.zero_le _)
  exact (measurable_bool_ite a b).comp hq_m1

private lemma condExp_rademacher_smul_eq_zero (q : StochWitnessIdx) {k : ℕ}
    (hkq : k ≤ stochWitnessRank q) (v : EuclideanSpace ℝ (Fin 2)) :
    let P : Measure StochWitnessSpace := Measure.infinitePi (fun _ ↦ Optimization.fairCoinMeasure)
    P[fun ω : StochWitnessSpace ↦ (if ω q then (1 : ℝ) else -1) • v |
      stochWitnessSigma k] =ᵐ[P] 0 := by
  intro P
  obtain ⟨hm1_le, _, hindp⟩ := indep_singleton_stochWitnessSigma q hkq
  have hf_m1 : StronglyMeasurable[stochWitnessSingletonSigma q]
      (fun ω : StochWitnessSpace ↦ (if ω q then (1 : ℝ) else -1) • v) :=
    ((measurable_rademacher_singletonSigma q 1 (-1)).smul_const v).stronglyMeasurable
  have hce := MeasureTheory.condExp_indep_eq hm1_le (stochWitnessSigma_le k) hf_m1 hindp
  have hint_real : (∫ ω : StochWitnessSpace, (if ω q then (1 : ℝ) else -1) ∂P) = 0 := by
    let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
    rw [show (fun ω : StochWitnessSpace ↦ if ω q then (1 : ℝ) else -1) =
        fun ω ↦ φ (ω q) from rfl,
      ← integral_map (measurable_pi_apply q).aemeasurable
        (measurable_bool_ite 1 (-1)).aestronglyMeasurable,
      Measure.infinitePi_map_eval (fun _ ↦ Optimization.fairCoinMeasure) q,
      Optimization.integral_fairCoinMeasure]
    norm_num [φ]
  have hint : (∫ ω, (if ω q then (1 : ℝ) else -1) • v ∂P) = 0 := by
    rw [integral_smul_const, hint_real, zero_smul]
  exact hce.trans (Filter.Eventually.of_forall fun _ ↦ hint)

private lemma condExp_rademacher_real_eq_zero (q : StochWitnessIdx) {k : ℕ}
    (hkq : k ≤ stochWitnessRank q) (a : ℝ) :
    let P : Measure StochWitnessSpace := Measure.infinitePi (fun _ ↦ Optimization.fairCoinMeasure)
    P[fun ω : StochWitnessSpace ↦ (if ω q then a else -a) | stochWitnessSigma k] =ᵐ[P] 0 := by
  intro P
  obtain ⟨hm1_le, _, hindp⟩ := indep_singleton_stochWitnessSigma q hkq
  have hf_m1 : StronglyMeasurable[stochWitnessSingletonSigma q]
      (fun ω : StochWitnessSpace ↦ if ω q then a else -a) :=
    (measurable_rademacher_singletonSigma q a (-a)).stronglyMeasurable
  have hce := MeasureTheory.condExp_indep_eq hm1_le (stochWitnessSigma_le k) hf_m1 hindp
  have hint : (∫ ω : StochWitnessSpace, (if ω q then a else -a) ∂P) = 0 := by
    let φ : Bool → ℝ := fun b ↦ if b then a else -a
    rw [show (fun ω : StochWitnessSpace ↦ if ω q then a else -a) = fun ω ↦ φ (ω q) from rfl,
      ← integral_map (measurable_pi_apply q).aemeasurable
        (measurable_bool_ite a (-a)).aestronglyMeasurable,
      Measure.infinitePi_map_eval (fun _ ↦ Optimization.fairCoinMeasure) q,
      Optimization.integral_fairCoinMeasure]
    simp [φ, smul_eq_mul]
  exact hce.trans (Filter.Eventually.of_forall fun _ ↦ hint)

/-- Joint intended-domain non-vacuity witness for `stochSafeEF_explicit_corollary`,
`stochSafeEF_stochastic_convergence`, and `stochSafeEF_semi_stochastic_convergence` on
$E = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $n = 2$ heterogeneous nonsmooth workers,
strictly contractive Top-$1$ compression ($\delta = 1/2 < 1$), $x^0 = (2, 0) \ne (0, 0) = x^*$,
genuinely noisy $\pm 1$ Rademacher subgradient perturbations, and genuinely noisy sub-Gaussian
constraint evaluations ($\sigma_{\mathrm{fv}} = 1 > 0$). -/
theorem exists_stochSafeEF_stochastic_and_semi_stochastic_convergence :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω)
      (𝒢seq ℋ ℋsemi : ℕ → Fin 3 → MeasurableSpace Ω)
      (Ci : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f' g' : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gStoch : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) → ℝ)
      (fStochGrad gStochGrad :
        ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x0 xStar : EuclideanSpace ℝ (Fin 2)) (R M δ σfv β : ℝ) (T Nfv : ℕ),
      0 < T ∧ 0 < Nfv ∧ 0 < R ∧ 0 < M ∧ δ < 1 ∧ 0 < σfv ∧
      β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ x0 ≠ xStar ∧ f 0 ≠ f 1 ∧ g 0 ≠ g 1 ∧
      (∃ ω₁ ω₂ : Ω, gStoch 0 0 ω₁ x0 ≠ gStoch 0 0 ω₂ x0) ∧
      (∃ ω₁ ω₂ : Ω, fStochGrad 0 0 ω₁ x0 ≠ fStochGrad 0 0 ω₂ x0) ∧
      (∃ ω₁ ω₂ : Ω, gStochGrad 0 0 ω₁ x0 ≠ gStochGrad 0 0 ω₂ x0) ∧
      InProblemClassRM 2 R M f g f' g' x0 xStar ∧
      (∀ i : Fin 2, IsContractiveCompressor δ (Ci i)) ∧
      (∀ i : Fin 2, Measurable (Ci i)) ∧
      (∀ i : Fin 2, Measurable (f' i)) ∧ (∀ i : Fin 2, Measurable (g' i)) ∧
      (∀ s ω (i : Fin 2), HasBoundedSubgradOracle M (fStochGrad s i ω)) ∧
      (∀ s ω (i : Fin 2), HasBoundedSubgradOracle M (gStochGrad s i ω)) ∧
      (∀ t < T, ℱ t ≤ 𝒢 t) ∧ (∀ t < T, 𝒢seq t 0 = ℱ t) ∧
      (∀ t < T, Monotone (𝒢seq t)) ∧ (∀ t < T, 𝒢seq t (Fin.last 2) ≤ 𝒢 t) ∧
      (∀ t < T, ℋ t 0 = 𝒢 t) ∧ (∀ t < T, Monotone (ℋ t)) ∧
      (∀ t < T, ℋ t (Fin.last 2) ≤ ℱ (t + 1)) ∧
      (∀ t < T, ∀ i : Fin 2,
        @Measurable (Ω × EuclideanSpace ℝ (Fin 2)) ℝ ((𝒢seq t i.succ).prod inferInstance) _
          (fun p ↦ gStoch t i p.1 p.2)) ∧
      (∀ t < T, ∀ i : Fin 2,
        @Measurable (Ω × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ fStochGrad t i p.1 p.2)) ∧
      (∀ t < T, ∀ i : Fin 2,
        @Measurable (Ω × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ gStochGrad t i p.1 p.2)) ∧
      (∀ t < T, ℋsemi t 0 = ℱ t) ∧ (∀ t < T, Monotone (ℋsemi t)) ∧
      (∀ t < T, ℋsemi t (Fin.last 2) ≤ ℱ (t + 1)) ∧
      (∀ t < T, ∀ i : Fin 2,
        @Measurable (Ω × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          ((ℋsemi t i.succ).prod inferInstance) _ (fun p ↦ fStochGrad t i p.1 p.2)) ∧
      (∀ t < T, ∀ i : Fin 2,
        @Measurable (Ω × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          ((ℋsemi t i.succ).prod inferInstance) _ (fun p ↦ gStochGrad t i p.1 p.2)) ∧
      (let γ := R * Real.sqrt δ / (M * Real.sqrt (T : ℝ))
       let c := 128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))
       let C1 := stochSafeEFC1Of 24 2 (R * Real.sqrt δ / M) M
       let w := stochSafeEFWeight C1 T
       let iter := stochSafeEFIter 2 γ c Ci gStoch fStochGrad gStochGrad x0
       let x := fun s ω ↦ (iter s ω).x; let gHat := stochSafeEFGHat 2 gStoch x
       0 < γ ∧ 0 < c ∧
       50 * (1 + Real.sqrt (3 * Real.log ((T : ℝ) / β))) ^ 2 * σfv ^ 2 /
         ((2 : ℝ) * c ^ 2) ≤ (Nfv : ℝ) ∧
       (∀ t < T, ∀ i : Fin 2,
         condExp (ℋ t i.castSucc) (m₀ := mΩ) P
           (fun ω ↦ f' i (iter t ω).x - fStochGrad t i ω (iter t ω).x) =ᵐ[P] 0) ∧
       (∀ t < T, ∀ i : Fin 2,
         condExp (ℋ t i.castSucc) (m₀ := mΩ) P
           (fun ω ↦ g' i (iter t ω).x - gStochGrad t i ω (iter t ω).x) =ᵐ[P] 0) ∧
       (∀ t < T, ∀ i : Fin 2,
         condExp (𝒢seq t i.castSucc) (m₀ := mΩ) P
           (fun ω ↦ gStoch t i ω (iter t ω).x - g i (iter t ω).x) =ᵐ[P] 0) ∧
       (∀ t < T, ∀ i : Fin 2, Integrable (fun ω ↦ Real.exp
         ((gStoch t i ω (iter t ω).x - g i (iter t ω).x) ^ 2 / (σfv ^ 2 / (Nfv : ℝ)))) P) ∧
       (∀ t < T, ∀ i : Fin 2,
         condExp (𝒢seq t i.castSucc) (m₀ := mΩ) P (fun ω ↦ Real.exp
           ((gStoch t i ω (iter t ω).x - g i (iter t ω).x) ^ 2 / (σfv ^ 2 / (Nfv : ℝ)))) ≤ᵐ[P]
           fun _ ↦ Real.exp 1) ∧
       stochSafeEFRegretBoundOf 24 C1 β x0 xStar γ M δ T < (2 / 5 : ℝ) * (T : ℝ) * γ * c ∧
       1 - 2 * β ≤ P.real {ω | (stochSafeEFFeasibleSteps c gHat T ω).Nonempty ∧
         distAverage 2 f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage 2 f xStar ≤
           (M * R / Real.sqrt (δ * (T : ℝ))) * ((48 / (2 : ℝ)) * Real.log (1 / β) + 54) ∧
         distAverage 2 f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage 2 f xStar ≤
           (M * R / Real.sqrt (δ * (T : ℝ))) * (48 * Real.log (1 / β) + 128) ∧
         distAverage 2 f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage 2 f xStar ≤
           128 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
             Real.sqrt (δ * (T : ℝ)) ∧
         distAverage 2 g (stochSafeEFWeightedAvgIter c w gHat x T ω) ≤
           256 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
             Real.sqrt (δ * (T : ℝ)) ∧
         distAverage 2 g (stochSafeEFAvgIter c gHat x T ω) ≤
           256 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
             Real.sqrt (δ * (T : ℝ))}) ∧
      (let γ := R * Real.sqrt δ / (M * Real.sqrt (T : ℝ))
       let c := 128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))
       let C1 := stochSafeEFC1 2 (R * Real.sqrt δ / M) M
       let w := stochSafeEFWeight C1 T
       let gDet : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ i _ y ↦ g i y
       let iter := stochSafeEFIter 2 γ c Ci gDet fStochGrad gStochGrad x0
       let x := fun s ω ↦ (iter s ω).x; let gHat := stochSafeEFGHat 2 gDet x
       (∀ t < T, ∀ i : Fin 2,
         condExp (ℋsemi t i.castSucc) (m₀ := mΩ) P
           (fun ω ↦ f' i (iter t ω).x - fStochGrad t i ω (iter t ω).x) =ᵐ[P] 0) ∧
       (∀ t < T, ∀ i : Fin 2,
         condExp (ℋsemi t i.castSucc) (m₀ := mΩ) P
           (fun ω ↦ g' i (iter t ω).x - gStochGrad t i ω (iter t ω).x) =ᵐ[P] 0) ∧
       1 - β ≤ P.real {ω | (stochSafeEFFeasibleSteps c gHat T ω).Nonempty ∧
         distAverage 2 f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage 2 f xStar ≤
           128 * M * R * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) ∧
         distAverage 2 g (stochSafeEFWeightedAvgIter c w gHat x T ω) ≤
           128 * M * R * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) ∧
         distAverage 2 g (stochSafeEFAvgIter c gHat x T ω) ≤
           128 * M * R * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))}) := by
  let P : Measure StochWitnessSpace := Measure.infinitePi (fun _ ↦ Optimization.fairCoinMeasure)
  let mΩ : MeasurableSpace StochWitnessSpace := inferInstance
  let ℱ : Filtration ℕ mΩ :=
    ⟨fun t ↦ stochWitnessSigma (6 * t),
      fun _ _ hst ↦ stochWitnessSigma_mono (by omega), fun t ↦ stochWitnessSigma_le (6 * t)⟩
  let 𝒢 : ℕ → MeasurableSpace StochWitnessSpace := fun t ↦ stochWitnessSigma (6 * t + 2)
  let 𝒢seq : ℕ → Fin 3 → MeasurableSpace StochWitnessSpace :=
    fun t k ↦ stochWitnessSigma (6 * t + k.val)
  let ℋ : ℕ → Fin 3 → MeasurableSpace StochWitnessSpace :=
    fun t k ↦ stochWitnessSigma (6 * t + 2 + 2 * k.val)
  let ℋsemi : ℕ → Fin 3 → MeasurableSpace StochWitnessSpace :=
    fun t k ↦ stochWitnessSigma (if k.val = 0 then 6 * t else 6 * t + 2 + 2 * k.val)
  let signR : ℝ → ℝ := fun r ↦ if 0 ≤ r then 1 else -1
  have hsign_meas : Measurable signR :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hsign_conv : ∀ r s : ℝ, |r| + signR r * (s - r) ≤ |s| := fun r s ↦ by
    dsimp only [signR]; split_ifs with hr
    · rw [abs_of_nonneg hr]; linarith [le_abs_self s]
    · rw [abs_of_neg (not_le.mp hr)]; linarith [neg_le_abs s]
  have hsign_sq : ∀ r : ℝ, (signR r) ^ 2 = 1 := fun r ↦ by
    dsimp only [signR]; split_ifs <;> norm_num
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ |x i|
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ |x i| - 1
  let f' : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i x ↦ EuclideanSpace.single i (signR (x i))
  let x0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let Ci : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ topKCompressor 1
  let T : ℕ := 2
  let R : ℝ := 2; let M : ℝ := 2; let δ : ℝ := 1 / 2; let σfv : ℝ := 1; let β : ℝ := 1 / 4
  let γ0 : ℝ := R * Real.sqrt δ / (M * Real.sqrt (T : ℝ))
  let c0 : ℝ := 128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))
  let batchReq : ℝ :=
    50 * (1 + Real.sqrt (3 * Real.log ((T : ℝ) / β))) ^ 2 * σfv ^ 2 / ((2 : ℝ) * c0 ^ 2)
  let Nfv : ℕ := max 1 (Nat.ceil batchReq)
  have hNfv_pos : 0 < Nfv := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hbatch : batchReq ≤ (Nfv : ℝ) :=
    (Nat.le_ceil batchReq).trans (Nat.cast_le.mpr (le_max_right 1 _))
  let amp : ℝ := σfv / Real.sqrt (Nfv : ℝ)
  let gStoch : ℕ → Fin 2 → StochWitnessSpace → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t i ω x ↦ g i x + (if ω (t, i, 0) then amp else -amp)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let fStochGrad :
      ℕ → Fin 2 → StochWitnessSpace → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t i ω x ↦ f' i x + (if ω (t, i, 1) then (1 : ℝ) else -1) • e1
  let gStochGrad :
      ℕ → Fin 2 → StochWitnessSpace → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t i ω x ↦ f' i x + (if ω (t, i, 2) then (1 : ℝ) else -1) • e1
  have hsingle_inner : ∀ (i : Fin 2) (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      ⟪(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin 2)), z⟫_ℝ = a * z i := fun i a z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> simp [dotProduct, EuclideanSpace.single, mul_comm]
  have hf : ∀ i : Fin 2, IsConvexSubgradOracle (f i) (f' i) := fun i x y ↦ by
    dsimp only [f, f']; rw [hsingle_inner, PiLp.sub_apply]; exact hsign_conv (x i) (y i)
  have hg : ∀ i : Fin 2, IsConvexSubgradOracle (g i) (f' i) := fun i x y ↦ by
    dsimp only [g, f']; rw [hsingle_inner, PiLp.sub_apply]; linarith [hsign_conv (x i) (y i)]
  have hf'_norm1 : ∀ i x, ‖f' i x‖ ≤ 1 := fun i x ↦ by
    have hsq : ‖f' i x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i <;> simp [f', EuclideanSpace.single, PiLp.single_apply, hsign_sq]
    exact (abs_le_of_sq_le_sq' (by linarith) zero_le_one).2
  have he1_norm1 : ‖e1‖ ≤ 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [e1, EuclideanSpace.single, PiLp.single_apply]
    exact (abs_le_of_sq_le_sq' (by linarith) zero_le_one).2
  have hf' : ∀ i : Fin 2, HasBoundedSubgradOracle M (f' i) := fun i x ↦
    (hf'_norm1 i x).trans (by norm_num [M])
  have hf'_meas : ∀ i : Fin 2, Measurable (f' i) := fun i ↦
    (EuclideanSpace.measurable_single i).comp
      (hsign_meas.comp (PiLp.continuous_apply 2 _ i).measurable)
  have hg_meas : ∀ i : Fin 2, Measurable (g i) := fun i ↦
    ((PiLp.continuous_apply 2 _ i).abs.sub continuous_const).measurable
  have hfStoch_bdd : ∀ s ω i, HasBoundedSubgradOracle M (fStochGrad s i ω) := fun s ω i x ↦ by
    dsimp only [fStochGrad]
    have hpm : ‖(if ω (s, i, 1) then (1 : ℝ) else -1) • e1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simpa using he1_norm1
    exact (norm_add_le _ _).trans (by linarith [hf'_norm1 i x, show M = 2 from rfl])
  have hgStoch_bdd : ∀ s ω i, HasBoundedSubgradOracle M (gStochGrad s i ω) := fun s ω i x ↦ by
    dsimp only [gStochGrad]
    have hpm : ‖(if ω (s, i, 2) then (1 : ℝ) else -1) • e1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simpa using he1_norm1
    exact (norm_add_le _ _).trans (by linarith [hf'_norm1 i x, show M = 2 from rfl])
  have hxStar_feas : xStar ∈ feasibleSet 2 g := by
    simp [feasibleSet_def, distAverage_apply, Fin.sum_univ_two, g, xStar]
  have hmin : ∀ x ∈ feasibleSet 2 g, distAverage 2 f xStar ≤ distAverage 2 f x := fun x _ ↦ by
    have h0 : distAverage 2 f xStar = 0 := by simp [distAverage_apply, f, xStar]
    rw [h0, distAverage_apply, Fin.sum_univ_two]; dsimp only [f]; positivity
  have hR : ‖x0 - xStar‖ ≤ R := by
    have hsq : ‖x0 - xStar‖ ^ 2 = 4 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq]
      simp [x0, EuclideanSpace.single, PiLp.single_apply]; norm_num
    exact (abs_le_of_sq_le_sq' (by linarith) (by norm_num [R])).2
  have hProb : InProblemClassRM 2 R M f g f' f' x0 xStar :=
    ⟨hf, hg, hf', hf', hxStar_feas, hmin, hR⟩
  have hCi : ∀ i : Fin 2, IsContractiveCompressor δ (Ci i) := fun _ ↦ by
    simpa [Ci, δ] using
      isContractiveCompressor_topKCompressor (d := 2) (K := 1) le_rfl (by decide)
  have hCi_meas : ∀ i : Fin 2, Measurable (Ci i) := fun _ ↦ measurable_topKCompressor
  have hgStoch_seq_meas : ∀ t < T, ∀ i : Fin 2,
      @Measurable (StochWitnessSpace × EuclideanSpace ℝ (Fin 2)) ℝ
        ((𝒢seq t i.succ).prod inferInstance) _ (fun p ↦ gStoch t i p.1 p.2) := fun t _ i ↦ by
    have hbit : @Measurable StochWitnessSpace Bool (𝒢seq t i.succ) inferInstance
        (fun ω ↦ ω (t, i, 0)) :=
      measurable_eval_stochWitnessSigma (by fin_cases i <;> dsimp [stochWitnessRank] <;> omega)
    exact ((hg_meas i).comp measurable_snd).add
      ((measurable_bool_ite amp (-amp)).comp (hbit.comp measurable_fst))
  have hfStoch_meas : ∀ t < T, ∀ i : Fin 2,
      @Measurable (StochWitnessSpace × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ fStochGrad t i p.1 p.2) := fun t _ i ↦ by
    have hbit : @Measurable StochWitnessSpace Bool (ℋ t i.succ) inferInstance
        (fun ω ↦ ω (t, i, 1)) :=
      measurable_eval_stochWitnessSigma (by fin_cases i <;> dsimp [stochWitnessRank] <;> omega)
    exact ((hf'_meas i).comp measurable_snd).add
      (((measurable_bool_ite 1 (-1)).comp (hbit.comp measurable_fst)).smul_const e1)
  have hgStochGrad_meas : ∀ t < T, ∀ i : Fin 2,
      @Measurable (StochWitnessSpace × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ gStochGrad t i p.1 p.2) := fun t _ i ↦ by
    have hbit : @Measurable StochWitnessSpace Bool (ℋ t i.succ) inferInstance
        (fun ω ↦ ω (t, i, 2)) :=
      measurable_eval_stochWitnessSigma (by fin_cases i <;> dsimp [stochWitnessRank] <;> omega)
    exact ((hf'_meas i).comp measurable_snd).add
      (((measurable_bool_ite 1 (-1)).comp (hbit.comp measurable_fst)).smul_const e1)
  have hfStoch_semi_meas : ∀ t < T, ∀ i : Fin 2,
      @Measurable (StochWitnessSpace × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        ((ℋsemi t i.succ).prod inferInstance) _ (fun p ↦ fStochGrad t i p.1 p.2) := fun t _ i ↦
    (hfStoch_meas t ‹_› i).mono
      (MeasurableSpace.prod_mono
        (stochWitnessSigma_mono (by fin_cases i <;> dsimp [ℋ, ℋsemi] <;> omega)) le_rfl) le_rfl
  have hgStochGrad_semi_meas : ∀ t < T, ∀ i : Fin 2,
      @Measurable (StochWitnessSpace × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        ((ℋsemi t i.succ).prod inferInstance) _ (fun p ↦ gStochGrad t i p.1 p.2) := fun t _ i ↦
    (hgStochGrad_meas t ‹_› i).mono
      (MeasurableSpace.prod_mono
        (stochWitnessSigma_mono (by fin_cases i <;> dsimp [ℋ, ℋsemi] <;> omega)) le_rfl) le_rfl
  have hf_diff : ∀ (y : StochWitnessSpace → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (i : Fin 2),
      (fun ω ↦ f' i (y ω) - fStochGrad t i ω (y ω)) =
        fun ω ↦ (if ω (t, i, 1) then (1 : ℝ) else -1) • (-e1) := fun y t i ↦ by
    ext ω; dsimp only [fStochGrad]; split_ifs <;> simp [sub_eq_add_neg]
  have hg_diff : ∀ (y : StochWitnessSpace → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (i : Fin 2),
      (fun ω ↦ f' i (y ω) - gStochGrad t i ω (y ω)) =
        fun ω ↦ (if ω (t, i, 2) then (1 : ℝ) else -1) • (-e1) := fun y t i ↦ by
    ext ω; dsimp only [gStochGrad]; split_ifs <;> simp [sub_eq_add_neg]
  have hg_fv_exp_eq : ∀ (y : StochWitnessSpace → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (i : Fin 2),
      (fun ω ↦ Real.exp ((gStoch t i ω (y ω) - g i (y ω)) ^ 2 / (σfv ^ 2 / (Nfv : ℝ)))) =
        fun _ ↦ Real.exp 1 := fun y t i ↦ by
    ext ω
    have hpos : (0 : ℝ) < Nfv := Nat.cast_pos.mpr hNfv_pos
    have hsub : gStoch t i ω (y ω) - g i (y ω) = if ω (t, i, 0) then amp else -amp := by
      dsimp only [gStoch]; ring
    rw [hsub]; dsimp only [amp]
    cases ω (t, i, 0) <;> simp [Real.sq_sqrt hpos.le, hpos.ne', σfv]
  have hℱ𝒢 : ∀ t < T, ℱ t ≤ 𝒢 t := fun _ _ ↦ stochWitnessSigma_mono (by omega)
  have h𝒢seq0 : ∀ t < T, 𝒢seq t 0 = ℱ t := fun _ _ ↦ rfl
  have h𝒢seq_mono : ∀ t < T, Monotone (𝒢seq t) := fun _ _ a b hab ↦
    stochWitnessSigma_mono (by have hle : a.val ≤ b.val := hab; omega)
  have h𝒢seq_le : ∀ t < T, 𝒢seq t (Fin.last 2) ≤ 𝒢 t := fun _ _ ↦ le_rfl
  have hℋ0 : ∀ t < T, ℋ t 0 = 𝒢 t := fun _ _ ↦ rfl
  have hℋ_mono : ∀ t < T, Monotone (ℋ t) := fun _ _ a b hab ↦
    stochWitnessSigma_mono (by have hle : a.val ≤ b.val := hab; omega)
  have hℋ_le : ∀ t < T, ℋ t (Fin.last 2) ≤ ℱ (t + 1) := fun _ _ ↦
    stochWitnessSigma_mono (by dsimp [ℱ, ℋ]; omega)
  have hℋsemi0 : ∀ t < T, ℋsemi t 0 = ℱ t := fun _ _ ↦ rfl
  have hℋsemi_mono : ∀ t < T, Monotone (ℋsemi t) := fun _ _ a b hab ↦
    stochWitnessSigma_mono (by
      fin_cases a <;> fin_cases b <;> dsimp [ℋsemi] <;> simp at hab ⊢ <;> omega)
  have hℋsemi_le : ∀ t < T, ℋsemi t (Fin.last 2) ≤ ℱ (t + 1) := fun t _ ↦
    stochWitnessSigma_mono (by
      change (if (Fin.last 2).val = 0 then 6 * t else 6 * t + 2 + 2 * (Fin.last 2).val) ≤
        6 * (t + 1)
      simp [Fin.last]; omega)
  have hf_cond_stoch : ∀ t < T, ∀ i : Fin 2,
      P[fun ω ↦ f' i (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        fStochGrad t i ω (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        ℋ t i.castSucc] =ᵐ[P] 0 := fun t _ i ↦ by
    rw [hf_diff]; exact condExp_rademacher_smul_eq_zero (t, i, 1)
      (by fin_cases i <;> dsimp [stochWitnessRank] <;> omega) (-e1)
  have hg_cond_stoch : ∀ t < T, ∀ i : Fin 2,
      P[fun ω ↦ f' i (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        gStochGrad t i ω (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        ℋ t i.castSucc] =ᵐ[P] 0 := fun t _ i ↦ by
    rw [hg_diff]; exact condExp_rademacher_smul_eq_zero (t, i, 2)
      (by fin_cases i <;> dsimp [stochWitnessRank] <;> omega) (-e1)
  have hg_fv_cond : ∀ t < T, ∀ i : Fin 2,
      P[fun ω ↦ gStoch t i ω
          (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        g i (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        𝒢seq t i.castSucc] =ᵐ[P] 0 := fun t _ i ↦ by
    have hsub : (fun ω ↦ gStoch t i ω (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad
          x0 t ω).x - g i (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x) =
        fun ω ↦ if ω (t, i, 0) then amp else -amp := by ext ω; dsimp only [gStoch]; ring
    rw [hsub]; exact condExp_rademacher_real_eq_zero (t, i, 0)
      (by fin_cases i <;> dsimp [stochWitnessRank] <;> omega) amp
  have hg_fv_int : ∀ t < T, ∀ i : Fin 2, Integrable (fun ω ↦ Real.exp
      ((gStoch t i ω (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        g i (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x) ^ 2 /
        (σfv ^ 2 / (Nfv : ℝ)))) P := fun t _ i ↦ by
    rw [hg_fv_exp_eq]; exact integrable_const _
  have hg_fv_sg : ∀ t < T, ∀ i : Fin 2, P[fun ω ↦ Real.exp
      ((gStoch t i ω (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        g i (stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0 t ω).x) ^ 2 /
        (σfv ^ 2 / (Nfv : ℝ))) | 𝒢seq t i.castSucc] ≤ᵐ[P] fun _ ↦ Real.exp 1 := fun t _ i ↦ by
    rw [hg_fv_exp_eq]
    exact Filter.Eventually.of_forall fun ω ↦
      (congrFun (condExp_const (stochWitnessSigma_le _) (Real.exp 1)) ω).le
  have hExplicit := stochSafeEF_explicit_corollary (P := P) (ℱ := ℱ) (𝒢 := 𝒢) (𝒢seq := 𝒢seq)
    (ℋ := ℋ) (gStoch := gStoch) (x0 := x0) (xStar := xStar) (R := R) (M := M) (δ := δ)
    (σfv := σfv) (β := β) (T := T) (Nfv := Nfv) (by decide) (by decide) (by norm_num [R])
    (by norm_num [M]) hCi hCi_meas hf hg hf' hf' hf'_meas hf'_meas hfStoch_bdd hgStoch_bdd
    hxStar_feas hR hℋ_mono hℋ_le hfStoch_meas hgStochGrad_meas
    (by norm_num [σfv]) ⟨by norm_num [β], by norm_num [β]⟩
    hℱ𝒢 h𝒢seq0 h𝒢seq_mono h𝒢seq_le hℋ0 hgStoch_seq_meas hNfv_pos
    hf_cond_stoch hg_cond_stoch hg_fv_cond hg_fv_int hg_fv_sg hbatch
  have hStochFull :
      let C1 := stochSafeEFC1Of 24 2 (R * Real.sqrt δ / M) M
      let w := stochSafeEFWeight C1 T
      let iter := stochSafeEFIter 2 γ0 c0 Ci gStoch fStochGrad gStochGrad x0
      let x := fun s ω ↦ (iter s ω).x; let gHat := stochSafeEFGHat 2 gStoch x
      stochSafeEFRegretBoundOf 24 C1 β x0 xStar γ0 M δ T < (2 / 5 : ℝ) * (T : ℝ) * γ0 * c0 ∧
      1 - 2 * β ≤ P.real {ω | (stochSafeEFFeasibleSteps c0 gHat T ω).Nonempty ∧
        distAverage 2 f (stochSafeEFWeightedAvgIter c0 w gHat x T ω) - distAverage 2 f xStar ≤
          (M * R / Real.sqrt (δ * (T : ℝ))) * ((48 / (2 : ℝ)) * Real.log (1 / β) + 54) ∧
        distAverage 2 f (stochSafeEFWeightedAvgIter c0 w gHat x T ω) - distAverage 2 f xStar ≤
          (M * R / Real.sqrt (δ * (T : ℝ))) * (48 * Real.log (1 / β) + 128) ∧
        distAverage 2 f (stochSafeEFWeightedAvgIter c0 w gHat x T ω) - distAverage 2 f xStar ≤
          128 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
            Real.sqrt (δ * (T : ℝ)) ∧
        distAverage 2 g (stochSafeEFWeightedAvgIter c0 w gHat x T ω) ≤
          256 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
            Real.sqrt (δ * (T : ℝ)) ∧
        distAverage 2 g (stochSafeEFAvgIter c0 gHat x T ω) ≤
          256 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
            Real.sqrt (δ * (T : ℝ))} := by
    refine ⟨hExplicit.1, hExplicit.2.trans (measureReal_mono fun ω hω ↦ ?_)⟩
    rcases hω with ⟨hB_ne, hf_le1, hf_uncond, hg_w, hg_u⟩
    have hlog_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by norm_num [β])
    have hMR_le : M * R ≤ M * R + σfv / Real.sqrt (Nfv : ℝ) := by
      linarith [show 0 ≤ σfv / Real.sqrt (Nfv : ℝ) by positivity]
    have hf_rel : (M * R / Real.sqrt (δ * (T : ℝ))) * (48 * Real.log (1 / β) + 128) ≤
        128 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
          Real.sqrt (δ * (T : ℝ)) := by
      calc (M * R / Real.sqrt (δ * (T : ℝ))) * (48 * Real.log (1 / β) + 128)
        _ ≤ (M * R / Real.sqrt (δ * (T : ℝ))) * (128 * (1 + Real.log (1 / β))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 128 * (M * R) * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) := by ring
        _ ≤ 128 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
              Real.sqrt (δ * (T : ℝ)) := by gcongr
    have hg_rel : 256 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) ≤
        256 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
          Real.sqrt (δ * (T : ℝ)) := by
      rw [show 256 * R * M * (1 + Real.log (1 / β)) = 256 * (M * R) * (1 + Real.log (1 / β))
        by ring]
      gcongr
    exact ⟨hB_ne, hf_le1, hf_uncond, hf_uncond.trans hf_rel, hg_w.trans hg_rel, hg_u.trans hg_rel⟩
  let gDet : ℕ → Fin 2 → StochWitnessSpace → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ i _ y ↦ g i y
  have hf_cond_semi : ∀ t < T, ∀ i : Fin 2,
      P[fun ω ↦ f' i (stochSafeEFIter 2 γ0 c0 Ci gDet fStochGrad gStochGrad x0 t ω).x -
        fStochGrad t i ω (stochSafeEFIter 2 γ0 c0 Ci gDet fStochGrad gStochGrad x0 t ω).x |
        ℋsemi t i.castSucc] =ᵐ[P] 0 := fun t _ i ↦ by
    rw [hf_diff]; exact condExp_rademacher_smul_eq_zero (t, i, 1)
      (by fin_cases i <;> dsimp [stochWitnessRank] <;> omega) (-e1)
  have hg_cond_semi : ∀ t < T, ∀ i : Fin 2,
      P[fun ω ↦ f' i (stochSafeEFIter 2 γ0 c0 Ci gDet fStochGrad gStochGrad x0 t ω).x -
        gStochGrad t i ω (stochSafeEFIter 2 γ0 c0 Ci gDet fStochGrad gStochGrad x0 t ω).x |
        ℋsemi t i.castSucc] =ᵐ[P] 0 := fun t _ i ↦ by
    rw [hg_diff]; exact condExp_rademacher_smul_eq_zero (t, i, 2)
      (by fin_cases i <;> dsimp [stochWitnessRank] <;> omega) (-e1)
  have hSemi := stochSafeEF_semi_stochastic_convergence (P := P) (ℱ := ℱ) (ℋ := ℋsemi)
    (x0 := x0) (xStar := xStar) (R := R) (M := M) (δ := δ) (β := β) (T := T)
    (by decide) (by decide) (by norm_num [R]) (by norm_num [M]) hCi hCi_meas hf hg hf' hf'
    hf'_meas hf'_meas hfStoch_bdd hgStoch_bdd hxStar_feas hR
    hℋsemi_mono hℋsemi_le hfStoch_semi_meas hgStochGrad_semi_meas
    ⟨by norm_num [β], by norm_num [β]⟩ hℋsemi0 hf_cond_semi hg_cond_semi
  have hx0_ne : x0 ≠ xStar := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x0, xStar, EuclideanSpace.single] at h0
  have hf_ne : f 0 ≠ f 1 := fun h ↦ by
    have h0 := congrFun h x0; simp [f, x0, EuclideanSpace.single] at h0
  have hg_ne : g 0 ≠ g 1 := fun h ↦ by
    have h0 := congrFun h x0; simp [g, x0, EuclideanSpace.single] at h0
  have hgStoch_noisy : ∃ ω₁ ω₂ : StochWitnessSpace, gStoch 0 0 ω₁ x0 ≠ gStoch 0 0 ω₂ x0 := by
    refine ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ ?_⟩
    have hamp : 0 < amp := by dsimp [amp, σfv]; positivity
    simp only [gStoch, ↓reduceIte, Bool.false_eq_true] at h
    linarith
  have hfStoch_noisy :
      ∃ ω₁ ω₂ : StochWitnessSpace, fStochGrad 0 0 ω₁ x0 ≠ fStochGrad 0 0 ω₂ x0 := by
    refine ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ ?_⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [fStochGrad, f', e1, EuclideanSpace.single] at h1
    norm_num at h1
  have hgStochGrad_noisy :
      ∃ ω₁ ω₂ : StochWitnessSpace, gStochGrad 0 0 ω₁ x0 ≠ gStochGrad 0 0 ω₂ x0 := by
    refine ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ ?_⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [gStochGrad, f', e1, EuclideanSpace.single] at h1
    norm_num at h1
  exact ⟨StochWitnessSpace, mΩ, P, inferInstance, ℱ, 𝒢, 𝒢seq, ℋ, ℋsemi, Ci, f, g, f', f',
    gStoch, fStochGrad, gStochGrad, x0, xStar, R, M, δ, σfv, β, T, Nfv, by decide, hNfv_pos,
    by norm_num [R], by norm_num [M], by norm_num [δ], by norm_num [σfv],
    ⟨by norm_num [β], by norm_num [β]⟩, hx0_ne, hf_ne, hg_ne, hgStoch_noisy, hfStoch_noisy,
    hgStochGrad_noisy, hProb, hCi, hCi_meas, hf'_meas, hf'_meas, hfStoch_bdd, hgStoch_bdd,
    hℱ𝒢, h𝒢seq0, h𝒢seq_mono, h𝒢seq_le, hℋ0, hℋ_mono, hℋ_le, hgStoch_seq_meas, hfStoch_meas,
    hgStochGrad_meas, hℋsemi0, hℋsemi_mono, hℋsemi_le, hfStoch_semi_meas, hgStochGrad_semi_meas,
    ⟨by dsimp only [R, δ, M, T]; positivity,
      by dsimp only [R, M, δ, T, β]; have : 0 ≤ Real.log (1 / (1 / 4 : ℝ)) :=
        Real.log_nonneg (by norm_num); positivity,
      hbatch, hf_cond_stoch,
      hg_cond_stoch, hg_fv_cond, hg_fv_int, hg_fv_sg, hStochFull.1, hStochFull.2⟩,
    ⟨hf_cond_semi, hg_cond_semi, hSemi⟩⟩

end StochasticNonVacuityWitnesses

end Papers.arxiv_2505_06053
