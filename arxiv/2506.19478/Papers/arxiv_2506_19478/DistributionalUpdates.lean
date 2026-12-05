module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Döring, Benedikt Wille, Maximilian
   Birr, Mihail Bîrsan, Martin Slowik, "ADDQ: Adaptive Distributional Double Q-Learning",
   arXiv:2506.19478 (v1), https://arxiv.org/abs/2506.19478. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.CramerDistance
public import Papers.arxiv_2506_19478.Defs

/-!
# Distributional Bellman Operators, SARSA Bias Decomposition, ADDQ Steps, and Adaptive Weights

This module formalizes the distributional bootstrap and Bellman operators, categorical and quantile
measure parametrizations, quantile Huber loss, scalar and distributional Q-learning / double
Q-learning / clipped Q-learning / ADDQ update steps, and local variance-ratio uncertainty weights
studied in `arXiv:2506.19478v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_19478.bootstrapMap`, `Papers.arxiv_2506_19478.bootstrapPushforward`,
  `Papers.arxiv_2506_19478.distBellmanOp`, `Papers.arxiv_2506_19478.projDistBellmanOp`,
  `Papers.arxiv_2506_19478.supCramerDist`, `Papers.arxiv_2506_19478.supCramerDistSq`:
  distributional bootstrap pushforward `b_{r,γ}#ν`, distributional Bellman operator `T^π`,
  categorical Cramér-projected operator `Π_C T^π`, and supremum Cramér metric `l̄₂`.
* `Papers.arxiv_2506_19478.categoricalFamily`, `Papers.arxiv_2506_19478.quantileFamily`,
  `Papers.arxiv_2506_19478.quantileHuberLoss`: categorical `F_{C,m+1}` and quantile `F_{Q,m}`
  measure families and the quantile Huber loss `ρ_τ^κ`.
* `Papers.arxiv_2506_19478.qLearningUpdate`, `Papers.arxiv_2506_19478.doubleQLearningUpdate`,
  `Papers.arxiv_2506_19478.sarsaDoubleBias`, `Papers.arxiv_2506_19478.clippedDoubleBias`,
  `Papers.arxiv_2506_19478.weightedDoubleQUpdate`, `Papers.arxiv_2506_19478.distQLearningStep`,
  `Papers.arxiv_2506_19478.addqTargetMixture`, `Papers.arxiv_2506_19478.addqStep`:
  tabular scalar and distributional Q-learning, double Q-learning, clipped Q-learning, and ADDQ
  update operators.
* `Papers.arxiv_2506_19478.returnVariance`, `Papers.arxiv_2506_19478.besselReturnVariance`,
  `Papers.arxiv_2506_19478.symReturnVariance`, `Papers.arxiv_2506_19478.stateAvgVariance`,
  `Papers.arxiv_2506_19478.relReturnVariance`, `Papers.arxiv_2506_19478.adaptiveBeta`:
  local variance-ratio uncertainty estimators and the exemplary three-bin adaptive weight rule.

## Source correspondence

* Section 2.3 & `\label{alg:CDRL}` (`main.tex`, lines 314–342):
  `bootstrapMap`, `bootstrapPushforward`, `distBellmanOp`, `categoricalFamily`, `quantileFamily`,
  `distQLearningStep`.
* Sections 3.1–3.2, & `\label{adap_rule}` (`main.tex`, lines 376–510):
  `qLearningUpdate`, `doubleQLearningUpdate`, `sarsaDoubleBias`, `clippedDoubleBias`,
  `weightedDoubleQUpdate`, `addqTargetMixture`, `addqStep`, `returnVariance`,
  `besselReturnVariance`, `symReturnVariance`, `stateAvgVariance`, `relReturnVariance`,
  `adaptiveBeta`.
* Appendix D & `\label{eq:qrdqn loss}` (`main.tex`, lines 1432–1456): `quantileHuberLoss`.
* Appendix F Remark (`main.tex`, lines 1616–1626): `supCramerDistSq`, `supCramerDist`,
  `projDistBellmanOp`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for statement-level notes on
Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Distributional Bellman Operator, Parametrizations, and Supremum Cramér Metric -/

/-- Affine return-bootstrap map `b_{r,γ}(z) = r + γ z`. -/
def bootstrapMap (r γ z : ℝ) : ℝ := r + γ * z

/-- Definitional unfolding of `bootstrapMap`. -/
lemma bootstrapMap_def (r γ : ℝ) : bootstrapMap r γ = fun z ↦ r + γ * z := (rfl)

@[simp]
lemma bootstrapMap_apply (r γ z : ℝ) : bootstrapMap r γ z = r + γ * z := (rfl)

/-- Measure pushforward `b_{r,γ}#ν` under `z ↦ r + γ z`. -/
def bootstrapPushforward (r γ : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  ν.map (bootstrapMap r γ)

/-- Definitional unfolding of `bootstrapPushforward`. -/
lemma bootstrapPushforward_def (r γ : ℝ) (ν : Measure ℝ) :
    bootstrapPushforward r γ ν = ν.map (fun z ↦ r + γ * z) := (rfl)

/-- Pushforward of a probability measure under `b_{r,γ}` is a probability measure. -/
instance instIsProbabilityMeasureBootstrapPushforward (r γ : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (bootstrapPushforward r γ ν) :=
  ⟨by rw [bootstrapPushforward_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

/-- Categorical measure family `F_{C,m+1} = { ∑_i p_i δ_{θ_i} | p ∈ Δ^m }`. -/
def categoricalFamily {m : ℕ} (θ : Fin (m + 1) → ℝ) : Set (Measure ℝ) :=
  Set.range (categoricalSupportMeasure θ)

/-- Definitional unfolding of `categoricalFamily`. -/
lemma categoricalFamily_def {m : ℕ} (θ : Fin (m + 1) → ℝ) :
    categoricalFamily θ = Set.range (categoricalSupportMeasure θ) := (rfl)

lemma mem_categoricalFamily_iff {m : ℕ} {θ : Fin (m + 1) → ℝ} {ν : Measure ℝ} :
    ν ∈ categoricalFamily θ ↔ ∃ p : StdSimplex ℝ≥0 (Fin (m + 1)),
      categoricalSupportMeasure θ p = ν := by
  rw [categoricalFamily, Set.mem_range]

/-- Quantile measure family `F_{Q,m} = { (1/m) ∑_{i=1}^m δ_{θ_i} | θ ∈ ℝ^m }`. -/
def quantileFamily (m : ℕ) : Set (Measure ℝ) :=
  Set.range fun θ : Fin m → ℝ ↦ ∑ i : Fin m, ((m : ℝ≥0∞)⁻¹) • Measure.dirac (θ i)

/-- Definitional unfolding of `quantileFamily`. -/
lemma quantileFamily_def (m : ℕ) :
    quantileFamily m =
      Set.range fun θ : Fin m → ℝ ↦ ∑ i : Fin m, ((m : ℝ≥0∞)⁻¹) • Measure.dirac (θ i) := (rfl)

/-- Quantile Huber loss `ρ_τ^κ(u)`. -/
def quantileHuberLoss (τ κ u : ℝ) : ℝ :=
  |τ - if u < 0 then 1 else 0| *
    if |u| ≤ κ then (1 / 2) * u ^ 2 else κ * (|u| - (1 / 2) * κ)

/-- Definitional unfolding of `quantileHuberLoss`. -/
lemma quantileHuberLoss_def (τ κ u : ℝ) :
    quantileHuberLoss τ κ u =
      |τ - if u < 0 then 1 else 0| *
        if |u| ≤ κ then (1 / 2) * u ^ 2 else κ * (|u| - (1 / 2) * κ) := (rfl)

@[simp]
lemma quantileHuberLoss_zero (τ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    quantileHuberLoss τ κ 0 = 0 := by
  simp [quantileHuberLoss, hκ]

/-- Nonnegativity of `quantileHuberLoss` when `κ ≥ 0`. -/
theorem quantileHuberLoss_nonneg (τ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) :
    0 ≤ quantileHuberLoss τ κ u := by
  rw [quantileHuberLoss]
  refine mul_nonneg (abs_nonneg _) ?_
  split_ifs with h
  · positivity
  · push Not at h
    exact mul_nonneg hκ (by linarith)

section DistributionalBellman

variable {S A : Type*} [Fintype S] [MeasurableSpace S] [Fintype A]

/-- Distributional Bellman operator `(T^π η)(s, a)` pushing return distributions forward along
`z ↦ r + γ z` under `(r, s') ~ κ(s, a)` and `a' ~ π(s')`. -/
def distBellmanOp (κ : S → A → Measure (ℝ × S)) (π : S → PMF A) (γ : ℝ)
    (η : S × A → Measure ℝ) (sa : S × A) : Measure ℝ :=
  ∑ s' : S, ∑ a' : A, (π s' a') •
    (((rewardSubmeasure κ sa.1 sa.2 s').prod (η (s', a'))).map (fun rz : ℝ × ℝ ↦ rz.1 + γ * rz.2))

/-- Definitional unfolding of `distBellmanOp`. -/
lemma distBellmanOp_def (κ : S → A → Measure (ℝ × S)) (π : S → PMF A) (γ : ℝ)
    (η : S × A → Measure ℝ) (sa : S × A) :
    distBellmanOp κ π γ η sa =
      ∑ s' : S, ∑ a' : A, (π s' a') •
        (((rewardSubmeasure κ sa.1 sa.2 s').prod (η (s', a'))).map
          (fun rz : ℝ × ℝ ↦ rz.1 + γ * rz.2)) := (rfl)

/-- Categorical Cramér-projected distributional Bellman operator `(Π_C T^π η)(s, a)`. -/
def projDistBellmanOp {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (κ : S → A → Measure (ℝ × S)) (π : S → PMF A) (γ : ℝ)
    (η : S × A → Measure ℝ) (sa : S × A) : Measure ℝ :=
  categoricalCramerProj θ hθ (distBellmanOp κ π γ η sa)

/-- Definitional unfolding of `projDistBellmanOp`. -/
lemma projDistBellmanOp_def {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (κ : S → A → Measure (ℝ × S)) (π : S → PMF A) (γ : ℝ)
    (η : S × A → Measure ℝ) (sa : S × A) :
    projDistBellmanOp θ hθ κ π γ η sa =
      categoricalCramerProj θ hθ (distBellmanOp κ π γ η sa) := (rfl)

@[simp]
lemma projDistBellmanOp_mem_categoricalFamily {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (κ : S → A → Measure (ℝ × S)) (π : S → PMF A) (γ : ℝ)
    (η : S × A → Measure ℝ) (sa : S × A) :
    projDistBellmanOp θ hθ κ π γ η sa ∈ categoricalFamily θ :=
  ⟨categoricalCramerWeights θ hθ (distBellmanOp κ π γ η sa),
    (categoricalCramerProj_def θ hθ _).symm⟩

end DistributionalBellman

section SupCramerMetric

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Squared supremum Cramér distance `sup_{s, a} ℓ₂²(η(s, a), η'(s, a))` (`0` if `S × A` empty). -/
def supCramerDistSq (η η' : S × A → Measure ℝ) : ℝ := by
  classical
  exact if h : Nonempty (S × A) then
    let _ := h
    Finset.univ.sup' Finset.univ_nonempty (fun sa ↦ cramerDistSq (η sa) (η' sa))
  else 0

/-- Supremum Cramér distance `l̄₂(η, η') = sup_{s, a} ℓ₂(η(s, a), η'(s, a))`. -/
def supCramerDist (η η' : S × A → Measure ℝ) : ℝ := by
  classical
  exact if h : Nonempty (S × A) then
    let _ := h
    Finset.univ.sup' Finset.univ_nonempty (fun sa ↦ cramerDist (η sa) (η' sa))
  else 0

lemma supCramerDistSq_of_nonempty [h : Nonempty (S × A)] (η η' : S × A → Measure ℝ) :
    supCramerDistSq η η' =
      Finset.univ.sup' Finset.univ_nonempty (fun sa ↦ cramerDistSq (η sa) (η' sa)) := by
  simp only [supCramerDistSq, h, ↓reduceDIte]

lemma supCramerDist_of_nonempty [h : Nonempty (S × A)] (η η' : S × A → Measure ℝ) :
    supCramerDist η η' =
      Finset.univ.sup' Finset.univ_nonempty (fun sa ↦ cramerDist (η sa) (η' sa)) := by
  simp only [supCramerDist, h, ↓reduceDIte]

lemma cramerDistSq_le_supCramerDistSq (η η' : S × A → Measure ℝ) (sa : S × A) :
    cramerDistSq (η sa) (η' sa) ≤ supCramerDistSq η η' := by
  have _ : Nonempty (S × A) := ⟨sa⟩
  rw [supCramerDistSq_of_nonempty]
  exact Finset.le_sup' (fun p ↦ cramerDistSq (η p) (η' p)) (Finset.mem_univ sa)

lemma cramerDist_le_supCramerDist (η η' : S × A → Measure ℝ) (sa : S × A) :
    cramerDist (η sa) (η' sa) ≤ supCramerDist η η' := by
  have _ : Nonempty (S × A) := ⟨sa⟩
  rw [supCramerDist_of_nonempty]
  exact Finset.le_sup' (fun p ↦ cramerDist (η p) (η' p)) (Finset.mem_univ sa)

@[simp]
lemma supCramerDistSq_nonneg (η η' : S × A → Measure ℝ) : 0 ≤ supCramerDistSq η η' := by
  classical
  by_cases h : Nonempty (S × A)
  · obtain ⟨sa₀⟩ := h
    exact (cramerDistSq_nonneg _ _).trans (cramerDistSq_le_supCramerDistSq η η' sa₀)
  · simp [supCramerDistSq, h]

@[simp]
lemma supCramerDist_nonneg (η η' : S × A → Measure ℝ) : 0 ≤ supCramerDist η η' := by
  classical
  by_cases h : Nonempty (S × A)
  · obtain ⟨sa₀⟩ := h
    exact (cramerDist_nonneg _ _).trans (cramerDist_le_supCramerDist η η' sa₀)
  · simp [supCramerDist, h]

end SupCramerMetric

/-! ### 2. Scalar & Distributional Q-Learning, Double Q-Learning, and ADDQ Updates -/

section ScalarUpdates

variable {S A : Type*}

/-- Scalar Q-learning update at `(s, a)` given sample `(r, s')` and greedy action `zStar`. -/
def qLearningUpdate (α γ r : ℝ) (Q : S × A → ℝ) (sa : S × A) (s' : S) (zStar : A) : ℝ :=
  (1 - α) * Q sa + α * (r + γ * Q (s', zStar))

/-- Definitional unfolding of `qLearningUpdate`. -/
lemma qLearningUpdate_def (α γ r : ℝ) (Q : S × A → ℝ) (sa : S × A) (s' : S) (zStar : A) :
    qLearningUpdate α γ r Q sa s' zStar =
      (1 - α) * Q sa + α * (r + γ * Q (s', zStar)) := (rfl)

/-- Scalar double Q-learning update evaluating `QOther` at `zStar = argmax QSelf(s', ·)`. -/
def doubleQLearningUpdate (α γ r : ℝ) (QSelf QOther : S × A → ℝ) (sa : S × A)
    (s' : S) (zStar : A) : ℝ :=
  (1 - α) * QSelf sa + α * (r + γ * QOther (s', zStar))

/-- Definitional unfolding of `doubleQLearningUpdate`. -/
lemma doubleQLearningUpdate_def (α γ r : ℝ) (QSelf QOther : S × A → ℝ) (sa : S × A)
    (s' : S) (zStar : A) :
    doubleQLearningUpdate α γ r QSelf QOther sa s' zStar =
      (1 - α) * QSelf sa + α * (r + γ * QOther (s', zStar)) := (rfl)

/-- SARSA-trick bias term `b = α (γ QOther(s', z^*) - γ QSelf(s', z^*))` (`main.tex:390`). -/
def sarsaDoubleBias (α γ : ℝ) (QSelf QOther : S × A → ℝ) (s' : S) (zStar : A) : ℝ :=
  α * (γ * QOther (s', zStar) - γ * QSelf (s', zStar))

/-- Definitional unfolding of `sarsaDoubleBias`. -/
lemma sarsaDoubleBias_def (α γ : ℝ) (QSelf QOther : S × A → ℝ) (s' : S) (zStar : A) :
    sarsaDoubleBias α γ QSelf QOther s' zStar =
      α * (γ * QOther (s', zStar) - γ * QSelf (s', zStar)) := (rfl)

/-- Clipped Q-learning bias `b_clip = α min(γ QOther(s', z^*) - γ QSelf(s', z^*), 0)`. -/
def clippedDoubleBias (α γ : ℝ) (QSelf QOther : S × A → ℝ) (s' : S) (zStar : A) : ℝ :=
  α * min (γ * QOther (s', zStar) - γ * QSelf (s', zStar)) 0

/-- Definitional unfolding of `clippedDoubleBias`. -/
lemma clippedDoubleBias_def (α γ : ℝ) (QSelf QOther : S × A → ℝ) (s' : S) (zStar : A) :
    clippedDoubleBias α γ QSelf QOther s' zStar =
      α * min (γ * QOther (s', zStar) - γ * QSelf (s', zStar)) 0 := (rfl)

/-- Locally weighted double Q-learning update interpolating between QL (`β = 1`) and DQL (`β = 0`):
`(1 - α) QSelf(s, a) + α (r + γ (β QSelf(s', z^*) + (1 - β) QOther(s', z^*)))`. -/
def weightedDoubleQUpdate (α β γ r : ℝ) (QSelf QOther : S × A → ℝ) (sa : S × A)
    (s' : S) (zStar : A) : ℝ :=
  qLearningUpdate α γ r QSelf sa s' zStar + (1 - β) * sarsaDoubleBias α γ QSelf QOther s' zStar

/-- Exact SARSA-trick decomposition (`main.tex:388-396`): `doubleQLearningUpdate` equals
`qLearningUpdate + sarsaDoubleBias`, and `weightedDoubleQUpdate` interpolates `β = 1` (QL) to
`β = 0` (DQL). -/
theorem weightedDoubleQUpdate_eq_convex_target (α β γ r : ℝ) (QSelf QOther : S × A → ℝ)
    (sa : S × A) (s' : S) (zStar : A) :
    weightedDoubleQUpdate α β γ r QSelf QOther sa s' zStar =
      (1 - α) * QSelf sa +
        α * (r + γ * (β * QSelf (s', zStar) + (1 - β) * QOther (s', zStar))) := by
  simp only [weightedDoubleQUpdate, qLearningUpdate, sarsaDoubleBias]
  ring

@[simp]
theorem weightedDoubleQUpdate_one (α γ r : ℝ) (QSelf QOther : S × A → ℝ)
    (sa : S × A) (s' : S) (zStar : A) :
    weightedDoubleQUpdate α 1 γ r QSelf QOther sa s' zStar =
      qLearningUpdate α γ r QSelf sa s' zStar := by
  simp [weightedDoubleQUpdate]

@[simp]
theorem weightedDoubleQUpdate_zero (α γ r : ℝ) (QSelf QOther : S × A → ℝ)
    (sa : S × A) (s' : S) (zStar : A) :
    weightedDoubleQUpdate α 0 γ r QSelf QOther sa s' zStar =
      doubleQLearningUpdate α γ r QSelf QOther sa s' zStar := by
  rw [weightedDoubleQUpdate_eq_convex_target, doubleQLearningUpdate]
  ring

/-- Single-estimator distributional Q-learning update step. -/
def distQLearningStep (projF : Measure ℝ → Measure ℝ) (α γ r : ℝ)
    (η : S × A → Measure ℝ) (saUpd : S × A) (s' : S) (aStar : A)
    (sa : S × A) : Measure ℝ := by
  classical
  exact if sa = saUpd then
    ENNReal.ofReal (1 - α) • η sa +
      ENNReal.ofReal α • projF (bootstrapPushforward r γ (η (s', aStar)))
  else η sa

/-- ADDQ target mixture `ν = β ηSelf(s', a^*) + (1 - β) ηOther(s', a^*)`. -/
def addqTargetMixture (β : ℝ) (ηSelf ηOther : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - (1 - β)) • ηSelf + ENNReal.ofReal (1 - β) • ηOther

/-- Definitional unfolding of `addqTargetMixture`. -/
lemma addqTargetMixture_def (β : ℝ) (ηSelf ηOther : Measure ℝ) :
    addqTargetMixture β ηSelf ηOther =
      ENNReal.ofReal (1 - (1 - β)) • ηSelf + ENNReal.ofReal (1 - β) • ηOther := (rfl)

lemma addqTargetMixture_eq (β : ℝ) (ηSelf ηOther : Measure ℝ) :
    addqTargetMixture β ηSelf ηOther =
      ENNReal.ofReal β • ηSelf + ENNReal.ofReal (1 - β) • ηOther := by
  rw [addqTargetMixture, sub_sub_cancel]

/-- `addqTargetMixture` of two probability measures with `β ∈ [0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_addqTargetMixture {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (ηSelf ηOther : Measure ℝ) [IsProbabilityMeasure ηSelf] [IsProbabilityMeasure ηOther] :
    IsProbabilityMeasure (addqTargetMixture β ηSelf ηOther) :=
  isProbabilityMeasure_convexComb (by linarith) (by linarith)

@[simp]
lemma addqTargetMixture_one (ηSelf ηOther : Measure ℝ) :
    addqTargetMixture 1 ηSelf ηOther = ηSelf := by
  simp [addqTargetMixture_eq]

@[simp]
lemma addqTargetMixture_zero (ηSelf ηOther : Measure ℝ) :
    addqTargetMixture 0 ηSelf ηOther = ηOther := by
  simp [addqTargetMixture_eq]

/-- Tabular ADDQ update step updating `η^A` when `updA = true` and `η^B`
when `updA = false`. -/
def addqStep (projF : Measure ℝ → Measure ℝ) (updA : Bool) (α βA βB γ r : ℝ)
    (ηA ηB : S × A → Measure ℝ) (saUpd : S × A) (s' : S) (aStar bStar : A) :
    (S × A → Measure ℝ) × (S × A → Measure ℝ) := by
  classical
  exact if updA then
    (fun sa ↦ if sa = saUpd then
        ENNReal.ofReal (1 - α) • ηA sa +
          ENNReal.ofReal α • projF
            (bootstrapPushforward r γ (addqTargetMixture βA (ηA (s', aStar)) (ηB (s', aStar))))
      else ηA sa,
      ηB)
  else
    (ηA,
      fun sa ↦ if sa = saUpd then
        ENNReal.ofReal (1 - α) • ηB sa +
          ENNReal.ofReal α • projF
            (bootstrapPushforward r γ (addqTargetMixture βB (ηB (s', bStar)) (ηA (s', bStar))))
      else ηB sa)

@[simp]
lemma distQLearningStep_self (projF : Measure ℝ → Measure ℝ) (α γ r : ℝ)
    (η : S × A → Measure ℝ) (saUpd : S × A) (s' : S) (aStar : A) :
    distQLearningStep projF α γ r η saUpd s' aStar saUpd =
      ENNReal.ofReal (1 - α) • η saUpd +
        ENNReal.ofReal α • projF (bootstrapPushforward r γ (η (s', aStar))) := by
  classical
  simp [distQLearningStep]

@[simp]
lemma distQLearningStep_of_ne (projF : Measure ℝ → Measure ℝ) (α γ r : ℝ)
    (η : S × A → Measure ℝ) {saUpd sa : S × A} (hne : sa ≠ saUpd) (s' : S) (aStar : A) :
    distQLearningStep projF α γ r η saUpd s' aStar sa = η sa := by
  classical
  simp [distQLearningStep, hne]

@[simp]
lemma addqStep_fst_true_self (projF : Measure ℝ → Measure ℝ) (α βA βB γ r : ℝ)
    (ηA ηB : S × A → Measure ℝ) (saUpd : S × A) (s' : S) (aStar bStar : A) :
    (addqStep projF true α βA βB γ r ηA ηB saUpd s' aStar bStar).1 saUpd =
      ENNReal.ofReal (1 - α) • ηA saUpd +
        ENNReal.ofReal α • projF
          (bootstrapPushforward r γ (addqTargetMixture βA (ηA (s', aStar)) (ηB (s', aStar)))) := by
  classical
  simp [addqStep]

@[simp]
lemma addqStep_fst_true_of_ne (projF : Measure ℝ → Measure ℝ) (α βA βB γ r : ℝ)
    (ηA ηB : S × A → Measure ℝ) {saUpd sa : S × A} (hne : sa ≠ saUpd) (s' : S)
    (aStar bStar : A) :
    (addqStep projF true α βA βB γ r ηA ηB saUpd s' aStar bStar).1 sa = ηA sa := by
  classical
  simp [addqStep, hne]

@[simp]
lemma addqStep_snd_true (projF : Measure ℝ → Measure ℝ) (α βA βB γ r : ℝ)
    (ηA ηB : S × A → Measure ℝ) (saUpd : S × A) (s' : S) (aStar bStar : A) :
    (addqStep projF true α βA βB γ r ηA ηB saUpd s' aStar bStar).2 = ηB := by
  classical
  simp [addqStep]

@[simp]
lemma addqStep_fst_false (projF : Measure ℝ → Measure ℝ) (α βA βB γ r : ℝ)
    (ηA ηB : S × A → Measure ℝ) (saUpd : S × A) (s' : S) (aStar bStar : A) :
    (addqStep projF false α βA βB γ r ηA ηB saUpd s' aStar bStar).1 = ηA := by
  classical
  simp [addqStep]

@[simp]
lemma addqStep_snd_false_self (projF : Measure ℝ → Measure ℝ) (α βA βB γ r : ℝ)
    (ηA ηB : S × A → Measure ℝ) (saUpd : S × A) (s' : S) (aStar bStar : A) :
    (addqStep projF false α βA βB γ r ηA ηB saUpd s' aStar bStar).2 saUpd =
      ENNReal.ofReal (1 - α) • ηB saUpd +
        ENNReal.ofReal α • projF
          (bootstrapPushforward r γ (addqTargetMixture βB (ηB (s', bStar)) (ηA (s', bStar)))) := by
  classical
  simp [addqStep]

@[simp]
lemma addqStep_snd_false_of_ne (projF : Measure ℝ → Measure ℝ) (α βA βB γ r : ℝ)
    (ηA ηB : S × A → Measure ℝ) {saUpd sa : S × A} (hne : sa ≠ saUpd) (s' : S)
    (aStar bStar : A) :
    (addqStep projF false α βA βB γ r ηA ηB saUpd s' aStar bStar).2 sa = ηB sa := by
  classical
  simp [addqStep, hne]

lemma addqStep_fst_apply [DecidableEq S] [DecidableEq A] (projF : Measure ℝ → Measure ℝ)
    (updA : Bool) (α βA βB γ r : ℝ) (ηA ηB : S × A → Measure ℝ) (saUpd : S × A) (s' : S)
    (aStar bStar : A) (sa : S × A) :
    (addqStep projF updA α βA βB γ r ηA ηB saUpd s' aStar bStar).1 sa =
      let αA := if updA ∧ sa = saUpd then α else 0
      ENNReal.ofReal (1 - αA) • ηA sa +
        ENNReal.ofReal αA • projF
          (bootstrapPushforward r γ (addqTargetMixture βA (ηA (s', aStar)) (ηB (s', aStar)))) := by
  classical
  rcases updA with _ | _ <;> by_cases h : sa = saUpd <;> simp [addqStep, h]

lemma addqStep_snd_apply [DecidableEq S] [DecidableEq A] (projF : Measure ℝ → Measure ℝ)
    (updA : Bool) (α βA βB γ r : ℝ) (ηA ηB : S × A → Measure ℝ) (saUpd : S × A) (s' : S)
    (aStar bStar : A) (sa : S × A) :
    (addqStep projF updA α βA βB γ r ηA ηB saUpd s' aStar bStar).2 sa =
      let αB := if !updA ∧ sa = saUpd then α else 0
      ENNReal.ofReal (1 - αB) • ηB sa +
        ENNReal.ofReal αB • projF
          (bootstrapPushforward r γ (addqTargetMixture βB (ηB (s', bStar)) (ηA (s', bStar)))) := by
  classical
  rcases updA with _ | _ <;> by_cases h : sa = saUpd <;> simp [addqStep, h]

end ScalarUpdates

/-! ### 3. Local Return-Variance Ratios and Exemplary Adaptive Weight Rule -/

section AdaptiveWeights

/-- Return-distribution variance `∫ (z - ∫ w ∂ν)² ∂ν`. -/
def returnVariance (ν : Measure ℝ) : ℝ :=
  ∫ z, (z - ∫ w, w ∂ν) ^ 2 ∂ν

/-- Definitional unfolding of `returnVariance`. -/
lemma returnVariance_def (ν : Measure ℝ) :
    returnVariance ν = ∫ z, (z - ∫ w, w ∂ν) ^ 2 ∂ν := (rfl)

@[simp]
lemma returnVariance_nonneg (ν : Measure ℝ) : 0 ≤ returnVariance ν :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Bessel-rescaled variance `(n - 1)⁻¹ * returnVariance ν` on `n`-atom return distributions. -/
def besselReturnVariance (n : ℕ) (ν : Measure ℝ) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * returnVariance ν

/-- Definitional unfolding of `besselReturnVariance`. -/
lemma besselReturnVariance_def (n : ℕ) (ν : Measure ℝ) :
    besselReturnVariance n ν = ((n : ℝ) - 1)⁻¹ * returnVariance ν := (rfl)

/-- Symmetric pair variance `S²_{s,a} = (1/2) (V(η^A(s, a)) + V(η^B(s, a)))` (`main.tex:491`). -/
def symReturnVariance {S A : Type*} (V : Measure ℝ → ℝ) (ηA ηB : S × A → Measure ℝ)
    (s : S) (a : A) : ℝ :=
  (1 / 2) * (V (ηA (s, a)) + V (ηB (s, a)))

/-- Definitional unfolding of `symReturnVariance`. -/
lemma symReturnVariance_def {S A : Type*} (V : Measure ℝ → ℝ) (ηA ηB : S × A → Measure ℝ)
    (s : S) (a : A) :
    symReturnVariance V ηA ηB s a = (1 / 2) * (V (ηA (s, a)) + V (ηB (s, a))) := (rfl)

/-- State-averaged variance `S²_s = (1 / |A|) ∑_{a ∈ A} S²_{s,a}` (`main.tex:492`). -/
def stateAvgVariance {S A : Type*} [Fintype A] (V : Measure ℝ → ℝ) (ηA ηB : S × A → Measure ℝ)
    (s : S) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a : A, symReturnVariance V ηA ηB s a

/-- Definitional unfolding of `stateAvgVariance`. -/
lemma stateAvgVariance_def {S A : Type*} [Fintype A] (V : Measure ℝ → ℝ)
    (ηA ηB : S × A → Measure ℝ) (s : S) :
    stateAvgVariance V ηA ηB s =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, symReturnVariance V ηA ηB s a := (rfl)

/-- Relative action variance `S²_rel(s, a) = S²_{s,a} / S²_s` (`1` if `S²_s = 0` so balanced
zero-variance actions receive neutral weight `0.5`, guarding `/ 0`; `main.tex:493`). -/
def relReturnVariance {S A : Type*} [Fintype A] (V : Measure ℝ → ℝ)
    (ηA ηB : S × A → Measure ℝ) (s : S) (a : A) : ℝ :=
  if stateAvgVariance V ηA ηB s = 0 then 1
  else symReturnVariance V ηA ηB s a / stateAvgVariance V ηA ηB s

/-- Definitional unfolding of `relReturnVariance`. -/
lemma relReturnVariance_def {S A : Type*} [Fintype A] (V : Measure ℝ → ℝ)
    (ηA ηB : S × A → Measure ℝ) (s : S) (a : A) :
    relReturnVariance V ηA ηB s a =
      if stateAvgVariance V ηA ηB s = 0 then 1
      else symReturnVariance V ηA ηB s a / stateAvgVariance V ηA ηB s := (rfl)

/-- Scale invariance of `relReturnVariance`: multiplying `V` by any nonzero constant `c ≠ 0`
(in particular Bessel's `(n - 1)⁻¹` for `n ≥ 2`) leaves `relReturnVariance` unchanged. -/
theorem relReturnVariance_const_mul {S A : Type*} [Fintype A] (V : Measure ℝ → ℝ)
    {c : ℝ} (hc : c ≠ 0) (ηA ηB : S × A → Measure ℝ) (s : S) (a : A) :
    relReturnVariance (fun ν ↦ c * V ν) ηA ηB s a = relReturnVariance V ηA ηB s a := by
  have hsym : ∀ a', symReturnVariance (fun ν ↦ c * V ν) ηA ηB s a' =
      c * symReturnVariance V ηA ηB s a' := fun a' ↦ by
    simp only [symReturnVariance]; ring
  have havg : stateAvgVariance (fun ν ↦ c * V ν) ηA ηB s =
      c * stateAvgVariance V ηA ηB s := by
    simp only [stateAvgVariance, hsym, ← Finset.mul_sum]; ring
  simp only [relReturnVariance, hsym, havg, mul_eq_zero, hc, false_or]
  split_ifs with h0
  · rfl
  · exact mul_div_mul_left _ _ hc

/-- Symmetry of `relReturnVariance` under swapping `ηA` and `ηB`. -/
theorem relReturnVariance_comm {S A : Type*} [Fintype A] (V : Measure ℝ → ℝ)
    (ηA ηB : S × A → Measure ℝ) (s : S) (a : A) :
    relReturnVariance V ηB ηA s a = relReturnVariance V ηA ηB s a := by
  have hsym : ∀ a', symReturnVariance V ηB ηA s a' = symReturnVariance V ηA ηB s a' := fun a' ↦ by
    simp only [symReturnVariance, add_comm]
  have havg : stateAvgVariance V ηB ηA s = stateAvgVariance V ηA ηB s := by
    simp only [stateAvgVariance, hsym]
  simp only [relReturnVariance, hsym, havg]

/-- Exemplary three-bin adaptive weight rule `\label{adap_rule}` (`main.tex:502-508`). -/
def adaptiveBeta (relVar : ℝ) : ℝ :=
  if relVar < 3 / 4 then 3 / 4
  else if relVar ≤ 5 / 4 then 1 / 2
  else 1 / 4

/-- Definitional unfolding of `adaptiveBeta`. -/
lemma adaptiveBeta_def (relVar : ℝ) :
    adaptiveBeta relVar =
      if relVar < 3 / 4 then 3 / 4
      else if relVar ≤ 5 / 4 then 1 / 2
      else 1 / 4 := (rfl)

/-- Tight range `adaptiveBeta relVar ∈ [1/4, 3/4]`. -/
theorem adaptiveBeta_mem_Icc_tight (relVar : ℝ) :
    adaptiveBeta relVar ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  rw [adaptiveBeta]
  split_ifs <;> constructor <;> norm_num

/-- `adaptiveBeta` always lies in `[0, 1]`. -/
theorem adaptiveBeta_mem_Icc (relVar : ℝ) :
    adaptiveBeta relVar ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := adaptiveBeta_mem_Icc_tight relVar
  exact ⟨by linarith, by linarith⟩

end AdaptiveWeights

end Papers.arxiv_2506_19478
