module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sturma, Michèle Wigger, "Typicality
   with Feedback", arXiv:2507.16384 (v1), https://arxiv.org/abs/2507.16384v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16384.FeedbackTypes
public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Integrated Sensing and Communication (ISAC) SDMC Model, Bayes Estimator, and Expurgation

Formalization of the Integrated Sensing and Communication (ISAC) system over a state-dependent
discrete memoryless channel (SDMC) with noiseless causal output feedback from Section 3 and
Appendix B of *Typicality with Feedback* (`arXiv:2507.16384v1`), under standard Lean axioms:

- **ISAC feedback codes and induced joint law**: `ISACCode` bundling adaptive message-dependent
  feedback strategies `encoder : Fin M → FeedbackStrategy X Y n`, block message decoder
  `decoder : (Fin n → Y) → Fin M`, and causal/block state estimator
  `estimator : (Fin n → X) → (Fin n → Y) → (Fin n → S)`; the augmented SDMC channel
  `augSDMCChannel` and lifted feedback strategy `liftFeedbackStrategy`; conditional trajectory
  distribution `isacCondPMF` (`P_{S^n, Y^n | M = m}`) and joint distribution `isacJointPMF`
  (`P_{M, S^n, Y^n}`).
- **Performance criteria and achievability (Definition 1)**: block average distortion
  `avgDistortion`, average decoding error probability `isacAvgError` ($P_e^{(n)}$), excess
  distortion probability `isacExcessDistProb` ($P_D^{(n)}$), message count `msgCount`, and the
  $(\varepsilon, \delta)$-achievability predicate `IsISACAchievable`.
- **Bayes optimal state estimator (`eq:shat`) and Chebyshev excess-distortion transfer**: posterior
  state distribution `postStatePMF` ($P_{S \mid XY}(\cdot \mid x, y)$), posterior Bayes risk
  `bayesStateRisk`, symbol-by-symbol optimal estimator `optimalStateEstimator` ($\hat{s}(x, y)$),
  its optimality (`optimalStateEstimator_isMin`, `optimalStateEstimator_post_isMin`,
  `isOptimalStateEstimator_expected_eq`), and the finite-blocklength Chebyshev transfer bound
  `isacExcessDistProb_optimalStateEstimator_le` replacing an arbitrary estimator by
  `optimalStateEstimator` at distortion slack $2\alpha$.
- **Message expurgation (`eq:subexp1`, `eq:cardMtilden`, Appendix B)**: the good-message subset
  `goodMessages` ($\tilde{\mathcal{M}}_n$) and the Markov cardinality lower bound
  `card_goodMessages_ge`.

## Main declarations

- `ISACCode`, `isacInputSeq`.
- `augSDMCChannel`, `augSDMCChannel_apply`, `liftFeedbackStrategy`, `isacCondPMF`,
  `isacCondPMF_apply`, `isacCondPMF_marginal_y`, `isacJointPMF`, `isacJointPMF_apply`.
- `avgDistortion`, `isacCodewordError`, `isacAvgError`, `isacCodewordExcessDist`,
  `isacExcessDistProb`, `msgCount`, `msgCount_pos`, `IsISACAchievable`.
- `postStatePMF`, `bayesStateRisk`, `optimalStateEstimator`, `optimalStateEstimator_isMin`,
  `optimalStateEstimator_post_isMin`, `isOptimalStateEstimator_expected_eq`.
- `isacExcessDistProb_optimalStateEstimator_le`.
- `isacCodewordBadProb`, `goodMessages`, `card_goodMessages_ge`.

## Source correspondence

In `main.tex` (`arXiv:2507.16384v1`):
- Section 3 setup (`main.tex:375-401`): `ISACCode`, `isacInputSeq`, `augSDMCChannel`,
  `liftFeedbackStrategy`, `isacCondPMF`, `isacJointPMF`, `avgDistortion`, `isacAvgError`,
  `isacExcessDistProb`.
- Definition 1 (`main.tex:404-412`, eqs. `ISACerror`–`ISACexcess`): `msgCount`,
  `IsISACAchievable`.
- Theorem 1 (`main.tex:414-424`, eq. `eq:shat`): `postStatePMF`, `bayesStateRisk`,
  `optimalStateEstimator`, `optimalStateEstimator_isMin`, `isOptimalStateEstimator_expected_eq`.
- Section 3.1 estimator replacement (`main.tex:437-442`):
  `isacExcessDistProb_optimalStateEstimator_le`.
- Expurgation (`main.tex:456-467`, eqs. `eq:subexp1`, `eq:cardMtilden`) and
  Appendix B (`app:D`, `main.tex:743-758`): `goodMessages`, `card_goodMessages_ge`.

## Formalization Notes

None for Section 3 definitions, `eq:shat`, or Appendix B.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory Filter

namespace Papers.arxiv_2507_16384

/-! ### ISAC feedback codes and induced joint distributions -/

section ISACSystem

/-- An `(n, M)` Integrated Sensing and Communication (ISAC) feedback code over input alphabet
`X`, output alphabet `Y`, and state alphabet `S`, consisting of a message-indexed family of causal
feedback strategies `encoder`, a block message decoder `decoder`, and a state sequence estimator
`estimator`. -/
@[ext, nolint defsWithUnderscore]
structure ISACCode (X Y S : Type*) (n M : ℕ) where
  /-- Message-dependent causal feedback encoding strategies `f_i^{(n)}(m, y^{i-1})`. -/
  encoder : Fin M → FeedbackStrategy X Y n
  /-- Block message decoder `g^{(n)}(y^n)`. -/
  decoder : (Fin n → Y) → Fin M
  /-- State sequence estimator `h^{(n)}(x^n, y^n)`. -/
  estimator : (Fin n → X) → (Fin n → Y) → (Fin n → S)

attribute [nolint defsWithUnderscore] ISACCode.encoder ISACCode.decoder ISACCode.estimator

/-- Channel input sequence `X^n(m, y^n)` generated by message `m` along output trajectory `y`. -/
@[expose, nolint defsWithUnderscore]
def isacInputSeq {X Y S : Type*} {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M)
    (y : Fin n → Y) : Fin n → X :=
  strategyInputs (C.encoder m) y

/-- Definitional unfolding of `isacInputSeq`. -/
lemma isacInputSeq_def {X Y S : Type*} {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M)
    (y : Fin n → Y) : isacInputSeq C m y = strategyInputs (C.encoder m) y := rfl

/-- Augmented SDMC transition kernel `P_{S, Y | X}(s, y | x) = P_S(s) P_{Y | X, S}(y | x, s)`
viewing the i.i.d. state and channel output together as a memoryless channel with input `X` and
output `S × Y`. -/
@[expose, nolint defsWithUnderscore]
def augSDMCChannel {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y) :
    DiscreteChannel X (S × Y) :=
  fun x ↦ pS.bind fun s ↦ (W s x).map fun y ↦ (s, y)

/-- Definitional unfolding of `augSDMCChannel`. -/
lemma augSDMCChannel_def {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y) :
    augSDMCChannel pS W = fun x ↦ pS.bind fun s ↦ (W s x).map fun y ↦ (s, y) := rfl

/-- Pointwise evaluation of `augSDMCChannel pS W x` at `(s, y)` equals `pS s * W s x y`. -/
@[simp, grind =]
theorem augSDMCChannel_apply {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y)
    (x : X) (s : S) (y : Y) :
    augSDMCChannel pS W x (s, y) = pS s * W s x y := by
  classical
  rw [augSDMCChannel_def, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.map_apply, tsum_eq_single y] <;> [simp; (intro y' hy'; simp [hy'.symm])]
  · intro s' hs'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hs'.symm], mul_zero]

/-- Projecting `augSDMCChannel pS W x` onto the second coordinate recovers the state-averaged
marginal channel `marginalStateChannel pS W x`. -/
@[simp, grind =]
theorem map_snd_augSDMCChannel {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y)
    (x : X) : (augSDMCChannel pS W x).map Prod.snd = marginalStateChannel pS W x := by
  rw [augSDMCChannel_def, marginalStateChannel_def, PMF.map_bind]
  congr 1; funext s
  rw [PMF.map_comp, show Prod.snd ∘ (fun y : Y ↦ (s, y)) = (id : Y → Y) from rfl, PMF.map_id]

/-- Lift of a causal feedback strategy `h : FeedbackStrategy X Y n` to `S × Y` outputs by
projecting onto the observed `Y` coordinates. -/
@[expose, nolint defsWithUnderscore]
def liftFeedbackStrategy {X Y S : Type*} {n : ℕ} (h : FeedbackStrategy X Y n) :
    FeedbackStrategy X (S × Y) n :=
  fun i sy ↦ h i (fun j ↦ (sy j).2)

/-- Definitional unfolding of `liftFeedbackStrategy`. -/
lemma liftFeedbackStrategy_def {X Y S : Type*} {n : ℕ} (h : FeedbackStrategy X Y n) :
    liftFeedbackStrategy (S := S) h = fun i sy ↦ h i (fun j ↦ (sy j).2) := rfl

/-- Pointwise evaluation of `liftFeedbackStrategy`. -/
@[simp, grind =]
theorem liftFeedbackStrategy_apply {X Y S : Type*} {n : ℕ} (h : FeedbackStrategy X Y n)
    (i : Fin n) (sy : Fin i.1 → S × Y) :
    liftFeedbackStrategy h i sy = h i (fun j ↦ (sy j).2) := rfl

/-- Input sequence produced by `liftFeedbackStrategy h` along `(s, y)` depends only on `y`. -/
@[simp, grind =]
theorem strategyInputs_liftFeedbackStrategy {X Y S : Type*} {n : ℕ}
    (h : FeedbackStrategy X Y n) (sy : Fin n → S × Y) :
    strategyInputs (liftFeedbackStrategy h) sy = strategyInputs h (fun j ↦ (sy j).2) := by
  ext i
  rw [strategyInputs_def, liftFeedbackStrategy_apply, strategyInputs_def]

/-- Conditional probability mass function `P_{S^n, Y^n | M = m}` on `(Fin n → S) × (Fin n → Y)`
induced by transmitting message `m` using ISAC code `C` over SDMC `(pS, W)` with noiseless
output feedback. -/
@[expose, nolint defsWithUnderscore]
def isacCondPMF {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M) :
    PMF ((Fin n → S) × (Fin n → Y)) :=
  (feedbackOutputPMF (augSDMCChannel pS W) (liftFeedbackStrategy (C.encoder m))).map
    (fun sy ↦ (fun i ↦ (sy i).1, fun i ↦ (sy i).2))

/-- Definitional unfolding of `isacCondPMF`. -/
lemma isacCondPMF_def {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M) :
    isacCondPMF pS W C m =
      (feedbackOutputPMF (augSDMCChannel pS W) (liftFeedbackStrategy (C.encoder m))).map
        (fun sy ↦ (fun i ↦ (sy i).1, fun i ↦ (sy i).2)) := rfl

/-- Pointwise evaluation of `isacCondPMF pS W C m (s, y)`:
`P_S^{\otimes n}(s^n) \prod_{i=1}^n P_{Y|XS}(y_i | x_i(m, y^{i-1}), s_i)`. -/
@[simp, grind =]
theorem isacCondPMF_apply {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M)
    (s : Fin n → S) (y : Fin n → Y) :
    isacCondPMF pS W C m (s, y) =
      PMF.pi (fun _ : Fin n ↦ pS) s * ∏ i : Fin n, W (s i) (isacInputSeq C m y i) (y i) := by
  let sy₀ : Fin n → S × Y := fun i ↦ (s i, y i)
  rw [isacCondPMF_def, PMF.map_apply, tsum_eq_single sy₀]
  · simp only [sy₀, ↓reduceIte, feedbackOutputPMF_apply, strategyInputs_liftFeedbackStrategy]
    have hprod : (∏ i : Fin n,
        augSDMCChannel pS W (strategyInputs (C.encoder m) y i) (s i, y i)) =
        ∏ i : Fin n, (pS (s i) * W (s i) (isacInputSeq C m y i) (y i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [augSDMCChannel_apply, isacInputSeq_def]
    rw [hprod, Finset.prod_mul_distrib, PMF.pi_apply]
  · intro sy hsy
    have hne : (s, y) ≠ (fun i ↦ (sy i).1, fun i ↦ (sy i).2) := fun h ↦ by
      apply hsy
      ext i
      · exact (congrFun (Prod.mk.inj h).1 i).symm
      · exact (congrFun (Prod.mk.inj h).2 i).symm
    split_ifs with heq
    · exact False.elim (hne heq)
    · rfl

/-- Real-valued pointwise evaluation of `isacCondPMF pS W C m (s, y)`. -/
theorem toReal_isacCondPMF_apply {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M)
    (s : Fin n → S) (y : Fin n → Y) :
    (isacCondPMF pS W C m (s, y)).toReal =
      (PMF.pi (fun _ : Fin n ↦ pS) s).toReal *
        ∏ i : Fin n, (W (s i) (isacInputSeq C m y i) (y i)).toReal := by
  rw [isacCondPMF_apply pS W C m s y, ENNReal.toReal_mul, ENNReal.toReal_prod]

/-- Marginalizing `isacCondPMF pS W C m` over `s : Fin n → S` yields the output trajectory PMF
`feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m)`. -/
theorem isacCondPMF_marginal_y {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M)
    (y : Fin n → Y) :
    ∑ s : Fin n → S, isacCondPMF pS W C m (s, y) =
      feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y := by
  have hterm : ∀ s : Fin n → S,
      isacCondPMF pS W C m (s, y) =
        ∏ i : Fin n, (pS (s i) * W (s i) (strategyInputs (C.encoder m) y i) (y i)) :=
    fun s ↦ by
      rw [isacCondPMF_apply, PMF.pi_apply, ← Finset.prod_mul_distrib, isacInputSeq_def]
  simp_rw [hterm]
  rw [← Fintype.prod_sum
      (fun (i : Fin n) (s_i : S) ↦ pS s_i * W s_i (strategyInputs (C.encoder m) y i) (y i)),
    feedbackOutputPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [marginalStateChannel_apply_fintype]

/-- Second coordinate marginal of `isacCondPMF pS W C m` is
`feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m)`. -/
@[simp, grind =]
theorem map_snd_isacCondPMF {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M) :
    (isacCondPMF pS W C m).map Prod.snd =
      feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) := by
  rw [PMF.map_snd_eq_iff_fintype]
  exact isacCondPMF_marginal_y pS W C m

/-- Joint probability mass function `P_{M, S^n, Y^n}` of a uniformly distributed message
`M ~ Unif(Fin M)` (`NeZero M`) and the induced state-output trajectories `(S^n, Y^n)`. -/
@[expose, nolint defsWithUnderscore]
def isacJointPMF {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} [NeZero M] (C : ISACCode X Y S n M) :
    PMF (Fin M × (Fin n → S) × (Fin n → Y)) :=
  (PMF.uniformFintype (Fin M)).bind fun m ↦ (isacCondPMF pS W C m).map fun sy ↦ (m, sy)

/-- Definitional unfolding of `isacJointPMF`. -/
lemma isacJointPMF_def {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} [NeZero M] (C : ISACCode X Y S n M) :
    isacJointPMF pS W C =
      (PMF.uniformFintype (Fin M)).bind fun m ↦ (isacCondPMF pS W C m).map fun sy ↦ (m, sy) :=
  rfl

/-- Pointwise evaluation of `isacJointPMF pS W C (m, s, y)`. -/
@[simp, grind =]
theorem isacJointPMF_apply {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} [NeZero M] (C : ISACCode X Y S n M)
    (m : Fin M) (s : Fin n → S) (y : Fin n → Y) :
    isacJointPMF pS W C (m, s, y) = (M : ℝ≥0∞)⁻¹ * isacCondPMF pS W C m (s, y) := by
  rw [isacJointPMF_def pS W C, PMF.bind_apply, tsum_eq_single m]
  · rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply, tsum_eq_single (s, y)]
    · simp
    · intro sy hsy
      have hne : (m, s, y) ≠ (m, sy) := fun h ↦ hsy (Prod.mk.inj h).2.symm
      simp [hne]
  · intro m' hm'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun sy ↦ by simp [hm'.symm], mul_zero]

/-- Real-valued pointwise evaluation of `isacJointPMF pS W C (m, s, y)`. -/
theorem toReal_isacJointPMF_apply {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} [NeZero M] (C : ISACCode X Y S n M)
    (m : Fin M) (s : Fin n → S) (y : Fin n → Y) :
    (isacJointPMF pS W C (m, s, y)).toReal =
      (M : ℝ)⁻¹ * (isacCondPMF pS W C m (s, y)).toReal := by
  rw [isacJointPMF_apply pS W C m s y,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end ISACSystem

/-! ### Distortion, error criteria, and $(\varepsilon, \delta)$-achievability (Definition 1) -/

section Achievability

/-- Block average per-symbol distortion
`\mathrm{dist}^n(\hat{s}^n, s^n) = \frac{1}{n} \sum_{i=1}^n d(\hat{s}_i, s_i)`. -/
@[expose, nolint defsWithUnderscore]
def avgDistortion {S : Type*} {n : ℕ} (d : S → S → ℝ) (sHat s : Fin n → S) : ℝ :=
  (∑ i : Fin n, d (sHat i) (s i)) / (n : ℝ)

/-- Definitional unfolding of `avgDistortion`. -/
lemma avgDistortion_def {S : Type*} {n : ℕ} (d : S → S → ℝ) (sHat s : Fin n → S) :
    avgDistortion d sHat s = (∑ i : Fin n, d (sHat i) (s i)) / (n : ℝ) := rfl

/-- Conditional decoding error probability `P(\hat{M} ≠ m | M = m)` for message `m : Fin M`. -/
@[expose, nolint defsWithUnderscore]
def isacCodewordError {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M) : ℝ :=
  ∑ sy : (Fin n → S) × (Fin n → Y),
    if C.decoder sy.2 ≠ m then (isacCondPMF pS W C m sy).toReal else 0

/-- Definitional unfolding of `isacCodewordError`. -/
lemma isacCodewordError_def {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M) :
    isacCodewordError pS W C m =
      ∑ sy : (Fin n → S) × (Fin n → Y),
        if C.decoder sy.2 ≠ m then (isacCondPMF pS W C m sy).toReal else 0 := rfl

/-- Conditional excess-distortion probability `P(\mathrm{dist}^n(\hat{S}^n, S^n) > D | M = m)`
for message `m : Fin M`. -/
@[expose, nolint defsWithUnderscore]
def isacCodewordExcessDist {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) (m : Fin M) : ℝ :=
  ∑ sy : (Fin n → S) × (Fin n → Y),
    if D < avgDistortion d (C.estimator (isacInputSeq C m sy.2) sy.2) sy.1 then
      (isacCondPMF pS W C m sy).toReal
    else 0

/-- Definitional unfolding of `isacCodewordExcessDist`. -/
lemma isacCodewordExcessDist_def {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) (m : Fin M) :
    isacCodewordExcessDist pS W d C D m =
      ∑ sy : (Fin n → S) × (Fin n → Y),
        if D < avgDistortion d (C.estimator (isacInputSeq C m sy.2) sy.2) sy.1 then
          (isacCondPMF pS W C m sy).toReal
        else 0 := rfl

/-- Average probability of decoding error `P_e^{(n)} = P(\hat{M} ≠ M)` under uniform message
prior. -/
@[expose, nolint defsWithUnderscore]
def isacAvgError {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) : ℝ :=
  (∑ m : Fin M, isacCodewordError pS W C m) / (M : ℝ)

/-- Definitional unfolding of `isacAvgError`. -/
lemma isacAvgError_def {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) :
    isacAvgError pS W C = (∑ m : Fin M, isacCodewordError pS W C m) / (M : ℝ) := rfl

/-- Excess state-distortion probability `P_D^{(n)} = P(\mathrm{dist}^n(\hat{S}^n, S^n) > D)`
under uniform message prior. -/
@[expose, nolint defsWithUnderscore]
def isacExcessDistProb {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) : ℝ :=
  (∑ m : Fin M, isacCodewordExcessDist pS W d C D m) / (M : ℝ)

/-- Definitional unfolding of `isacExcessDistProb`. -/
lemma isacExcessDistProb_def {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) :
    isacExcessDistProb pS W d C D =
      (∑ m : Fin M, isacCodewordExcessDist pS W d C D m) / (M : ℝ) := rfl

/-- Joint-PMF sum representation of `isacAvgError` when `NeZero M`. -/
theorem isacAvgError_eq_sum_joint {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} [NeZero M] (C : ISACCode X Y S n M) :
    isacAvgError pS W C =
      ∑ z : Fin M × (Fin n → S) × (Fin n → Y),
        if C.decoder z.2.2 ≠ z.1 then (isacJointPMF pS W C z).toReal else 0 := by
  rw [isacAvgError_def pS W C, div_eq_inv_mul, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [isacCodewordError_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sy _ ↦ ?_
  split_ifs
  · rw [toReal_isacJointPMF_apply]
  · simp

/-- Joint-PMF sum representation of `isacExcessDistProb` when `NeZero M`. -/
theorem isacExcessDistProb_eq_sum_joint {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} [NeZero M]
    (C : ISACCode X Y S n M) (D : ℝ) :
    isacExcessDistProb pS W d C D =
      ∑ z : Fin M × (Fin n → S) × (Fin n → Y),
        if D < avgDistortion d (C.estimator (isacInputSeq C z.1 z.2.2) z.2.2) z.2.1 then
          (isacJointPMF pS W C z).toReal
        else 0 := by
  rw [isacExcessDistProb_def pS W d C D, div_eq_inv_mul, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [isacCodewordExcessDist_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sy _ ↦ ?_
  split_ifs
  · rw [toReal_isacJointPMF_apply]
  · simp

/-- Each codeword decoding error probability is nonnegative. -/
theorem isacCodewordError_nonneg {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M) :
    0 ≤ isacCodewordError pS W C m := by
  rw [isacCodewordError_def pS W C m]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Each codeword decoding error probability is at most `1`. -/
theorem isacCodewordError_le_one {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) (m : Fin M) :
    isacCodewordError pS W C m ≤ 1 := by
  refine (Finset.sum_le_sum fun sy _ ↦ ?_).trans_eq (isacCondPMF pS W C m).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Average decoding error probability is nonnegative. -/
theorem isacAvgError_nonneg {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) :
    0 ≤ isacAvgError pS W C := by
  rw [isacAvgError_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ isacCodewordError_nonneg pS W C m)
    (Nat.cast_nonneg M)

/-- Average decoding error probability is at most `1`. -/
theorem isacAvgError_le_one {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {n M : ℕ} (C : ISACCode X Y S n M) :
    isacAvgError pS W C ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [isacAvgError_def]
  · rw [isacAvgError_def, div_le_one (Nat.cast_pos.mpr hM)]
    calc ∑ m : Fin M, isacCodewordError pS W C m
        ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ isacCodewordError_le_one pS W C m
      _ = (M : ℝ) := by simp

/-- Each codeword excess-distortion probability is nonnegative. -/
theorem isacCodewordExcessDist_nonneg {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) (m : Fin M) :
    0 ≤ isacCodewordExcessDist pS W d C D m := by
  rw [isacCodewordExcessDist_def pS W d C D m]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Each codeword excess-distortion probability is at most `1`. -/
theorem isacCodewordExcessDist_le_one {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) (m : Fin M) :
    isacCodewordExcessDist pS W d C D m ≤ 1 := by
  refine (Finset.sum_le_sum fun sy _ ↦ ?_).trans_eq (isacCondPMF pS W C m).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Excess distortion probability `isacExcessDistProb` is nonnegative. -/
theorem isacExcessDistProb_nonneg {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) :
    0 ≤ isacExcessDistProb pS W d C D := by
  rw [isacExcessDistProb_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ isacCodewordExcessDist_nonneg pS W d C D m)
    (Nat.cast_nonneg M)

/-- Excess distortion probability `isacExcessDistProb` is at most `1`. -/
theorem isacExcessDistProb_le_one {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) :
    isacExcessDistProb pS W d C D ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [isacExcessDistProb_def]
  · rw [isacExcessDistProb_def, div_le_one (Nat.cast_pos.mpr hM)]
    calc ∑ m : Fin M, isacCodewordExcessDist pS W d C D m
        ≤ ∑ _m : Fin M, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ isacCodewordExcessDist_le_one pS W d C D m
      _ = (M : ℝ) := by simp

/-- Message alphabet size `\lfloor 2^{nR} \rfloor` at blocklength `n` and rate `R`. -/
@[expose, nolint defsWithUnderscore]
def msgCount (n : ℕ) (R : ℝ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))

/-- Definitional unfolding of `msgCount`. -/
lemma msgCount_def (n : ℕ) (R : ℝ) :
    msgCount n R = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := rfl

/-- For every blocklength `n` and nonnegative rate `0 ≤ R`, `0 < msgCount n R`. -/
theorem msgCount_pos {n : ℕ} {R : ℝ} (hR : 0 ≤ R) : 0 < msgCount n R := by
  rw [msgCount_def, Nat.floor_pos]
  exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR)

/-- **Definition 1 (`main.tex:404-412`)**: a rate-distortion pair `(R, D)` with `0 ≤ R` is
`(ε, δ)`-achievable over SDMC `(pS, W)` with distortion measure `d` if there exists a sequence of
`(n, \lfloor 2^{nR} \rfloor)` ISAC feedback codes `C n` satisfying
`\limsup_{n \to \infty} P_e^{(n)} ≤ ε` and `\limsup_{n \to \infty} P_D^{(n)} ≤ δ`. -/
@[expose, nolint defsWithUnderscore]
def IsISACAchievable {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) (ε δ R D : ℝ) : Prop :=
  0 ≤ R ∧ ∃ C : ∀ n : ℕ, ISACCode X Y S n (msgCount n R),
    Filter.limsup (fun n : ℕ ↦ isacAvgError pS W (C n)) atTop ≤ ε ∧
      Filter.limsup (fun n : ℕ ↦ isacExcessDistProb pS W d (C n) D) atTop ≤ δ

/-- Definitional unfolding of `IsISACAchievable`. -/
lemma isISACAchievable_def {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) (ε δ R D : ℝ) :
    IsISACAchievable pS W d ε δ R D =
      (0 ≤ R ∧ ∃ C : ∀ n : ℕ, ISACCode X Y S n (msgCount n R),
        Filter.limsup (fun n : ℕ ↦ isacAvgError pS W (C n)) atTop ≤ ε ∧
          Filter.limsup (fun n : ℕ ↦ isacExcessDistProb pS W d (C n) D) atTop ≤ δ) := rfl

/-- Equivalence characterization of `IsISACAchievable`. -/
@[simp, grind =]
theorem isISACAchievable_iff {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) (ε δ R D : ℝ) :
    IsISACAchievable pS W d ε δ R D ↔
      0 ≤ R ∧ ∃ C : ∀ n : ℕ, ISACCode X Y S n (msgCount n R),
        Filter.limsup (fun n : ℕ ↦ isacAvgError pS W (C n)) atTop ≤ ε ∧
          Filter.limsup (fun n : ℕ ↦ isacExcessDistProb pS W d (C n) D) atTop ≤ δ := Iff.rfl

end Achievability

/-! ### Posterior state law and Bayes optimal state estimator (`eq:shat`) -/

section OptimalEstimator

/-- Single-letter posterior state distribution `P_{S | X, Y}(\cdot | x, y)` given input `x` and
output `y`, defined as `(pS s * W s x y) / marginalStateChannel pS W x y` when the denominator is
nonzero and `pS` on null `(x, y)` pairs. -/
@[expose, nolint defsWithUnderscore]
def postStatePMF {X Y S : Type*} [Fintype S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (x : X) (y : Y) : PMF S :=
  if h : marginalStateChannel pS W x y = 0 then pS
  else
    PMF.ofFintype (fun s : S ↦ pS s * W s x y / marginalStateChannel pS W x y) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← marginalStateChannel_apply_fintype, ← div_eq_mul_inv]
      exact ENNReal.div_self h ((marginalStateChannel pS W x).apply_ne_top y))

/-- Definitional unfolding of `postStatePMF`. -/
lemma postStatePMF_def {X Y S : Type*} [Fintype S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (x : X) (y : Y) :
    postStatePMF pS W x y =
      if h : marginalStateChannel pS W x y = 0 then pS
      else
        PMF.ofFintype (fun s : S ↦ pS s * W s x y / marginalStateChannel pS W x y) (by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← marginalStateChannel_apply_fintype, ← div_eq_mul_inv]
          exact ENNReal.div_self h ((marginalStateChannel pS W x).apply_ne_top y)) := rfl

/-- Evaluation of `postStatePMF` when `marginalStateChannel pS W x y ≠ 0`. -/
theorem postStatePMF_apply_of_ne_zero {X Y S : Type*} [Fintype S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {x : X} {y : Y}
    (h : marginalStateChannel pS W x y ≠ 0) (s : S) :
    postStatePMF pS W x y s = pS s * W s x y / marginalStateChannel pS W x y := by
  rw [postStatePMF_def]
  split_ifs with h0
  · exact False.elim (h h0)
  · rfl

/-- Evaluation of `postStatePMF` on null `(x, y)` pairs where
`marginalStateChannel pS W x y = 0`. -/
theorem postStatePMF_apply_of_eq_zero {X Y S : Type*} [Fintype S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) {x : X} {y : Y}
    (h : marginalStateChannel pS W x y = 0) (s : S) :
    postStatePMF pS W x y s = pS s := by
  rw [postStatePMF_def, dite_eq_left h]

/-- Unconditional joint-marginal identity
`P_{Y | X}(y | x) * P_{S | X, Y}(s | x, y) = P_S(s) * P_{Y | X, S}(y | x, s)`. -/
theorem marginalStateChannel_mul_postStatePMF {X Y S : Type*} [Fintype S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) (x : X) (y : Y) (s : S) :
    marginalStateChannel pS W x y * postStatePMF pS W x y s = pS s * W s x y := by
  by_cases h : marginalStateChannel pS W x y = 0
  · have hsum : ∑ s' : S, pS s' * W s' x y = 0 := by
      rwa [← marginalStateChannel_apply_fintype]
    have hterm : pS s * W s x y = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum) s (Finset.mem_univ s)
    rw [h, zero_mul, hterm]
  · rw [postStatePMF_apply_of_ne_zero pS W h s, mul_comm (marginalStateChannel pS W x y),
      div_eq_mul_inv, mul_assoc,
      ENNReal.inv_mul_cancel h ((marginalStateChannel pS W x).apply_ne_top y), mul_one]

/-- Real-valued joint-marginal identity
`P_{Y | X}(y | x) * P_{S | X, Y}(s | x, y) = P_S(s) * P_{Y | X, S}(y | x, s)`. -/
theorem toReal_marginalStateChannel_mul_postStatePMF {X Y S : Type*} [Fintype S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) (x : X) (y : Y) (s : S) :
    (marginalStateChannel pS W x y).toReal * (postStatePMF pS W x y s).toReal =
      (pS s).toReal * (W s x y).toReal := by
  have h := congrArg ENNReal.toReal (marginalStateChannel_mul_postStatePMF pS W x y s)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at h

/-- Conditional law factorization: given message `m` and output trajectory `y`, the state sequence
`S^n` is distributed as the product of single-letter posteriors
`PMF.pi (fun i ↦ postStatePMF pS W (isacInputSeq C m y i) (y i))`. -/
theorem isacCondPMF_eq_feedbackOutputPMF_mul_pi {X Y S : Type*} [Fintype S]
    [Fintype Y] (pS : PMF S) (W : S → DiscreteChannel X Y) {n M : ℕ}
    (C : ISACCode X Y S n M) (m : Fin M) (s : Fin n → S) (y : Fin n → Y) :
    isacCondPMF pS W C m (s, y) =
      feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y *
        PMF.pi (fun i : Fin n ↦ postStatePMF pS W (isacInputSeq C m y i) (y i)) s := by
  rw [feedbackOutputPMF_apply, PMF.pi_apply, ← Finset.prod_mul_distrib, isacCondPMF_apply,
    PMF.pi_apply, ← Finset.prod_mul_distrib, isacInputSeq_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (marginalStateChannel_mul_postStatePMF pS W
    (strategyInputs (C.encoder m) y i) (y i) (s i)).symm

/-- Real-valued conditional law factorization of `isacCondPMF`. -/
theorem toReal_isacCondPMF_eq_feedbackOutputPMF_mul_pi {X Y S : Type*} [Fintype S]
    [Fintype Y] (pS : PMF S) (W : S → DiscreteChannel X Y) {n M : ℕ}
    (C : ISACCode X Y S n M) (m : Fin M) (s : Fin n → S) (y : Fin n → Y) :
    (isacCondPMF pS W C m (s, y)).toReal =
      (feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y).toReal *
        (PMF.pi (fun i : Fin n ↦ postStatePMF pS W (isacInputSeq C m y i) (y i)) s).toReal := by
  rw [isacCondPMF_eq_feedbackOutputPMF_mul_pi pS W C m s y, ENNReal.toReal_mul]

/-- Unnormalized single-letter Bayes state risk
`\sum_{s \in S} P_S(s) P_{Y | X, S}(y | x, s) d(\hat{s}, s)` for reconstruction symbol
`sHat : S` given `(x, y)`. -/
@[expose, nolint defsWithUnderscore]
def bayesStateRisk {X Y S : Type*} [Fintype S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) (x : X) (y : Y) (sHat : S) : ℝ :=
  ∑ s : S, (pS s).toReal * (W s x y).toReal * d sHat s

/-- Definitional unfolding of `bayesStateRisk`. -/
lemma bayesStateRisk_def {X Y S : Type*} [Fintype S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) (x : X) (y : Y) (sHat : S) :
    bayesStateRisk pS W d x y sHat =
      ∑ s : S, (pS s).toReal * (W s x y).toReal * d sHat s := rfl

/-- Relationship between posterior expected distortion under `postStatePMF` and `bayesStateRisk`.
-/
theorem marginalStateChannel_mul_post_risk_eq_bayesStateRisk {X Y S : Type*} [Fintype S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) (x : X) (y : Y)
    (sHat : S) :
    (marginalStateChannel pS W x y).toReal *
        (∑ s : S, (postStatePMF pS W x y s).toReal * d sHat s) =
      bayesStateRisk pS W d x y sHat := by
  rw [Finset.mul_sum, bayesStateRisk_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc, toReal_marginalStateChannel_mul_postStatePMF]

/-- **Bayes optimal single-letter state estimator (`eq:shat`, `main.tex:422`)**:
`\hat{s}(x, y) \in \arg\min_{\hat{s} \in S} \sum_s P_{S|XY}(s|x,y) d(\hat{s}, s)`. -/
@[expose, nolint defsWithUnderscore]
def optimalStateEstimator {X Y S : Type*} [Fintype S] [Nonempty S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) (x : X) (y : Y) : S :=
  (Finset.exists_min_image Finset.univ (bayesStateRisk pS W d x y) Finset.univ_nonempty).choose

/-- Definitional unfolding of `optimalStateEstimator`. -/
lemma optimalStateEstimator_def {X Y S : Type*} [Fintype S] [Nonempty S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) (x : X) (y : Y) :
    optimalStateEstimator pS W d x y =
      (Finset.exists_min_image Finset.univ (bayesStateRisk pS W d x y)
        Finset.univ_nonempty).choose := rfl

/-- `optimalStateEstimator pS W d x y` minimizes `bayesStateRisk pS W d x y` over `s' : S`. -/
theorem optimalStateEstimator_isMin {X Y S : Type*} [Fintype S] [Nonempty S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) (x : X) (y : Y) (s' : S) :
    bayesStateRisk pS W d x y (optimalStateEstimator pS W d x y) ≤
      bayesStateRisk pS W d x y s' :=
  (Finset.exists_min_image Finset.univ (bayesStateRisk pS W d x y)
    Finset.univ_nonempty).choose_spec.2 s' (Finset.mem_univ s')

/-- `optimalStateEstimator pS W d x y` minimizes posterior expected distortion
`\sum_s P_{S|XY}(s|x,y) d(\hat{s}, s)` whenever `P_{Y|X}(y|x) ≠ 0`. -/
theorem optimalStateEstimator_post_isMin {X Y S : Type*} [Fintype S] [Nonempty S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {x : X} {y : Y}
    (hy : marginalStateChannel pS W x y ≠ 0) (s' : S) :
    (∑ s : S, (postStatePMF pS W x y s).toReal * d (optimalStateEstimator pS W d x y) s) ≤
      ∑ s : S, (postStatePMF pS W x y s).toReal * d s' s := by
  have hpos : 0 < (marginalStateChannel pS W x y).toReal :=
    ENNReal.toReal_pos hy ((marginalStateChannel pS W x).apply_ne_top y)
  have hle := optimalStateEstimator_isMin pS W d x y s'
  rw [← marginalStateChannel_mul_post_risk_eq_bayesStateRisk,
    ← marginalStateChannel_mul_post_risk_eq_bayesStateRisk] at hle
  exact le_of_mul_le_mul_left hle hpos

/-- Any estimator `sHat : X → Y → S` minimizing posterior expected distortion
`\sum_s P_{S|XY}(s|x,y) d(\hat{s}, s)` achieves the exact same single-letter expected distortion
under `P_X P_S P_{Y|XS}` as `optimalStateEstimator pS W d`. -/
theorem isOptimalStateEstimator_expected_eq {X Y S : Type*} [Fintype X] [Fintype Y]
    [Fintype S] [Nonempty S] (pX : PMF X) (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) (sHat : X → Y → S)
    (hmin : ∀ x y s',
      (∑ s : S, (postStatePMF pS W x y s).toReal * d (sHat x y) s) ≤
        ∑ s : S, (postStatePMF pS W x y s).toReal * d s' s) :
    (∑ x : X, ∑ y : Y, ∑ s : S,
        (pX x).toReal * (pS s).toReal * (W s x y).toReal * d (sHat x y) s) =
      ∑ x : X, ∑ y : Y, ∑ s : S,
        (pX x).toReal * (pS s).toReal * (W s x y).toReal *
          d (optimalStateEstimator pS W d x y) s := by
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have heq_risk : bayesStateRisk pS W d x y (sHat x y) =
      bayesStateRisk pS W d x y (optimalStateEstimator pS W d x y) := by
    by_cases hy : marginalStateChannel pS W x y = 0
    · rw [← marginalStateChannel_mul_post_risk_eq_bayesStateRisk,
        ← marginalStateChannel_mul_post_risk_eq_bayesStateRisk, hy, ENNReal.toReal_zero,
        zero_mul, zero_mul]
    · refine le_antisymm ?_ (optimalStateEstimator_isMin pS W d x y (sHat x y))
      rw [← marginalStateChannel_mul_post_risk_eq_bayesStateRisk,
        ← marginalStateChannel_mul_post_risk_eq_bayesStateRisk]
      exact mul_le_mul_of_nonneg_left (hmin x y (optimalStateEstimator pS W d x y))
        ENNReal.toReal_nonneg
  calc ∑ s : S, (pX x).toReal * (pS s).toReal * (W s x y).toReal * d (sHat x y) s
      = (pX x).toReal * bayesStateRisk pS W d x y (sHat x y) := by
          rw [bayesStateRisk_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = (pX x).toReal * bayesStateRisk pS W d x y (optimalStateEstimator pS W d x y) := by
          rw [heq_risk]
    _ = ∑ s : S, (pX x).toReal * (pS s).toReal * (W s x y).toReal *
          d (optimalStateEstimator pS W d x y) s := by
          rw [bayesStateRisk_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring

end OptimalEstimator

/-! ### Chebyshev excess-distortion transfer for `optimalStateEstimator` -/

section ChebyshevTransfer

private lemma piSplit_toReal {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (μ : ∀ i, PMF (α i)) (i : ι) (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1) :
    (PMF.pi μ ((Equiv.piSplitAt i α).symm (a, rest))).toReal =
      (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal
  rw [hk]

private lemma sum_pmfPi_eval_mul {α : Type*} [Fintype α] {n : ℕ} (μ : Fin n → PMF α)
    (g : Fin n → α → ℝ) (i : Fin n) :
    (∑ w : Fin n → α, (PMF.pi μ w).toReal * g i (w i)) =
      ∑ a : α, (μ i a).toReal * g i a := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi μ (eqv (a, rest))).toReal * g i (eqv (a, rest) i) =
        ((μ i a).toReal * g i a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_toReal μ i a rest]
      ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k : Fin n // k ≠ i} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

private lemma sum_pmfPi_pair_mul {α : Type*} [Fintype α] {n : ℕ} (μ : Fin n → PMF α)
    {m m' : Fin n} (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin n → α, (PMF.pi μ c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ m a).toReal * (μ m' b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ ↦ α)).symm
  let j₀ : {j : Fin n // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin n // j ≠ m} → α),
      (PMF.pi μ (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m) (eqv1 (a, rest) m') =
        (μ m a).toReal *
          ((PMF.pi (fun j : {j // j ≠ m} ↦ μ j.1) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal μ m a rest]
      ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : Fin n // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : Fin n // j ≠ m} → α,
      (PMF.pi (fun j : {j // j ≠ m} ↦ μ j.1) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ m' b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun j : {j // j ≠ m} ↦ μ j.1) (eqv2 (b, rest2))).toReal *
            G a (eqv2 (b, rest2) j₀) =
          ((μ m' b).toReal * G a b) *
            (PMF.pi (fun k : {k // k ≠ j₀} ↦ μ k.1.1) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal (fun j : {j // j ≠ m} ↦ μ j.1) j₀ b rest2]
        ring
    simp_rw [hs2, ← Finset.mul_sum,
      (PMF.pi (fun k : {k // k ≠ j₀} ↦ μ k.1.1)).sum_toReal_eq_one, mul_one]
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pmfPi_centered_sq {α : Type*} [Fintype α] {n : ℕ} (μ : Fin n → PMF α)
    {g : Fin n → α → ℝ} (hmean : ∀ i : Fin n, ∑ a : α, (μ i a).toReal * g i a = 0) :
    (∑ w : Fin n → α, (PMF.pi μ w).toReal * (∑ i : Fin n, g i (w i)) ^ 2) =
      ∑ i : Fin n, ∑ a : α, (μ i a).toReal * (g i a) ^ 2 := by
  have hexp : ∀ w : Fin n → α,
      (PMF.pi μ w).toReal * (∑ i : Fin n, g i (w i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (PMF.pi μ w).toReal * (g i (w i) * g j (w j)) :=
    fun w ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have hpair : ∀ j : Fin n,
      (∑ w : Fin n → α, (PMF.pi μ w).toReal * (g i (w i) * g j (w j))) =
        if j = i then ∑ a : α, (μ i a).toReal * (g i a) ^ 2 else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, ← sq]
      exact sum_pmfPi_eval_mul μ (fun k a ↦ (g k a) ^ 2) j
    · simp only [hji, ↓reduceIte]
      rw [sum_pmfPi_pair_mul μ hji (fun a b ↦ g i a * g j b)]
      have hfac : ∀ a : α,
          (∑ b : α, (μ i a).toReal * (μ j b).toReal * (g i a * g j b)) =
            ((μ i a).toReal * g i a) * ∑ b : α, (μ j b).toReal * g j b := fun a ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      simp only [hfac, hmean j, mul_zero, Finset.sum_const_zero]
  simp_rw [hpair]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma chebyshev_pmfPi_avg_le {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    (μ : Fin n → PMF α) (f : Fin n → α → ℝ) {B : ℝ} (hB : ∀ i a, |f i a| ≤ B)
    {α' : ℝ} (hα : 0 < α') :
    let m : Fin n → ℝ := fun i ↦ ∑ a : α, (μ i a).toReal * f i a
    let e : ℝ := (∑ i : Fin n, m i) / (n : ℝ)
    (∑ w : Fin n → α,
        if e + α' < (∑ i : Fin n, f i (w i)) / (n : ℝ) then (PMF.pi μ w).toReal else 0) ≤
      B ^ 2 / ((n : ℝ) * α' ^ 2) := by
  dsimp only
  set m : Fin n → ℝ := fun i ↦ ∑ a : α, (μ i a).toReal * f i a
  set e : ℝ := (∑ i : Fin n, m i) / (n : ℝ)
  set g : Fin n → α → ℝ := fun i a ↦ f i a - m i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmean : ∀ i : Fin n, ∑ a : α, (μ i a).toReal * g i a = 0 := fun i ↦ by
    dsimp [g, m]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (μ i).sum_toReal_eq_one,
      one_mul, sub_self]
  have hvar_eq :
      (∑ w : Fin n → α, (PMF.pi μ w).toReal * (∑ i : Fin n, g i (w i)) ^ 2) =
        ∑ i : Fin n, ∑ a : α, (μ i a).toReal * (g i a) ^ 2 :=
    sum_pmfPi_centered_sq μ hmean
  have hvar_coord : ∀ i : Fin n,
      (∑ a : α, (μ i a).toReal * (g i a) ^ 2) ≤ B ^ 2 := fun i ↦ by
    have hexp_i :
        (∑ a : α, (μ i a).toReal * (g i a) ^ 2) =
          (∑ a : α, (μ i a).toReal * (f i a) ^ 2) - (m i) ^ 2 := by
      dsimp [g]
      have hterm : ∀ a : α,
          (μ i a).toReal * (f i a - m i) ^ 2 =
            (μ i a).toReal * (f i a) ^ 2 - 2 * m i * ((μ i a).toReal * f i a) +
              (m i) ^ 2 * (μ i a).toReal := fun a ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        (μ i).sum_toReal_eq_one]
      dsimp [m]
      ring
    rw [hexp_i]
    have hsq_le : (∑ a : α, (μ i a).toReal * (f i a) ^ 2) ≤ B ^ 2 := by
      calc ∑ a : α, (μ i a).toReal * (f i a) ^ 2
          ≤ ∑ a : α, (μ i a).toReal * B ^ 2 := by
            refine Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            exact sq_le_sq.mpr ((hB i a).trans (le_abs_self B))
        _ = B ^ 2 := by rw [← Finset.sum_mul, (μ i).sum_toReal_eq_one, one_mul]
    nlinarith [sq_nonneg (m i)]
  have hvar_le :
      (∑ w : Fin n → α, (PMF.pi μ w).toReal * (∑ i : Fin n, g i (w i)) ^ 2) ≤
        (n : ℝ) * B ^ 2 := by
    rw [hvar_eq]
    calc ∑ i : Fin n, ∑ a : α, (μ i a).toReal * (g i a) ^ 2
        ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦ hvar_coord i
      _ = (n : ℝ) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmarkov :
      (∑ w : Fin n → α,
          if e + α' < (∑ i : Fin n, f i (w i)) / (n : ℝ) then (PMF.pi μ w).toReal else 0) *
        ((n : ℝ) * α') ^ 2 ≤
        ∑ w : Fin n → α, (PMF.pi μ w).toReal * (∑ i : Fin n, g i (w i)) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    by_cases hgt : e + α' < (∑ i : Fin n, f i (w i)) / (n : ℝ)
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hgt)]
      have hgt' : (∑ i : Fin n, m i) + (n : ℝ) * α' < ∑ i : Fin n, f i (w i) := by
        rw [← div_lt_div_iff_of_pos_right hn_pos, add_div, mul_div_cancel_left₀ _ hn_pos.ne']
        exact hgt
      have hdiff : (n : ℝ) * α' < ∑ i : Fin n, g i (w i) := by
        dsimp [g]
        rw [Finset.sum_sub_distrib]
        linarith
      have hsq : ((n : ℝ) * α') ^ 2 ≤ (∑ i : Fin n, g i (w i)) ^ 2 := by
        nlinarith [mul_pos hn_pos hα]
      exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hgt h), zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hden_pos : 0 < ((n : ℝ) * α') ^ 2 := sq_pos_of_pos (mul_pos hn_pos hα)
  have hdiv :
      (∑ w : Fin n → α,
          if e + α' < (∑ i : Fin n, f i (w i)) / (n : ℝ) then (PMF.pi μ w).toReal else 0) ≤
        ((n : ℝ) * B ^ 2) / ((n : ℝ) * α') ^ 2 :=
    (le_div_iff₀ hden_pos).mpr (hmarkov.trans hvar_le)
  refine hdiv.trans_eq ?_
  field_simp [hn_pos.ne', hα.ne']

private lemma cond_excessDistProb_optimalStateEstimator_le {X Y S : Type*} [Fintype S]
    [Nonempty S] [Fintype Y] (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ)
    {n M : ℕ} (hn : 0 < n) (C : ISACCode X Y S n M) (m : Fin M) (y : Fin n → Y)
    (hy : feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y ≠ 0)
    {D α : ℝ} (hα : 0 < α) :
    let x := isacInputSeq C m y
    let μ : Fin n → PMF S := fun i ↦ postStatePMF pS W (x i) (y i)
    let sOpt : Fin n → S := fun i ↦ optimalStateEstimator pS W d (x i) (y i)
    let sEst : Fin n → S := C.estimator x y
    let M_d : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ |d p.1 p.2|)
    (∑ s : Fin n → S,
        if D + 2 * α < avgDistortion d sOpt s then (PMF.pi μ s).toReal else 0) ≤
      (∑ s : Fin n → S,
        if D < avgDistortion d sEst s then (PMF.pi μ s).toReal else 0) +
        2 * M_d ^ 2 / ((n : ℝ) * α ^ 2) := by
  dsimp only
  set x := isacInputSeq C m y
  set μ : Fin n → PMF S := fun i ↦ postStatePMF pS W (x i) (y i)
  set sOpt : Fin n → S := fun i ↦ optimalStateEstimator pS W d (x i) (y i)
  set sEst : Fin n → S := C.estimator x y
  set M_d : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ |d p.1 p.2|)
  have hM_d : ∀ s₁ s₂ : S, |d s₁ s₂| ≤ M_d := fun s₁ s₂ ↦
    Finset.le_sup' (fun p : S × S ↦ |d p.1 p.2|) (Finset.mem_univ (s₁, s₂))
  have hM_d_nn : 0 ≤ M_d :=
    (abs_nonneg _).trans (hM_d (Classical.arbitrary S) (Classical.arbitrary S))
  have h1m : M_d ^ 2 / ((n : ℝ) * α ^ 2) ≤ 2 * M_d ^ 2 / ((n : ℝ) * α ^ 2) := by
    have hnonneg : 0 ≤ M_d ^ 2 / ((n : ℝ) * α ^ 2) := by positivity
    rw [mul_div_assoc]
    linarith
  set eOpt : ℝ := (∑ i : Fin n, ∑ a : S, (μ i a).toReal * d (sOpt i) a) / (n : ℝ)
  set eEst : ℝ := (∑ i : Fin n, ∑ a : S, (μ i a).toReal * d (sEst i) a) / (n : ℝ)
  have hcheb_opt :=
    chebyshev_pmfPi_avg_le hn μ (fun i a ↦ d (sOpt i) a) (fun i a ↦ hM_d (sOpt i) a) hα
  by_cases he : eOpt ≤ D + α
  · have hsub :
        (∑ s : Fin n → S,
            if D + 2 * α < avgDistortion d sOpt s then (PMF.pi μ s).toReal else 0) ≤
          ∑ s : Fin n → S,
            if eOpt + α < (∑ i : Fin n, d (sOpt i) (s i)) / (n : ℝ) then
              (PMF.pi μ s).toReal
            else 0 := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      by_cases h1 : D + 2 * α < avgDistortion d sOpt s
      · have h2 : eOpt + α < (∑ i : Fin n, d (sOpt i) (s i)) / (n : ℝ) := by
          rw [avgDistortion_def] at h1
          linarith
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h1),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hnonneg_est :
        0 ≤ ∑ s : Fin n → S,
          if D < avgDistortion d sEst s then (PMF.pi μ s).toReal else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    linarith [hsub.trans hcheb_opt]
  · push Not at he
    have hy_all : ∀ i : Fin n, marginalStateChannel pS W (x i) (y i) ≠ 0 := by
      rw [feedbackOutputPMF_apply] at hy
      have hprod := Finset.prod_ne_zero_iff.mp hy
      intro i
      simpa [x, isacInputSeq_def] using hprod i (Finset.mem_univ i)
    have hopt_le_est : eOpt ≤ eEst := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp [eOpt, eEst]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hn_pos.le
      exact optimalStateEstimator_post_isMin pS W d (hy_all i) (sEst i)
    have hcheb_est :=
      chebyshev_pmfPi_avg_le hn μ (fun i a ↦ -d (sEst i) a)
        (fun i a ↦ by rw [abs_neg]; exact hM_d (sEst i) a) hα
    have hmean_neg :
        (∑ i : Fin n, ∑ a : S, (μ i a).toReal * -d (sEst i) a) / (n : ℝ) = -eEst := by
      dsimp [eEst]
      simp_rw [mul_neg, Finset.sum_neg_distrib, neg_div]
    have hcomp_le :
        (∑ s : Fin n → S,
            if ¬ D < avgDistortion d sEst s then (PMF.pi μ s).toReal else 0) ≤
          M_d ^ 2 / ((n : ℝ) * α ^ 2) := by
      refine (Finset.sum_le_sum fun s _ ↦ ?_).trans hcheb_est
      by_cases h1 : ¬ D < avgDistortion d sEst s
      · have h2 : (∑ i : Fin n, ∑ a : S, (μ i a).toReal * -d (sEst i) a) / (n : ℝ) + α <
            (∑ i : Fin n, -d (sEst i) (s i)) / (n : ℝ) := by
          rw [hmean_neg]
          rw [not_lt, avgDistortion_def] at h1
          have hsum_neg :
              (∑ i : Fin n, -d (sEst i) (s i)) / (n : ℝ) =
                -((∑ i : Fin n, d (sEst i) (s i)) / (n : ℝ)) := by
            rw [Finset.sum_neg_distrib, neg_div]
          rw [hsum_neg]
          linarith
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h1),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hsum_split :
        (∑ s : Fin n → S,
            if D < avgDistortion d sEst s then (PMF.pi μ s).toReal else 0) +
          (∑ s : Fin n → S,
            if ¬ D < avgDistortion d sEst s then (PMF.pi μ s).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hite : ∀ s : Fin n → S,
          (if D < avgDistortion d sEst s then (PMF.pi μ s).toReal else 0) +
            (if ¬ D < avgDistortion d sEst s then (PMF.pi μ s).toReal else 0) =
            (PMF.pi μ s).toReal := fun s ↦ by split_ifs <;> simp
      simp_rw [hite, (PMF.pi μ).sum_toReal_eq_one]
    have hlhs_le_one :
        (∑ s : Fin n → S,
            if D + 2 * α < avgDistortion d sOpt s then (PMF.pi μ s).toReal else 0) ≤ 1 :=
      (Finset.sum_le_sum fun s _ ↦ by
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans_eq
        (PMF.pi μ).sum_toReal_eq_one
    linarith

/-- **Chebyshev estimator-replacement transfer (`main.tex:437-442`)**: replacing an arbitrary
state estimator `C.estimator` by the symbol-by-symbol Bayes optimal estimator
`optimalStateEstimator pS W d` increases the excess-distortion probability at slack `2 * α` by at
most `2 * M_d ^ 2 / (n * α ^ 2)`, where `M_d = \max_{s, s'} |d(s, s')|`. -/
theorem isacExcessDistProb_optimalStateEstimator_le {X Y S : Type*} [Fintype S] [Nonempty S]
    [Fintype Y] (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (hn : 0 < n) (hM : 0 < M) (C : ISACCode X Y S n M) {D α : ℝ} (hα : 0 < α) :
    let C_opt : ISACCode X Y S n M :=
      { encoder := C.encoder
        decoder := C.decoder
        estimator := fun x y i ↦ optimalStateEstimator pS W d (x i) (y i) }
    let M_d : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ |d p.1 p.2|)
    isacExcessDistProb pS W d C_opt (D + 2 * α) ≤
      isacExcessDistProb pS W d C D + 2 * M_d ^ 2 / ((n : ℝ) * α ^ 2) := by
  dsimp only
  set C_opt : ISACCode X Y S n M :=
    { encoder := C.encoder
      decoder := C.decoder
      estimator := fun x y i ↦ optimalStateEstimator pS W d (x i) (y i) }
  set M_d : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ |d p.1 p.2|)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcw : ∀ m : Fin M,
      isacCodewordExcessDist pS W d C_opt (D + 2 * α) m ≤
        isacCodewordExcessDist pS W d C D m + 2 * M_d ^ 2 / ((n : ℝ) * α ^ 2) := fun m ↦ by
    rw [isacCodewordExcessDist_def, isacCodewordExcessDist_def, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right]
    dsimp only
    have h_inner : ∀ y : Fin n → Y,
        (∑ s : Fin n → S,
            if D + 2 * α < avgDistortion d (C_opt.estimator (isacInputSeq C_opt m y) y) s then
              (isacCondPMF pS W C_opt m (s, y)).toReal
            else 0) ≤
          (∑ s : Fin n → S,
              if D < avgDistortion d (C.estimator (isacInputSeq C m y) y) s then
                (isacCondPMF pS W C m (s, y)).toReal
              else 0) +
            (feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y).toReal *
              (2 * M_d ^ 2 / ((n : ℝ) * α ^ 2)) := fun y ↦ by
      have henc_eq : C_opt.encoder m = C.encoder m := rfl
      have hinp_eq : isacInputSeq C_opt m y = isacInputSeq C m y := rfl
      have hcond_eq : ∀ s : Fin n → S,
          (isacCondPMF pS W C_opt m (s, y)).toReal =
            (feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y).toReal *
              (PMF.pi (fun i : Fin n ↦
                postStatePMF pS W (isacInputSeq C m y i) (y i)) s).toReal := fun s ↦ by
        rw [toReal_isacCondPMF_eq_feedbackOutputPMF_mul_pi, henc_eq, hinp_eq]
      have hcond_eq' : ∀ s : Fin n → S,
          (isacCondPMF pS W C m (s, y)).toReal =
            (feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y).toReal *
              (PMF.pi (fun i : Fin n ↦
                postStatePMF pS W (isacInputSeq C m y i) (y i)) s).toReal := fun s ↦
        toReal_isacCondPMF_eq_feedbackOutputPMF_mul_pi pS W C m s y
      have hfactor_lhs :
          (∑ s : Fin n → S,
              if D + 2 * α < avgDistortion d (C_opt.estimator (isacInputSeq C_opt m y) y) s then
                (isacCondPMF pS W C_opt m (s, y)).toReal
              else 0) =
            (feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y).toReal *
              (∑ s : Fin n → S,
                (if D + 2 * α <
                    avgDistortion d (fun i ↦ optimalStateEstimator pS W d
                      (isacInputSeq C m y i) (y i)) s then
                  (PMF.pi (fun i : Fin n ↦
                    postStatePMF pS W (isacInputSeq C m y i) (y i)) s).toReal
                else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hest_eq :
            C_opt.estimator (isacInputSeq C_opt m y) y =
              fun i ↦ optimalStateEstimator pS W d (isacInputSeq C m y i) (y i) := rfl
        rw [hest_eq]
        split_ifs
        · exact hcond_eq s
        · simp
      have hfactor_rhs :
          (∑ s : Fin n → S,
              if D < avgDistortion d (C.estimator (isacInputSeq C m y) y) s then
                (isacCondPMF pS W C m (s, y)).toReal
              else 0) =
            (feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y).toReal *
              (∑ s : Fin n → S,
                (if D < avgDistortion d (C.estimator (isacInputSeq C m y) y) s then
                  (PMF.pi (fun i : Fin n ↦
                    postStatePMF pS W (isacInputSeq C m y i) (y i)) s).toReal
                else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs
        · exact hcond_eq' s
        · simp
      rw [hfactor_lhs, hfactor_rhs]
      by_cases hy0 : feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y = 0
      · simp [hy0]
      · rw [← mul_add]
        exact mul_le_mul_of_nonneg_left
          (cond_excessDistProb_optimalStateEstimator_le pS W d hn C m y hy0 hα)
          ENNReal.toReal_nonneg
    calc ∑ y : Fin n → Y,
          (∑ s : Fin n → S,
            if D + 2 * α < avgDistortion d (C_opt.estimator (isacInputSeq C_opt m y) y) s then
              (isacCondPMF pS W C_opt m (s, y)).toReal
            else 0)
        ≤ ∑ y : Fin n → Y,
            ((∑ s : Fin n → S,
                if D < avgDistortion d (C.estimator (isacInputSeq C m y) y) s then
                  (isacCondPMF pS W C m (s, y)).toReal
                else 0) +
              (feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m) y).toReal *
                (2 * M_d ^ 2 / ((n : ℝ) * α ^ 2))) :=
          Finset.sum_le_sum fun y _ ↦ h_inner y
      _ = (∑ y : Fin n → Y,
            (∑ s : Fin n → S,
              if D < avgDistortion d (C.estimator (isacInputSeq C m y) y) s then
                (isacCondPMF pS W C m (s, y)).toReal
              else 0)) +
          2 * M_d ^ 2 / ((n : ℝ) * α ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul,
            (feedbackOutputPMF (marginalStateChannel pS W) (C.encoder m)).sum_toReal_eq_one,
            one_mul]
  rw [isacExcessDistProb_def, isacExcessDistProb_def, div_le_iff₀ hM_pos, add_mul,
    div_mul_cancel₀ _ hM_pos.ne']
  calc ∑ m : Fin M, isacCodewordExcessDist pS W d C_opt (D + 2 * α) m
      ≤ ∑ m : Fin M,
          (isacCodewordExcessDist pS W d C D m + 2 * M_d ^ 2 / ((n : ℝ) * α ^ 2)) :=
        Finset.sum_le_sum fun m _ ↦ hcw m
    _ = (∑ m : Fin M, isacCodewordExcessDist pS W d C D m) +
          2 * M_d ^ 2 / ((n : ℝ) * α ^ 2) * (M : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm (M : ℝ)]

end ChebyshevTransfer

/-! ### Message expurgation (`eq:subexp1`, `eq:cardMtilden`, Appendix B) -/

section Expurgation

/-- Conditional joint failure probability
`P(\hat{M} ≠ m ∨ \mathrm{dist}^n(\hat{S}^n, S^n) > D | M = m)` for message `m : Fin M`. -/
@[expose, nolint defsWithUnderscore]
def isacCodewordBadProb {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) (m : Fin M) : ℝ :=
  ∑ sy : (Fin n → S) × (Fin n → Y),
    if C.decoder sy.2 ≠ m ∨ D < avgDistortion d (C.estimator (isacInputSeq C m sy.2) sy.2) sy.1
    then (isacCondPMF pS W C m sy).toReal
    else 0

/-- Definitional unfolding of `isacCodewordBadProb`. -/
lemma isacCodewordBadProb_def {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) (m : Fin M) :
    isacCodewordBadProb pS W d C D m =
      ∑ sy : (Fin n → S) × (Fin n → Y),
        if C.decoder sy.2 ≠ m ∨
            D < avgDistortion d (C.estimator (isacInputSeq C m sy.2) sy.2) sy.1
        then (isacCondPMF pS W C m sy).toReal
        else 0 := rfl

/-- Nonnegativity of `isacCodewordBadProb`. -/
theorem isacCodewordBadProb_nonneg {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) (m : Fin M) :
    0 ≤ isacCodewordBadProb pS W d C D m := by
  rw [isacCodewordBadProb_def pS W d C D m]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Union bound `isacCodewordBadProb ≤ isacCodewordError + isacCodewordExcessDist`. -/
theorem isacCodewordBadProb_le_add {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D : ℝ) (m : Fin M) :
    isacCodewordBadProb pS W d C D m ≤
      isacCodewordError pS W C m + isacCodewordExcessDist pS W d C D m := by
  rw [isacCodewordBadProb_def, isacCodewordError_def, isacCodewordExcessDist_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun sy _ ↦ ?_
  by_cases h1 : C.decoder sy.2 ≠ m <;>
    by_cases h2 : D < avgDistortion d (C.estimator (isacInputSeq C m sy.2) sy.2) sy.1 <;>
    simp [h1, h2, ENNReal.toReal_nonneg]

/-- Expurgated good-message subset `\tilde{\mathcal{M}}_n` (`eq:subexp1`, `main.tex:456-459`),
consisting of all messages `m : Fin M` whose conditional joint decoding-or-distortion failure
probability is at most `1 - η`. -/
@[expose, nolint defsWithUnderscore]
def goodMessages {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D η : ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun m : Fin M ↦ isacCodewordBadProb pS W d C D m ≤ 1 - η

/-- Definitional unfolding of `goodMessages`. -/
lemma goodMessages_def {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D η : ℝ) :
    goodMessages pS W d C D η =
      Finset.univ.filter fun m : Fin M ↦ isacCodewordBadProb pS W d C D m ≤ 1 - η := rfl

/-- Membership characterization for `goodMessages`. -/
@[simp, grind =]
theorem mem_goodMessages_iff {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D η : ℝ) (m : Fin M) :
    m ∈ goodMessages pS W d C D η ↔ isacCodewordBadProb pS W d C D m ≤ 1 - η := by
  simp [goodMessages_def pS W d C D η]

/-- **Expurgation cardinality lower bound (`eq:cardMtilden`, Appendix B `app:D`,
`main.tex:743-758`)**: for `0 < M` and `η < 1`,
`|\tilde{\mathcal{M}}_n| / M \ge 1 - (P_e^{(n)} + P_D^{(n)}) / (1 - \eta)`. -/
theorem card_goodMessages_ge {X Y S : Type*} [Fintype S] [Fintype Y] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (hM : 0 < M)
    (C : ISACCode X Y S n M) (D : ℝ) {η : ℝ} (hη : η < 1) :
    ((goodMessages pS W d C D η).card : ℝ) / (M : ℝ) ≥
      1 - (isacAvgError pS W C + isacExcessDistProb pS W d C D) / (1 - η) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1m_pos : 0 < 1 - η := sub_pos.mpr hη
  let G : Finset (Fin M) := goodMessages pS W d C D η
  let B : Finset (Fin M) :=
    Finset.univ.filter fun m : Fin M ↦ ¬ isacCodewordBadProb pS W d C D m ≤ 1 - η
  have hpart : G.card + B.card = M := by
    simpa [G, B, goodMessages_def, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not
        (p := fun m : Fin M ↦ isacCodewordBadProb pS W d C D m ≤ 1 - η) (s := Finset.univ)
  have hB_sum_ge : (B.card : ℝ) * (1 - η) ≤ ∑ m ∈ B, isacCodewordBadProb pS W d C D m := by
    rw [show (B.card : ℝ) * (1 - η) = ∑ _m ∈ B, (1 - η) by
      rw [Finset.sum_const, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun m hm ↦ (not_le.mp (Finset.mem_filter.mp hm).2).le
  have hB_sum_le :
      (∑ m ∈ B, isacCodewordBadProb pS W d C D m) ≤
        (M : ℝ) * (isacAvgError pS W C + isacExcessDistProb pS W d C D) := by
    calc ∑ m ∈ B, isacCodewordBadProb pS W d C D m
        ≤ ∑ m : Fin M, isacCodewordBadProb pS W d C D m :=
          Finset.sum_le_univ_sum_of_nonneg fun m ↦ isacCodewordBadProb_nonneg pS W d C D m
      _ ≤ ∑ m : Fin M, (isacCodewordError pS W C m + isacCodewordExcessDist pS W d C D m) :=
          Finset.sum_le_sum fun m _ ↦ isacCodewordBadProb_le_add pS W d C D m
      _ = (∑ m : Fin M, isacCodewordError pS W C m) +
            ∑ m : Fin M, isacCodewordExcessDist pS W d C D m :=
          Finset.sum_add_distrib
      _ = (M : ℝ) * (isacAvgError pS W C + isacExcessDistProb pS W d C D) := by
          rw [isacAvgError_def, isacExcessDistProb_def, mul_add,
            mul_div_cancel₀ _ hM_pos.ne', mul_div_cancel₀ _ hM_pos.ne']
  have hB_le :
      (B.card : ℝ) ≤ (M : ℝ) * (isacAvgError pS W C + isacExcessDistProb pS W d C D) / (1 - η) := by
    rw [le_div_iff₀ h1m_pos]
    exact hB_sum_ge.trans hB_sum_le
  have hpart_r : (G.card : ℝ) + (B.card : ℝ) = (M : ℝ) := by exact_mod_cast hpart
  rw [ge_iff_le, le_div_iff₀ hM_pos, sub_mul, one_mul, div_mul_eq_mul_div, mul_comm _ (M : ℝ)]
  linarith

end Expurgation

end Papers.arxiv_2507_16384

end
