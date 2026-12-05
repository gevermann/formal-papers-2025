module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Risk level dependent Minimax Quantile lower bounds for
   Interactive Statistical Decision Making", arXiv:2510.05808 (v1),
   https://arxiv.org/abs/2510.05808v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Papers.arxiv_2510_05808.ISDM

import PaperLib.InformationTheory.FDivergence.Kernel
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# High-Probability Interactive Fano Lower Bounds for Minimax Quantiles

Formalization of Section 3.2 (Theorem 3, and
Corollary 1) of Raghav Bongole, Amirreza Zamani, Tobias J.
Oechtering, and Mikael Skoglund, *Risk level dependent Minimax Quantile lower bounds for
Interactive Statistical Decision Making* (`arXiv:2510.05808v1`, `ICASSP.tex`), together with a
joint non-vacuity witness on `Fin 3`.

## Main declarations

- **Interactive Fano carriers (`ICASSP.tex` lines 215–233, 260–263)**:
  - `Papers.arxiv_2510_05808.bayesSuccessProb`,
    `Papers.arxiv_2510_05808.coe_bayesSuccessProb`.
  - `Papers.arxiv_2510_05808.bernoulliFDivThreshold`,
    `Papers.arxiv_2510_05808.bernoulliFDivThreshold_def`,
    `Papers.arxiv_2510_05808.bernoulliFDivThreshold_of_le`,
    `Papers.arxiv_2510_05808.bernoulliFDivThreshold_of_gt`.
  - `Papers.arxiv_2510_05808.fanoUniformThreshold`,
    `Papers.arxiv_2510_05808.fanoUniformThreshold_def`,
    `Papers.arxiv_2510_05808.fanoUniformThreshold_nonneg`,
    `Papers.arxiv_2510_05808.fanoUniformThreshold_le_one`.
  - `Papers.arxiv_2510_05808.maxBallMass`,
    `Papers.arxiv_2510_05808.maxBallMass_def`,
    `Papers.arxiv_2510_05808.bayesSuccessProb_le_maxBallMass`.
- **Theorem 3 — High-probability interactive Fano (`\label{High-probability interactive Fano}`,
  `ICASSP.tex` lines 213–248)**:
  - `Papers.arxiv_2510_05808.interactiveFano_bayes_tail_gt`: per-algorithm Bayes strict-tail
    lower bound under an $f$-divergence condition.
  - `Papers.arxiv_2510_05808.interactiveFano_le_isdmLowerMinimaxQuantile`,
    `Papers.arxiv_2510_05808.interactiveFano_le_isdmMinimaxQuantile`: uniform lower and strict
    minimax quantile bounds for all $\delta \in [0, \epsilon^\star)$.
- **Corollary 1 — Mutual information criterion (`\label{cor:info-criterion}`, `ICASSP.tex`
  lines 258–273)**:
  - `Papers.arxiv_2510_05808.mi_criterion_mul_le_isdmLowerMinimaxQuantile`,
    `Papers.arxiv_2510_05808.mi_criterion_le_isdmLowerMinimaxQuantile`,
    `Papers.arxiv_2510_05808.mi_criterion_le_isdmMinimaxQuantile`.
- **Non-vacuity sanity check**:
  - `Papers.arxiv_2510_05808.exists_interactiveFano_and_mi_positive_witness`.

## Source correspondence

- `ICASSP.tex` Section 3.2, Theorem 3 (`\label{High-probability interactive Fano}`, lines 213–248):
  `bayesSuccessProb`, `bernoulliFDivThreshold`, `fanoUniformThreshold`,
  `interactiveFano_bayes_tail_gt`, `interactiveFano_le_isdmLowerMinimaxQuantile`,
  `interactiveFano_le_isdmMinimaxQuantile`.
- `ICASSP.tex` Section 3.2, Corollary 1 (`\label{cor:info-criterion}`, lines 258–273):
  `maxBallMass`, `bayesSuccessProb_le_maxBallMass`,
  `mi_criterion_mul_le_isdmLowerMinimaxQuantile`, `mi_criterion_le_isdmLowerMinimaxQuantile`,
  `mi_criterion_le_isdmMinimaxQuantile`.

## Formalization notes

Theorem 3 and Corollary 1 in Section 3.2 of `arXiv:2510.05808v1` hold as stated. Note as an
expository proof detail that in the proof sketch of Corollary 1 (`ICASSP.tex` line 272), the
marginal law $Q_{\mathrm{ALG}} = \mathbb{E}_{M \sim \mu} \mathbb{P}^{M,\mathrm{ALG}}$ depends on
$\mathrm{ALG}$, so Corollary 1 applies the per-algorithm interactive Fano step (lines 241–245) to
each $\mathrm{ALG}$ with $Q = Q_{\mathrm{ALG}}$ and then invokes the tail-to-quantile conversion of
Theorem 2 directly. Both `mi_criterion_le_isdmLowerMinimaxQuantile` and
`mi_criterion_le_isdmMinimaxQuantile` require only `maxBallMass μ L Δ < 1` (matching $p_{\max} < 1$
in Corollary 1): when `maxBallMass μ L Δ = 0` and `channelMutualInfo μ (P alg) ≠ ⊤`, Lean's
totalized defaults `Real.log 0 = 0` and `x / 0 = 0` evaluate `1 + (...)/0 = 1 ≥ ε`, while event
contraction (`binaryKL_measureReal_le_klDiv`) and `binaryKL_zero_right` force
`(μ ⊗ₘ P alg).real {z | L z.1 z.2 ≤ Δ} = 0` and hence
`(μ ⊗ₘ P alg).real {z | Δ < L z.1 z.2} = 1 > δ` for all `δ ∈ (0, ε)`. The finiteness hypothesis
`channelMutualInfo μ (P alg) ≠ ⊤` guards Lean's totalized default `ENNReal.toReal ⊤ = 0`, while
`mi_criterion_mul_le_isdmLowerMinimaxQuantile` states the `ℝ≥0∞` multiplicative inequality for
`0 < maxBallMass μ L Δ < 1`.
-/

namespace Papers.arxiv_2510_05808

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

public section

/-! ### Interactive Fano Definitions (`ICASSP.tex` Section 3.2) -/

/-- Reference success probability $\bar\rho_{\Delta,Q} :=
\mathbb{P}_{M \sim \mu,\, X \sim Q}(L(M, X) \le \Delta)$ valued in `unitInterval`. -/
noncomputable def bayesSuccessProb {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (μ : Measure M) [IsProbabilityMeasure μ] (L : M → X → ℝ) (Δ : ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] : unitInterval :=
  ⟨(μ.prod Q).real {p : M × X | L p.1 p.2 ≤ Δ}, by simp⟩

/-- Coercion of `bayesSuccessProb μ L Δ Q` to `ℝ`. -/
@[simp, grind =]
theorem coe_bayesSuccessProb {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (μ : Measure M) [IsProbabilityMeasure μ] (L : M → X → ℝ) (Δ : ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] :
    (bayesSuccessProb μ L Δ Q : ℝ) = (μ.prod Q).real {p : M × X | L p.1 p.2 ≤ Δ} := by
  rfl

/-- Truncated Bernoulli $f$-divergence threshold
$d_{f,\epsilon}(p) := D_f(\mathrm{Bern}(1 - \epsilon), \mathrm{Bern}(p))$ for $p \le 1 - \epsilon$
and $0$ for $p > 1 - \epsilon$. -/
noncomputable def bernoulliFDivThreshold (f : ℝ → ℝ) (ε p : unitInterval) : ℝ≥0∞ :=
  if (p : ℝ) ≤ 1 - (ε : ℝ) then
    InformationTheory.fDiv f
      (bernoulliMeasure true false (unitInterval.symm ε))
      (bernoulliMeasure true false p)
  else 0

/-- Definitional unfolding of `bernoulliFDivThreshold`. -/
theorem bernoulliFDivThreshold_def (f : ℝ → ℝ) (ε p : unitInterval) :
    bernoulliFDivThreshold f ε p =
      if (p : ℝ) ≤ 1 - (ε : ℝ) then
        InformationTheory.fDiv f
          (bernoulliMeasure true false (unitInterval.symm ε))
          (bernoulliMeasure true false p)
      else 0 := by
  rfl

/-- Evaluation of `bernoulliFDivThreshold` when `(p : ℝ) ≤ 1 - (ε : ℝ)`. -/
theorem bernoulliFDivThreshold_of_le (f : ℝ → ℝ) {ε p : unitInterval}
    (h : (p : ℝ) ≤ 1 - (ε : ℝ)) :
    bernoulliFDivThreshold f ε p =
      InformationTheory.fDiv f
        (bernoulliMeasure true false (unitInterval.symm ε))
        (bernoulliMeasure true false p) := by
  rw [bernoulliFDivThreshold_def]
  simp [h]

/-- Evaluation of `bernoulliFDivThreshold` when `1 - (ε : ℝ) < (p : ℝ)`. -/
theorem bernoulliFDivThreshold_of_gt (f : ℝ → ℝ) {ε p : unitInterval}
    (h : 1 - (ε : ℝ) < (p : ℝ)) :
    bernoulliFDivThreshold f ε p = 0 := by
  rw [bernoulliFDivThreshold_def]
  simp [not_le.2 h]

/-- Uniform interactive Fano threshold
$\epsilon^\star := \sup_{Q \in \Delta(\mathcal{X}),\, \epsilon \in [0, 1]}
\{\epsilon : \sup_{\mathrm{ALG}} \mathbb{E}_{M \sim \mu}[D_f(\mathbb{P}_{M,\mathrm{ALG}} \Vert Q)]
< d_{f,\epsilon}(\bar\rho_{\Delta,Q})\}$. -/
noncomputable def fanoUniformThreshold {X M D : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (f : ℝ → ℝ) (μ : Measure M) [IsProbabilityMeasure μ]
    (P : D → Kernel M X) (L : M → X → ℝ) (Δ : ℝ) : ℝ :=
  sSup {ε : ℝ | ∃ (hε : ε ∈ Set.Icc (0 : ℝ) 1) (Q : Measure X) (hQ : IsProbabilityMeasure Q),
    (⨆ alg : D, ∫⁻ m, InformationTheory.fDiv f (P alg m) Q ∂μ) <
      bernoulliFDivThreshold f ⟨ε, hε⟩ (@bayesSuccessProb M X _ _ μ _ L Δ Q hQ)}

/-- Definitional unfolding of `fanoUniformThreshold`. -/
theorem fanoUniformThreshold_def {X M D : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (f : ℝ → ℝ) (μ : Measure M) [IsProbabilityMeasure μ]
    (P : D → Kernel M X) (L : M → X → ℝ) (Δ : ℝ) :
    fanoUniformThreshold f μ P L Δ =
      sSup {ε : ℝ | ∃ (hε : ε ∈ Set.Icc (0 : ℝ) 1) (Q : Measure X)
        (hQ : IsProbabilityMeasure Q),
        (⨆ alg : D, ∫⁻ m, InformationTheory.fDiv f (P alg m) Q ∂μ) <
          bernoulliFDivThreshold f ⟨ε, hε⟩ (@bayesSuccessProb M X _ _ μ _ L Δ Q hQ)} := by
  rfl

private lemma bddAbove_fanoThresholdSet {X M D : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (f : ℝ → ℝ) (μ : Measure M) [IsProbabilityMeasure μ]
    (P : D → Kernel M X) (L : M → X → ℝ) (Δ : ℝ) :
    BddAbove {ε : ℝ | ∃ (hε : ε ∈ Set.Icc (0 : ℝ) 1) (Q : Measure X)
      (hQ : IsProbabilityMeasure Q),
      (⨆ alg : D, ∫⁻ m, InformationTheory.fDiv f (P alg m) Q ∂μ) <
        bernoulliFDivThreshold f ⟨ε, hε⟩ (@bayesSuccessProb M X _ _ μ _ L Δ Q hQ)} :=
  ⟨1, fun _ ⟨hε, _, _, _⟩ ↦ hε.2⟩

/-- `fanoUniformThreshold` is always non-negative. -/
theorem fanoUniformThreshold_nonneg {X M D : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (f : ℝ → ℝ) (μ : Measure M) [IsProbabilityMeasure μ]
    (P : D → Kernel M X) (L : M → X → ℝ) (Δ : ℝ) :
    0 ≤ fanoUniformThreshold f μ P L Δ := by
  rw [fanoUniformThreshold_def]
  exact Real.sSup_nonneg fun _ ⟨hε, _, _, _⟩ ↦ hε.1

/-- `fanoUniformThreshold` is always at most `1`. -/
theorem fanoUniformThreshold_le_one {X M D : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (f : ℝ → ℝ) (μ : Measure M) [IsProbabilityMeasure μ]
    (P : D → Kernel M X) (L : M → X → ℝ) (Δ : ℝ) :
    fanoUniformThreshold f μ P L Δ ≤ 1 := by
  rw [fanoUniformThreshold_def]
  rcases Set.eq_empty_or_nonempty {ε : ℝ | ∃ (hε : ε ∈ Set.Icc (0 : ℝ) 1) (Q : Measure X)
      (hQ : IsProbabilityMeasure Q),
      (⨆ alg : D, ∫⁻ m, InformationTheory.fDiv f (P alg m) Q ∂μ) <
        bernoulliFDivThreshold f ⟨ε, hε⟩ (@bayesSuccessProb M X _ _ μ _ L Δ Q hQ)} with hemp | hne
  · rw [hemp, Real.sSup_empty]; norm_num
  · exact csSup_le hne fun _ ⟨hε, _, _, _⟩ ↦ hε.2

/-! ### Interactive Fano Theorems -/

private lemma map_indicatorBool_eq_bernoulliMeasure {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {E : Set α} (hE : MeasurableSet E)
    [DecidablePred (· ∈ E)] :
    ν.map (fun z ↦ if z ∈ E then true else false) =
      bernoulliMeasure true false ⟨ν.real E, by simp⟩ := by
  let g : α → Bool := fun z ↦ if z ∈ E then true else false
  have hg : Measurable g := Measurable.ite hE measurable_const measurable_const
  refine Measure.ext_of_singleton fun b ↦ ?_
  cases b
  · have hpre : g ⁻¹' {false} = Eᶜ := by ext z; simp [g]
    rw [Measure.map_apply hg (measurableSet_singleton false), hpre, ← ofReal_measureReal,
      probReal_compl_eq_one_sub hE, ← ofReal_measureReal,
      bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
  · have hpre : g ⁻¹' {true} = E := by ext z; simp [g]
    rw [Measure.map_apply hg (measurableSet_singleton true), hpre, ← ofReal_measureReal,
      ← ofReal_measureReal,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]

private lemma le_iSup_tail_of_bayes_tail_gt {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (μ : Measure M) [IsProbabilityMeasure μ] (κ : Kernel M X) [IsMarkovKernel κ]
    {L : M → X → ℝ} (hL : Measurable (Function.uncurry L)) {Δ : ℝ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (h_gt : ε < (μ ⊗ₘ κ).real {p : M × X | Δ < L p.1 p.2}) :
    ENNReal.ofReal ε ≤ ⨆ m : M, κ m {x : X | Δ < L m x} := by
  have hE : MeasurableSet {p : M × X | Δ < L p.1 p.2} :=
    measurableSet_lt measurable_const hL
  have h_lt_enn : ENNReal.ofReal ε < (μ ⊗ₘ κ) {p : M × X | Δ < L p.1 p.2} := by
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (hε0.trans_lt h_gt)).2 h_gt
  refine h_lt_enn.le.trans ?_
  rw [Measure.compProd_apply hE]
  calc ∫⁻ m, κ m (Prod.mk m ⁻¹' {p : M × X | Δ < L p.1 p.2}) ∂μ
    _ ≤ ∫⁻ _, (⨆ m' : M, κ m' {x : X | Δ < L m' x}) ∂μ :=
        lintegral_mono fun m ↦ le_iSup (fun m' : M ↦ κ m' {x : X | Δ < L m' x}) m
    _ = ⨆ m' : M, κ m' {x : X | Δ < L m' x} := by simp

/-- **Per-algorithm interactive Fano bound**: for any convex generator `f` on `(0, ∞)` with
`f 1 = 0`, prior `μ`, interactive Markov kernel `κ : Kernel M X`, jointly measurable loss `L`,
reference probability measure `Q`, and `ε ∈ [0, 1]`, if
$\mathbb{E}_{M \sim \mu}[D_f(\kappa(M) \Vert Q)] < d_{f,\epsilon}(\bar\rho_{\Delta,Q})$, then
$\mathbb{P}_{M \sim \mu,\, X \sim \kappa(M)}(L(M, X) > \Delta) > \epsilon$. -/
theorem interactiveFano_bayes_tail_gt {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated M X]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure M) [IsProbabilityMeasure μ] (κ : Kernel M X) [IsMarkovKernel κ]
    {L : M → X → ℝ} (hL : Measurable (Function.uncurry L)) (Δ : ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] (ε : unitInterval)
    (h_div : (∫⁻ m, InformationTheory.fDiv f (κ m) Q ∂μ) <
      bernoulliFDivThreshold f ε (bayesSuccessProb μ L Δ Q)) :
    (ε : ℝ) < (μ ⊗ₘ κ).real {p : M × X | Δ < L p.1 p.2} := by
  classical
  let E : Set (M × X) := {p | L p.1 p.2 ≤ Δ}
  have hE : MeasurableSet E := measurableSet_le hL measurable_const
  let g : M × X → Bool := fun p ↦ if p ∈ E then true else false
  have hg : Measurable g := Measurable.ite hE measurable_const measurable_const
  let r : unitInterval := ⟨(μ ⊗ₘ κ).real E, by simp⟩
  let p : unitInterval := bayesSuccessProb μ L Δ Q
  have hmap₁ : (μ ⊗ₘ κ).map g = bernoulliMeasure true false r :=
    map_indicatorBool_eq_bernoulliMeasure (μ ⊗ₘ κ) hE
  have hmap₂ : (μ.prod Q).map g = bernoulliMeasure true false p :=
    map_indicatorBool_eq_bernoulliMeasure (μ.prod Q) hE
  have h_dp :
      InformationTheory.fDiv f
        (bernoulliMeasure true false r) (bernoulliMeasure true false p) ≤
      ∫⁻ m, InformationTheory.fDiv f (κ m) Q ∂μ := by
    rw [← hmap₁, ← hmap₂, ← InformationTheory.fDiv_compProd_prod hf μ κ Q]
    exact InformationTheory.fDiv_map_le hf hf1 (μ ⊗ₘ κ) (μ.prod Q) hg
  have h_lt :
      InformationTheory.fDiv f
        (bernoulliMeasure true false r) (bernoulliMeasure true false p) <
      if (p : ℝ) ≤ (unitInterval.symm ε : ℝ) then
        InformationTheory.fDiv f
          (bernoulliMeasure true false (unitInterval.symm ε))
          (bernoulliMeasure true false p)
      else 0 := by
    refine h_dp.trans_lt ?_
    by_cases hp_le : (p : ℝ) ≤ (unitInterval.symm ε : ℝ)
    · simp only [hp_le, ↓reduceIte]
      have hp_le' : (bayesSuccessProb μ L Δ Q : ℝ) ≤ 1 - (ε : ℝ) := by
        simpa [p, unitInterval.coe_symm_eq] using hp_le
      rwa [bernoulliFDivThreshold_of_le f hp_le'] at h_div
    · have hp_gt' : 1 - (ε : ℝ) < (bayesSuccessProb μ L Δ Q : ℝ) := by
        simpa [p, unitInterval.coe_symm_eq] using lt_of_not_ge hp_le
      rw [bernoulliFDivThreshold_of_gt f hp_gt'] at h_div
      exact absurd h_div (not_lt_zero)
  have hr_lt : (r : ℝ) < 1 - (ε : ℝ) := by
    simpa only [unitInterval.coe_symm_eq] using
      InformationTheory.bernoulliMeasure_lt_of_fDiv_lt hf hf1 h_lt
  have hcompl : {p : M × X | Δ < L p.1 p.2} = Eᶜ := by ext z; simp [E]
  rw [hcompl, probReal_compl_eq_one_sub hE]
  dsimp [r] at hr_lt
  linarith

/-- **High-probability interactive Fano lower minimax quantile bound**: for any $f$-divergence
(`ConvexOn ℝ (Set.Ioi 0) f`, `f 1 = 0`), prior `μ`, interactive Markov kernel family `P`, jointly
measurable loss `L`, threshold `Δ`, and risk level $\delta \in [0, \epsilon^\star)$,
$\mathfrak{M}_{-}(\delta) \ge \Delta$. -/
theorem interactiveFano_le_isdmLowerMinimaxQuantile {X M D : Type*} [MeasurableSpace M]
    [MeasurableSpace X] [MeasurableSpace.CountableOrCountablyGenerated M X]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure M) [IsProbabilityMeasure μ]
    (P : D → Kernel M X) [∀ alg, IsMarkovKernel (P alg)]
    {L : M → X → ℝ} (hL : Measurable (Function.uncurry L)) (Δ : ℝ)
    {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) (fanoUniformThreshold f μ P L Δ)) :
    ENNReal.ofReal Δ ≤ isdmLowerMinimaxQuantile (fun m alg ↦ P alg m) L δ := by
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · rw [ENNReal.ofReal_of_nonpos hΔ]; exact zero_le
  · let S := {ε : ℝ | ∃ (hε : ε ∈ Set.Icc (0 : ℝ) 1) (Q : Measure X)
      (hQ : IsProbabilityMeasure Q),
      (⨆ alg : D, ∫⁻ m, InformationTheory.fDiv f (P alg m) Q ∂μ) <
        bernoulliFDivThreshold f ⟨ε, hε⟩ (@bayesSuccessProb M X _ _ μ _ L Δ Q hQ)}
    have hlt_S : δ < sSup S := by
      simpa only [fanoUniformThreshold_def] using hδ.2
    have hS_ne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Real.sSup_empty] at hlt_S
      exact absurd hlt_S (not_lt.2 hδ.1)
    obtain ⟨ε, ⟨hε, Q, hQ, h_sup⟩, hδε⟩ :=
      (lt_csSup_iff (bddAbove_fanoThresholdSet f μ P L Δ) hS_ne).1 hlt_S
    have : IsProbabilityMeasure Q := hQ
    refine le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_real_tail
      (fun m alg ↦ P alg m) L δ hΔ.le ?_
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hδ.1.trans_lt hδε)).2 hδε) ?_
    refine le_iInf fun alg ↦ ?_
    have halg : (∫⁻ m, InformationTheory.fDiv f (P alg m) Q ∂μ) <
        bernoulliFDivThreshold f ⟨ε, hε⟩ (bayesSuccessProb μ L Δ Q) :=
      (le_iSup (fun a : D ↦ ∫⁻ m, InformationTheory.fDiv f (P a m) Q ∂μ) alg).trans_lt h_sup
    exact le_iSup_tail_of_bayes_tail_gt μ (P alg) hL hε.1
      (interactiveFano_bayes_tail_gt hf hf1 μ (P alg) hL Δ Q ⟨ε, hε⟩ halg)

/-- **High-probability interactive Fano strict minimax quantile bound**: under the hypotheses of
`interactiveFano_le_isdmLowerMinimaxQuantile`, $\mathfrak{M}(\delta) \ge \Delta$ for all
$\delta \in [0, \epsilon^\star)$. -/
theorem interactiveFano_le_isdmMinimaxQuantile {X M D : Type*} [MeasurableSpace M]
    [MeasurableSpace X] [MeasurableSpace.CountableOrCountablyGenerated M X]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure M) [IsProbabilityMeasure μ]
    (P : D → Kernel M X) [∀ alg, IsMarkovKernel (P alg)]
    {L : M → X → ℝ} (hL : Measurable (Function.uncurry L)) (Δ : ℝ)
    {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) (fanoUniformThreshold f μ P L Δ)) :
    ENNReal.ofReal Δ ≤ isdmMinimaxQuantile (fun m alg ↦ P alg m) L δ :=
  (interactiveFano_le_isdmLowerMinimaxQuantile hf hf1 μ P hL Δ hδ).trans
    (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile _ L δ)

/-! ### Mutual Information Criterion (`ICASSP.tex` Corollary 1) -/

/-- Worst-case prior $\Delta$-ball mass
$p_{\max} := \sup_{x \in \mathcal{X}} \mu(\{M : L(M, x) \le \Delta\})$. -/
noncomputable def maxBallMass {M X : Type*} [MeasurableSpace M]
    (μ : Measure M) (L : M → X → ℝ) (Δ : ℝ) : ℝ :=
  ⨆ x : X, μ.real {m : M | L m x ≤ Δ}

/-- Definitional unfolding of `maxBallMass`. -/
theorem maxBallMass_def {M X : Type*} [MeasurableSpace M]
    (μ : Measure M) (L : M → X → ℝ) (Δ : ℝ) :
    maxBallMass μ L Δ = ⨆ x : X, μ.real {m : M | L m x ≤ Δ} := by
  rfl

/-- For every reference probability measure `Q` on `X`, the Bayes success probability
`bayesSuccessProb μ L Δ Q` is bounded above by `maxBallMass μ L Δ`. -/
theorem bayesSuccessProb_le_maxBallMass {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (μ : Measure M) [IsProbabilityMeasure μ] {L : M → X → ℝ} (hL : Measurable (Function.uncurry L))
    (Δ : ℝ) (Q : Measure X) [IsProbabilityMeasure Q] :
    (bayesSuccessProb μ L Δ Q : ℝ) ≤ maxBallMass μ L Δ := by
  have hX : Nonempty X := by
    by_contra h_emp
    rw [not_nonempty_iff] at h_emp
    have h0 : Q Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.2 h_emp, measure_empty]
    exact one_ne_zero ((measure_univ (μ := Q)).symm.trans h0)
  have h_bdd : BddAbove (Set.range fun x : X ↦ μ.real {m : M | L m x ≤ Δ}) :=
    ⟨1, Set.forall_mem_range.2 fun _ ↦ measureReal_le_one⟩
  have hp_nn : 0 ≤ maxBallMass μ L Δ := by
    obtain ⟨x₀⟩ := hX
    exact measureReal_nonneg.trans (le_ciSup h_bdd x₀)
  have hE : MeasurableSet {p : M × X | L p.1 p.2 ≤ Δ} := measurableSet_le hL measurable_const
  have h_prod : (μ.prod Q) {p : M × X | L p.1 p.2 ≤ Δ} ≤
      ENNReal.ofReal (maxBallMass μ L Δ) := by
    rw [Measure.prod_apply_symm hE]
    calc ∫⁻ x, μ ((fun m ↦ (m, x)) ⁻¹' {p : M × X | L p.1 p.2 ≤ Δ}) ∂Q
      _ ≤ ∫⁻ _, ENNReal.ofReal (maxBallMass μ L Δ) ∂Q := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (le_ciSup h_bdd x)
      _ = ENNReal.ofReal (maxBallMass μ L Δ) := by simp
  rw [coe_bayesSuccessProb, measureReal_def]
  exact (ENNReal.toReal_le_of_le_ofReal hp_nn h_prod)

private lemma ofReal_mul_log_inv_le_binaryKL_add_log_two {pMax : ℝ} (hp0 : 0 < pMax)
    (hp1 : pMax < 1) {ε' : ℝ} (hε0 : 0 < ε') (hε1 : ε' < 1)
    {p : unitInterval} (hp_le : (p : ℝ) ≤ pMax) :
    ENNReal.ofReal ((1 - ε') * Real.log (1 / pMax)) ≤
      InformationTheory.binaryKL ⟨1 - ε', by linarith, by linarith⟩ p +
        ENNReal.ofReal (Real.log 2) := by
  let q : unitInterval := ⟨1 - ε', by linarith, by linarith⟩
  have hq0 : 0 < (q : ℝ) := by dsimp [q]; linarith
  have hq1 : (q : ℝ) < 1 := by dsimp [q]; linarith
  rcases eq_or_lt_of_le p.2.1 with hp_zero | hp_pos
  · have hp_eq : p = 0 := Subtype.ext hp_zero.symm
    have hq_ne : q ≠ 0 := fun h ↦ hq0.ne' (congrArg Subtype.val h)
    rw [hp_eq, InformationTheory.binaryKL_zero_right q, ite_eq_right (fun h ↦ hq_ne h), top_add]
    exact le_top
  · have hp_lt_one : (p : ℝ) < 1 := hp_le.trans_lt hp1
    rw [InformationTheory.binaryKL_of_pos_of_lt_one q hp_pos hp_lt_one]
    set X : ℝ := (q : ℝ) * Real.log ((q : ℝ) / p) +
      (1 - (q : ℝ)) * Real.log ((1 - (q : ℝ)) / (1 - p))
    have hX_eq : ENNReal.ofReal X = ENNReal.ofReal (max 0 X) := by
      rcases le_total 0 X with hX | hX
      · rw [max_eq_right hX]
      · rw [max_eq_left hX, ENNReal.ofReal_of_nonpos hX, ENNReal.ofReal_zero]
    rw [hX_eq, ← ENNReal.ofReal_add (le_max_left 0 X) (Real.log_nonneg (by norm_num))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1p : 0 < 1 - (p : ℝ) := sub_pos.2 hp_lt_one
    have h1q : 0 < 1 - (q : ℝ) := sub_pos.2 hq1
    have h_ident : X + Real.log 2 =
        (Real.log 2 - Real.binEntropy q) + (q : ℝ) * Real.log (1 / (p : ℝ)) +
          (1 - (q : ℝ)) * Real.log (1 / (1 - (p : ℝ))) := by
      dsimp [X]
      rw [Real.log_div hq0.ne' hp_pos.ne', Real.log_div h1q.ne' h1p.ne',
        one_div, Real.log_inv, one_div, Real.log_inv,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
      ring
    have h_ent : 0 ≤ Real.log 2 - Real.binEntropy q := sub_nonneg.2 Real.binEntropy_le_log_two
    have h_pmax : (q : ℝ) * Real.log (1 / pMax) ≤ (q : ℝ) * Real.log (1 / (p : ℝ)) := by
      gcongr
    have h_comp : 0 ≤ (1 - (q : ℝ)) * Real.log (1 / (1 - (p : ℝ))) :=
      mul_nonneg h1q.le (Real.log_nonneg ((one_le_div h1p).2 (by linarith [p.2.1])))
    have h_real : (1 - ε') * Real.log (1 / pMax) ≤ X + Real.log 2 := by
      change (q : ℝ) * Real.log (1 / pMax) ≤ X + Real.log 2
      linarith [h_ident, h_ent, h_pmax, h_comp]
    exact h_real.trans (add_le_add_left (le_max_right 0 X) _)

private lemma pMax_le_one_sub_of_log_two_lt {pMax ε' : ℝ} (hp0 : 0 < pMax)
    (_hε0 : 0 < ε') (hε1 : ε' < 1)
    (h_lt : Real.log 2 < (1 - ε') * Real.log (1 / pMax)) :
    pMax ≤ 1 - ε' := by
  by_contra! hgt
  set q : ℝ := 1 - ε'
  have hq0 : 0 < q := sub_pos.2 hε1
  have h1q : 0 < 1 - q := by dsimp [q]; linarith
  have h_log_lt : Real.log (1 / pMax) < Real.log (1 / q) :=
    Real.log_lt_log (one_div_pos.2 hp0) (one_div_lt_one_div_of_lt hq0 hgt)
  have h_mul_lt : q * Real.log (1 / pMax) < -q * Real.log q := by
    have h := mul_lt_mul_of_pos_left h_log_lt hq0
    rw [show (1 : ℝ) / q = q⁻¹ from one_div q, Real.log_inv] at h
    linarith
  have h_comp_nn : 0 ≤ -(1 - q) * Real.log (1 - q) := by
    have hlog_neg : Real.log (1 - q) ≤ 0 := Real.log_nonpos h1q.le (by linarith)
    nlinarith
  have h_le_log2 : -q * Real.log q ≤ Real.log 2 := by
    have hent := Real.binEntropy_le_log_two (p := q)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog] at hent
    linarith
  exact absurd (h_lt.trans (h_mul_lt.trans_le h_le_log2)) (lt_irrefl _)

/-- **Mutual information criterion (multiplicative `ℝ≥0∞` form)**: if
$0 < p_{\max} < 1$ and there exists $\epsilon \in (0, 1]$ such that
$I_{\mu,\mathrm{ALG}}(M; X) + \log 2 \le (1 - \epsilon) \log(1 / p_{\max})$ for every algorithm
`alg`, then $\mathfrak{M}_{-}(\delta) \ge \Delta$ for all $\delta \in [0, \epsilon)$. -/
theorem mi_criterion_mul_le_isdmLowerMinimaxQuantile {X M D : Type*} [MeasurableSpace M]
    [MeasurableSpace X] (μ : Measure M) [IsProbabilityMeasure μ]
    (P : D → Kernel M X) [∀ alg, IsMarkovKernel (P alg)]
    {L : M → X → ℝ} (hL : Measurable (Function.uncurry L)) (Δ : ℝ)
    (hp0 : 0 < maxBallMass μ L Δ) (hp1 : maxBallMass μ L Δ < 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (h_mi : ∀ alg : D,
      InformationTheory.channelMutualInfo μ (P alg) + ENNReal.ofReal (Real.log 2) ≤
        ENNReal.ofReal ((1 - ε) * Real.log (1 / maxBallMass μ L Δ)))
    {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) ε) :
    ENNReal.ofReal Δ ≤ isdmLowerMinimaxQuantile (fun m alg ↦ P alg m) L δ := by
  rcases isEmpty_or_nonempty D with _ | _
  · simp
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · rw [ENNReal.ofReal_of_nonpos hΔ]; exact zero_le
  · set pMax := maxBallMass μ L Δ
    have hlog_pos : 0 < Real.log (1 / pMax) :=
      Real.log_pos ((one_lt_div hp0).2 hp1)
    set ε' : ℝ := (δ + ε) / 2
    have hδε' : δ < ε' := by dsimp [ε']; linarith [hδ.2]
    have hε'ε : ε' < ε := by dsimp [ε']; linarith [hδ.2]
    have hε'0 : 0 < ε' := hδ.1.trans_lt hδε'
    have hε'1 : ε' < 1 := hε'ε.trans_le hε.2
    refine le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_real_tail
      (fun m alg ↦ P alg m) L δ hΔ.le ?_
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε'0).2 hδε') ?_
    refine le_iInf fun alg ↦ ?_
    let Q : Measure X := P alg ∘ₘ μ
    let E : Set (M × X) := {z | L z.1 z.2 ≤ Δ}
    have hE : MeasurableSet E := measurableSet_le hL measurable_const
    let r : unitInterval := ⟨(μ ⊗ₘ P alg).real E, by simp⟩
    let p : unitInterval := bayesSuccessProb μ L Δ Q
    have hp_le : (p : ℝ) ≤ pMax := bayesSuccessProb_le_maxBallMass μ hL Δ Q
    have h_strict_rhs :
        ENNReal.ofReal ((1 - ε) * Real.log (1 / pMax)) <
          ENNReal.ofReal ((1 - ε') * Real.log (1 / pMax)) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos (sub_pos.2 hε'1) hlog_pos)).2
        (mul_lt_mul_of_pos_right (by linarith) hlog_pos)
    have h_dp : InformationTheory.binaryKL r p ≤ InformationTheory.channelMutualInfo μ (P alg) := by
      rw [InformationTheory.channelMutualInfo_eq_klDiv_compProd_prod]
      exact InformationTheory.binaryKL_measureReal_le_klDiv (μ ⊗ₘ P alg) (μ.prod Q) hE
    have h_add_lt :
        InformationTheory.binaryKL r p + ENNReal.ofReal (Real.log 2) <
          InformationTheory.binaryKL ⟨1 - ε', by linarith, by linarith⟩ p +
            ENNReal.ofReal (Real.log 2) :=
      ((add_le_add_left h_dp _).trans (h_mi alg)).trans_lt
        (h_strict_rhs.trans_le (ofReal_mul_log_inv_le_binaryKL_add_log_two hp0 hp1 hε'0 hε'1 hp_le))
    have h_kl_lt :
        InformationTheory.binaryKL r p <
          InformationTheory.binaryKL ⟨1 - ε', by linarith, by linarith⟩ p := by
      by_contra! hge
      exact h_add_lt.not_ge (add_le_add_left hge _)
    have h_log2_lt : Real.log 2 < (1 - ε') * Real.log (1 / pMax) := by
      have h1 : ENNReal.ofReal (Real.log 2) < ENNReal.ofReal ((1 - ε') * Real.log (1 / pMax)) :=
        (le_add_self.trans (h_mi alg)).trans_lt h_strict_rhs
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (sub_pos.2 hε'1) hlog_pos)).1 h1
    have hp_le_q : (p : ℝ) ≤ 1 - ε' :=
      hp_le.trans (pMax_le_one_sub_of_log_two_lt hp0 hε'0 hε'1 h_log2_lt)
    let q : unitInterval := ⟨1 - ε', by linarith, by linarith⟩
    have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
      Real.convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
    have hf_lt :
        InformationTheory.fDiv (fun t : ℝ ↦ t * Real.log t)
          (bernoulliMeasure true false r) (bernoulliMeasure true false p) <
        if (p : ℝ) ≤ (q : ℝ) then
          InformationTheory.fDiv (fun t : ℝ ↦ t * Real.log t)
            (bernoulliMeasure true false q) (bernoulliMeasure true false p)
        else 0 := by
      simp only [show (p : ℝ) ≤ (q : ℝ) from hp_le_q, ↓reduceIte, InformationTheory.fDiv_mul_log,
        ← InformationTheory.binaryKL_def]
      exact h_kl_lt
    have hr_lt : (r : ℝ) < 1 - ε' :=
      InformationTheory.bernoulliMeasure_lt_of_fDiv_lt hcvx (by simp) hf_lt
    have h_tail_gt : ε' < (μ ⊗ₘ P alg).real {z : M × X | Δ < L z.1 z.2} := by
      have hcompl : {z : M × X | Δ < L z.1 z.2} = Eᶜ := by ext z; simp [E]
      rw [hcompl, probReal_compl_eq_one_sub hE]
      dsimp [r] at hr_lt
      linarith
    exact le_iSup_tail_of_bayes_tail_gt μ (P alg) hL hε'0.le h_tail_gt

/-- **Mutual information criterion (quotient form)**: if $p_{\max} < 1$, each algorithm has
finite mutual information $I_{\mu,\mathrm{ALG}}(M; X) < \infty$, and there exists
$\epsilon \in (0, 1]$ such that
$1 + (I_{\mu,\mathrm{ALG}}(M; X) + \log 2) / \log p_{\max} \ge \epsilon$ for all `alg`, then
$\mathfrak{M}_{-}(\delta) \ge \Delta$ for all $\delta \in (0, \epsilon)$. -/
theorem mi_criterion_le_isdmLowerMinimaxQuantile {X M D : Type*} [MeasurableSpace M]
    [MeasurableSpace X] (μ : Measure M) [IsProbabilityMeasure μ]
    (P : D → Kernel M X) [∀ alg, IsMarkovKernel (P alg)]
    {L : M → X → ℝ} (hL : Measurable (Function.uncurry L)) (Δ : ℝ)
    (hp1 : maxBallMass μ L Δ < 1)
    (hI_fin : ∀ alg : D, InformationTheory.channelMutualInfo μ (P alg) ≠ ⊤)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (h_mi : ∀ alg : D,
      ε ≤ 1 + ((InformationTheory.channelMutualInfo μ (P alg)).toReal + Real.log 2) /
        Real.log (maxBallMass μ L Δ))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) ε) :
    ENNReal.ofReal Δ ≤ isdmLowerMinimaxQuantile (fun m alg ↦ P alg m) L δ := by
  rcases lt_or_ge 0 (maxBallMass μ L Δ) with hp0 | hp_le0
  · refine mi_criterion_mul_le_isdmLowerMinimaxQuantile μ P hL Δ hp0 hp1 hε (fun alg ↦ ?_)
      ⟨hδ.1.le, hδ.2⟩
    set pMax := maxBallMass μ L Δ
    have hlog_neg : Real.log pMax < 0 := Real.log_neg hp0 hp1
    have hq := h_mi alg
    have h_sub : (InformationTheory.channelMutualInfo μ (P alg)).toReal + Real.log 2 ≤
        (1 - ε) * (-Real.log pMax) := by
      have h1 : (ε - 1) * Real.log pMax ≥
          (InformationTheory.channelMutualInfo μ (P alg)).toReal + Real.log 2 := by
        have hm := mul_le_mul_of_nonpos_right (by linarith [hq] : ε - 1 ≤
          ((InformationTheory.channelMutualInfo μ (P alg)).toReal + Real.log 2) / Real.log pMax)
          hlog_neg.le
        rwa [div_mul_cancel₀ _ hlog_neg.ne] at hm
      linarith
    rw [← ENNReal.ofReal_toReal (hI_fin alg),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num)),
      one_div, Real.log_inv]
    exact ENNReal.ofReal_le_ofReal h_sub
  · rcases isEmpty_or_nonempty D with _ | _
    · simp
    rcases le_or_gt Δ 0 with hΔ | hΔ
    · rw [ENNReal.ofReal_of_nonpos hΔ]; exact zero_le
    · set ε' : ℝ := (δ + 1) / 2
      have hδ1 : δ < 1 := hδ.2.trans_le hε.2
      have hδε' : δ < ε' := by dsimp [ε']; linarith
      have hε'1 : ε' < 1 := by dsimp [ε']; linarith
      have hε'0 : 0 < ε' := hδ.1.trans hδε'
      refine le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_real_tail
        (fun m alg ↦ P alg m) L δ hΔ.le ?_
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε'0).2 hδε') ?_
      refine le_iInf fun alg ↦ ?_
      refine le_iSup_tail_of_bayes_tail_gt μ (P alg) hL hε'0.le ?_
      let Q : Measure X := P alg ∘ₘ μ
      let E : Set (M × X) := {z | L z.1 z.2 ≤ Δ}
      have hE : MeasurableSet E := measurableSet_le hL measurable_const
      let r : unitInterval := ⟨(μ ⊗ₘ P alg).real E, by simp⟩
      let p : unitInterval := bayesSuccessProb μ L Δ Q
      have hp_zero : p = 0 := Subtype.ext <|
        le_antisymm ((bayesSuccessProb_le_maxBallMass μ hL Δ Q).trans hp_le0) p.2.1
      have h_dp : InformationTheory.binaryKL r p ≤
          InformationTheory.channelMutualInfo μ (P alg) := by
        rw [InformationTheory.channelMutualInfo_eq_klDiv_compProd_prod]
        exact InformationTheory.binaryKL_measureReal_le_klDiv (μ ⊗ₘ P alg) (μ.prod Q) hE
      have h_bin_ne_top : InformationTheory.binaryKL r 0 ≠ ⊤ := by
        rw [← hp_zero]
        exact ne_top_of_le_ne_top (hI_fin alg) h_dp
      have hr_zero : r = 0 := by
        rw [InformationTheory.binaryKL_zero_right] at h_bin_ne_top
        by_contra hr
        simp [hr] at h_bin_ne_top
      have hr_real : (μ ⊗ₘ P alg).real E = 0 := congrArg Subtype.val hr_zero
      have hcompl : {z : M × X | Δ < L z.1 z.2} = Eᶜ := by ext z; simp [E]
      rw [hcompl, probReal_compl_eq_one_sub hE, hr_real, sub_zero]
      exact hε'1

/-- **Mutual information criterion for strict minimax quantiles**: under the hypotheses of
`mi_criterion_le_isdmLowerMinimaxQuantile`, $\mathfrak{M}(\delta) \ge \Delta$ for all
$\delta \in (0, \epsilon)$. -/
theorem mi_criterion_le_isdmMinimaxQuantile {X M D : Type*} [MeasurableSpace M]
    [MeasurableSpace X] (μ : Measure M) [IsProbabilityMeasure μ]
    (P : D → Kernel M X) [∀ alg, IsMarkovKernel (P alg)]
    {L : M → X → ℝ} (hL : Measurable (Function.uncurry L)) (Δ : ℝ)
    (hp1 : maxBallMass μ L Δ < 1)
    (hI_fin : ∀ alg : D, InformationTheory.channelMutualInfo μ (P alg) ≠ ⊤)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (h_mi : ∀ alg : D,
      ε ≤ 1 + ((InformationTheory.channelMutualInfo μ (P alg)).toReal + Real.log 2) /
        Real.log (maxBallMass μ L Δ))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) ε) :
    ENNReal.ofReal Δ ≤ isdmMinimaxQuantile (fun m alg ↦ P alg m) L δ :=
  (mi_criterion_le_isdmLowerMinimaxQuantile μ P hL Δ hp1 hI_fin hε h_mi hδ).trans
    (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile _ L δ)

/-! ### Joint Non-Vacuity Sanity Check on `Fin 3` -/

/-- **Joint non-vacuity witness for interactive Fano and MI criterion on `Fin 3`**: there exist
a probability prior `μ` on `Fin 3`, an interactive Markov kernel family `P` on `Fin 3`, a jointly
measurable non-negative loss `L`, risk threshold `Δ = 1/2 > 0`, threshold `ε ∈ (0, 1)`, and risk
level `δ ∈ (0, ε)` simultaneously satisfying all hypotheses of
`interactiveFano_le_isdmLowerMinimaxQuantile` (for KL $f$-divergence) and
`mi_criterion_le_isdmLowerMinimaxQuantile`, with $0 < \Delta \le \mathfrak{M}_{-}(\delta) \le
\mathfrak{M}(\delta) < \infty$. -/
theorem exists_interactiveFano_and_mi_positive_witness :
    ∃ (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ)
      (P : Bool → Kernel (Fin 3) (Fin 3)) (_ : ∀ alg, IsMarkovKernel (P alg))
      (L : Fin 3 → Fin 3 → ℝ) (Δ ε δ : ℝ),
      Measurable (Function.uncurry L) ∧
      (∀ m x, 0 ≤ L m x) ∧
      0 < Δ ∧
      0 < maxBallMass μ L Δ ∧
      maxBallMass μ L Δ < 1 ∧
      (∀ alg, InformationTheory.channelMutualInfo μ (P alg) ≠ ⊤) ∧
      ε ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∀ alg, ε ≤ 1 + ((InformationTheory.channelMutualInfo μ (P alg)).toReal + Real.log 2) /
        Real.log (maxBallMass μ L Δ)) ∧
      δ ∈ Set.Ioo (0 : ℝ) ε ∧
      δ ∈ Set.Ico (0 : ℝ) (fanoUniformThreshold (fun t : ℝ ↦ t * Real.log t) μ P L Δ) ∧
      0 < ENNReal.ofReal Δ ∧
      ENNReal.ofReal Δ ≤ isdmLowerMinimaxQuantile (fun m alg ↦ P alg m) L δ ∧
      isdmMinimaxQuantile (fun m alg ↦ P alg m) L δ < ⊤ := by
  let μ : Measure (Fin 3) :=
    ENNReal.ofReal (1 / 3) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 3) • Measure.dirac 1 +
      ENNReal.ofReal (1 / 3) • Measure.dirac 2
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let P : Bool → Kernel (Fin 3) (Fin 3) := fun _ ↦ Kernel.const (Fin 3) μ
  have hP : ∀ alg, IsMarkovKernel (P alg) := fun _ ↦ inferInstance
  let L : Fin 3 → Fin 3 → ℝ := fun m x ↦ if m = x then 0 else 1
  have hL_meas : Measurable (Function.uncurry L) := Measurable.of_discrete
  have hL_nn : ∀ m x, 0 ≤ L m x := fun m x ↦ by by_cases h : m = x <;> simp [L, h]
  have h_ball : ∀ x : Fin 3, μ.real {m : Fin 3 | L m x ≤ (1 / 2 : ℝ)} = 1 / 3 := by
    intro x
    have hset : {m : Fin 3 | L m x ≤ (1 / 2 : ℝ)} = {x} := by
      ext m; by_cases h : m = x <;> simp [L, h]; norm_num
    rw [hset, measureReal_def]
    fin_cases x <;> simp [μ]
  have hp_val : maxBallMass μ L (1 / 2) = 1 / 3 := by
    rw [maxBallMass_def]
    simp_rw [h_ball, ciSup_const]
  have hlog2_lt_log3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let ε : ℝ := 1 - Real.log 2 / Real.log 3
  have hε0 : 0 < ε := by
    dsimp [ε]
    rw [sub_pos, div_lt_one hlog3_pos]
    exact hlog2_lt_log3
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    linarith [div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hlog3_pos.le]
  let δ : ℝ := ε / 2
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) ε := ⟨half_pos hε0, half_lt_self hε0⟩
  have h_mi : ∀ alg : Bool,
      ε ≤ 1 + ((InformationTheory.channelMutualInfo μ (P alg)).toReal + Real.log 2) /
        Real.log (maxBallMass μ L (1 / 2)) := by
    intro alg
    rw [hp_val]
    simp only [P, InformationTheory.channelMutualInfo_const, ENNReal.toReal_zero, zero_add,
      one_div, Real.log_inv, div_neg]
    dsimp [ε]
    linarith
  have h_fano_thr : ε ≤ fanoUniformThreshold (fun t : ℝ ↦ t * Real.log t) μ P L (1 / 2) := by
    rw [fanoUniformThreshold_def]
    refine le_csSup (bddAbove_fanoThresholdSet _ μ P L (1 / 2)) ?_
    refine ⟨⟨hε0.le, hε1⟩, μ, hμ, ?_⟩
    have h_lhs_zero :
        (⨆ alg : Bool, ∫⁻ m, InformationTheory.fDiv (fun t : ℝ ↦ t * Real.log t) (P alg m) μ ∂μ) =
          0 := by
      simp [P, InformationTheory.fDiv_self]
    rw [h_lhs_zero]
    let p := @bayesSuccessProb (Fin 3) (Fin 3) _ _ μ hμ L (1 / 2) μ hμ
    have hp_le_third : (p : ℝ) ≤ 1 / 3 := by
      rw [← hp_val]
      exact bayesSuccessProb_le_maxBallMass μ hL_meas (1 / 2) μ
    have hdiv : 1 / 3 < Real.log 2 / Real.log 3 := by
      rw [lt_div_iff₀ hlog3_pos,
        show (1 / 3 : ℝ) * Real.log 3 = Real.log (3 ^ (1 / 3 : ℝ)) by
          rw [Real.log_rpow (by norm_num)]]
      refine Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) ?_
      have hpow : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (2 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
    have hp_le_symm : (p : ℝ) ≤ 1 - ε := by
      dsimp [ε]
      linarith
    rw [bernoulliFDivThreshold_of_le _ hp_le_symm, InformationTheory.fDiv_mul_log,
      ← InformationTheory.binaryKL_def]
    rw [pos_iff_ne_zero, ne_eq, InformationTheory.binaryKL_eq_zero_iff]
    intro heq
    have hval := congrArg Subtype.val heq
    rw [unitInterval.coe_symm_eq] at hval
    change 1 - ε = (p : ℝ) at hval
    dsimp [ε] at hval
    linarith
  have h_lower : ENNReal.ofReal (1 / 2) ≤
      isdmLowerMinimaxQuantile (fun m alg ↦ P alg m) L δ :=
    mi_criterion_le_isdmLowerMinimaxQuantile μ P hL_meas (1 / 2)
      (by rw [hp_val]; norm_num)
      (fun _ ↦ by simp [P]) ⟨hε0, hε1⟩ h_mi hδ_mem
  have h_upper : isdmMinimaxQuantile (fun m alg ↦ P alg m) L δ ≤ ENNReal.ofReal 1 := by
    rw [isdmMinimaxQuantile_def]
    refine iInf_le_of_le true (iSup_le fun m ↦ (lossQuantile_le_iff _ _ _ _).2 ?_)
    have h_emp : {x : Fin 3 | ENNReal.ofReal 1 < ENNReal.ofReal (L m x)} = ∅ := by
      ext x; by_cases h : m = x <;> simp [L, h]
    rw [h_emp, measure_empty]
    exact zero_le
  exact ⟨μ, hμ, P, hP, L, 1 / 2, ε, δ, hL_meas, hL_nn, by norm_num,
    by rw [hp_val]; norm_num, by rw [hp_val]; norm_num,
    fun _ ↦ by simp [P], ⟨hε0, hε1⟩, h_mi, hδ_mem,
    ⟨hδ_mem.1.le, hδ_mem.2.trans_le h_fano_thr⟩,
    ENNReal.ofReal_pos.2 (by norm_num), h_lower, h_upper.trans_lt ENNReal.ofReal_lt_top⟩

end

end Papers.arxiv_2510_05808
