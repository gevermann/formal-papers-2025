module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Krishna
   Jagannathan, "Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate
   Feedback", arXiv:2507.08599 (v3), https://arxiv.org/abs/2507.08599v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Mathlib.Probability.Distributions.Binomial

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Core Carriers and Definitions for Unknown Binary Erasure Channel Transmission

Foundational definitions and canonical carriers for *Learning to Transmit Over Unknown Erasure
Channels with Empirical Erasure Rate Feedback* (`arXiv:2507.08599v3`):

- **Gaussian tail inverse (`gaussianQInv`)**: $Q^{-1}(\epsilon) = -z(\epsilon)$ via the standard
  Gaussian quantile function, with exact inversion $Q(Q^{-1}(\epsilon)) = \epsilon$ on $(0, 1)$ and
  $Q^{-1}(Q(x)) = x$ on $\mathbb{R}$.
- **Binary Erasure Channel (`becSingleChannel`, `becChannel`)**: single-letter channel defined
  directly via the canonical `InformationTheory.erasureChannel` applied to `PMF.pure`, and its
  $n$-fold memoryless extension `InformationTheory.dmcExtend n (becSingleChannel δ)`, erasure
  pattern sets `erasureSet`, erasure counts `erasureCount`, erasure masks `erasureMask`, and
  input-output compatibility `IsCompatibleOutput`.
- **Finite-blocklength BEC codes and Polyanskiy–Poor–Verdú bounds (`avgErrProb`, `maxErrProb`,
  `IsBECCode`, `becOptAvgErrProb`, `becOptMaxErrProb`, `ppvUpperBound`, `ppvLowerBound`,
  `optimalRate`, `optimalAvgRate`, `normalApproxRate`, `oracleSuccessBits`, `capacityOracleBits`,
  `strategyRegret`)**: average and maximum block decoding error probabilities, $(n, M, \epsilon)$-
  codes, optimal error and rate functions (with `optimalRate` under maximum error matching Section
  2.1), achievability and converse binomial bounds, and oracle throughput and regret.
- **Estimate-then-Transmit and Windowing strategies (`binomialPMF`, `empiricalRate`,
  `effectiveErrProb`, `expectedSuccessBits`, `paperFractionUpperBound`, `stepErrProb`,
  `stepEffectiveErrProb`, `gaussianEffectiveErrProb`, `stepSuccessBits`, `normThroughputFs`,
  `leadingThroughputFs`, `leadingSuccessBits`, `leadingSuccessBitsOfBackoff`,
  `leadingSuccessBitsOfErr`, `gaussianPenaltyFactor`, `windowBackoff`, `windowingSuccessBits`,
  `geomWindowVec`, `geomWindowSuccessBits`)**: exact and step-function throughput and regret models
  for two-phase and geometric windowing transmission protocols.

## Main declarations

- `Papers.arxiv_2507_08599.gaussianQInv`,
  `Papers.arxiv_2507_08599.gaussianQ_gaussianQInv`,
  `Papers.arxiv_2507_08599.gaussianQInv_gaussianQ`
- `Papers.arxiv_2507_08599.becSingleChannel`,
  `Papers.arxiv_2507_08599.infoCapacity_becSingleChannel`,
  `Papers.arxiv_2507_08599.becChannel`,
  `Papers.arxiv_2507_08599.erasureSet`, `Papers.arxiv_2507_08599.erasureCount`,
  `Papers.arxiv_2507_08599.erasureMask`, `Papers.arxiv_2507_08599.IsCompatibleOutput`
- `Papers.arxiv_2507_08599.codewordErrProb`, `Papers.arxiv_2507_08599.avgErrProb`,
  `Papers.arxiv_2507_08599.maxErrProb`, `Papers.arxiv_2507_08599.IsBECCode`,
  `Papers.arxiv_2507_08599.msgCount`, `Papers.arxiv_2507_08599.becOptAvgErrProb`,
  `Papers.arxiv_2507_08599.becOptMaxErrProb`, `Papers.arxiv_2507_08599.ppvUpperBound`,
  `Papers.arxiv_2507_08599.ppvLowerBound`, `Papers.arxiv_2507_08599.optimalRate`,
  `Papers.arxiv_2507_08599.optimalAvgRate`, `Papers.arxiv_2507_08599.normalApproxRate`,
  `Papers.arxiv_2507_08599.oracleSuccessBits`, `Papers.arxiv_2507_08599.capacityOracleBits`,
  `Papers.arxiv_2507_08599.strategyRegret`
- `Papers.arxiv_2507_08599.binomialPMF`, `Papers.arxiv_2507_08599.empiricalRate`,
  `Papers.arxiv_2507_08599.effectiveErrProb`, `Papers.arxiv_2507_08599.expectedSuccessBits`,
  `Papers.arxiv_2507_08599.paperFractionUpperBound`, `Papers.arxiv_2507_08599.stepErrProb`,
  `Papers.arxiv_2507_08599.stepEffectiveErrProb`,
  `Papers.arxiv_2507_08599.gaussianEffectiveErrProb`,
  `Papers.arxiv_2507_08599.stepSuccessBits`, `Papers.arxiv_2507_08599.normThroughputFs`,
  `Papers.arxiv_2507_08599.leadingThroughputFs`, `Papers.arxiv_2507_08599.leadingSuccessBits`,
  `Papers.arxiv_2507_08599.leadingSuccessBitsOfBackoff`,
  `Papers.arxiv_2507_08599.leadingSuccessBitsOfErr`,
  `Papers.arxiv_2507_08599.gaussianPenaltyFactor`, `Papers.arxiv_2507_08599.windowBackoff`,
  `Papers.arxiv_2507_08599.windowingSuccessBits`, `Papers.arxiv_2507_08599.geomWindowVec`,
  `Papers.arxiv_2507_08599.geomWindowSuccessBits`

## Source correspondence

- `2_preliminaries_and_problem_statement.tex`:
  `\label{sec:preliminaries_and_problem_formulation}`, `\label{eqn:optimal_oracle}`.
- `3.1_exploration_exploitation.tex`:
  `\label{eqn:NNN_eff_exact_expr}`, `\label{eqn:NNN_expression}`.
- `3.2_windowing.tex`: `\label{thm:geometric_windowing}`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2507_08599

/-! ### 1. Inverse Gaussian Tail Function $Q^{-1}$ -/

/-- Inverse of the standard Gaussian upper tail function $Q^{-1}(\epsilon) = -z(\epsilon)$,
defined via the standard Gaussian quantile `((gaussianReal 0 1).quantile ε)`. -/
@[expose]
def gaussianQInv (ε : ℝ) : ℝ :=
  -((gaussianReal 0 1).quantile ε)

/-- Definitional unfolding of `gaussianQInv`. -/
theorem gaussianQInv_def (ε : ℝ) :
    gaussianQInv ε = -((gaussianReal 0 1).quantile ε) := rfl

/-- On $(0, 1)$, $Q(Q^{-1}(\epsilon)) = \epsilon$. -/
@[simp, grind =]
theorem gaussianQ_gaussianQInv {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianQ (gaussianQInv ε) = ε :=
  gaussianQ_neg_quantile_gaussianReal hε

/-- Every real number $x \in \mathbb{R}$ satisfies $Q^{-1}(Q(x)) = x$. -/
@[simp, grind =]
theorem gaussianQInv_gaussianQ (x : ℝ) :
    gaussianQInv (gaussianQ x) = x := by
  have hx : gaussianQ x ∈ Set.Ioo (0 : ℝ) 1 := ⟨gaussianQ_pos x, gaussianQ_lt_one x⟩
  exact strictAnti_gaussianQ.injective (gaussianQ_gaussianQInv hx)

/-- At $\epsilon = 1 / 2$, $Q^{-1}(1 / 2) = 0$. -/
@[grind =]
theorem gaussianQInv_half : gaussianQInv (1 / 2) = 0 := by
  rw [gaussianQInv_def, quantile_gaussianReal_zero_one_half, neg_zero]

/-- On $(0, 1 / 2)$, $Q^{-1}(\epsilon) > 0$. -/
theorem gaussianQInv_pos_of_lt_half {ε : ℝ} (h0 : 0 < ε) (hhalf : ε < 1 / 2) :
    0 < gaussianQInv ε := by
  rw [gaussianQInv_def, neg_pos]
  exact quantile_gaussianReal_zero_one_lt_zero ⟨h0, hhalf⟩

/-- On $(0, 1 / 2]$, $Q^{-1}(\epsilon) \ge 0$. -/
theorem gaussianQInv_nonneg_of_le_half {ε : ℝ} (h0 : 0 < ε) (hhalf : ε ≤ 1 / 2) :
    0 ≤ gaussianQInv ε := by
  rcases eq_or_lt_of_le hhalf with rfl | hlt
  · rw [gaussianQInv_half]
  · exact (gaussianQInv_pos_of_lt_half h0 hlt).le

/-- Reflection symmetry $Q^{-1}(1 - \epsilon) = -Q^{-1}(\epsilon)$ for $\epsilon \in (0, 1)$. -/
theorem gaussianQInv_one_sub {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianQInv (1 - ε) = -gaussianQInv ε := by
  rw [gaussianQInv_def, gaussianQInv_def, quantile_gaussianReal_zero_one_one_sub hε, neg_neg]

/-! ### 2. Binary Erasure Channel (BEC) and Block Codes -/

/-- Single-letter Binary Erasure Channel (BEC) with erasure probability $\delta \in [0, 1]$,
defined via the canonical `InformationTheory.erasureChannel` applied to the noiseless binary
channel `PMF.pure`. It maps an input bit `x : Bool` to `some x` with probability $1 - \delta$ and
to `none` (the erasure symbol `?`) with probability $\delta$. -/
@[expose]
def becSingleChannel (δ : unitInterval) : DiscreteChannel Bool (Option Bool) :=
  InformationTheory.erasureChannel (δ : ℝ) δ.2.1 δ.2.2 (PMF.pure : DiscreteChannel Bool Bool)

/-- Definitional unfolding of `becSingleChannel`. -/
theorem becSingleChannel_def (δ : unitInterval) :
    becSingleChannel δ =
      InformationTheory.erasureChannel (δ : ℝ) δ.2.1 δ.2.2
        (PMF.pure : DiscreteChannel Bool Bool) := rfl

/-- Evaluation of `becSingleChannel` at the un-erased input symbol `some x`. -/
@[simp, grind =]
theorem becSingleChannel_apply_some_self (δ : unitInterval) (x : Bool) :
    becSingleChannel δ x (some x) = ENNReal.ofReal (1 - (δ : ℝ)) := by
  rw [becSingleChannel_def, erasureChannel_apply_some]
  simp

/-- Evaluation of `becSingleChannel` at the flipped un-erased symbol `some b` with `b ≠ x`. -/
theorem becSingleChannel_apply_some_ne (δ : unitInterval) {x b : Bool} (h : b ≠ x) :
    becSingleChannel δ x (some b) = 0 := by
  rw [becSingleChannel_def, erasureChannel_apply_some, PMF.pure_apply, ite_eq_right h, mul_zero]

/-- Evaluation of `becSingleChannel` at the erasure symbol `none` (`?`). -/
@[simp, grind =]
theorem becSingleChannel_apply_none (δ : unitInterval) (x : Bool) :
    becSingleChannel δ x none = ENNReal.ofReal (δ : ℝ) := by
  rw [becSingleChannel_def, erasureChannel_apply_none]

/-- Real transition probability of `becSingleChannel` at `some x` is $1 - \delta$. -/
@[grind =]
theorem toReal_becSingleChannel_apply_some_self (δ : unitInterval) (x : Bool) :
    (becSingleChannel δ x (some x)).toReal = 1 - (δ : ℝ) := by
  rw [becSingleChannel_apply_some_self, ENNReal.toReal_ofReal (sub_nonneg.mpr δ.2.2)]

/-- Real transition probability of `becSingleChannel` at `some b` (`b ≠ x`) is `0`. -/
theorem toReal_becSingleChannel_apply_some_ne (δ : unitInterval) {x b : Bool} (h : b ≠ x) :
    (becSingleChannel δ x (some b)).toReal = 0 := by
  rw [becSingleChannel_apply_some_ne δ h, ENNReal.toReal_zero]

/-- Real transition probability of `becSingleChannel` at `none` is $\delta$. -/
@[grind =]
theorem toReal_becSingleChannel_apply_none (δ : unitInterval) (x : Bool) :
    (becSingleChannel δ x none).toReal = (δ : ℝ) := by
  rw [becSingleChannel_apply_none, ENNReal.toReal_ofReal δ.2.1]

/-- Information capacity of the single-letter Binary Erasure Channel `becSingleChannel δ`
equals $1 - \delta$ bits per channel use. -/
theorem infoCapacity_becSingleChannel (δ : unitInterval) :
    infoCapacity (becSingleChannel δ) = 1 - (δ : ℝ) :=
  infoCapacity_erasureChannel_pure (δ : ℝ) δ.2.1 δ.2.2

/-- $n$-fold memoryless Binary Erasure Channel `dmcExtend n (becSingleChannel δ)` mapping
`Fin n → Bool` to `PMF (Fin n → Option Bool)`. -/
abbrev becChannel (n : ℕ) (δ : unitInterval) :
    DiscreteChannel (Fin n → Bool) (Fin n → Option Bool) :=
  dmcExtend n (becSingleChannel δ)

/-- The set of erased coordinate indices `{i : Fin n | y i = none}` of a received BEC word `y`. -/
@[expose]
def erasureSet {n : ℕ} (y : Fin n → Option Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ y i = none

/-- Definitional unfolding of `erasureSet`. -/
theorem erasureSet_def {n : ℕ} (y : Fin n → Option Bool) :
    erasureSet y = Finset.univ.filter fun i ↦ y i = none := rfl

/-- Membership in `erasureSet y` holds iff `y i = none`. -/
@[simp, grind =]
theorem mem_erasureSet_iff {n : ℕ} {y : Fin n → Option Bool} {i : Fin n} :
    i ∈ erasureSet y ↔ y i = none := by
  simp [erasureSet_def]

/-- Total number of erasures $|E(y)|$ in a received BEC word `y`. -/
@[expose]
def erasureCount {n : ℕ} (y : Fin n → Option Bool) : ℕ :=
  (erasureSet y).card

/-- Definitional unfolding of `erasureCount`. -/
theorem erasureCount_def {n : ℕ} (y : Fin n → Option Bool) :
    erasureCount y = (erasureSet y).card := rfl

/-- The output word produced when codeword `x : Fin n → Bool` experiences erasures on
`E : Finset (Fin n)`. -/
@[expose]
def erasureMask {n : ℕ} (x : Fin n → Bool) (E : Finset (Fin n)) : Fin n → Option Bool :=
  fun i ↦ if i ∈ E then none else some (x i)

/-- Definitional unfolding of `erasureMask`. -/
theorem erasureMask_def {n : ℕ} (x : Fin n → Bool) (E : Finset (Fin n)) :
    erasureMask x E = fun i ↦ if i ∈ E then none else some (x i) := rfl

/-- Coordinatewise evaluation of `erasureMask`. -/
@[grind =]
theorem erasureMask_apply {n : ℕ} (x : Fin n → Bool) (E : Finset (Fin n)) (i : Fin n) :
    erasureMask x E i = if i ∈ E then none else some (x i) := rfl

/-- The erasure set of `erasureMask x E` recovers `E`. -/
@[simp, grind =]
theorem erasureSet_erasureMask {n : ℕ} (x : Fin n → Bool) (E : Finset (Fin n)) :
    erasureSet (erasureMask x E) = E := by
  ext i
  simp [erasureMask_def]

/-- The erasure count of `erasureMask x E` equals `E.card`. -/
@[simp, grind =]
theorem erasureCount_erasureMask {n : ℕ} (x : Fin n → Bool) (E : Finset (Fin n)) :
    erasureCount (erasureMask x E) = E.card := by
  rw [erasureCount_def, erasureSet_erasureMask]

/-- An output word `y : Fin n → Option Bool` is compatible with input codeword `x : Fin n → Bool`
if every coordinate is either erased (`none`) or equal to `some (x i)`. -/
@[expose]
def IsCompatibleOutput {n : ℕ} (x : Fin n → Bool) (y : Fin n → Option Bool) : Prop :=
  ∀ i : Fin n, y i = none ∨ y i = some (x i)

/-- Definitional unfolding of `IsCompatibleOutput`. -/
theorem isCompatibleOutput_def {n : ℕ} (x : Fin n → Bool) (y : Fin n → Option Bool) :
    IsCompatibleOutput x y = ∀ i : Fin n, y i = none ∨ y i = some (x i) := rfl

/-- Equivalence characterization of `IsCompatibleOutput`. -/
@[grind =]
theorem isCompatibleOutput_iff {n : ℕ} {x : Fin n → Bool} {y : Fin n → Option Bool} :
    IsCompatibleOutput x y ↔ ∀ i : Fin n, y i = none ∨ y i = some (x i) := Iff.rfl

/-- `erasureMask x E` is always compatible with `x`. -/
theorem isCompatibleOutput_erasureMask {n : ℕ} (x : Fin n → Bool) (E : Finset (Fin n)) :
    IsCompatibleOutput x (erasureMask x E) := by
  intro i
  by_cases hi : i ∈ E <;> simp [hi, erasureMask_apply]

/-- An output word `y` is compatible with `x` iff `y = erasureMask x (erasureSet y)`. -/
theorem isCompatibleOutput_iff_eq_erasureMask {n : ℕ} {x : Fin n → Bool}
    {y : Fin n → Option Bool} :
    IsCompatibleOutput x y ↔ y = erasureMask x (erasureSet y) := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ isCompatibleOutput_erasureMask x (erasureSet y)⟩
  rcases h i with hi | hi <;> simp [hi, erasureMask_apply]

/-! ### 3. Block Decoding Error Probabilities, $(n, M, \epsilon)$-Codes, and PPV Bounds -/

/-- Per-codeword probability of decoding error $1 - \mathbb{P}(\hat{X} = m \mid X = m)$ for message
`m : Fin M` under block code `C` on the BEC with erasure probability $\delta$. -/
@[expose]
def codewordErrProb {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) (m : Fin M) : ℝ :=
  codeWordError (becSingleChannel δ) C m

/-- Definitional unfolding of `codewordErrProb`. -/
theorem codewordErrProb_def {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) (m : Fin M) :
    codewordErrProb δ C m = codeWordError (becSingleChannel δ) C m := rfl

/-- **Average probability of error** $\epsilon_{\mathrm{av}} = \frac{1}{|\mathcal{C}|}
\sum_{x \in \mathcal{C}} (1 - \mathbb{P}(\hat{X} = x \mid X = x))$ for block code `C` over the BEC
with erasure probability $\delta$. -/
@[expose]
def avgErrProb {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) : ℝ :=
  avgBlockError (becSingleChannel δ) C

/-- Definitional unfolding of `avgErrProb`. -/
theorem avgErrProb_def {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) :
    avgErrProb δ C = avgBlockError (becSingleChannel δ) C := rfl

/-- **Maximum probability of error** $\epsilon_{\max} = \max_{x \in \mathcal{C}}
(1 - \mathbb{P}(\hat{X} = x \mid X = x))$ for block code `C` over the BEC with erasure probability
$\delta$. -/
@[expose]
def maxErrProb {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) : ℝ :=
  maxBlockError (becSingleChannel δ) C

/-- Definitional unfolding of `maxErrProb`. -/
theorem maxErrProb_def {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) :
    maxErrProb δ C = maxBlockError (becSingleChannel δ) C := rfl

/-- Rate $r = \frac{\log_2 |\mathcal{C}|}{n}$ of a block code of blocklength $n$ and codebook size
$M = |\mathcal{C}|$. -/
@[expose]
def codeRate (n M : ℕ) : ℝ :=
  Real.logb 2 (M : ℝ) / (n : ℝ)

/-- Definitional unfolding of `codeRate`. -/
theorem codeRate_def (n M : ℕ) :
    codeRate n M = Real.logb 2 (M : ℝ) / (n : ℝ) := rfl

/-- An **$(n, M, \epsilon)$-code** for the BEC with erasure probability $\delta$ is a nonempty block
code of blocklength $n$ and codebook size $M > 0$ whose maximum probability of error equals
$\epsilon$. -/
@[expose]
def IsBECCode {n M : ℕ} (δ : unitInterval) (ε : ℝ)
    (C : ChannelBlockCode Bool (Option Bool) n M) : Prop :=
  0 < M ∧ maxErrProb δ C = ε

/-- Definitional unfolding of `IsBECCode`. -/
theorem isBECCode_def {n M : ℕ} (δ : unitInterval) (ε : ℝ)
    (C : ChannelBlockCode Bool (Option Bool) n M) :
    IsBECCode δ ε C = (0 < M ∧ maxErrProb δ C = ε) := rfl

/-- Equivalence characterization of `IsBECCode`. -/
@[grind =]
theorem isBECCode_iff {n M : ℕ} {δ : unitInterval} {ε : ℝ}
    {C : ChannelBlockCode Bool (Option Bool) n M} :
    IsBECCode δ ε C ↔ 0 < M ∧ maxErrProb δ C = ε := Iff.rfl

/-- Number of codewords $M(n, r) = \max(1, \lceil 2^{n r} \rceil)$ associated with blocklength $n$
and real rate $r$. -/
@[expose]
def msgCount (n : ℕ) (r : ℝ) : ℕ :=
  max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊

/-- Definitional unfolding of `msgCount`. -/
theorem msgCount_def (n : ℕ) (r : ℝ) :
    msgCount n r = max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊ := rfl

/-- `1 ≤ msgCount n r` for all $n$ and $r$. -/
theorem one_le_msgCount (n : ℕ) (r : ℝ) : 1 ≤ msgCount n r :=
  le_max_left 1 _

/-- `0 < msgCount n r` for all $n$ and $r$. -/
theorem msgCount_pos (n : ℕ) (r : ℝ) : 0 < msgCount n r :=
  one_le_msgCount n r

/-- $2^{n r} \le M(n, r)$ for all $n$ and $r$. -/
theorem rpow_le_msgCount (n : ℕ) (r : ℝ) :
    (2 : ℝ) ^ ((n : ℝ) * r) ≤ (msgCount n r : ℝ) := by
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast le_max_right 1 ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊

/-- $M(n, r) - 1 \le 2^{n r}$ for all $n$ and $r$. -/
theorem msgCount_sub_one_le_rpow (n : ℕ) (r : ℝ) :
    ((msgCount n r - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r) := by
  have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * r) := Real.rpow_pos_of_pos two_pos _
  rcases le_or_gt ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊ 1 with hle | hgt
  · have h1 : msgCount n r = 1 := max_eq_left hle
    rw [h1]
    simpa using hpos.le
  · have heq : msgCount n r = ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊ := max_eq_right hgt.le
    rw [heq, Nat.cast_sub hgt.le, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hpos.le]

/-- At dyadic rate $r = k / n$ ($n > 0$), `msgCount n (k / n) = 2 ^ k`. -/
theorem msgCount_div_nat (n k : ℕ) (hn : 0 < n) :
    msgCount n ((k : ℝ) / (n : ℝ)) = 2 ^ k := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [msgCount_def, mul_div_cancel₀ _ hn_ne, Real.rpow_natCast]
  have hceil : ⌈((2 : ℝ) ^ k)⌉₊ = 2 ^ k := by
    exact_mod_cast Nat.ceil_natCast (2 ^ k)
  rw [hceil]
  exact max_eq_right (Nat.one_le_two_pow)

/-- Minimum average block decoding error probability $\epsilon_{\mathrm{av}}(\delta, n, r)$ over all
block codes of blocklength $n$ and message count `msgCount n r`. -/
@[expose]
def becOptAvgErrProb (δ : unitInterval) (n : ℕ) (r : ℝ) : ℝ :=
  sInf (Set.range fun C : ChannelBlockCode Bool (Option Bool) n (msgCount n r) ↦ avgErrProb δ C)

/-- Definitional unfolding of `becOptAvgErrProb`. -/
theorem becOptAvgErrProb_def (δ : unitInterval) (n : ℕ) (r : ℝ) :
    becOptAvgErrProb δ n r =
      sInf (Set.range fun C : ChannelBlockCode Bool (Option Bool) n (msgCount n r) ↦
        avgErrProb δ C) := rfl

/-- Minimum maximum block decoding error probability $\epsilon(\delta, n, r)$ over all block codes
of blocklength $n$ and message count `msgCount n r`. -/
@[expose]
def becOptMaxErrProb (δ : unitInterval) (n : ℕ) (r : ℝ) : ℝ :=
  sInf (Set.range fun C : ChannelBlockCode Bool (Option Bool) n (msgCount n r) ↦ maxErrProb δ C)

/-- Definitional unfolding of `becOptMaxErrProb`. -/
theorem becOptMaxErrProb_def (δ : unitInterval) (n : ℕ) (r : ℝ) :
    becOptMaxErrProb δ n r =
      sInf (Set.range fun C : ChannelBlockCode Bool (Option Bool) n (msgCount n r) ↦
        maxErrProb δ C) := rfl

/-- Polyanskiy–Poor–Verdú random-coding upper bound on the BEC block error probability:
$\sum_{t=0}^n \binom{n}{t} \delta^t (1 - \delta)^{n-t} 2^{-[n(1 - r) - t]^+}$. -/
@[expose]
def ppvUpperBound (δ : unitInterval) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (n + 1),
    (n.choose t : ℝ) * (δ : ℝ) ^ t * (1 - (δ : ℝ)) ^ (n - t) *
      (2 : ℝ) ^ (-max ((n : ℝ) * (1 - r) - (t : ℝ)) 0)

/-- Definitional unfolding of `ppvUpperBound`. -/
theorem ppvUpperBound_def (δ : unitInterval) (n : ℕ) (r : ℝ) :
    ppvUpperBound δ n r =
      ∑ t ∈ Finset.range (n + 1),
        (n.choose t : ℝ) * (δ : ℝ) ^ t * (1 - (δ : ℝ)) ^ (n - t) *
          (2 : ℝ) ^ (-max ((n : ℝ) * (1 - r) - (t : ℝ)) 0) := rfl

/-- Polyanskiy–Poor–Verdú converse lower bound on the BEC block error probability:
$\sum_{t = \lfloor n(1 - r) \rfloor + 1}^n \binom{n}{t} \delta^t (1 - \delta)^{n-t}
(1 - 2^{n(1 - r)} / 2^t)$. -/
@[expose]
def ppvLowerBound (δ : unitInterval) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico (⌊(n : ℝ) * (1 - r)⌋₊ + 1) (n + 1),
    (n.choose t : ℝ) * (δ : ℝ) ^ t * (1 - (δ : ℝ)) ^ (n - t) *
      (1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ t)

/-- Definitional unfolding of `ppvLowerBound`. -/
theorem ppvLowerBound_def (δ : unitInterval) (n : ℕ) (r : ℝ) :
    ppvLowerBound δ n r =
      ∑ t ∈ Finset.Ico (⌊(n : ℝ) * (1 - r)⌋₊ + 1) (n + 1),
        (n.choose t : ℝ) * (δ : ℝ) ^ t * (1 - (δ : ℝ)) ^ (n - t) *
          (1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ t) := rfl

/-- Optimal finite-blocklength coding rate $r^*(\delta, n, \epsilon)$ at blocklength $n$ and target
maximum probability of error $\epsilon$ (matching Section 2.1 where $\epsilon \equiv
\epsilon_{\max}$). -/
@[expose]
def optimalRate (δ : unitInterval) (n : ℕ) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ becOptMaxErrProb δ n r ≤ ε}

/-- Definitional unfolding of `optimalRate`. -/
theorem optimalRate_def (δ : unitInterval) (n : ℕ) (ε : ℝ) :
    optimalRate δ n ε = sSup {r : ℝ | 0 ≤ r ∧ becOptMaxErrProb δ n r ≤ ε} := rfl

/-- Optimal finite-blocklength coding rate $r_{\mathrm{av}}^*(\delta, n, \epsilon)$ at blocklength
$n$ and target average probability of error $\epsilon$. -/
@[expose]
def optimalAvgRate (δ : unitInterval) (n : ℕ) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ becOptAvgErrProb δ n r ≤ ε}

/-- Definitional unfolding of `optimalAvgRate`. -/
theorem optimalAvgRate_def (δ : unitInterval) (n : ℕ) (ε : ℝ) :
    optimalAvgRate δ n ε = sSup {r : ℝ | 0 ≤ r ∧ becOptAvgErrProb δ n r ≤ ε} := rfl

/-- Second-order normal approximation $(1 - \delta) - \sqrt{\frac{\delta(1 - \delta)}{n}}
Q^{-1}(\epsilon)$ to the optimal finite-blocklength BEC rate $r^*(\delta, n, \epsilon)$. -/
@[expose]
def normalApproxRate (δ : unitInterval) (n : ℕ) (ε : ℝ) : ℝ :=
  (1 - (δ : ℝ)) - Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (n : ℝ)) * gaussianQInv ε

/-- Definitional unfolding of `normalApproxRate`. -/
theorem normalApproxRate_def (δ : unitInterval) (n : ℕ) (ε : ℝ) :
    normalApproxRate δ n ε =
      (1 - (δ : ℝ)) - Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (n : ℝ)) * gaussianQInv ε := rfl

/-- Expected number of successfully-decoded information bits $\mathcal{N}^o(\epsilon_{\mathrm{eff}})
= T \cdot r^*(T, \epsilon_{\mathrm{eff}}) \cdot (1 - \epsilon_{\mathrm{eff}})$ achieved by an oracle
who knows $\delta$. -/
@[expose]
def oracleSuccessBits (δ : unitInterval) (T : ℕ) (εeff : ℝ) : ℝ :=
  (T : ℝ) * optimalRate δ T εeff * (1 - εeff)

/-- Definitional unfolding of `oracleSuccessBits`. -/
theorem oracleSuccessBits_def (δ : unitInterval) (T : ℕ) (εeff : ℝ) :
    oracleSuccessBits δ T εeff = (T : ℝ) * optimalRate δ T εeff * (1 - εeff) := rfl

/-- Leading-order step-function capacity oracle throughput $T (1 - \delta) (1 -
\epsilon_{\mathrm{eff}})$. -/
@[expose]
def capacityOracleBits (δ : unitInterval) (T : ℕ) (εeff : ℝ) : ℝ :=
  (T : ℝ) * (1 - (δ : ℝ)) * (1 - εeff)

/-- Definitional unfolding of `capacityOracleBits`. -/
theorem capacityOracleBits_def (δ : unitInterval) (T : ℕ) (εeff : ℝ) :
    capacityOracleBits δ T εeff = (T : ℝ) * (1 - (δ : ℝ)) * (1 - εeff) := rfl

/-- Regret $\mathcal{R}(\epsilon_{\mathrm{eff}}) = \mathcal{N}^o(\epsilon_{\mathrm{eff}}) -
\mathcal{N}(\epsilon_{\mathrm{eff}})$ measuring the performance gap between an oracle and a
transmission strategy. -/
@[expose]
def strategyRegret (oracleBits strategyBits : ℝ) : ℝ :=
  oracleBits - strategyBits

/-- Definitional unfolding of `strategyRegret`. -/
theorem strategyRegret_def (oracleBits strategyBits : ℝ) :
    strategyRegret oracleBits strategyBits = oracleBits - strategyBits := rfl

/-! ### 4. Estimate-then-Transmit and Windowing Strategy Definitions -/

/-- Binomial probability mass function $f_K(k) = \binom{n}{k} \delta^k (1 - \delta)^{n - k}$. -/
@[expose]
def binomialPMF (n : ℕ) (δ : unitInterval) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (δ : ℝ) ^ k * (1 - (δ : ℝ)) ^ (n - k)

/-- Definitional unfolding of `binomialPMF`. -/
theorem binomialPMF_def (n : ℕ) (δ : unitInterval) (k : ℕ) :
    binomialPMF n δ k = (n.choose k : ℝ) * (δ : ℝ) ^ k * (1 - (δ : ℝ)) ^ (n - k) := rfl

/-- `binomialPMF n δ k` is nonnegative for all $n, \delta, k$. -/
theorem binomialPMF_nonneg (n : ℕ) (δ : unitInterval) (k : ℕ) :
    0 ≤ binomialPMF n δ k := by
  rw [binomialPMF_def]
  have h1 : 0 ≤ (δ : ℝ) := δ.2.1
  have h2 : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr δ.2.2
  positivity

/-- For all $n, \delta, k$, `Bin(n, δ).real {k} = binomialPMF n δ k`. -/
theorem binomial_real_singleton_eq_binomialPMF (n : ℕ) (δ : unitInterval) (k : ℕ) :
    Bin(n, δ).real {k} = binomialPMF n δ k := by
  rw [ProbabilityTheory.binomial_real_singleton, binomialPMF_def]

/-- Empirical-rate transmission rule $\rho = \max(0, 1 - k / T_e - b)$ after observing $k$ erasures
in $T_e$ estimation bits with rate backoff $b$. -/
@[expose]
def empiricalRate (Te k : ℕ) (b : ℝ) : ℝ :=
  max 0 (1 - (k : ℝ) / (Te : ℝ) - b)

/-- Definitional unfolding of `empiricalRate`. -/
theorem empiricalRate_def (Te k : ℕ) (b : ℝ) :
    empiricalRate Te k b = max 0 (1 - (k : ℝ) / (Te : ℝ) - b) := rfl

/-- `0 ≤ empiricalRate Te k b` for all $T_e, k, b$. -/
theorem empiricalRate_nonneg (Te k : ℕ) (b : ℝ) :
    0 ≤ empiricalRate Te k b :=
  le_max_left 0 _

/-- Average block error probability $\epsilon_{\mathrm{eff}}(b) = \mathbb{E}[\epsilon(\delta, T_t,
\rho)]$ of the Estimate-then-Transmit strategy under a general block error function $\epsilon$. -/
@[expose]
def effectiveErrProb (ε : unitInterval → ℕ → ℝ → ℝ) (δ : unitInterval) (T Te : ℕ) (b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Te + 1),
    binomialPMF Te δ k * ε δ (T - Te) (empiricalRate Te k b)

/-- Definitional unfolding of `effectiveErrProb`. -/
theorem effectiveErrProb_def (ε : unitInterval → ℕ → ℝ → ℝ) (δ : unitInterval) (T Te : ℕ)
    (b : ℝ) :
    effectiveErrProb ε δ T Te b =
      ∑ k ∈ Finset.range (Te + 1),
        binomialPMF Te δ k * ε δ (T - Te) (empiricalRate Te k b) := rfl

/-- Expected number of successfully-decoded information bits
$\mathcal{N}(\epsilon_{\mathrm{eff}}, \delta, T, T_e) = T_t \sum_{k=0}^{T_e} \binom{T_e}{k}
\delta^k (1 - \delta)^{T_e - k} (1 - \epsilon(\delta, T_t, r)) r$ for the Estimate-then-Transmit
strategy under block error function $\epsilon$. -/
@[expose]
def expectedSuccessBits (ε : unitInterval → ℕ → ℝ → ℝ) (δ : unitInterval) (T Te : ℕ)
    (b : ℝ) : ℝ :=
  ((T - Te : ℕ) : ℝ) *
    ∑ k ∈ Finset.range (Te + 1),
      binomialPMF Te δ k * (1 - ε δ (T - Te) (empiricalRate Te k b)) * empiricalRate Te k b

/-- Definitional unfolding of `expectedSuccessBits`. -/
theorem expectedSuccessBits_def (ε : unitInterval → ℕ → ℝ → ℝ) (δ : unitInterval) (T Te : ℕ)
    (b : ℝ) :
    expectedSuccessBits ε δ T Te b =
      ((T - Te : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (Te + 1),
          binomialPMF Te δ k * (1 - ε δ (T - Te) (empiricalRate Te k b)) *
            empiricalRate Te k b := rfl

/-- Paper's displayed upper-bound expression in Equation (15) (`eqn:fraction_upper_bound`),
using $s_k = \min(1, \frac{k}{T_e} + b)$ inside the inner converse sum. -/
@[expose]
def paperFractionUpperBound (δ : unitInterval) (T Te : ℕ) (b : ℝ) : ℝ :=
  let Tt : ℕ := T - Te
  (Tt : ℝ) *
    ∑ k ∈ Finset.range (Te + 1),
      binomialPMF Te δ k *
        (1 - ∑ t ∈ Finset.Ico (⌊(Tt : ℝ) * min 1 ((k : ℝ) / (Te : ℝ) + b)⌋₊ + 1) (Tt + 1),
          binomialPMF Tt δ t *
            (1 - (2 : ℝ) ^ ((Tt : ℝ) * min 1 ((k : ℝ) / (Te : ℝ) + b)) / (2 : ℝ) ^ t)) *
        empiricalRate Te k b

/-- Definitional unfolding of `paperFractionUpperBound`. -/
theorem paperFractionUpperBound_def (δ : unitInterval) (T Te : ℕ) (b : ℝ) :
    paperFractionUpperBound δ T Te b =
      ((T - Te : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (Te + 1),
          binomialPMF Te δ k *
            (1 - ∑ t ∈ Finset.Ico
              (⌊((T - Te : ℕ) : ℝ) * min 1 ((k : ℝ) / (Te : ℝ) + b)⌋₊ + 1) (T - Te + 1),
              binomialPMF (T - Te) δ t *
                (1 - (2 : ℝ) ^ (((T - Te : ℕ) : ℝ) * min 1 ((k : ℝ) / (Te : ℝ) + b)) /
                  (2 : ℝ) ^ t)) *
            empiricalRate Te k b := rfl

/-- Step function approximation to the finite-blocklength BEC block error probability:
$\epsilon_{\mathrm{step}}(\delta, n, r) = 0$ for $r \le 1 - \delta$ and $1$ for $r > 1 - \delta$. -/
@[expose]
def stepErrProb (δ : unitInterval) (_n : ℕ) (r : ℝ) : ℝ :=
  if r ≤ 1 - (δ : ℝ) then 0 else 1

/-- Definitional unfolding of `stepErrProb`. -/
theorem stepErrProb_def (δ : unitInterval) (n : ℕ) (r : ℝ) :
    stepErrProb δ n r = if r ≤ 1 - (δ : ℝ) then 0 else 1 := rfl

/-- Effective block error probability $\epsilon_{\mathrm{eff}}(b)$ under the step function
approximation (corresponding to strict rate exceedance $r > 1 - \delta$, i.e.,
$K < T_e(\delta - b)$). -/
@[expose]
def stepEffectiveErrProb (δ : unitInterval) (T Te : ℕ) (b : ℝ) : ℝ :=
  effectiveErrProb stepErrProb δ T Te b

/-- Definitional unfolding of `stepEffectiveErrProb`. -/
theorem stepEffectiveErrProb_def (δ : unitInterval) (T Te : ℕ) (b : ℝ) :
    stepEffectiveErrProb δ T Te b = effectiveErrProb stepErrProb δ T Te b := rfl

/-- Cumulative distribution form $F_K(T_e(\delta - b)) = \mathbb{P}(K \le T_e(\delta - b))$ of the
step-function effective block error probability used in Appendix A. -/
@[expose]
def cdfEffectiveErrProb (δ : unitInterval) (Te : ℕ) (b : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (Te + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (Te : ℝ) * ((δ : ℝ) - b)),
    binomialPMF Te δ k

/-- Definitional unfolding of `cdfEffectiveErrProb`. -/
theorem cdfEffectiveErrProb_def (δ : unitInterval) (Te : ℕ) (b : ℝ) :
    cdfEffectiveErrProb δ Te b =
      ∑ k ∈ (Finset.range (Te + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (Te : ℝ) * ((δ : ℝ) - b)),
        binomialPMF Te δ k := rfl

/-- Gaussian approximation $Q\left(b \sqrt{\frac{T_e}{\delta(1 - \delta)}}\right)$ to the effective
block error probability $\epsilon_{\mathrm{eff}}(b)$. -/
@[expose]
def gaussianEffectiveErrProb (δ : unitInterval) (Te : ℕ) (b : ℝ) : ℝ :=
  gaussianQ (b * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ)))))

/-- Definitional unfolding of `gaussianEffectiveErrProb`. -/
theorem gaussianEffectiveErrProb_def (δ : unitInterval) (Te : ℕ) (b : ℝ) :
    gaussianEffectiveErrProb δ Te b =
      gaussianQ (b * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ))))) := rfl

/-- Expected number of successfully-decoded information bits $\mathcal{N}(b, \delta, T, T_e)$ under
the step function approximation. -/
@[expose]
def stepSuccessBits (δ : unitInterval) (T Te : ℕ) (b : ℝ) : ℝ :=
  expectedSuccessBits stepErrProb δ T Te b

/-- Definitional unfolding of `stepSuccessBits`. -/
theorem stepSuccessBits_def (δ : unitInterval) (T Te : ℕ) (b : ℝ) :
    stepSuccessBits δ T Te b = expectedSuccessBits stepErrProb δ T Te b := rfl

/-- Normalized expected throughput per transmission bit
$F_s(b, \delta, T_e) = \mathbb{E}[(1 - \epsilon_{\mathrm{step}}(\delta, T_t, \rho)) \cdot \rho]$
under the step function approximation. -/
@[expose]
def normThroughputFs (δ : unitInterval) (Te : ℕ) (b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Te + 1),
    binomialPMF Te δ k * (1 - stepErrProb δ 0 (empiricalRate Te k b)) * empiricalRate Te k b

/-- Definitional unfolding of `normThroughputFs`. -/
theorem normThroughputFs_def (δ : unitInterval) (Te : ℕ) (b : ℝ) :
    normThroughputFs δ Te b =
      ∑ k ∈ Finset.range (Te + 1),
        binomialPMF Te δ k * (1 - stepErrProb δ 0 (empiricalRate Te k b)) *
          empiricalRate Te k b := rfl

/-- Leading-order normalized throughput per transmission bit
$(1 - \delta - b)(1 - \epsilon_{\mathrm{eff}}) -
\sqrt{\frac{\delta(1 - \delta)}{2\pi T_e}} e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}))^2 / 2}$. -/
@[expose]
def leadingThroughputFs (δ : unitInterval) (Te : ℝ) (b εeff : ℝ) : ℝ :=
  (1 - (δ : ℝ) - b) * (1 - εeff) -
    Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2)

/-- Definitional unfolding of `leadingThroughputFs`. -/
theorem leadingThroughputFs_def (δ : unitInterval) (Te : ℝ) (b εeff : ℝ) :
    leadingThroughputFs δ Te b εeff =
      (1 - (δ : ℝ) - b) * (1 - εeff) -
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
          Real.exp (-(gaussianQInv εeff) ^ 2 / 2) := rfl

/-- Leading-order expected number of successfully-decoded information bits
$T_t \left((1 - \delta - b)(1 - \epsilon_{\mathrm{eff}}) -
\sqrt{\frac{\delta(1 - \delta)}{2\pi T_e}} e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}))^2 / 2}\right)$
with $T_t = T - T_e$. -/
@[expose]
def leadingSuccessBits (δ : unitInterval) (T Te : ℝ) (b εeff : ℝ) : ℝ :=
  (T - Te) * leadingThroughputFs δ Te b εeff

/-- Definitional unfolding of `leadingSuccessBits`. -/
theorem leadingSuccessBits_def (δ : unitInterval) (T Te : ℝ) (b εeff : ℝ) :
    leadingSuccessBits δ T Te b εeff = (T - Te) * leadingThroughputFs δ Te b εeff := rfl

/-- Leading-order expected number of successfully-decoded information bits as an explicit function
of the backoff $b$ (with $\epsilon_{\mathrm{eff}}(b) = Q(b\sqrt{T_e / (\delta(1 - \delta))})$). -/
@[expose]
def leadingSuccessBitsOfBackoff (δ : unitInterval) (T Te : ℝ) (b : ℝ) : ℝ :=
  (T - Te) *
    ((1 - (δ : ℝ) - b) *
      (1 - gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))) -
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
        Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))))

/-- Definitional unfolding of `leadingSuccessBitsOfBackoff`. -/
theorem leadingSuccessBitsOfBackoff_def (δ : unitInterval) (T Te : ℝ) (b : ℝ) :
    leadingSuccessBitsOfBackoff δ T Te b =
      (T - Te) *
        ((1 - (δ : ℝ) - b) *
          (1 - gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))) -
          Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
            Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))))) := rfl

/-- Leading-order expected number of successfully-decoded information bits as a function of
$(T_e, \epsilon_{\mathrm{eff}})$ with the fixed-$\epsilon_{\mathrm{eff}}$ backoff coupling
$b(T_e) = \sqrt{\frac{\delta(1 - \delta)}{T_e}} Q^{-1}(\epsilon_{\mathrm{eff}})$. -/
@[expose]
def leadingSuccessBitsOfErr (δ : unitInterval) (T Te εeff : ℝ) : ℝ :=
  leadingSuccessBits δ T Te
    (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * gaussianQInv εeff) εeff

/-- Definitional unfolding of `leadingSuccessBitsOfErr`. -/
theorem leadingSuccessBitsOfErr_def (δ : unitInterval) (T Te εeff : ℝ) :
    leadingSuccessBitsOfErr δ T Te εeff =
      leadingSuccessBits δ T Te
        (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * gaussianQInv εeff) εeff := rfl

/-- Gaussian penalty coefficient $Q^{-1}(\epsilon_{\mathrm{eff}})(1 - \epsilon_{\mathrm{eff}}) +
\frac{e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}))^2 / 2}}{\sqrt{2\pi}}$ appearing in the multi-block
windowing throughput expansion. -/
@[expose]
def gaussianPenaltyFactor (εeff : ℝ) : ℝ :=
  gaussianQInv εeff * (1 - εeff) +
    Real.exp (-(gaussianQInv εeff) ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- Definitional unfolding of `gaussianPenaltyFactor`. -/
theorem gaussianPenaltyFactor_def (εeff : ℝ) :
    gaussianPenaltyFactor εeff =
      gaussianQInv εeff * (1 - εeff) +
        Real.exp (-(gaussianQInv εeff) ^ 2 / 2) / Real.sqrt (2 * Real.pi) := rfl

/-- Per-block backoff $b_i = \sqrt{\frac{\delta(1 - \delta)}{\sum_{j < i} T_j}}
Q^{-1}(\epsilon_{\mathrm{eff}})$ in a multi-block windowing strategy. -/
@[expose]
def windowBackoff (δ : unitInterval) (prevBits : ℕ) (εeff : ℝ) : ℝ :=
  Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (prevBits : ℝ)) * gaussianQInv εeff

/-- Definitional unfolding of `windowBackoff`. -/
theorem windowBackoff_def (δ : unitInterval) (prevBits : ℕ) (εeff : ℝ) :
    windowBackoff δ prevBits εeff =
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (prevBits : ℝ)) * gaussianQInv εeff := rfl

/-- Multi-block windowing expected throughput $\mathcal{N}(\epsilon_{\mathrm{eff}}, \delta, M,
\vec{T})$ over the $M - 1$ transmission blocks $i > 0$ (matching Section 3.2, where block 1
is a pure estimation pilot block and each block $i \ge 2$ transmits using cumulative prior
bits $T_{e, i} = \sum_{j < i} T_j > 0$). -/
@[expose]
def windowingSuccessBits (δ : unitInterval) (εeff : ℝ) (M : ℕ) (Tvec : Fin M → ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ 0 < (i : ℕ)),
    (Tvec i : ℝ) *
      ((1 - (δ : ℝ)) * (1 - εeff) -
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) /
          (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < i), (Tvec j : ℝ))) *
          gaussianPenaltyFactor εeff)

/-- Definitional unfolding of `windowingSuccessBits`. -/
theorem windowingSuccessBits_def (δ : unitInterval) (εeff : ℝ) (M : ℕ) (Tvec : Fin M → ℕ) :
    windowingSuccessBits δ εeff M Tvec =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ 0 < (i : ℕ)),
        (Tvec i : ℝ) *
          ((1 - (δ : ℝ)) * (1 - εeff) -
            Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) /
              (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < i), (Tvec j : ℝ))) *
              gaussianPenaltyFactor εeff) := rfl

/-- Geometric windowing blocklengths $T_i = 2^{i - 1}$ (indexed over `i : Fin M` as `2 ^ i.val`). -/
@[expose]
def geomWindowVec (M : ℕ) : Fin M → ℕ :=
  fun i ↦ 2 ^ (i : ℕ)

/-- Definitional unfolding of `geomWindowVec`. -/
theorem geomWindowVec_def (M : ℕ) (i : Fin M) :
    geomWindowVec M i = 2 ^ (i : ℕ) := rfl

/-- Expected number of successfully-decoded information bits
$\mathcal{N}(\epsilon_{\mathrm{eff}}, \delta, M, \vec{T})$ for the Geometric Windowing strategy
with $T_i = 2^{i - 1}$ ($1 \le i \le M$). -/
@[expose]
def geomWindowSuccessBits (δ : unitInterval) (εeff : ℝ) (M : ℕ) : ℝ :=
  windowingSuccessBits δ εeff M (geomWindowVec M)

/-- Definitional unfolding of `geomWindowSuccessBits`. -/
theorem geomWindowSuccessBits_def (δ : unitInterval) (εeff : ℝ) (M : ℕ) :
    geomWindowSuccessBits δ εeff M = windowingSuccessBits δ εeff M (geomWindowVec M) := rfl

end Papers.arxiv_2507_08599

end
