module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikit Phadke, "The Information Theory of
   Similarity", arXiv:2512.00378 (v1), https://arxiv.org/abs/2512.00378. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.ProductMeasure

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Hash Channel and REWA Capacity Bounds

This module formalizes the noisy hash-channel model of Random Encoded Witness Aggregation (REWA),
the expected collision score and signal-to-noise gap, the single-coordinate effective
Kullback–Leibler hash capacity and its $m$-fold product tensorization, the exact Z-channel Shannon
mutual-information conservation identity and separation from Shannon capacity, the non-asymptotic
quadratic capacity sandwich and sharp local quadratic Taylor upper bound, Pinsker sufficiency, and
a joint non-vacuity witness from Sections 5.1 and 5.2 of:
Nikit Phadke, *"The Information Theory of Similarity"*, `arXiv:2512.00378v1`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). For the unconditional KL data-processing, $N$-item planted-neighbor Fano, Le Cam
two-point, and block-coding converses as well as the Theorem 5.2 finite-sample counterexamples,
see `Papers.arxiv_2512_00378.HashChannelConverses`.

## Main declarations

- **Hash Channel Model (Section 5.1)**:
  - `Papers.arxiv_2512_00378.bernoulliBoolPMF`,
    `Papers.arxiv_2512_00378.toMeasure_bernoulliBoolPMF`: binary Bernoulli probability mass
    function on `Bool` assigning collision probability `p` to `true` and `1 - p` to `false`.
  - `Papers.arxiv_2512_00378.hashChannel`,
    `Papers.arxiv_2512_00378.accidentalCollisionParam`,
    `Papers.arxiv_2512_00378.hashChannelRatio`: asymmetric hash collision discrete memoryless
    channel on `Bool` with transition probabilities $\mathbb{P}[Z = 1 \mid X = 1] = 1$ and
    $\mathbb{P}[Z = 1 \mid X = 0] = p_0 = K / m$.
  - `Papers.arxiv_2512_00378.neighborCollisionParam`,
    `Papers.arxiv_2512_00378.channelOutputPMF_bernoulliBoolPMF_hashChannel`,
    `Papers.arxiv_2512_00378.channelOutputPMF_nonNeighbor_hashChannel`: output collision parameter
    $p_0 + \rho(1 - p_0)$ and exact channel output law under shared-witness prior $\rho$.
- **Expected Score, Gap, and Effective KL Capacity (Section 5.2)**:
  - `Papers.arxiv_2512_00378.expectedHashScore`,
    `Papers.arxiv_2512_00378.expectedHashScore_nonNeighbor`,
    `Papers.arxiv_2512_00378.expectedHashGap`, `Papers.arxiv_2512_00378.expectedHashGap_eq`,
    `Papers.arxiv_2512_00378.expectedHashGap_eq_mul_one_sub`,
    `Papers.arxiv_2512_00378.expectedHashGap_pos`: expected collision score for overlap $\Delta$,
    non-neighbor baseline $K^2 L^2 / m$, and expected similarity gap
    $\Gamma = K \Delta (1 - K L / m)$.
  - `Papers.arxiv_2512_00378.effectiveHashCapacity`,
    `Papers.arxiv_2512_00378.effectiveHashCapacity_zero_right`,
    `Papers.arxiv_2512_00378.effectiveHashCapacity_nonneg`,
    `Papers.arxiv_2512_00378.effectiveHashCapacity_pos`: single-coordinate effective hash
    capacity $C(\Delta) = D_{\mathrm{KL}}(P(Z \mid \text{neighbor}) \Vert
    P(Z \mid \text{non-neighbor}))$.
  - `Papers.arxiv_2512_00378.klDiv_pi_hashChannel`,
    `Papers.arxiv_2512_00378.toReal_klDiv_pi_hashChannel`: $m$-fold product tensorization of
    hash-collision relative entropy across independent hash positions.
  - `Papers.arxiv_2512_00378.pmfShannonEntropyReal_bernoulliBoolPMF`,
    `Papers.arxiv_2512_00378.channelMutualInfoNat_bernoulliBoolPMF_hashChannel`,
    `Papers.arxiv_2512_00378.channelMutualInfoNat_add_effectiveHashCapacity`,
    `Papers.arxiv_2512_00378.effectiveHashCapacity_lt_channelCapacityNat_witness`: exact
    Z-channel Shannon mutual information $I(X; Z) = H_b(p_0 + \rho(1 - p_0)) - (1 - \rho) H_b(p_0)$,
    conservation law $I(X; Z) + C(\rho) = \rho \log(1 / p_0)$, and strict separation witness
    $C(\rho) < I(X; Z) \le C_{\mathrm{Sh}}(\mathcal{C}) \log 2$.
  - `Papers.arxiv_2512_00378.two_mul_one_sub_sq_mul_sq_le_effectiveHashCapacity`,
    `Papers.arxiv_2512_00378.effectiveHashCapacity_le_one_sub_div_mul_sq`,
    `Papers.arxiv_2512_00378.effectiveHashCapacity_le_quadratic_add_cubic`,
    `Papers.arxiv_2512_00378.two_mul_one_sub_sq_mul_div_sq_le_effectiveHashCapacity`,
    `Papers.arxiv_2512_00378.effectiveHashCapacity_le_one_sub_div_mul_div_sq`: non-asymptotic
    quadratic capacity sandwich
    $2(1 - p_0)^2 (\Delta / L)^2 \le C(\Delta / L) \le \frac{1 - p_0}{p_0}(\Delta / L)^2$
    for witness-set cardinality $L \in \mathbb{N}$ and sharp local quadratic Taylor bound
    $C(\rho) \le \frac{1 - p_0}{2 p_0}\rho^2 + (1 - p_0)\rho^3$ for $\rho \le 1/2$.
  - `Papers.arxiv_2512_00378.kl_threshold_of_hashBits_ge_pinsker`: Pinsker sufficiency bound
    showing $m \ge \frac{1}{2(1 - p_0)^2} \frac{L^2}{\Delta^2}(\log N + \log(1 / \delta))$ yields
    $m \cdot C(\Delta / L) \ge \log N + \log(1 / \delta)$.
  - `Papers.arxiv_2512_00378.exists_hashChannel_capacity_pos_witness`: non-vacuity witness
    inhabiting positive similarity gap and the quadratic capacity sandwich.

## Source correspondence

- Section 5, Definition 5.1 (`\label{def:hash-channel}`, lines 327–339):
  `bernoulliBoolPMF`, `toMeasure_bernoulliBoolPMF`, `hashChannel`, `accidentalCollisionParam`,
  `hashChannelRatio`, `hashChannel_true_true`, `hashChannel_true_false`,
  `hashChannel_false_true`, `hashChannel_false_false`, `hashChannelRatio_false_true`,
  `neighborCollisionParam`, `channelOutputPMF_bernoulliBoolPMF_hashChannel`,
  `channelOutputPMF_nonNeighbor_hashChannel`.
- Section 5, Theorem 5.2 (`\label{thm:capacity}`, lines 341–404 — direct capacity bounds,
  Z-channel mutual information comparison, local quadratic Taylor bound, and Pinsker sufficiency):
  `expectedHashScore`, `expectedHashScore_nonNeighbor`, `expectedHashGap`, `expectedHashGap_eq`,
  `expectedHashGap_eq_mul_one_sub`, `expectedHashGap_pos`, `effectiveHashCapacity`,
  `effectiveHashCapacity_zero_right`, `effectiveHashCapacity_nonneg`, `effectiveHashCapacity_pos`,
  `klDiv_pi_hashChannel`, `toReal_klDiv_pi_hashChannel`,
  `pmfShannonEntropyReal_bernoulliBoolPMF`,
  `channelMutualInfoNat_bernoulliBoolPMF_hashChannel`,
  `channelMutualInfoNat_add_effectiveHashCapacity`,
  `effectiveHashCapacity_lt_channelCapacityNat_witness`,
  `two_mul_one_sub_sq_mul_sq_le_effectiveHashCapacity`,
  `effectiveHashCapacity_le_one_sub_div_mul_sq`,
  `effectiveHashCapacity_le_quadratic_add_cubic`,
  `two_mul_one_sub_sq_mul_div_sq_le_effectiveHashCapacity`,
  `effectiveHashCapacity_le_one_sub_div_mul_div_sq`,
  `kl_threshold_of_hashBits_ge_pinsker`, `exists_hashChannel_capacity_pos_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2512_00378

/-! ### Section 5.1: The Hash Channel Model -/

/-- Binary Bernoulli probability mass function on `Bool` with collision parameter
`p : unitInterval`, assigning probability mass `p` to `true` ($Z = 1$, hash collision) and
`1 - p` to `false` ($Z = 0$, no collision). -/
def bernoulliBoolPMF (p : unitInterval) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then (p : ℝ) else 1 - (p : ℝ)))
    (by simp [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2)])

/-- Definitional unfolding of `bernoulliBoolPMF`. -/
lemma bernoulliBoolPMF_def (p : unitInterval) :
    bernoulliBoolPMF p = PMF.ofFintype
      (fun b : Bool ↦ ENNReal.ofReal (if b then (p : ℝ) else 1 - (p : ℝ)))
      (by simp [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2)]) := by rfl

/-- Pointwise evaluation of `bernoulliBoolPMF p` at `b : Bool`. -/
theorem bernoulliBoolPMF_apply (p : unitInterval) (b : Bool) :
    bernoulliBoolPMF p b = ENNReal.ofReal (if b then (p : ℝ) else 1 - (p : ℝ)) := by rfl

/-- Probability mass assigned by `bernoulliBoolPMF p` to `true` ($Z = 1$). -/
@[simp, grind =]
theorem bernoulliBoolPMF_true (p : unitInterval) :
    bernoulliBoolPMF p true = ENNReal.ofReal (p : ℝ) := by rfl

/-- Probability mass assigned by `bernoulliBoolPMF p` to `false` ($Z = 0$). -/
@[simp, grind =]
theorem bernoulliBoolPMF_false (p : unitInterval) :
    bernoulliBoolPMF p false = ENNReal.ofReal (1 - (p : ℝ)) := by rfl

/-- Real-valued probability mass assigned by `bernoulliBoolPMF p` to `true` ($Z = 1$). -/
@[grind =]
theorem toReal_bernoulliBoolPMF_true (p : unitInterval) :
    (bernoulliBoolPMF p true).toReal = (p : ℝ) :=
  ENNReal.toReal_ofReal p.2.1

/-- Real-valued probability mass assigned by `bernoulliBoolPMF p` to `false` ($Z = 0$). -/
@[grind =]
theorem toReal_bernoulliBoolPMF_false (p : unitInterval) :
    (bernoulliBoolPMF p false).toReal = 1 - (p : ℝ) :=
  ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)

/-- Real-valued evaluation of `bernoulliBoolPMF p` at `b : Bool`. -/
theorem toReal_bernoulliBoolPMF_apply (p : unitInterval) (b : Bool) :
    (bernoulliBoolPMF p b).toReal = if b then (p : ℝ) else 1 - (p : ℝ) := by
  cases b
  · exact toReal_bernoulliBoolPMF_false p
  · exact toReal_bernoulliBoolPMF_true p

/-- The probability measure `(bernoulliBoolPMF p).toMeasure` on `Bool` coincides with
`ProbabilityTheory.bernoulliMeasure true false p`. -/
theorem toMeasure_bernoulliBoolPMF (p : unitInterval) :
    (bernoulliBoolPMF p).toMeasure = ProbabilityTheory.bernoulliMeasure true false p := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  cases b
  · rw [bernoulliBoolPMF_false,
      bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
    exact (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top ENNReal.coe_ne_top).mp
      (ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2))
  · rw [bernoulliBoolPMF_true,
      bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
    exact (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top ENNReal.coe_ne_top).mp
      (ENNReal.toReal_ofReal p.2.1)

/-- The REWA hash collision discrete memoryless channel $\mathcal{C} : \mathrm{Bool} \to
\mathrm{PMF}\,\mathrm{Bool}$ with accidental collision probability `p₀ : unitInterval`:
a shared witness (`x = true`, $X = 1$) collides with probability $1$ (`PMF.pure true`), while
distinct witnesses (`x = false`, $X = 0$) collide with probability $p_0$ (`bernoulliBoolPMF p₀`). -/
def hashChannel (p₀ : unitInterval) : InformationTheory.DiscreteChannel Bool Bool :=
  fun x ↦ if x then PMF.pure true else bernoulliBoolPMF p₀

/-- Definitional unfolding of `hashChannel`. -/
lemma hashChannel_def (p₀ : unitInterval) :
    hashChannel p₀ = fun x ↦ if x then PMF.pure true else bernoulliBoolPMF p₀ := by rfl

/-- Transition distribution of `hashChannel p₀` on a shared witness (`x = true`). -/
@[simp, grind =]
theorem hashChannel_true (p₀ : unitInterval) :
    hashChannel p₀ true = PMF.pure true := by rfl

/-- Transition distribution of `hashChannel p₀` on distinct witnesses (`x = false`). -/
@[simp, grind =]
theorem hashChannel_false (p₀ : unitInterval) :
    hashChannel p₀ false = bernoulliBoolPMF p₀ := by rfl

/-- Shared-witness collision transition probability $\mathbb{P}[Z = 1 \mid X = 1] = 1$. -/
@[grind =]
theorem hashChannel_true_true (p₀ : unitInterval) :
    (hashChannel p₀ true true).toReal = 1 := by
  simp

/-- Shared-witness non-collision transition probability $\mathbb{P}[Z = 0 \mid X = 1] = 0$. -/
@[grind =]
theorem hashChannel_true_false (p₀ : unitInterval) :
    (hashChannel p₀ true false).toReal = 0 := by
  simp

/-- Accidental collision transition probability $\mathbb{P}[Z = 1 \mid X = 0] = p_0$. -/
@[grind =]
theorem hashChannel_false_true (p₀ : unitInterval) :
    (hashChannel p₀ false true).toReal = (p₀ : ℝ) := by
  rw [hashChannel_false, toReal_bernoulliBoolPMF_true]

/-- Accidental non-collision transition probability $\mathbb{P}[Z = 0 \mid X = 0] = 1 - p_0$. -/
@[grind =]
theorem hashChannel_false_false (p₀ : unitInterval) :
    (hashChannel p₀ false false).toReal = 1 - (p₀ : ℝ) := by
  rw [hashChannel_false, toReal_bernoulliBoolPMF_false]

/-- Accidental collision probability parameter $p_0 = K / m \in [0, 1]$ for $K \le m$ hash
functions into $m$ buckets. -/
def accidentalCollisionParam (K m : ℕ) (hKm : K ≤ m) : unitInterval :=
  ⟨(K : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg m),
    div_le_one_of_le₀ (by exact_mod_cast hKm) (Nat.cast_nonneg m)⟩

/-- Coercion of `accidentalCollisionParam K m hKm` to `ℝ` equals `(K : ℝ) / (m : ℝ)`. -/
@[simp, grind =]
theorem coe_accidentalCollisionParam (K m : ℕ) (hKm : K ≤ m) :
    ((accidentalCollisionParam K m hKm : unitInterval) : ℝ) = (K : ℝ) / (m : ℝ) := by rfl

/-- The REWA hash collision discrete memoryless channel specialized to accidental collision ratio
$p_0 = K / m$ for $K \le m$. -/
def hashChannelRatio (K m : ℕ) (hKm : K ≤ m) : InformationTheory.DiscreteChannel Bool Bool :=
  hashChannel (accidentalCollisionParam K m hKm)

/-- Definitional unfolding of `hashChannelRatio`. -/
lemma hashChannelRatio_def (K m : ℕ) (hKm : K ≤ m) :
    hashChannelRatio K m hKm = hashChannel (accidentalCollisionParam K m hKm) := by rfl

/-- Shared-witness collision probability for `hashChannelRatio K m hKm`:
$\mathbb{P}[Z = 1 \mid X = 1] = 1$. -/
@[simp, grind =]
theorem hashChannelRatio_true_true (K m : ℕ) (hKm : K ≤ m) :
    (hashChannelRatio K m hKm true true).toReal = 1 :=
  hashChannel_true_true _

/-- Shared-witness non-collision probability for `hashChannelRatio K m hKm`:
$\mathbb{P}[Z = 0 \mid X = 1] = 0$. -/
@[simp, grind =]
theorem hashChannelRatio_true_false (K m : ℕ) (hKm : K ≤ m) :
    (hashChannelRatio K m hKm true false).toReal = 0 :=
  hashChannel_true_false _

/-- Accidental collision probability for `hashChannelRatio K m hKm`:
$\mathbb{P}[Z = 1 \mid X = 0] = K / m$. -/
@[simp, grind =]
theorem hashChannelRatio_false_true (K m : ℕ) (hKm : K ≤ m) :
    (hashChannelRatio K m hKm false true).toReal = (K : ℝ) / (m : ℝ) :=
  hashChannel_false_true _

/-- Accidental non-collision probability for `hashChannelRatio K m hKm`:
$\mathbb{P}[Z = 0 \mid X = 0] = 1 - K / m$. -/
@[simp, grind =]
theorem hashChannelRatio_false_false (K m : ℕ) (hKm : K ≤ m) :
    (hashChannelRatio K m hKm false false).toReal = 1 - (K : ℝ) / (m : ℝ) :=
  hashChannel_false_false _

/-- Output collision probability parameter $p_{\mathrm{neighbor}} = p_0 + \rho (1 - p_0) \in [0, 1]$
when transmitting a shared-witness indicator with prior probability $\rho \in [0, 1]$ across
`hashChannel p₀`. -/
def neighborCollisionParam (p₀ prior : unitInterval) : unitInterval :=
  ⟨(p₀ : ℝ) + (prior : ℝ) * (1 - (p₀ : ℝ)),
    add_nonneg p₀.2.1 (mul_nonneg prior.2.1 (sub_nonneg.mpr p₀.2.2)),
    by nlinarith [p₀.2.1, p₀.2.2, prior.2.1, prior.2.2]⟩

/-- Coercion of `neighborCollisionParam p₀ prior` to `ℝ`. -/
@[simp, grind =]
theorem coe_neighborCollisionParam (p₀ prior : unitInterval) :
    ((neighborCollisionParam p₀ prior : unitInterval) : ℝ) =
      (p₀ : ℝ) + (prior : ℝ) * (1 - (p₀ : ℝ)) := by rfl

/-- Perturbation identity $p_{\mathrm{neighbor}} - p_0 = \rho (1 - p_0)$. -/
theorem coe_neighborCollisionParam_sub (p₀ prior : unitInterval) :
    ((neighborCollisionParam p₀ prior : unitInterval) : ℝ) - (p₀ : ℝ) =
      (prior : ℝ) * (1 - (p₀ : ℝ)) := by
  rw [coe_neighborCollisionParam]; ring

/-- Complementary probability identity
$1 - p_{\mathrm{neighbor}} = (1 - \rho)(1 - p_0)$. -/
theorem one_sub_coe_neighborCollisionParam (p₀ prior : unitInterval) :
    1 - ((neighborCollisionParam p₀ prior : unitInterval) : ℝ) =
      (1 - (prior : ℝ)) * (1 - (p₀ : ℝ)) := by
  rw [coe_neighborCollisionParam]; ring

/-- At zero shared-witness prior ($\rho = 0$, non-neighbor), `neighborCollisionParam p₀ 0 = p₀`. -/
@[simp, grind =]
theorem neighborCollisionParam_zero_right (p₀ : unitInterval) :
    neighborCollisionParam p₀ 0 = p₀ := by
  ext; simp [neighborCollisionParam]

/-- At unit shared-witness prior ($\rho = 1$), `neighborCollisionParam p₀ 1 = 1`. -/
@[simp, grind =]
theorem neighborCollisionParam_one_right (p₀ : unitInterval) :
    neighborCollisionParam p₀ 1 = 1 := by
  ext; simp [neighborCollisionParam]

/-- **Hash channel output collision distribution**: transmitting a witness pair indicator
`bernoulliBoolPMF prior` across `hashChannel p₀` produces the Bernoulli collision law
`bernoulliBoolPMF (neighborCollisionParam p₀ prior)`. -/
theorem channelOutputPMF_bernoulliBoolPMF_hashChannel (p₀ prior : unitInterval) :
    InformationTheory.channelOutputPMF (bernoulliBoolPMF prior) (hashChannel p₀) =
      bernoulliBoolPMF (neighborCollisionParam p₀ prior) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff'
    ((InformationTheory.channelOutputPMF _ _).apply_ne_top z)
    ((bernoulliBoolPMF _).apply_ne_top z)).mp
  rw [InformationTheory.toReal_channelOutputPMF_apply, Fintype.sum_bool]
  cases z
  · simp only [toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false,
      hashChannel_true_false, hashChannel_false_false, coe_neighborCollisionParam]
    ring
  · simp only [toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false,
      hashChannel_true_true, hashChannel_false_true, coe_neighborCollisionParam]
    ring

/-- For a non-neighbor ($\rho = 0$), the output distribution of `hashChannel p₀` is the accidental
collision distribution `bernoulliBoolPMF p₀`. -/
@[simp, grind =]
theorem channelOutputPMF_nonNeighbor_hashChannel (p₀ : unitInterval) :
    InformationTheory.channelOutputPMF (bernoulliBoolPMF 0) (hashChannel p₀) =
      bernoulliBoolPMF p₀ := by
  rw [channelOutputPMF_bernoulliBoolPMF_hashChannel, neighborCollisionParam_zero_right]

/-! ### Section 5.2: Expected Similarity Score, Gap, and REWA Capacity Bound -/

/-- Expected binary similarity score $\mathbb{E}[S(q, u)] = K \Delta + \frac{K^2 L^2}{m}(1 -
\frac{\Delta}{L})$ between a query $q$ and an item $u$ with witness overlap $\Delta$, witness set
size $L$, $K$ hash functions, and $m$ hash bits. -/
def expectedHashScore (K L m Δ : ℝ) : ℝ :=
  K * Δ + (K ^ 2 * L ^ 2 / m) * (1 - Δ / L)

/-- Definitional unfolding of `expectedHashScore`. -/
lemma expectedHashScore_def (K L m Δ : ℝ) :
    expectedHashScore K L m Δ = K * Δ + (K ^ 2 * L ^ 2 / m) * (1 - Δ / L) := by rfl

/-- Expected binary similarity score for a non-neighbor ($\Delta = 0$):
$\mathbb{E}[S(q, w)] = K^2 L^2 / m$. -/
@[simp, grind =]
theorem expectedHashScore_nonNeighbor (K L m : ℝ) :
    expectedHashScore K L m 0 = K ^ 2 * L ^ 2 / m := by
  simp [expectedHashScore_def]

/-- Expected similarity gap $\Gamma = \mathbb{E}[S(q, u)] - \mathbb{E}[S(q, w)]$ between a true
neighbor of overlap $\Delta$ and a non-neighbor of overlap $0$. -/
def expectedHashGap (K L m Δ : ℝ) : ℝ :=
  expectedHashScore K L m Δ - expectedHashScore K L m 0

/-- Definitional unfolding of `expectedHashGap`. -/
lemma expectedHashGap_def (K L m Δ : ℝ) :
    expectedHashGap K L m Δ = expectedHashScore K L m Δ - expectedHashScore K L m 0 := by rfl

/-- Closed-form identity for the expected similarity gap when $L \ne 0$:
$\Gamma = K \Delta - K^2 L \Delta / m$. -/
theorem expectedHashGap_eq (K m Δ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    expectedHashGap K L m Δ = K * Δ - K ^ 2 * L * Δ / m := by
  rw [expectedHashGap_def, expectedHashScore_def, expectedHashScore_nonNeighbor]
  have hcancel : L ^ 2 * (Δ / L) = L * Δ := by
    rw [sq, mul_assoc, mul_div_cancel₀ Δ hL]
  calc K * Δ + (K ^ 2 * L ^ 2 / m) * (1 - Δ / L) - K ^ 2 * L ^ 2 / m
      = K * Δ - K ^ 2 * (L ^ 2 * (Δ / L)) / m := by ring
    _ = K * Δ - K ^ 2 * L * Δ / m := by rw [hcancel]; ring

/-- Factored form of the expected similarity gap when $L \ne 0$:
$\Gamma = K \Delta (1 - K L / m)$. -/
theorem expectedHashGap_eq_mul_one_sub (K m Δ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    expectedHashGap K L m Δ = K * Δ * (1 - K * L / m) := by
  rw [expectedHashGap_eq K m Δ hL]; ring

/-- Whenever $K, L, \Delta, m > 0$ and $K L < m$, the expected similarity gap $\Gamma$ is strictly
positive. -/
theorem expectedHashGap_pos {K L m Δ : ℝ} (hK : 0 < K) (hL : 0 < L) (hΔ : 0 < Δ)
    (hm : 0 < m) (hKLm : K * L < m) :
    0 < expectedHashGap K L m Δ := by
  rw [expectedHashGap_eq_mul_one_sub K m Δ hL.ne']
  have hdiv : K * L / m < 1 := (div_lt_one hm).mpr hKLm
  exact mul_pos (mul_pos hK hΔ) (sub_pos.mpr hdiv)

/-- Effective per-bit hash channel capacity
$C(\Delta) = D_{\mathrm{KL}}(P(Z \mid \text{neighbor}) \Vert P(Z \mid \text{non-neighbor}))$
for accidental collision probability `p₀ : unitInterval` and normalized overlap ratio
`ρ : unitInterval` ($\rho = \Delta / L \in [0, 1]$). -/
def effectiveHashCapacity (p₀ ρ : unitInterval) : ℝ :=
  (InformationTheory.binaryKL (neighborCollisionParam p₀ ρ) p₀).toReal

/-- Definitional unfolding of `effectiveHashCapacity`. -/
lemma effectiveHashCapacity_def (p₀ ρ : unitInterval) :
    effectiveHashCapacity p₀ ρ =
      (InformationTheory.binaryKL (neighborCollisionParam p₀ ρ) p₀).toReal := by rfl

/-- At zero overlap ($\rho = 0$), the effective hash capacity vanishes:
`effectiveHashCapacity p₀ 0 = 0`. -/
@[simp, grind =]
theorem effectiveHashCapacity_zero_right (p₀ : unitInterval) :
    effectiveHashCapacity p₀ 0 = 0 := by
  simp [effectiveHashCapacity_def]

/-- Effective hash capacity is always nonnegative: `0 ≤ effectiveHashCapacity p₀ ρ`. -/
theorem effectiveHashCapacity_nonneg (p₀ ρ : unitInterval) :
    0 ≤ effectiveHashCapacity p₀ ρ :=
  ENNReal.toReal_nonneg

/-- For strictly interior accidental collision probability $0 < p_0 < 1$ and positive overlap ratio
$0 < \rho$, the effective hash capacity is strictly positive. -/
theorem effectiveHashCapacity_pos {p₀ ρ : unitInterval} (hp₀0 : 0 < (p₀ : ℝ))
    (hp₀1 : (p₀ : ℝ) < 1) (hρ : 0 < (ρ : ℝ)) :
    0 < effectiveHashCapacity p₀ ρ := by
  rw [effectiveHashCapacity_def]
  have hfin : InformationTheory.binaryKL (neighborCollisionParam p₀ ρ) p₀ ≠ ∞ :=
    InformationTheory.binaryKL_ne_top_of_pos_of_lt_one _ hp₀0 hp₀1
  have hne : InformationTheory.binaryKL (neighborCollisionParam p₀ ρ) p₀ ≠ 0 := by
    rw [ne_eq, InformationTheory.binaryKL_eq_zero_iff]
    intro heq
    have hval : ((neighborCollisionParam p₀ ρ : unitInterval) : ℝ) = (p₀ : ℝ) :=
      congrArg Subtype.val heq
    rw [coe_neighborCollisionParam] at hval
    have hpos : 0 < (ρ : ℝ) * (1 - (p₀ : ℝ)) := mul_pos hρ (sub_pos.mpr hp₀1)
    linarith
  exact ENNReal.toReal_pos hne hfin

/-- **$m$-fold hash channel KL tensorization (in `ℝ≥0∞`)**: across $m$ independent hash coordinates,
the Kullback–Leibler divergence between the $m$-bit neighbor collision product measure and the
$m$-bit non-neighbor collision product measure equals $m$ times the single-coordinate binary KL
divergence. -/
theorem klDiv_pi_hashChannel (m : ℕ) (p₀ ρ : unitInterval) :
    InformationTheory.klDiv
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false (neighborCollisionParam p₀ ρ))
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false p₀) =
      (m : ℝ≥0∞) * InformationTheory.binaryKL (neighborCollisionParam p₀ ρ) p₀ := by
  rw [InformationTheory.klDiv_pi_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, InformationTheory.binaryKL_def]

/-- **$m$-fold hash channel KL tensorization (in `ℝ`)**: across $m$ independent hash coordinates,
the real-valued Kullback–Leibler divergence between the $m$-bit neighbor collision distribution
and the $m$-bit non-neighbor collision distribution equals `(m : ℝ) * effectiveHashCapacity p₀ ρ`.
-/
theorem toReal_klDiv_pi_hashChannel (m : ℕ) (p₀ ρ : unitInterval) :
    (InformationTheory.klDiv
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false (neighborCollisionParam p₀ ρ))
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false p₀)).toReal =
      (m : ℝ) * effectiveHashCapacity p₀ ρ := by
  rw [klDiv_pi_hashChannel, ENNReal.toReal_mul, ENNReal.toReal_natCast, effectiveHashCapacity_def]

/-- **Quadratic lower bound on effective hash capacity** (via binary Pinsker's inequality): for
$0 < p_0 < 1$ and $\rho \in [0, 1]$,
$2 (1 - p_0)^2 \rho^2 \le C(\rho)$. -/
theorem two_mul_one_sub_sq_mul_sq_le_effectiveHashCapacity {p₀ : unitInterval} (ρ : unitInterval)
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) :
    2 * (1 - (p₀ : ℝ)) ^ 2 * (ρ : ℝ) ^ 2 ≤ effectiveHashCapacity p₀ ρ := by
  have hfin : InformationTheory.binaryKL (neighborCollisionParam p₀ ρ) p₀ ≠ ∞ :=
    InformationTheory.binaryKL_ne_top_of_pos_of_lt_one _ hp₀0 hp₀1
  have hpinsker :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp
      (InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL (neighborCollisionParam p₀ ρ) p₀)
  rw [ ← effectiveHashCapacity_def, coe_neighborCollisionParam_sub] at hpinsker
  linarith [show 2 * ((ρ : ℝ) * (1 - (p₀ : ℝ))) ^ 2 = 2 * (1 - (p₀ : ℝ)) ^ 2 * (ρ : ℝ) ^ 2 by ring]

/-- **Quadratic upper bound on effective hash capacity** (via $\log x \le x - 1$, equivalently the
$\chi^2$-divergence upper bound on binary KL): for $0 < p_0 < 1$ and $\rho \in [0, 1]$,
$C(\rho) \le \frac{1 - p_0}{p_0} \rho^2$. -/
theorem effectiveHashCapacity_le_one_sub_div_mul_sq {p₀ : unitInterval} (ρ : unitInterval)
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) :
    effectiveHashCapacity p₀ ρ ≤ ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (ρ : ℝ) ^ 2 := by
  rw [effectiveHashCapacity_def,
    InformationTheory.binaryKL_of_pos_of_lt_one (neighborCollisionParam p₀ ρ) hp₀0 hp₀1]
  set p : ℝ := (neighborCollisionParam p₀ ρ : ℝ)
  have hp_eq : p = (p₀ : ℝ) + (ρ : ℝ) * (1 - (p₀ : ℝ)) := rfl
  have h1p_eq : 1 - p = (1 - (ρ : ℝ)) * (1 - (p₀ : ℝ)) := by rw [hp_eq]; ring
  have h1p₀ : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr hp₀1
  have hp_pos : 0 < p := by
    rw [hp_eq]
    exact add_pos_of_pos_of_nonneg hp₀0 (mul_nonneg ρ.2.1 h1p₀.le)
  have hterm1 : p * Real.log (p / (p₀ : ℝ)) ≤ p * ((p - (p₀ : ℝ)) / (p₀ : ℝ)) := by
    have hlog1 := Real.log_le_sub_one_of_pos (div_pos hp_pos hp₀0)
    have hsub1 : p / (p₀ : ℝ) - 1 = (p - (p₀ : ℝ)) / (p₀ : ℝ) := by
      field_simp [hp₀0.ne']
    rw [hsub1] at hlog1
    exact mul_le_mul_of_nonneg_left hlog1 hp_pos.le
  have hterm2 : (1 - p) * Real.log ((1 - p) / (1 - (p₀ : ℝ))) ≤ -(1 - p) * (ρ : ℝ) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr (neighborCollisionParam p₀ ρ).2.2) with h1p0 | h1p_pos
    · rw [← h1p0]; simp
    · have hlog2 := Real.log_le_sub_one_of_pos (div_pos h1p_pos h1p₀)
      have hsub2 : (1 - p) / (1 - (p₀ : ℝ)) - 1 = -(ρ : ℝ) := by
        rw [h1p_eq, mul_div_cancel_right₀ _ h1p₀.ne']; ring
      rw [hsub2] at hlog2
      have hmul := mul_le_mul_of_nonneg_left hlog2 h1p_pos.le
      linarith
  have hsum_eq :
      p * ((p - (p₀ : ℝ)) / (p₀ : ℝ)) + -(1 - p) * (ρ : ℝ) =
        ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (ρ : ℝ) ^ 2 := by
    rw [hp_eq]
    field_simp [hp₀0.ne']
    ring
  have hrhs_nn : 0 ≤ ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (ρ : ℝ) ^ 2 :=
    mul_nonneg (div_nonneg h1p₀.le hp₀0.le) (sq_nonneg _)
  rw [← ENNReal.toReal_ofReal hrhs_nn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Quadratic lower bound on effective hash capacity in terms of overlap $\Delta$ and witness size
$L \in \mathbb{N}$**: for $0 < p_0 < 1$, $0 < L$, and $0 \le \Delta \le L$,
$2 (1 - p_0)^2 (\Delta / L)^2 \le C(\Delta / L)$. -/
theorem two_mul_one_sub_sq_mul_div_sq_le_effectiveHashCapacity {p₀ : unitInterval}
    {L : ℕ} {Δ : ℝ} (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hL : 0 < L) (hΔ0 : 0 ≤ Δ)
    (hΔL : Δ ≤ (L : ℝ)) :
    2 * (1 - (p₀ : ℝ)) ^ 2 * (Δ / (L : ℝ)) ^ 2 ≤
      effectiveHashCapacity p₀
        ⟨Δ / (L : ℝ), div_nonneg hΔ0 (Nat.cast_nonneg L),
          (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ :=
  two_mul_one_sub_sq_mul_sq_le_effectiveHashCapacity
    ⟨Δ / (L : ℝ), div_nonneg hΔ0 (Nat.cast_nonneg L),
      (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ hp₀0 hp₀1

/-- **Quadratic upper bound on effective hash capacity in terms of overlap $\Delta$ and witness size
$L \in \mathbb{N}$**: for $0 < p_0 < 1$, $0 < L$, and $0 \le \Delta \le L$,
$C(\Delta / L) \le \frac{1 - p_0}{p_0} (\Delta / L)^2$. -/
theorem effectiveHashCapacity_le_one_sub_div_mul_div_sq {p₀ : unitInterval}
    {L : ℕ} {Δ : ℝ} (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hL : 0 < L) (hΔ0 : 0 ≤ Δ)
    (hΔL : Δ ≤ (L : ℝ)) :
    effectiveHashCapacity p₀
        ⟨Δ / (L : ℝ), div_nonneg hΔ0 (Nat.cast_nonneg L),
          (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ ≤
      ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (Δ / (L : ℝ)) ^ 2 :=
  effectiveHashCapacity_le_one_sub_div_mul_sq
    ⟨Δ / (L : ℝ), div_nonneg hΔ0 (Nat.cast_nonneg L),
      (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ hp₀0 hp₀1

/-- **Sufficiency of the Pinsker quadratic bit-complexity bound for the KL threshold**: whenever
$0 < p_0 < 1$, $0 < L$, $0 < \Delta \le L$, and
$m \ge \frac{1}{2(1 - p_0)^2} \frac{L^2}{\Delta^2} (\log N + \log(1 / \delta))$, the $m$-sample
hash-channel KL divergence satisfies $m \cdot C(\Delta / L) \ge \log N + \log(1 / \delta)$. -/
theorem kl_threshold_of_hashBits_ge_pinsker {p₀ : unitInterval} {m L : ℕ} {Δ N δ : ℝ}
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ))
    (hm : (1 / (2 * (1 - (p₀ : ℝ)) ^ 2)) * ((L : ℝ) ^ 2 / Δ ^ 2) *
      (Real.log N + Real.log (1 / δ)) ≤ (m : ℝ)) :
    Real.log N + Real.log (1 / δ) ≤
      (m : ℝ) *
        effectiveHashCapacity p₀
          ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
            (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h1p₀ : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr hp₀1
  have hlow_pos : 0 < 2 * (1 - (p₀ : ℝ)) ^ 2 * (Δ / (L : ℝ)) ^ 2 :=
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos h1p₀)) (sq_pos_of_pos (div_pos hΔ hL_pos))
  have hmul := mul_le_mul_of_nonneg_right hm hlow_pos.le
  have hlhs :
      (1 / (2 * (1 - (p₀ : ℝ)) ^ 2)) * ((L : ℝ) ^ 2 / Δ ^ 2) *
        (Real.log N + Real.log (1 / δ)) * (2 * (1 - (p₀ : ℝ)) ^ 2 * (Δ / (L : ℝ)) ^ 2) =
        Real.log N + Real.log (1 / δ) := by
    field_simp [h1p₀.ne', hL_pos.ne', hΔ.ne']
  rw [hlhs] at hmul
  exact hmul.trans
    (mul_le_mul_of_nonneg_left
      (two_mul_one_sub_sq_mul_div_sq_le_effectiveHashCapacity hp₀0 hp₀1 hL hΔ.le hΔL)
      (Nat.cast_nonneg m))

/-! ### Z-Channel Mutual Information vs. Effective KL Capacity -/

/-- The real-valued Shannon entropy (in nats) of `bernoulliBoolPMF p` equals the binary entropy
`Real.binEntropy (p : ℝ)`. -/
theorem pmfShannonEntropyReal_bernoulliBoolPMF (p : unitInterval) :
    InformationTheory.pmfShannonEntropyReal (bernoulliBoolPMF p) = Real.binEntropy (p : ℝ) := by
  rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_bool,
    toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- **Z-channel mutual information (in nats)** for the REWA hash channel `hashChannel p₀` with
shared-witness prior `bernoulliBoolPMF ρ`:
$I(X; Z) = H_b(p_0 + \rho(1 - p_0)) - (1 - \rho) H_b(p_0)$. -/
theorem channelMutualInfoNat_bernoulliBoolPMF_hashChannel (p₀ ρ : unitInterval) :
    InformationTheory.channelMutualInfoNat (bernoulliBoolPMF ρ) (hashChannel p₀) =
      Real.binEntropy (neighborCollisionParam p₀ ρ : ℝ) -
        (1 - (ρ : ℝ)) * Real.binEntropy (p₀ : ℝ) := by
  rw [InformationTheory.channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelOutputPMF_bernoulliBoolPMF_hashChannel, pmfShannonEntropyReal_bernoulliBoolPMF,
    Fintype.sum_bool, hashChannel_true, hashChannel_false,
    InformationTheory.pmfShannonEntropyReal_pure, pmfShannonEntropyReal_bernoulliBoolPMF,
    toReal_bernoulliBoolPMF_false]
  ring

/-- **Exact Z-channel mutual-information and effective-capacity conservation identity**: for
$0 < p_0 < 1$ and $\rho \in [0, 1]$,
$I(X; Z) + C(\rho) = \rho \log(1 / p_0)$. -/
theorem channelMutualInfoNat_add_effectiveHashCapacity {p₀ : unitInterval} (ρ : unitInterval)
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) :
    InformationTheory.channelMutualInfoNat (bernoulliBoolPMF ρ) (hashChannel p₀) +
        effectiveHashCapacity p₀ ρ =
      (ρ : ℝ) * Real.log (1 / (p₀ : ℝ)) := by
  set p : ℝ := (neighborCollisionParam p₀ ρ : ℝ)
  have hp_eq : p = (p₀ : ℝ) + (ρ : ℝ) * (1 - (p₀ : ℝ)) := rfl
  have h1p_eq : 1 - p = (1 - (ρ : ℝ)) * (1 - (p₀ : ℝ)) := by rw [hp_eq]; ring
  have h1p₀ : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr hp₀1
  have hp_pos : 0 < p := by
    rw [hp_eq]
    exact add_pos_of_pos_of_nonneg hp₀0 (mul_nonneg ρ.2.1 h1p₀.le)
  have hkl_nn :
      0 ≤ p * Real.log (p / (p₀ : ℝ)) + (1 - p) * Real.log ((1 - p) / (1 - (p₀ : ℝ))) := by
    have h1 : p - (p₀ : ℝ) ≤ p * Real.log (p / (p₀ : ℝ)) := by
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hp_pos hp₀0)
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have heq : p * (1 - (p / (p₀ : ℝ))⁻¹) = p - (p₀ : ℝ) := by
        field_simp [hp_pos.ne', hp₀0.ne']
      linarith
    have h2 : (1 - p) - (1 - (p₀ : ℝ)) ≤ (1 - p) * Real.log ((1 - p) / (1 - (p₀ : ℝ))) := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr (neighborCollisionParam p₀ ρ).2.2) with h1p0 | h1p_pos
      · change 0 = 1 - p at h1p0
        rw [← h1p0]; simp; linarith
      · change 0 < 1 - p at h1p_pos
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos h1p_pos h1p₀)
        have hmul := mul_le_mul_of_nonneg_left hlog h1p_pos.le
        have heq : (1 - p) * (1 - ((1 - p) / (1 - (p₀ : ℝ)))⁻¹) = (1 - p) - (1 - (p₀ : ℝ)) := by
          field_simp [h1p_pos.ne', h1p₀.ne']
        linarith
    linarith
  have heff :
      effectiveHashCapacity p₀ ρ =
        p * Real.log (p / (p₀ : ℝ)) + (1 - p) * Real.log ((1 - p) / (1 - (p₀ : ℝ))) := by
    rw [effectiveHashCapacity_def,
      InformationTheory.binaryKL_of_pos_of_lt_one (neighborCollisionParam p₀ ρ) hp₀0 hp₀1,
      ENNReal.toReal_ofReal hkl_nn]
  rw [channelMutualInfoNat_bernoulliBoolPMF_hashChannel, heff,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.log_div hp_pos.ne' hp₀0.ne', one_div, Real.log_inv]
  rcases eq_or_lt_of_le (sub_nonneg.mpr (neighborCollisionParam p₀ ρ).2.2) with h1p0 | h1p_pos
  · change 0 = 1 - p at h1p0
    have hρ1 : (ρ : ℝ) = 1 := by
      have hmul0 : (1 - (ρ : ℝ)) * (1 - (p₀ : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with h | h
      · linarith
      · linarith
    have hp1 : p = 1 := by linarith
    have hp1' : (neighborCollisionParam p₀ ρ : ℝ) = 1 := hp1
    rw [hp1', hp1, hρ1]
    simp [Real.negMulLog]
  · change 0 < 1 - p at h1p_pos
    rw [Real.log_div h1p_pos.ne' h1p₀.ne']
    change (Real.negMulLog p + Real.negMulLog (1 - p)) -
        (1 - (ρ : ℝ)) * (Real.negMulLog (p₀ : ℝ) + Real.negMulLog (1 - (p₀ : ℝ))) +
        (p * (Real.log p - Real.log (p₀ : ℝ)) +
          (1 - p) * (Real.log (1 - p) - Real.log (1 - (p₀ : ℝ)))) =
      (ρ : ℝ) * -Real.log (p₀ : ℝ)
    simp only [Real.negMulLog]
    have hcoeff1 : (1 - (ρ : ℝ)) * (p₀ : ℝ) - p = -(ρ : ℝ) := by rw [hp_eq]; ring
    have hcoeff2 : (1 - (ρ : ℝ)) * (1 - (p₀ : ℝ)) - (1 - p) = 0 := by rw [h1p_eq]; ring
    calc (-p * Real.log p + -(1 - p) * Real.log (1 - p)) -
            (1 - (ρ : ℝ)) * (-(p₀ : ℝ) * Real.log (p₀ : ℝ) +
              -(1 - (p₀ : ℝ)) * Real.log (1 - (p₀ : ℝ))) +
            (p * (Real.log p - Real.log (p₀ : ℝ)) +
              (1 - p) * (Real.log (1 - p) - Real.log (1 - (p₀ : ℝ))))
        = ((1 - (ρ : ℝ)) * (p₀ : ℝ) - p) * Real.log (p₀ : ℝ) +
            ((1 - (ρ : ℝ)) * (1 - (p₀ : ℝ)) - (1 - p)) * Real.log (1 - (p₀ : ℝ)) := by ring
      _ = (ρ : ℝ) * -Real.log (p₀ : ℝ) := by rw [hcoeff1, hcoeff2]; ring

/-- **Strict separation between effective KL hash capacity and Z-channel Shannon mutual information
/ capacity**: at $p_0 = 1/2$ and $\rho = 1/8$, the effective KL hash capacity $C(\rho)$ is strictly
smaller than both the Z-channel mutual information $I(X; Z)$ (in nats) and the Shannon channel
capacity $C_{\mathrm{Sh}}(\mathcal{C}) \log 2$ (in nats). -/
theorem effectiveHashCapacity_lt_channelCapacityNat_witness :
    let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let ρ : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    effectiveHashCapacity p₀ ρ <
        InformationTheory.channelMutualInfoNat (bernoulliBoolPMF ρ) (hashChannel p₀) ∧
      effectiveHashCapacity p₀ ρ <
        InformationTheory.infoCapacity (hashChannel p₀) * Real.log 2 := by
  intro p₀ ρ
  have hp₀0 : 0 < (p₀ : ℝ) := by norm_num [p₀]
  have hp₀1 : (p₀ : ℝ) < 1 := by norm_num [p₀]
  have hcap_le : effectiveHashCapacity p₀ ρ ≤ 1 / 64 := by
    have h := effectiveHashCapacity_le_one_sub_div_mul_sq ρ hp₀0 hp₀1
    have hval : ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (ρ : ℝ) ^ 2 = 1 / 64 := by norm_num [p₀, ρ]
    linarith
  have hsum := channelMutualInfoNat_add_effectiveHashCapacity ρ hp₀0 hp₀1
  have hrhs : (ρ : ℝ) * Real.log (1 / (p₀ : ℝ)) = (1 / 8 : ℝ) * Real.log 2 := by
    norm_num [p₀, ρ]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hmi_gt :
      effectiveHashCapacity p₀ ρ <
        InformationTheory.channelMutualInfoNat (bernoulliBoolPMF ρ) (hashChannel p₀) := by
    linarith
  have hmi_le_cap :
      InformationTheory.channelMutualInfoNat (bernoulliBoolPMF ρ) (hashChannel p₀) ≤
        InformationTheory.infoCapacity (hashChannel p₀) * Real.log 2 := by
    rw [InformationTheory.channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (InformationTheory.channelMutualInfo_le_infoCapacity (bernoulliBoolPMF ρ) (hashChannel p₀))
      (by linarith)
  exact ⟨hmi_gt, lt_of_lt_of_le hmi_gt hmi_le_cap⟩

/-! ### Sharp Local Quadratic Taylor Upper Bound -/

private theorem one_add_mul_log_sub_le_half_sq {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) * Real.log (1 + y) - y ≤ y ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - ((1 + t) * Real.log (1 + t) - t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t - Real.log (1 + t)) t := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      convert h using 1
      ring
    have hadd : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t :=
      (hasDerivAt_id t).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1t).comp t hadd
    have hmul :
        HasDerivAt (fun u : ℝ ↦ (1 + u) * Real.log (1 + u))
          (1 * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * 1)) t :=
      hadd.mul hlog
    have hsub :
        HasDerivAt (fun u : ℝ ↦ (1 + u) * Real.log (1 + u) - u)
          (1 * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * 1) - 1) t :=
      hmul.sub (hasDerivAt_id t)
    convert hsq.sub hsub using 1
    rw [mul_one, mul_inv_cancel₀ h1t]
    ring
  have hcont : ContinuousOn f (Set.Ici 0) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici 0)) := fun t ht ↦
    (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    rw [(hderiv t (interior_subset ht)).deriv]
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
    linarith
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hnonneg
  have hle := hmono (le_rfl : (0 : ℝ) ≤ 0) hy hy
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp [f] at hle
  linarith

private theorem one_sub_mul_log_add_le_half_sq_add_cube {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    (1 - r) * Real.log (1 - r) + r ≤ r ^ 2 / 2 + r ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + t ^ 3 - ((1 - t) * Real.log (1 - t) + t)
  have hderiv :
      ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (t + 3 * t ^ 2 + Real.log (1 - t)) t := by
    intro t ht
    have h1t : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 + u ^ 3) (t + 3 * t ^ 2) t := by
      have h2 := (hasDerivAt_pow 2 t).div_const 2
      have h3 := hasDerivAt_pow 3 t
      convert h2.add h3 using 1
      ring
    have hsub1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log h1t).comp t hsub1
    have hmul :
        HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.log (1 - u))
          ((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1))) t :=
      hsub1.mul hlog
    have hterm :
        HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.log (1 - u) + u)
          ((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1)) + 1) t :=
      hmul.add (hasDerivAt_id t)
    convert hpoly.sub hterm using 1
    have hcancel : (1 - t) * ((1 - t)⁻¹ * (-1)) = -1 := by
      rw [← mul_assoc, mul_inv_cancel₀ h1t, one_mul]
    rw [hcancel]
    ring
  have hcont : ContinuousOn g (Set.Icc 0 (1 / 2)) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 (1 / 2))) := fun t ht ↦
    (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), 0 ≤ deriv g t := by
    intro t ht
    have hmem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
    have h1t_pos : 0 < 1 - t := by linarith [hmem.2]
    rw [(hderiv t hmem).deriv]
    have hlog := Real.one_sub_inv_le_log_of_pos h1t_pos
    have hfrac : t + 3 * t ^ 2 + (1 - (1 - t)⁻¹) = t ^ 2 * (2 - 3 * t) / (1 - t) := by
      field_simp [h1t_pos.ne']
      ring
    have hnum_nn : 0 ≤ t ^ 2 * (2 - 3 * t) / (1 - t) :=
      div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [hmem.2])) h1t_pos.le
    linarith
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont hdiff hnonneg
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hr0, hr1⟩ hr0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hle
  dsimp [g] at hle
  linarith

/-- **Sharp local quadratic Taylor upper bound on effective hash capacity**: for $0 < p_0 < 1$ and
$0 \le \rho \le 1/2$,
$$C(\rho) \le \frac{1 - p_0}{2 p_0} \rho^2 + (1 - p_0) \rho^3,$$
matching the second-order expansion $D_{\mathrm{KL}}(p_0 + \epsilon \Vert p_0) =
\frac{\epsilon^2}{2 p_0 (1 - p_0)} + O(\epsilon^3)$ at $\epsilon = \rho(1 - p_0)$. -/
theorem effectiveHashCapacity_le_quadratic_add_cubic {p₀ ρ : unitInterval}
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hρ : (ρ : ℝ) ≤ 1 / 2) :
    effectiveHashCapacity p₀ ρ ≤
      ((1 - (p₀ : ℝ)) / (2 * (p₀ : ℝ))) * (ρ : ℝ) ^ 2 + (1 - (p₀ : ℝ)) * (ρ : ℝ) ^ 3 := by
  rw [effectiveHashCapacity_def,
    InformationTheory.binaryKL_of_pos_of_lt_one (neighborCollisionParam p₀ ρ) hp₀0 hp₀1]
  set p : ℝ := (neighborCollisionParam p₀ ρ : ℝ)
  set y : ℝ := (ρ : ℝ) * (1 - (p₀ : ℝ)) / (p₀ : ℝ)
  have h1p₀ : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr hp₀1
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg ρ.2.1 h1p₀.le) hp₀0.le
  have hp_div : p / (p₀ : ℝ) = 1 + y := by
    change ((p₀ : ℝ) + (ρ : ℝ) * (1 - (p₀ : ℝ))) / (p₀ : ℝ) =
      1 + (ρ : ℝ) * (1 - (p₀ : ℝ)) / (p₀ : ℝ)
    field_simp [hp₀0.ne']
  have h1p_div : (1 - p) / (1 - (p₀ : ℝ)) = 1 - (ρ : ℝ) := by
    rw [one_sub_coe_neighborCollisionParam, mul_div_cancel_right₀ _ h1p₀.ne']
  have hp_eq : p = (p₀ : ℝ) * (1 + y) := by
    rw [← hp_div, mul_div_cancel₀ _ hp₀0.ne']
  have h1p_eq : 1 - p = (1 - (p₀ : ℝ)) * (1 - (ρ : ℝ)) := by
    rw [one_sub_coe_neighborCollisionParam]; ring
  have hterm1 : (1 + y) * Real.log (1 + y) - y ≤ y ^ 2 / 2 :=
    one_add_mul_log_sub_le_half_sq hy0
  have hterm2 : (1 - (ρ : ℝ)) * Real.log (1 - (ρ : ℝ)) + (ρ : ℝ) ≤
      (ρ : ℝ) ^ 2 / 2 + (ρ : ℝ) ^ 3 :=
    one_sub_mul_log_add_le_half_sq_add_cube ρ.2.1 hρ
  have hdecomp :
      p * Real.log (p / (p₀ : ℝ)) + (1 - p) * Real.log ((1 - p) / (1 - (p₀ : ℝ))) =
        (p₀ : ℝ) * ((1 + y) * Real.log (1 + y) - y) +
          (1 - (p₀ : ℝ)) * ((1 - (ρ : ℝ)) * Real.log (1 - (ρ : ℝ)) + (ρ : ℝ)) := by
    rw [hp_div, h1p_div, h1p_eq, hp_eq]
    have hpy : (p₀ : ℝ) * y = (1 - (p₀ : ℝ)) * (ρ : ℝ) := by
      dsimp [y]
      field_simp [hp₀0.ne']
    linear_combination hpy
  have hsum_le :
      p * Real.log (p / (p₀ : ℝ)) + (1 - p) * Real.log ((1 - p) / (1 - (p₀ : ℝ))) ≤
        (p₀ : ℝ) * (y ^ 2 / 2) + (1 - (p₀ : ℝ)) * ((ρ : ℝ) ^ 2 / 2 + (ρ : ℝ) ^ 3) := by
    rw [hdecomp]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hterm1 hp₀0.le)
      (mul_le_mul_of_nonneg_left hterm2 h1p₀.le)
  have hrhs_eq :
      (p₀ : ℝ) * (y ^ 2 / 2) + (1 - (p₀ : ℝ)) * ((ρ : ℝ) ^ 2 / 2 + (ρ : ℝ) ^ 3) =
        ((1 - (p₀ : ℝ)) / (2 * (p₀ : ℝ))) * (ρ : ℝ) ^ 2 + (1 - (p₀ : ℝ)) * (ρ : ℝ) ^ 3 := by
    dsimp [y]
    field_simp [hp₀0.ne']
    ring
  have hrhs_nn :
      0 ≤ ((1 - (p₀ : ℝ)) / (2 * (p₀ : ℝ))) * (ρ : ℝ) ^ 2 + (1 - (p₀ : ℝ)) * (ρ : ℝ) ^ 3 :=
    add_nonneg
      (mul_nonneg (div_nonneg h1p₀.le (by linarith)) (sq_nonneg _))
      (mul_nonneg h1p₀.le (pow_nonneg ρ.2.1 3))
  rw [← ENNReal.toReal_ofReal hrhs_nn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ENNReal.ofReal_le_ofReal (hsum_le.trans_eq hrhs_eq))

/-- Concrete non-vacuity witness instantiating the hash channel and REWA capacity bounds on genuine
non-degenerate parameters ($K = 1$, $m_0 = 4$, $p_0 = 1/4$, $L = 4$, $\Delta = 1$, $\rho = 1/4$)
with strictly positive similarity gap and strictly positive finite effective capacity. -/
theorem exists_hashChannel_capacity_pos_witness :
    ∃ (p₀ ρ : unitInterval) (K L m Δ : ℝ),
      0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ 0 < (ρ : ℝ) ∧ (ρ : ℝ) < 1 ∧
      0 < expectedHashGap K L m Δ ∧
      0 < effectiveHashCapacity p₀ ρ ∧
      2 * (1 - (p₀ : ℝ)) ^ 2 * (ρ : ℝ) ^ 2 ≤ effectiveHashCapacity p₀ ρ ∧
      effectiveHashCapacity p₀ ρ ≤ ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (ρ : ℝ) ^ 2 := by
  let p₀ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let ρ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hp₀0 : 0 < (p₀ : ℝ) := by norm_num [p₀]
  have hp₀1 : (p₀ : ℝ) < 1 := by norm_num [p₀]
  have hρ0 : 0 < (ρ : ℝ) := by norm_num [ρ]
  have hρ1 : (ρ : ℝ) < 1 := by norm_num [ρ]
  refine ⟨p₀, ρ, 1, 4, 16, 1, hp₀0, hp₀1, hρ0, hρ1, ?_,
    effectiveHashCapacity_pos hp₀0 hp₀1 hρ0,
    two_mul_one_sub_sq_mul_sq_le_effectiveHashCapacity ρ hp₀0 hp₀1,
    effectiveHashCapacity_le_one_sub_div_mul_sq ρ hp₀0 hp₀1⟩
  exact expectedHashGap_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2512_00378

end
