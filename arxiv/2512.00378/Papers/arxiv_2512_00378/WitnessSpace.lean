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
public import PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.RateDistortion.Defs

/-!
# Witness Spaces and REWA Foundations

Formalization of Sections 2 and 3 of Nikit Phadke, *"The Information Theory of Similarity:
Witness Overlap as Mutual Information and the Capacity Limits of Semantic Search"*,
`arXiv:2512.00378v1`. All results in this module are proved under standard Lean axioms.

## Main declarations

- **Section 2.1 (Information-Theoretic Foundations)**:
  - `pmfShannonEntropyReal_eq_neg_sum_mul_log`: explicit negative-sum Shannon entropy identity.
  - `pmfMutualInfo_eq_sum_log_div`, `toReal_mutualInfo_toMeasure_eq_pmfMutualInfo`,
    `pmfMutualInfo_map_swap`: double-sum log-ratio formula, measure-theoretic `mutualInfo` bridge,
    and coordinate-swap symmetry for canonical `InformationTheory.pmfMutualInfo`.
  - `channelCapacityNat`, `channelCapacityNat_def`, `isGreatest_range_channelMutualInfoNat`:
    natural-base discrete memoryless channel capacity and extreme-value attainment.
  - `isGLB_rateDistortion`: greatest-lower-bound characterization of the single-letter
    rate-distortion function `InformationTheory.rateDistortion`.
- **Section 2.2 (REWA Foundations)**:
  - `witnessOverlap`, `witnessOverlapReal`: discrete and real-valued witness intersection
    cardinality $\Delta(u, v) = |W(u) \cap W(v)|$ with symmetry, self-overlap, upper bounds, and
    inclusion-exclusion identities.
  - `binaryCodeInner`, `expectedBinarySimilarity`, `IsREWAEncoding`, `indicatorREWAEncoder`,
    `isREWAEncoding_indicatorREWAEncoder`: binary code inner product, expected similarity under a
    randomized binary encoder `PMF (V → Fin m → Bool)`, affine monotonicity in witness overlap,
    and canonical indicator encoding witness.
  - `HasOverlapGap`, `hasOverlapGap_iff_le_inf'_sub_sup'`,
    `IsREWAEncoding.mul_gap_le_expectedBinarySimilarity_sub`: overlap gap condition and
    expected-similarity gap preservation under REWA encodings.
- **Section 3 (The Probabilistic Witness Space)**:
  - `booleanWitnessPMF`, `toReal_booleanWitnessPMF_apply`,
    `toReal_booleanWitnessPMF_eq_indicator`, `support_booleanWitnessPMF`: uniform witness
    distribution over a nonempty finite witness set.
  - `weightedWitnessPMF`, `toReal_weightedWitnessPMF_apply`,
    `weightedWitnessPMF_indicator_eq_booleanWitnessPMF`: importance-weighted witness distribution
    and specialization to Boolean REWA.
  - `measureWitnessDensity`, `measureWitnessDensity_nonneg`,
    `setIntegral_measureWitnessDensity_eq_measureReal`,
    `integral_measureWitnessDensity_eq_measureReal`, `integral_measureWitnessDensity_eq_one`:
    Radon–Nikodym witness density $d\mu_x / d\nu$, nonnegativity, and unit normalization for
    probability measures.
  - `witnessEntropy`, `witnessEntropy_booleanWitnessPMF`, `shannonEntropyRVReal_id_toMeasure`:
    Shannon entropy of a witness distribution, uniform semantic volume $\log |S_x|$, and
    random-variable entropy bridge for the identity witness variable.

## Source correspondence

- Section 2.1, Definitions 2.1–2.4: `pmfShannonEntropyReal_eq_neg_sum_mul_log`,
  `pmfMutualInfo_eq_sum_log_div`, `toReal_mutualInfo_toMeasure_eq_pmfMutualInfo`,
  `pmfMutualInfo_map_swap`, `channelCapacityNat`, `isGreatest_range_channelMutualInfoNat`,
  `isGLB_rateDistortion`.
- Section 2.2, Definitions 2.5–2.8: `witnessOverlap`, `witnessOverlapReal`, `binaryCodeInner`,
  `expectedBinarySimilarity`, `IsREWAEncoding`, `HasOverlapGap`.
- Section 3, Definition 3.1, Examples 3.2–3.4, Definition 3.5, Remark 3.6:
  `booleanWitnessPMF`, `weightedWitnessPMF`, `measureWitnessDensity`,
  `measureWitnessDensity_nonneg`, `integral_measureWitnessDensity_eq_one`, `witnessEntropy`,
  `witnessEntropy_booleanWitnessPMF`, `shannonEntropyRVReal_id_toMeasure`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set PaperLib

namespace Papers.arxiv_2512_00378

/-! ### Section 2.1: Information-Theoretic Foundations -/

section InformationTheoreticFoundations

variable {X Y : Type*}

/-- Explicit negative-sum formula $H(X) = -\sum_{x \in X} p(x) \log p(x)$ for discrete Shannon
entropy on a finite type `X`. -/
theorem pmfShannonEntropyReal_eq_neg_sum_mul_log [Fintype X] (p : PMF X) :
    InformationTheory.pmfShannonEntropyReal p =
      -∑ x : X, (p x).toReal * Real.log (p x).toReal := by
  rw [InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog]; ring

/-- Double-sum log-ratio representation of discrete mutual information:
$I(X; Y) = \sum_{x \in X} \sum_{y \in Y} p_{XY}(x, y) \log \frac{p_{XY}(x, y)}{p_X(x) p_Y(y)}$. -/
theorem pmfMutualInfo_eq_sum_log_div [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    InformationTheory.pmfMutualInfo p =
      ∑ x : X, ∑ y : Y,
        (p (x, y)).toReal *
          Real.log ((p (x, y)).toReal /
            ((p.map Prod.fst x).toReal * (p.map Prod.snd y).toReal)) :=
  InformationTheory.pmfMutualInfo_eq_sum p

/-- Bridge between measure-theoretic `InformationTheory.mutualInfo` of `p.toMeasure` and discrete
`InformationTheory.pmfMutualInfo` on finite measurable singleton spaces. -/
theorem toReal_mutualInfo_toMeasure_eq_pmfMutualInfo [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : PMF (X × Y)) :
    (InformationTheory.mutualInfo p.toMeasure).toReal = InformationTheory.pmfMutualInfo p := by
  have hfst : p.toMeasure.fst = (p.map Prod.fst).toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst]
  have hsnd : p.toMeasure.snd = (p.map Prod.snd).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd]
  rw [InformationTheory.toReal_mutualInfo_eq, hfst, hsnd,
    InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.shannonEntropyReal_toMeasure, InformationTheory.pmfMutualInfo_def]

/-- Discrete mutual information is symmetric under swapping the two coordinates of `X × Y`. -/
theorem pmfMutualInfo_map_swap [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    InformationTheory.pmfMutualInfo (p.map Prod.swap) = InformationTheory.pmfMutualInfo p := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [← toReal_mutualInfo_toMeasure_eq_pmfMutualInfo (p.map Prod.swap),
    ← toReal_mutualInfo_toMeasure_eq_pmfMutualInfo p,
    ← PMF.toMeasure_map _ _ measurable_swap, InformationTheory.mutualInfo_swap]

/-- Natural-base single-letter channel capacity (in nats)
$C_{\mathrm{nat}}(W) = (\log 2)\, C(W) = \max_{p(x)} I_{\mathrm{nat}}(p, W)$ of a discrete
memoryless channel `W : DiscreteChannel X Y`. -/
def channelCapacityNat [Fintype X] [Fintype Y]
    (W : InformationTheory.DiscreteChannel X Y) : ℝ :=
  Real.log 2 * InformationTheory.infoCapacity W

/-- Definitional unfolding of `channelCapacityNat`. -/
lemma channelCapacityNat_def [Fintype X] [Fintype Y]
    (W : InformationTheory.DiscreteChannel X Y) :
    channelCapacityNat W = Real.log 2 * InformationTheory.infoCapacity W := by rfl

/-- **Attainment of natural-base channel capacity**: on a nonempty finite input alphabet `X`,
`channelCapacityNat W` is the greatest element (`IsGreatest`) of the range of
`InformationTheory.channelMutualInfoNat · W`. -/
theorem isGreatest_range_channelMutualInfoNat [Fintype X] [Nonempty X] [Fintype Y]
    (W : InformationTheory.DiscreteChannel X Y) :
    IsGreatest (Set.range fun p : PMF X ↦ InformationTheory.channelMutualInfoNat p W)
      (channelCapacityNat W) := by
  obtain ⟨⟨p₀, hp₀⟩, hmax⟩ := InformationTheory.isGreatest_range_channelMutualInfo W
  dsimp only at hp₀
  refine ⟨⟨p₀, ?_⟩, ?_⟩
  · dsimp only
    rw [InformationTheory.channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, hp₀,
      channelCapacityNat_def]
  · rintro _ ⟨p, rfl⟩
    dsimp only
    rw [InformationTheory.channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
      channelCapacityNat_def]
    exact mul_le_mul_of_nonneg_left (hmax ⟨p, rfl⟩) (Real.log_nonneg (by norm_num))

/-- **Greatest-lower-bound characterization of the rate-distortion function**: whenever the
distortion-feasible channel set `InformationTheory.rdFeasibleChannels p d D` is nonempty,
`InformationTheory.rateDistortion p d D` is the greatest lower bound (`IsGLB`) of natural-base
channel mutual information over all feasible test channels. -/
theorem isGLB_rateDistortion [Fintype X] [Fintype Y] (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (hne : (InformationTheory.rdFeasibleChannels p d D).Nonempty) :
    IsGLB ((fun W ↦ InformationTheory.channelMutualInfoNat p W) ''
      InformationTheory.rdFeasibleChannels p d D)
      (InformationTheory.rateDistortion p d D) := by
  rw [InformationTheory.rateDistortion_def]
  exact isGLB_csInf (hne.image _) (InformationTheory.bddBelow_image_channelMutualInfoNat p _)

end InformationTheoreticFoundations

/-! ### Section 2.2: REWA Foundations -/

section REWAFoundations

variable {V Ω : Type*}

/-- Natural-number witness overlap $\Delta(u, v) = |W(u) \cap W(v)|$ between concepts `u, v : V`
under witness-set assignment `W : V → Finset Ω`. -/
def witnessOverlap [DecidableEq Ω] (W : V → Finset Ω) (u v : V) : ℕ :=
  (W u ∩ W v).card

/-- Definitional unfolding of `witnessOverlap`. -/
lemma witnessOverlap_def [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlap W u v = (W u ∩ W v).card := by rfl

/-- Real-valued witness overlap $\Delta(u, v) = |W(u) \cap W(v)| \in \mathbb{R}$ between concepts
`u, v : V` under witness-set assignment `W : V → Finset Ω`. -/
def witnessOverlapReal [DecidableEq Ω] (W : V → Finset Ω) (u v : V) : ℝ :=
  ((W u ∩ W v).card : ℝ)

/-- Definitional unfolding of `witnessOverlapReal`. -/
lemma witnessOverlapReal_def [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlapReal W u v = ((W u ∩ W v).card : ℝ) := by rfl

/-- `witnessOverlapReal` is the real cast of `witnessOverlap`. -/
@[simp, grind =]
lemma witnessOverlapReal_eq_natCast [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlapReal W u v = (witnessOverlap W u v : ℝ) := by rfl

/-- Witness overlap is symmetric in its two concept arguments. -/
theorem witnessOverlap_comm [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlap W u v = witnessOverlap W v u := by
  rw [witnessOverlap_def, witnessOverlap_def, Finset.inter_comm]

/-- Real-valued witness overlap is symmetric in its two concept arguments. -/
theorem witnessOverlapReal_comm [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlapReal W u v = witnessOverlapReal W v u := by
  rw [witnessOverlapReal_eq_natCast, witnessOverlapReal_eq_natCast, witnessOverlap_comm]

/-- Self-overlap of a concept `u` equals the cardinality of its witness set `W u`. -/
@[simp, grind =]
theorem witnessOverlap_self [DecidableEq Ω] (W : V → Finset Ω) (u : V) :
    witnessOverlap W u u = (W u).card := by
  rw [witnessOverlap_def, Finset.inter_self]

/-- Real-valued self-overlap of a concept `u` equals `((W u).card : ℝ)`. -/
@[grind =]
theorem witnessOverlapReal_self [DecidableEq Ω] (W : V → Finset Ω) (u : V) :
    witnessOverlapReal W u u = ((W u).card : ℝ) := by
  rw [witnessOverlapReal_eq_natCast, witnessOverlap_self]

/-- Real-valued witness overlap is always nonnegative. -/
theorem witnessOverlapReal_nonneg [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    0 ≤ witnessOverlapReal W u v :=
  Nat.cast_nonneg _

/-- Witness overlap never exceeds the cardinality of the first witness set. -/
theorem witnessOverlap_le_card_left [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlap W u v ≤ (W u).card :=
  Finset.card_le_card Finset.inter_subset_left

/-- Witness overlap never exceeds the cardinality of the second witness set. -/
theorem witnessOverlap_le_card_right [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlap W u v ≤ (W v).card :=
  Finset.card_le_card Finset.inter_subset_right

/-- Real-valued witness overlap never exceeds `((W u).card : ℝ)`. -/
theorem witnessOverlapReal_le_card_left [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlapReal W u v ≤ ((W u).card : ℝ) := by
  rw [witnessOverlapReal_eq_natCast]
  exact Nat.cast_le.mpr (witnessOverlap_le_card_left W u v)

/-- Real-valued witness overlap never exceeds `((W v).card : ℝ)`. -/
theorem witnessOverlapReal_le_card_right [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlapReal W u v ≤ ((W v).card : ℝ) := by
  rw [witnessOverlapReal_eq_natCast]
  exact Nat.cast_le.mpr (witnessOverlap_le_card_right W u v)

/-- Witness overlap never exceeds the cardinality of the union `W u ∪ W v`. -/
theorem witnessOverlap_le_card_union [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlap W u v ≤ (W u ∪ W v).card :=
  Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)

/-- Real-valued witness overlap never exceeds `((W u ∪ W v).card : ℝ)`. -/
theorem witnessOverlapReal_le_card_union [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    witnessOverlapReal W u v ≤ ((W u ∪ W v).card : ℝ) := by
  rw [witnessOverlapReal_eq_natCast]
  exact Nat.cast_le.mpr (witnessOverlap_le_card_union W u v)

/-- Inclusion-exclusion identity $|W(u) \cup W(v)| + \Delta(u, v) = |W(u)| + |W(v)|$. -/
theorem card_union_add_witnessOverlap [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    (W u ∪ W v).card + witnessOverlap W u v = (W u).card + (W v).card :=
  Finset.card_union_add_card_inter (W u) (W v)

/-- Real-valued inclusion-exclusion identity
$|W(u) \cup W(v)| = |W(u)| + |W(v)| - \Delta(u, v)$. -/
theorem card_union_eq_add_sub_witnessOverlapReal [DecidableEq Ω] (W : V → Finset Ω) (u v : V) :
    ((W u ∪ W v).card : ℝ) = ((W u).card : ℝ) + ((W v).card : ℝ) - witnessOverlapReal W u v := by
  have h : ((W u ∪ W v).card : ℝ) + witnessOverlapReal W u v =
      ((W u).card : ℝ) + ((W v).card : ℝ) := by
    rw [witnessOverlapReal_eq_natCast, ← Nat.cast_add, ← Nat.cast_add,
      card_union_add_witnessOverlap]
  linarith

/-- Inner product
$\langle b_1, b_2 \rangle = \sum_{i=1}^m \mathbf{1}[b_{1,i} = 1 \wedge b_{2,i} = 1]$
of two $m$-bit binary codewords `b₁, b₂ : Fin m → Bool`. -/
def binaryCodeInner {m : ℕ} (b₁ b₂ : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, if b₁ i && b₂ i then 1 else 0

/-- Definitional unfolding of `binaryCodeInner`. -/
lemma binaryCodeInner_def {m : ℕ} (b₁ b₂ : Fin m → Bool) :
    binaryCodeInner b₁ b₂ = ∑ i : Fin m, if b₁ i && b₂ i then 1 else 0 := by rfl

/-- Binary codeword inner product is symmetric. -/
theorem binaryCodeInner_comm {m : ℕ} (b₁ b₂ : Fin m → Bool) :
    binaryCodeInner b₁ b₂ = binaryCodeInner b₂ b₁ := by
  rw [binaryCodeInner_def, binaryCodeInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Bool.and_comm]

/-- Binary codeword inner product is nonnegative. -/
theorem binaryCodeInner_nonneg {m : ℕ} (b₁ b₂ : Fin m → Bool) :
    0 ≤ binaryCodeInner b₁ b₂ :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num

/-- Binary codeword inner product never exceeds the code length `m`. -/
theorem binaryCodeInner_le_card {m : ℕ} (b₁ b₂ : Fin m → Bool) :
    binaryCodeInner b₁ b₂ ≤ m := by
  rw [binaryCodeInner_def]
  calc
    ∑ i : Fin m, (if b₁ i && b₂ i then (1 : ℝ) else 0)
      ≤ ∑ _i : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = m := by simp

/-- Expected binary similarity $\mathbb{E}[\langle B(u), B(v) \rangle]$ under a randomized binary
encoder distribution `B : PMF (V → Fin m → Bool)`. -/
def expectedBinarySimilarity {m : ℕ} (B : PMF (V → Fin m → Bool)) (u v : V) : ℝ :=
  ∑' f : V → Fin m → Bool, (B f).toReal * binaryCodeInner (f u) (f v)

/-- Definitional unfolding of `expectedBinarySimilarity`. -/
lemma expectedBinarySimilarity_def {m : ℕ} (B : PMF (V → Fin m → Bool)) (u v : V) :
    expectedBinarySimilarity B u v =
      ∑' f : V → Fin m → Bool, (B f).toReal * binaryCodeInner (f u) (f v) := by rfl

/-- On a finite concept space `V`, `expectedBinarySimilarity` reduces to a finite sum over
all encoder maps `f : V → Fin m → Bool`. -/
theorem expectedBinarySimilarity_eq_sum [Fintype V] [DecidableEq V] {m : ℕ}
    (B : PMF (V → Fin m → Bool)) (u v : V) :
    expectedBinarySimilarity B u v =
      ∑ f : V → Fin m → Bool, (B f).toReal * binaryCodeInner (f u) (f v) :=
  tsum_fintype _

/-- Expected binary similarity under a deterministic encoder `PMF.pure f` equals
`binaryCodeInner (f u) (f v)`. -/
@[simp, grind =]
theorem expectedBinarySimilarity_pure {m : ℕ} (f : V → Fin m → Bool) (u v : V) :
    expectedBinarySimilarity (PMF.pure f) u v = binaryCodeInner (f u) (f v) := by
  classical
  rw [expectedBinarySimilarity_def, tsum_eq_single f]
  · simp
  · intro f' hf'
    simp [PMF.pure_apply, hf']

/-- A randomized binary encoder `B : PMF (V → Fin m → Bool)` is a **REWA encoding** of witness
assignment `W : V → Finset Ω` with parameters `α, β : ℝ` if `0 < α`, `0 ≤ β`, and
$\mathbb{E}[\langle B(u), B(v) \rangle] = \alpha \cdot \Delta(u, v) + \beta$ for all `u, v : V`. -/
def IsREWAEncoding [DecidableEq Ω] (W : V → Finset Ω) {m : ℕ} (B : PMF (V → Fin m → Bool))
    (α β : ℝ) : Prop :=
  0 < α ∧ 0 ≤ β ∧ ∀ u v : V, expectedBinarySimilarity B u v = α * witnessOverlapReal W u v + β

/-- Definitional unfolding of `IsREWAEncoding`. -/
lemma isREWAEncoding_def [DecidableEq Ω] (W : V → Finset Ω) {m : ℕ} (B : PMF (V → Fin m → Bool))
    (α β : ℝ) :
    IsREWAEncoding W B α β =
      (0 < α ∧ 0 ≤ β ∧
        ∀ u v : V, expectedBinarySimilarity B u v = α * witnessOverlapReal W u v + β) := by rfl

/-- Logical equivalence unfolding `IsREWAEncoding`. -/
theorem isREWAEncoding_iff [DecidableEq Ω] (W : V → Finset Ω) {m : ℕ} (B : PMF (V → Fin m → Bool))
    (α β : ℝ) :
    IsREWAEncoding W B α β ↔
      0 < α ∧ 0 ≤ β ∧
        ∀ u v : V, expectedBinarySimilarity B u v = α * witnessOverlapReal W u v + β :=
  Iff.rfl

/-- Positive slope parameter of a REWA encoding. -/
theorem IsREWAEncoding.pos [DecidableEq Ω] {W : V → Finset Ω} {m : ℕ} {B : PMF (V → Fin m → Bool)}
    {α β : ℝ} (h : IsREWAEncoding W B α β) : 0 < α :=
  h.1

/-- Nonnegative offset parameter of a REWA encoding. -/
theorem IsREWAEncoding.nonneg [DecidableEq Ω] {W : V → Finset Ω} {m : ℕ}
    {B : PMF (V → Fin m → Bool)} {α β : ℝ} (h : IsREWAEncoding W B α β) : 0 ≤ β :=
  h.2.1

/-- Affine identity satisfied by the expected binary similarity of a REWA encoding. -/
theorem IsREWAEncoding.expectedBinarySimilarity_eq [DecidableEq Ω] {W : V → Finset Ω} {m : ℕ}
    {B : PMF (V → Fin m → Bool)} {α β : ℝ} (h : IsREWAEncoding W B α β) (u v : V) :
    expectedBinarySimilarity B u v = α * witnessOverlapReal W u v + β :=
  h.2.2 u v

/-- Under a REWA encoding, strict inequality of expected binary similarities is equivalent to
strict inequality of witness overlaps. -/
theorem IsREWAEncoding.expectedBinarySimilarity_lt_iff [DecidableEq Ω] {W : V → Finset Ω} {m : ℕ}
    {B : PMF (V → Fin m → Bool)} {α β : ℝ} (h : IsREWAEncoding W B α β) (u₁ v₁ u₂ v₂ : V) :
    expectedBinarySimilarity B u₁ v₁ < expectedBinarySimilarity B u₂ v₂ ↔
      witnessOverlapReal W u₁ v₁ < witnessOverlapReal W u₂ v₂ := by
  rw [h.expectedBinarySimilarity_eq u₁ v₁, h.expectedBinarySimilarity_eq u₂ v₂,
    add_lt_add_iff_right, mul_lt_mul_iff_right₀ h.pos]

/-- Under a REWA encoding, weak inequality of expected binary similarities is equivalent to
weak inequality of witness overlaps. -/
theorem IsREWAEncoding.expectedBinarySimilarity_le_iff [DecidableEq Ω] {W : V → Finset Ω} {m : ℕ}
    {B : PMF (V → Fin m → Bool)} {α β : ℝ} (h : IsREWAEncoding W B α β) (u₁ v₁ u₂ v₂ : V) :
    expectedBinarySimilarity B u₁ v₁ ≤ expectedBinarySimilarity B u₂ v₂ ↔
      witnessOverlapReal W u₁ v₁ ≤ witnessOverlapReal W u₂ v₂ := by
  rw [h.expectedBinarySimilarity_eq u₁ v₁, h.expectedBinarySimilarity_eq u₂ v₂,
    add_le_add_iff_right, mul_le_mul_iff_right₀ h.pos]

/-- Direct witness-indicator binary encoder on a finite witness universe `Fin m`, mapping each
concept `v` to the characteristic bit-vector `fun i ↦ decide (i ∈ W v)`. -/
def indicatorREWAEncoder {m : ℕ} (W : V → Finset (Fin m)) : PMF (V → Fin m → Bool) :=
  PMF.pure (fun v i ↦ decide (i ∈ W v))

/-- Definitional unfolding of `indicatorREWAEncoder`. -/
lemma indicatorREWAEncoder_def {m : ℕ} (W : V → Finset (Fin m)) :
    indicatorREWAEncoder W = PMF.pure (fun v i ↦ decide (i ∈ W v)) := by rfl

/-- The direct witness-indicator encoder `indicatorREWAEncoder W` is a valid REWA encoding with
scale `α = 1 > 0` and offset `β = 0 ≥ 0`. -/
theorem isREWAEncoding_indicatorREWAEncoder {m : ℕ} (W : V → Finset (Fin m)) :
    IsREWAEncoding W (indicatorREWAEncoder W) 1 0 := by
  refine ⟨zero_lt_one, le_rfl, fun u v ↦ ?_⟩
  rw [indicatorREWAEncoder_def, expectedBinarySimilarity_pure, binaryCodeInner_def,
    witnessOverlapReal_def, one_mul, add_zero]
  have hsum :
      (∑ i : Fin m, if (decide (i ∈ W u) && decide (i ∈ W v)) = true then (1 : ℝ) else 0) =
        ∑ i : Fin m, if i ∈ W u ∩ W v then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Finset.mem_inter]
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Overlap Gap Condition**: for query `q : V` with true neighborhood `Nk : Finset V`, witness
overlap separates every neighbor `u ∈ Nk` from every non-neighbor `w ∉ Nk` by at least `Δ > 0`. -/
def HasOverlapGap [DecidableEq Ω] (W : V → Finset Ω) (q : V) (Nk : Finset V) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ u ∈ Nk, ∀ w ∉ Nk, Δ ≤ witnessOverlapReal W q u - witnessOverlapReal W q w

/-- Definitional unfolding of `HasOverlapGap`. -/
lemma hasOverlapGap_def [DecidableEq Ω] (W : V → Finset Ω) (q : V) (Nk : Finset V) (Δ : ℝ) :
    HasOverlapGap W q Nk Δ =
      (0 < Δ ∧ ∀ u ∈ Nk, ∀ w ∉ Nk, Δ ≤ witnessOverlapReal W q u - witnessOverlapReal W q w) := by
  rfl

/-- Logical equivalence unfolding `HasOverlapGap`. -/
theorem hasOverlapGap_iff [DecidableEq Ω] (W : V → Finset Ω) (q : V) (Nk : Finset V) (Δ : ℝ) :
    HasOverlapGap W q Nk Δ ↔
      0 < Δ ∧ ∀ u ∈ Nk, ∀ w ∉ Nk, Δ ≤ witnessOverlapReal W q u - witnessOverlapReal W q w :=
  Iff.rfl

/-- Positivity of the gap parameter in `HasOverlapGap`. -/
theorem HasOverlapGap.pos [DecidableEq Ω] {W : V → Finset Ω} {q : V} {Nk : Finset V} {Δ : ℝ}
    (h : HasOverlapGap W q Nk Δ) : 0 < Δ :=
  h.1

/-- Pairwise overlap separation implied by `HasOverlapGap`. -/
theorem HasOverlapGap.le_sub [DecidableEq Ω] {W : V → Finset Ω} {q : V} {Nk : Finset V} {Δ : ℝ}
    (h : HasOverlapGap W q Nk Δ) {u w : V} (hu : u ∈ Nk) (hw : w ∉ Nk) :
    Δ ≤ witnessOverlapReal W q u - witnessOverlapReal W q w :=
  h.2 u hu w hw

/-- Equivalence between `HasOverlapGap` and the extremal min-max formulation
$\min_{u \in N_k(q)} \Delta(q, u) - \max_{w \notin N_k(q)} \Delta(q, w) \ge \Delta$ on a finite
concept space `V`. -/
theorem hasOverlapGap_iff_le_inf'_sub_sup' [DecidableEq Ω] [Fintype V] [DecidableEq V]
    (W : V → Finset Ω) (q : V) (Nk : Finset V) (hNk : Nk.Nonempty)
    (hNkc : (Finset.univ \ Nk).Nonempty) (Δ : ℝ) :
    HasOverlapGap W q Nk Δ ↔
      0 < Δ ∧
        Δ ≤ Nk.inf' hNk (fun u ↦ witnessOverlapReal W q u) -
          (Finset.univ \ Nk).sup' hNkc (fun w ↦ witnessOverlapReal W q w) := by
  rw [hasOverlapGap_def]
  refine and_congr_right fun _ ↦ ?_
  rw [le_sub_iff_add_le, Finset.le_inf'_iff]
  refine forall₂_congr fun u _ ↦ ?_
  rw [add_comm, ← le_sub_iff_add_le, Finset.sup'_le_iff]
  exact ⟨fun h w hw ↦ by
      have hw' : w ∉ Nk := (Finset.mem_sdiff.mp hw).2
      linarith [h w hw'],
    fun h w hw ↦ by
      have hw' : w ∈ Finset.univ \ Nk := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      linarith [h w hw']⟩

/-- Under a REWA encoding `IsREWAEncoding W B α β` and `HasOverlapGap W q Nk Δ`, the expected
binary similarity separates every true neighbor `u ∈ Nk` from every non-neighbor `w ∉ Nk` by at
least `α * Δ`. -/
theorem IsREWAEncoding.mul_gap_le_expectedBinarySimilarity_sub [DecidableEq Ω] {W : V → Finset Ω}
    {m : ℕ} {B : PMF (V → Fin m → Bool)} {α β : ℝ} (hB : IsREWAEncoding W B α β) {q : V}
    {Nk : Finset V} {Δ : ℝ} (hgap : HasOverlapGap W q Nk Δ) {u w : V} (hu : u ∈ Nk)
    (hw : w ∉ Nk) :
    α * Δ ≤ expectedBinarySimilarity B q u - expectedBinarySimilarity B q w := by
  rw [hB.expectedBinarySimilarity_eq q u, hB.expectedBinarySimilarity_eq q w]
  have hsub : (α * witnessOverlapReal W q u + β) - (α * witnessOverlapReal W q w + β) =
      α * (witnessOverlapReal W q u - witnessOverlapReal W q w) := by ring
  rw [hsub]
  exact mul_le_mul_of_nonneg_left (hgap.le_sub hu hw) hB.pos.le

end REWAFoundations

/-! ### Section 3: The Probabilistic Witness Space -/

section ProbabilisticWitnessSpace

variable {Ω : Type*}

/-- **Boolean REWA witness distribution**: uniform probability mass function
$p_x(w) = |S_x|^{-1} \mathbf{1}[w \in S_x]$ over a nonempty finite witness set `S : Finset Ω`. -/
def booleanWitnessPMF [DecidableEq Ω] (S : Finset Ω) (hS : S.Nonempty) : PMF Ω :=
  PMF.ofFinset (fun w ↦ if w ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
          (ENNReal.natCast_ne_top S.card)])
    (fun _ hw ↦ ite_eq_right_iff.mpr fun h ↦ (hw h).elim)

/-- Definitional unfolding of `booleanWitnessPMF`. -/
lemma booleanWitnessPMF_def [DecidableEq Ω] (S : Finset Ω) (hS : S.Nonempty) :
    booleanWitnessPMF S hS =
      PMF.ofFinset (fun w ↦ if w ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S
        (by
          rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
              (ENNReal.natCast_ne_top S.card)])
        (fun _ hw ↦ ite_eq_right_iff.mpr fun h ↦ (hw h).elim) := by rfl

/-- Pointwise evaluation of `booleanWitnessPMF S hS` at `w : Ω`. -/
@[simp, grind =]
theorem booleanWitnessPMF_apply [DecidableEq Ω] (S : Finset Ω) (hS : S.Nonempty) (w : Ω) :
    booleanWitnessPMF S hS w = if w ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by rfl

/-- Real-valued pointwise evaluation of `booleanWitnessPMF S hS` at `w : Ω`. -/
@[grind =]
theorem toReal_booleanWitnessPMF_apply [DecidableEq Ω] (S : Finset Ω) (hS : S.Nonempty) (w : Ω) :
    (booleanWitnessPMF S hS w).toReal = if w ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [booleanWitnessPMF_apply]
  split_ifs <;> simp

/-- Indicator-function representation $p_x(w) = |S_x|^{-1} \mathbf{1}[w \in S_x]$ of
`(booleanWitnessPMF S hS w).toReal`. -/
theorem toReal_booleanWitnessPMF_eq_indicator [DecidableEq Ω] (S : Finset Ω) (hS : S.Nonempty)
    (w : Ω) :
    (booleanWitnessPMF S hS w).toReal = (S.card : ℝ)⁻¹ * (S : Set Ω).indicator 1 w := by
  rw [toReal_booleanWitnessPMF_apply]
  by_cases hw : w ∈ S <;> simp [hw]

/-- The support of `booleanWitnessPMF S hS` is `(S : Set Ω)`. -/
@[simp, grind =]
theorem support_booleanWitnessPMF [DecidableEq Ω] (S : Finset Ω) (hS : S.Nonempty) :
    (booleanWitnessPMF S hS).support = (S : Set Ω) := by
  ext w
  simp [PMF.mem_support_iff, ENNReal.natCast_ne_top]

/-- **Weighted REWA witness distribution**: probability mass function
$p_x(w) = \alpha_x(w) / \sum_{w'} \alpha_x(w')$ on a finite witness universe `Ω` associated with
nonnegative importance weights `α : Ω → ℝ≥0` of nonzero total mass. -/
def weightedWitnessPMF [Fintype Ω] (α : Ω → ℝ≥0) (hα : ∑ w : Ω, α w ≠ 0) : PMF Ω :=
  PMF.ofFintype (fun w ↦ (α w : ℝ≥0∞) / ∑ w' : Ω, (α w' : ℝ≥0∞)) (by
    have hsum : (∑ w' : Ω, (α w' : ℝ≥0∞)) = ((∑ w' : Ω, α w' : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rfl
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum]
    exact ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hα) ENNReal.coe_ne_top)

/-- Definitional unfolding of `weightedWitnessPMF`. -/
lemma weightedWitnessPMF_def [Fintype Ω] (α : Ω → ℝ≥0) (hα : ∑ w : Ω, α w ≠ 0) :
    weightedWitnessPMF α hα =
      PMF.ofFintype (fun w ↦ (α w : ℝ≥0∞) / ∑ w' : Ω, (α w' : ℝ≥0∞)) (by
        have hsum : (∑ w' : Ω, (α w' : ℝ≥0∞)) = ((∑ w' : Ω, α w' : ℝ≥0) : ℝ≥0∞) := by
          push_cast; rfl
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum]
        exact ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hα) ENNReal.coe_ne_top) := by rfl

/-- Pointwise evaluation of `weightedWitnessPMF α hα` at `w : Ω`. -/
@[simp, grind =]
theorem weightedWitnessPMF_apply [Fintype Ω] (α : Ω → ℝ≥0) (hα : ∑ w : Ω, α w ≠ 0) (w : Ω) :
    weightedWitnessPMF α hα w = (α w : ℝ≥0∞) / ∑ w' : Ω, (α w' : ℝ≥0∞) := by rfl

/-- Real-valued pointwise evaluation of `weightedWitnessPMF α hα` at `w : Ω`:
$p_x(w) = \alpha_x(w) / \sum_{w' \in \Omega} \alpha_x(w')$. -/
@[grind =]
theorem toReal_weightedWitnessPMF_apply [Fintype Ω] (α : Ω → ℝ≥0) (hα : ∑ w : Ω, α w ≠ 0)
    (w : Ω) :
    (weightedWitnessPMF α hα w).toReal = (α w : ℝ) / ∑ w' : Ω, (α w' : ℝ) := by
  have hsum : (∑ w' : Ω, (α w' : ℝ≥0∞)) = ((∑ w' : Ω, α w' : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [weightedWitnessPMF_apply, hsum, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_sum]

/-- Specializing `weightedWitnessPMF` to `{0, 1}` indicator weights on a nonempty finite set
`S : Finset Ω` recovers `booleanWitnessPMF S hS`. -/
theorem weightedWitnessPMF_indicator_eq_booleanWitnessPMF [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (hS : S.Nonempty)
    (hα : ∑ w : Ω, (if w ∈ S then (1 : ℝ≥0) else 0) ≠ 0 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Nat.cast_ne_zero.mpr hS.card_ne_zero) :
    weightedWitnessPMF (fun w ↦ if w ∈ S then (1 : ℝ≥0) else 0) hα = booleanWitnessPMF S hS := by
  ext w
  rw [weightedWitnessPMF_apply, booleanWitnessPMF_apply]
  have hsum : (∑ w' : Ω, ((if w' ∈ S then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ≥0∞)) = (S.card : ℝ≥0∞) := by
    have hite : (fun w' : Ω ↦ ((if w' ∈ S then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ≥0∞)) =
        fun w' : Ω ↦ if w' ∈ S then (1 : ℝ≥0∞) else 0 :=
      funext fun w' ↦ by split_ifs <;> rfl
    rw [hite, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum]
  by_cases hw : w ∈ S <;> simp [hw, div_eq_mul_inv]

/-- **Measure-Theoretic REWA witness density**: real-valued Radon–Nikodym density
$p_x(w) = \frac{d\mu}{d\nu}(w)$ of a continuous witness measure `μ` with respect to a base measure
`ν` on `Ω`. -/
def measureWitnessDensity [MeasurableSpace Ω] (μ ν : Measure Ω) (w : Ω) : ℝ :=
  (μ.rnDeriv ν w).toReal

/-- Definitional unfolding of `measureWitnessDensity`. -/
lemma measureWitnessDensity_def [MeasurableSpace Ω] (μ ν : Measure Ω) (w : Ω) :
    measureWitnessDensity μ ν w = (μ.rnDeriv ν w).toReal := by rfl

/-- When `μ ≪ ν` for $\sigma$-finite measures `μ` and `ν`, integrating `measureWitnessDensity μ ν`
over any set `s : Set Ω` with respect to `ν` recovers `μ.real s`. -/
theorem setIntegral_measureWitnessDensity_eq_measureReal [MeasurableSpace Ω] (μ ν : Measure Ω)
    [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) (s : Set Ω) :
    ∫ w in s, measureWitnessDensity μ ν w ∂ν = μ.real s :=
  Measure.setIntegral_toReal_rnDeriv hμν s

/-- When `μ ≪ ν` for $\sigma$-finite measures `μ` and `ν`, the full integral of
`measureWitnessDensity μ ν` against `ν` equals `μ.real Set.univ`. -/
theorem integral_measureWitnessDensity_eq_measureReal [MeasurableSpace Ω] (μ ν : Measure Ω)
    [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    ∫ w, measureWitnessDensity μ ν w ∂ν = μ.real Set.univ :=
  Measure.integral_toReal_rnDeriv hμν

/-- The Radon–Nikodym witness density `measureWitnessDensity μ ν` is pointwise nonnegative. -/
theorem measureWitnessDensity_nonneg [MeasurableSpace Ω] (μ ν : Measure Ω) (w : Ω) :
    0 ≤ measureWitnessDensity μ ν w :=
  ENNReal.toReal_nonneg

/-- When `μ` is a probability measure absolutely continuous with respect to a $\sigma$-finite
base measure `ν`, the witness density `measureWitnessDensity μ ν` integrates to `1` against `ν`. -/
theorem integral_measureWitnessDensity_eq_one [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    ∫ w, measureWitnessDensity μ ν w ∂ν = 1 := by
  rw [integral_measureWitnessDensity_eq_measureReal μ ν hμν, probReal_univ]

/-- **Witness Entropy**: Shannon entropy $H(W_x) = -\sum_{w \in \Omega} p_x(w) \log p_x(w)$ of a
witness distribution `p : PMF Ω` on a finite witness universe `Ω`. -/
def witnessEntropy [Fintype Ω] (p : PMF Ω) : ℝ :=
  InformationTheory.pmfShannonEntropyReal p

/-- Definitional unfolding of `witnessEntropy`. -/
lemma witnessEntropy_def [Fintype Ω] (p : PMF Ω) :
    witnessEntropy p = InformationTheory.pmfShannonEntropyReal p := by rfl

/-- Explicit negative-sum log formula for `witnessEntropy`. -/
theorem witnessEntropy_eq_neg_sum_mul_log [Fintype Ω] (p : PMF Ω) :
    witnessEntropy p = -∑ w : Ω, (p w).toReal * Real.log (p w).toReal :=
  pmfShannonEntropyReal_eq_neg_sum_mul_log p

/-- Witness entropy is always nonnegative. -/
theorem witnessEntropy_nonneg [Fintype Ω] (p : PMF Ω) :
    0 ≤ witnessEntropy p :=
  InformationTheory.pmfShannonEntropyReal_nonneg p

/-- **Semantic volume of Boolean REWA**: for uniform witnesses over a nonempty finite witness set
`S : Finset Ω`, $H(W_x) = \log |S|$. -/
theorem witnessEntropy_booleanWitnessPMF [Fintype Ω] [DecidableEq Ω] (S : Finset Ω)
    (hS : S.Nonempty) :
    witnessEntropy (booleanWitnessPMF S hS) = Real.log S.card := by
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [witnessEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
  have hsum : (∑ w : Ω, Real.negMulLog (booleanWitnessPMF S hS w).toReal) =
      ∑ w : Ω, if w ∈ S then Real.negMulLog (S.card : ℝ)⁻¹ else 0 :=
    Finset.sum_congr rfl fun w _ ↦ by
      rw [toReal_booleanWitnessPMF_apply]
      split_ifs <;> simp
  rw [hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  ring_nf
  rw [mul_inv_cancel₀ hcard_ne, one_mul]

/-- Bridge between the random-variable Shannon entropy `InformationTheory.shannonEntropyRVReal`
of the canonical identity witness variable on `(Ω, p.toMeasure)` and `witnessEntropy p`. -/
theorem shannonEntropyRVReal_id_toMeasure [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) :
    InformationTheory.shannonEntropyRVReal id p.toMeasure = witnessEntropy p := by
  rw [InformationTheory.shannonEntropyRVReal_def, Measure.map_id,
    InformationTheory.shannonEntropyReal_toMeasure, witnessEntropy_def]

end ProbabilisticWitnessSpace

end Papers.arxiv_2512_00378
