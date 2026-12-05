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

public import Papers.arxiv_2512_00378.QaryHammingRD
public import Papers.arxiv_2512_00378.WitnessSpace
public import Papers.arxiv_2512_00378.OverlapIsomorphism
public import Papers.arxiv_2512_00378.HashChannelCapacity

/-!
# Ranking Preservation as Lossy Compression and the Shannon–REWA Dictionary

Formalization of Sections 6 and 7 of Nikit Phadke, *The Information Theory of Similarity*
(`arXiv:2512.00378v1`), building on `QaryHammingRD`, `WitnessSpace`, `OverlapIsomorphism`, and
`HashChannelCapacity`. All declarations are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Top-$k$ neighborhood carrier and ranking distortion (Section 6.1, Definition 6.1)**:
   `KSubset`, `card_kSubset`, `nonempty_kSubset_of_le`, `topKDistortion`, `topKDistortion_def`,
   `topKDistortion_self`, `topKDistortion_of_ne`, `topKDistortion_eq_indicator`,
   `topKDistortion_nonneg`, `topKDistortion_le_one`, `expectedDistortion_topKDistortion`.
2. **Rate-distortion for top-$k$ rankings, binomial entropy scaling, and errata (Section 6.2)**:
   `uniformTopKSource`, `uniformTopKSource_def`, `uniformTopKSource_apply`,
   `pmfShannonEntropyReal_uniformTopKSource`, `mul_log_div_le_log_choose`,
   `log_choose_le_mul_log`, `rankingRateDistortion`, `rankingRateDistortion_def`,
   `rankingRateDistortion_eq_of_le`, `rankingRateDistortion_ge_one_sub_mul_log`,
   `rankingRateDistortion_eq_zero_of_ge`, `rankingRateDistortion_zero`,
   `mul_log_div_le_rankingRateDistortion_zero`, `rankingRateDistortion_of_choose_eq_two`,
   `rankingRateDistortion_le_mul_log_div`, and concrete counterexamples
   `erratum_thm6_2_eq429_counterexample` and `erratum_thm6_2_eq449_counterexample` showing that
   omitting the $M$-ary Fano term $\varepsilon \log(\binom{N}{k} - 1)$ in eq. (429) or writing
   $(1 - H(\varepsilon)) \log \binom{N}{k}$ in eq. (449) violates the zero-rate threshold
   $\varepsilon \ge 1 - \binom{N}{k}^{-1}$.
3. **REWA inverse-capacity vs. rate-distortion comparisons (Section 6.2, Corollary 6.3)**:
   `log_card_le_rateDistortion_zero_of_lt`, `rewa_inverse_capacity_le_total_rateDistortion_zero`,
   `rateDistortion_le_mul_effectiveHashCapacity_budget`, and
   `rewa_inverse_capacity_le_mul_rankingRateDistortion_zero` linking `effectiveHashCapacity` and
   its Pinsker and $\chi^2$ bounds (for witness-set cardinality $L \in \mathbb{N}$) with ranking
   rate-distortion.
4. **The Shannon–REWA Dictionary and joint non-vacuity witness (Section 7, Table 1)**:
   `shannonRewaDictionary` (uniting witness entropy, the canonical `Finset.jaccardSimilarity`
   overlap-information isomorphism bridge, similarity and information gap preservation, the
   hash-channel output law, the Z-channel mutual-information conservation identity, the quadratic
   capacity sandwich, exact ranking rate-distortion, and inverse-capacity comparisons) and
   `exists_shannonRewaDictionary_witness`.

## Source correspondence

In `main.tex` (`arXiv:2512.00378v1`):
- Section 6, Definition 6.1 (lines 417–423, eq. 420): `KSubset`, `card_kSubset`,
  `nonempty_kSubset_of_le`, `topKDistortion`, `topKDistortion_eq_indicator`,
  `expectedDistortion_topKDistortion`.
- Section 6, Theorem 6.2 (`\label{thm:rate-distortion}`, lines 425–461, eqs. 429, 435, 442, 449,
  460): `uniformTopKSource`, `pmfShannonEntropyReal_uniformTopKSource`,
  `mul_log_div_le_log_choose`, `log_choose_le_mul_log`, `rankingRateDistortion`,
  `rankingRateDistortion_eq_of_le`, `rankingRateDistortion_ge_one_sub_mul_log`,
  `rankingRateDistortion_eq_zero_of_ge`, `rankingRateDistortion_zero`,
  `mul_log_div_le_rankingRateDistortion_zero`, `rankingRateDistortion_of_choose_eq_two`.
- Section 6, Corollary 6.3 (lines 463–465): `rankingRateDistortion_le_mul_log_div`,
  `log_card_le_rateDistortion_zero_of_lt`, `rewa_inverse_capacity_le_total_rateDistortion_zero`,
  `rateDistortion_le_mul_effectiveHashCapacity_budget`,
  `rewa_inverse_capacity_le_mul_rankingRateDistortion_zero`.
- Section 7, Table 1 (`\label{tab:dictionary}`, lines 470–498): `shannonRewaDictionary`,
  `exists_shannonRewaDictionary_witness`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2512_00378

/-! ### Section 6.1: Top-$k$ neighborhood carrier and ranking distortion -/

section RankingDistortion

/-- The carrier of $k$-element subsets (top-$k$ neighborhoods $N_k^f(q)$) of a database `U`. -/
def KSubset (U : Type*) (k : ℕ) : Type _ :=
  {S : Finset U // S.card = k}

instance instDecidableEqKSubset {U : Type*} [DecidableEq U] (k : ℕ) :
    DecidableEq (KSubset U k) :=
  inferInstanceAs (DecidableEq {S : Finset U // S.card = k})

instance instFintypeKSubset {U : Type*} [Fintype U] (k : ℕ) :
    Fintype (KSubset U k) :=
  inferInstanceAs (Fintype {S : Finset U // S.card = k})

/-- The number of $k$-element neighborhoods in a finite database `U` is
`(Fintype.card U).choose k`. -/
@[simp]
theorem card_kSubset {U : Type*} [Fintype U] (k : ℕ) :
    Fintype.card (KSubset U k) = (Fintype.card U).choose k := by
  have hequiv :
      KSubset U k ≃ {S : Finset U // S ∈ Finset.powersetCard k (Finset.univ : Finset U)} :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard_univ.mpr S.2⟩
      invFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard_univ.mp S.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Whenever `k ≤ Fintype.card U`, the carrier `KSubset U k` of $k$-element neighborhoods is
nonempty. -/
theorem nonempty_kSubset_of_le {U : Type*} [Fintype U] {k : ℕ} (hk : k ≤ Fintype.card U) :
    Nonempty (KSubset U k) := by
  rw [← Fintype.card_pos_iff, card_kSubset]
  exact Nat.choose_pos hk

/-- Top-$k$ ranking distortion $d_k(R_{\mathrm{true}}, \hat{R}) =
\mathbf{1}[\hat{R} \ne R_{\mathrm{true}}]$ on $k$-element neighborhoods `KSubset U k`, modeled via
`InformationTheory.hammingDistortion (KSubset U k)`. -/
def topKDistortion {U : Type*} [DecidableEq U] {k : ℕ} (R_true R_hat : KSubset U k) : ℝ :=
  InformationTheory.hammingDistortion (KSubset U k) R_true R_hat

/-- Definitional unfolding of `topKDistortion`. -/
lemma topKDistortion_def {U : Type*} [DecidableEq U] {k : ℕ} (R_true R_hat : KSubset U k) :
    topKDistortion R_true R_hat =
      InformationTheory.hammingDistortion (KSubset U k) R_true R_hat := by rfl

/-- Top-$k$ ranking distortion vanishes when the reconstructed top-$k$ set matches the true top-$k$
neighborhood. -/
@[simp, grind =]
theorem topKDistortion_self {U : Type*} [DecidableEq U] {k : ℕ} (R : KSubset U k) :
    topKDistortion R R = 0 :=
  InformationTheory.hammingDistortion_self (KSubset U k) R

/-- Top-$k$ ranking distortion equals `1` when the true and reconstructed top-$k$ sets differ. -/
@[simp]
theorem topKDistortion_of_ne {U : Type*} [DecidableEq U] {k : ℕ} {R_true R_hat : KSubset U k}
    (h : R_true ≠ R_hat) :
    topKDistortion R_true R_hat = 1 :=
  InformationTheory.hammingDistortion_of_ne h

/-- Indicator representation $d_k(R_{\mathrm{true}}, \hat{R}) =
\mathbf{1}[\hat{R} \ne R_{\mathrm{true}}]$ of top-$k$ ranking distortion. -/
theorem topKDistortion_eq_indicator {U : Type*} [DecidableEq U] {k : ℕ}
    (R_true R_hat : KSubset U k) :
    topKDistortion R_true R_hat = if R_hat ≠ R_true then 1 else 0 := by
  rw [topKDistortion_def, InformationTheory.hammingDistortion_def]
  by_cases h : R_true = R_hat
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Top-$k$ ranking distortion is always nonnegative. -/
theorem topKDistortion_nonneg {U : Type*} [DecidableEq U] {k : ℕ}
    (R_true R_hat : KSubset U k) :
    0 ≤ topKDistortion R_true R_hat :=
  InformationTheory.hammingDistortion_nonneg (KSubset U k) R_true R_hat

/-- Top-$k$ ranking distortion never exceeds `1`. -/
theorem topKDistortion_le_one {U : Type*} [DecidableEq U] {k : ℕ}
    (R_true R_hat : KSubset U k) :
    topKDistortion R_true R_hat ≤ 1 :=
  InformationTheory.hammingDistortion_le_one (KSubset U k) R_true R_hat

/-- For any source `p : PMF (KSubset U k)` and reconstruction channel `W`, the expected top-$k$
distortion `InformationTheory.expectedDistortion p W topKDistortion` equals the total misranking
probability $\sum_{R_{\mathrm{true}}, \hat{R}} \mathbf{1}[\hat{R} \ne R_{\mathrm{true}}]
p(R_{\mathrm{true}}) W(\hat{R} \mid R_{\mathrm{true}})$. -/
theorem expectedDistortion_topKDistortion {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}
    (p : PMF (KSubset U k))
    (W : InformationTheory.DiscreteChannel (KSubset U k) (KSubset U k)) :
    InformationTheory.expectedDistortion p W topKDistortion =
      ∑ R_true : KSubset U k, ∑ R_hat : KSubset U k,
        if R_hat ≠ R_true then (p R_true).toReal * (W R_true R_hat).toReal else 0 := by
  rw [InformationTheory.expectedDistortion_def]
  refine Finset.sum_congr rfl fun R_true _ ↦ Finset.sum_congr rfl fun R_hat _ ↦ ?_
  rw [topKDistortion_eq_indicator]
  split_ifs <;> ring

end RankingDistortion

/-! ### Section 6.2: Binomial entropy scaling and uniform top-$k$ source entropy -/

section UniformTopKSource

/-- Uniform probability distribution over all $\binom{|U|}{k}$ top-$k$ neighborhoods in `U`. -/
def uniformTopKSource (U : Type*) [Fintype U] (k : ℕ) [Nonempty (KSubset U k)] :
    PMF (KSubset U k) :=
  PMF.uniformFintype (KSubset U k)

/-- Definitional unfolding of `uniformTopKSource`. -/
lemma uniformTopKSource_def (U : Type*) [Fintype U] (k : ℕ) [Nonempty (KSubset U k)] :
    uniformTopKSource U k = PMF.uniformFintype (KSubset U k) := by rfl

/-- Pointwise mass of `uniformTopKSource U k` at each $k$-subset is
`((Fintype.card U).choose k)⁻¹`. -/
@[simp, grind =]
theorem uniformTopKSource_apply (U : Type*) [Fintype U] (k : ℕ) [Nonempty (KSubset U k)]
    (R : KSubset U k) :
    uniformTopKSource U k R = (((Fintype.card U).choose k : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformTopKSource_def, PMF.uniformFintype_apply, card_kSubset]

/-- Natural-base Shannon entropy of `uniformTopKSource U k` equals $\log \binom{|U|}{k}$. -/
@[simp, grind =]
theorem pmfShannonEntropyReal_uniformTopKSource (U : Type*) [Fintype U] (k : ℕ)
    [Nonempty (KSubset U k)] :
    InformationTheory.pmfShannonEntropyReal (uniformTopKSource U k) =
      Real.log ((Fintype.card U).choose k) := by
  have hent :=
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (uniformTopKSource U k)).mpr rfl
  rwa [card_kSubset] at hent

private lemma pow_le_choose_mul_pow : ∀ {k N : ℕ}, k ≤ N → N ^ k ≤ N.choose k * k ^ k
  | 0, _, _ => by simp
  | k + 1, N, hkN => by
    rcases k with _ | k
    · simp
    · have ih := pow_le_choose_mul_pow (by omega : k + 1 ≤ N - 1)
      have hsub : N = N - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ N)).symm
      have hpow : N ^ (k + 1) * (k + 1) ^ (k + 1) ≤ (N - 1) ^ (k + 1) * (k + 2) ^ (k + 1) := by
        rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) (k + 1)
      have hstep : N ^ (k + 1) * (k + 1) ^ (k + 1) ≤
          (N - 1).choose (k + 1) * (k + 2) ^ (k + 1) * (k + 1) ^ (k + 1) :=
        hpow.trans ((Nat.mul_le_mul_right _ ih).trans_eq (by ring))
      have hstep2 := Nat.le_of_mul_le_mul_right hstep (Nat.pow_pos (by omega))
      have habs : N * (N - 1).choose (k + 1) = N.choose (k + 2) * (k + 2) := by
        have h := Nat.add_one_mul_choose_eq (N - 1) (k + 1)
        rwa [Nat.sub_add_cancel (by omega)] at h
      have hstep3 : N ^ (k + 2) * (k + 2) ≤ N.choose (k + 2) * (k + 2) ^ (k + 2) * (k + 2) :=
        calc N ^ (k + 2) * (k + 2)
            = N * N ^ (k + 1) * (k + 2) := by rw [pow_succ']
          _ ≤ N * ((N - 1).choose (k + 1) * (k + 2) ^ (k + 1)) * (k + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left N hstep2)
          _ = N.choose (k + 2) * (k + 2) ^ (k + 2) * (k + 2) := by
              rw [← mul_assoc N, habs, pow_succ']; ring
      exact Nat.le_of_mul_le_mul_right hstep3 (by omega)

private lemma self_le_choose : ∀ {N k : ℕ}, 1 ≤ k → k < N → N ≤ N.choose k
  | 0, _, _, hkN => by omega
  | n + 1, k, hk, hkN => by
    rcases k with _ | j
    · omega
    · rcases j with _ | j'
      · simp
      · rcases eq_or_lt_of_le (by omega : j' + 2 ≤ n) with heq | hlt
        · subst heq
          change (j' + 2) + 1 ≤ ((j' + 2) + 1).choose (j' + 2)
          rw [Nat.choose_succ_self_right]
        · have ih1 := self_le_choose (by omega : 1 ≤ j' + 1) (by omega : j' + 1 < n)
          have ih2 := self_le_choose (by omega : 1 ≤ j' + 2) hlt
          change n + 1 ≤ (n + 1).choose (j' + 1).succ
          rw [Nat.choose_succ_succ]
          change n + 1 ≤ n.choose (j' + 1) + n.choose (j' + 2)
          omega

/-- Lower binomial log-entropy bound $k \log(N / k) \le \log \binom{N}{k}$ for $1 \le k \le N$. -/
theorem mul_log_div_le_log_choose {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (k : ℝ) * Real.log ((N : ℝ) / k) ≤ Real.log (N.choose k) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hk hkN)
  have hpow_nat : (N : ℝ) ^ k ≤ (N.choose k : ℝ) * (k : ℝ) ^ k := by
    exact_mod_cast pow_le_choose_mul_pow hkN
  have hdiv_pow : ((N : ℝ) / k) ^ k ≤ (N.choose k : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)]; exact hpow_nat
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (div_pos hN_pos hk_pos) k) hdiv_pow

/-- Upper binomial log-entropy bound $\log \binom{N}{k} \le k \log N$ for $1 \le N$. -/
theorem log_choose_le_mul_log {N k : ℕ} (hN : 1 ≤ N) :
    Real.log (N.choose k) ≤ (k : ℝ) * Real.log N := by
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hkN : k ≤ N
  · have hpos : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkN
    have hle : (N.choose k : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow N k
    rw [← Real.log_pow]
    exact Real.log_le_log hpos hle
  · push Not at hkN
    rw [Nat.choose_eq_zero_of_lt hkN, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hN_ge1)

end UniformTopKSource

/-! ### Theorem 6.2, Corollary 6.3, and Section 6 Errata Counterexamples -/

section RankingRateDistortion

/-- Per-concept rate-distortion function (in nats per concept) for top-$k$ ranking preservation
across `numConcepts` concepts ($|V|$) at expected distortion threshold `ε`:
$R(\varepsilon) = \frac{1}{|V|} R(p_{\mathrm{unif}}, d_k, \varepsilon)$. -/
def rankingRateDistortion (U : Type*) [Fintype U] [DecidableEq U] (k : ℕ)
    [Nonempty (KSubset U k)] (numConcepts : ℕ) (ε : ℝ) : ℝ :=
  InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion ε / numConcepts

/-- Definitional unfolding of `rankingRateDistortion`. -/
lemma rankingRateDistortion_def (U : Type*) [Fintype U] [DecidableEq U] (k : ℕ)
    [Nonempty (KSubset U k)] (numConcepts : ℕ) (ε : ℝ) :
    rankingRateDistortion U k numConcepts ε =
      InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion ε / numConcepts := by
  rfl

/-- **Exact Rate-Distortion for Top-$k$ Rankings**: for `2 ≤ (Fintype.card U).choose k` and
`0 ≤ ε ≤ 1 - ((Fintype.card U).choose k : ℝ)⁻¹`,
$R(\varepsilon) = \frac{1}{|V|}(\log \binom{|U|}{k} - H(\varepsilon) -
\varepsilon \log(\binom{|U|}{k} - 1))$. -/
theorem rankingRateDistortion_eq_of_le (U : Type*) [Fintype U] [DecidableEq U] (k : ℕ)
    [Nonempty (KSubset U k)] (numConcepts : ℕ)
    (hcard : 2 ≤ (Fintype.card U).choose k) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - ((Fintype.card U).choose k : ℝ)⁻¹) :
    rankingRateDistortion U k numConcepts ε =
      (Real.log ((Fintype.card U).choose k) - Real.binEntropy ε -
        ε * Real.log (((Fintype.card U).choose k : ℝ) - 1)) / numConcepts := by
  have hcard' : 2 ≤ Fintype.card (KSubset U k) := by rwa [card_kSubset]
  have hε1' : ε ≤ 1 - (Fintype.card (KSubset U k) : ℝ)⁻¹ := by rwa [card_kSubset]
  rw [rankingRateDistortion_def, uniformTopKSource_def,
    show (topKDistortion : KSubset U k → KSubset U k → ℝ) =
      InformationTheory.hammingDistortion (KSubset U k) from rfl,
    rateDistortion_uniformFintype_hamming_eq_of_le hcard' hε0 hε1', card_kSubset]

/-- **Fano lower bound for top-$k$ ranking rate-distortion**: for
`2 ≤ (Fintype.card U).choose k` and `0 ≤ ε ≤ 1 - ((Fintype.card U).choose k : ℝ)⁻¹`,
$\frac{1}{|V|}((1 - \varepsilon) \log \binom{|U|}{k} - H(\varepsilon)) \le R(\varepsilon)$. -/
theorem rankingRateDistortion_ge_one_sub_mul_log (U : Type*) [Fintype U] [DecidableEq U] (k : ℕ)
    [Nonempty (KSubset U k)] (numConcepts : ℕ)
    (hcard : 2 ≤ (Fintype.card U).choose k) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - ((Fintype.card U).choose k : ℝ)⁻¹) :
    ((1 - ε) * Real.log ((Fintype.card U).choose k) - Real.binEntropy ε) / numConcepts ≤
      rankingRateDistortion U k numConcepts ε := by
  rw [rankingRateDistortion_eq_of_le U k numConcepts hcard hε0 hε1]
  have hM : (2 : ℝ) ≤ (Fintype.card U).choose k := by exact_mod_cast hcard
  have hlog : Real.log (((Fintype.card U).choose k : ℝ) - 1) ≤
      Real.log ((Fintype.card U).choose k) := Real.log_le_log (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlog hε0
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg numConcepts)

/-- **Zero-rate regime for top-$k$ ranking rate-distortion**: whenever
`1 - ((Fintype.card U).choose k : ℝ)⁻¹ ≤ ε`, `rankingRateDistortion U k numConcepts ε = 0`. -/
theorem rankingRateDistortion_eq_zero_of_ge (U : Type*) [Fintype U] [DecidableEq U] (k : ℕ)
    [Nonempty (KSubset U k)] (numConcepts : ℕ) {ε : ℝ}
    (hε : 1 - ((Fintype.card U).choose k : ℝ)⁻¹ ≤ ε) :
    rankingRateDistortion U k numConcepts ε = 0 := by
  have hε' : 1 - (Fintype.card (KSubset U k) : ℝ)⁻¹ ≤ ε := by rwa [card_kSubset]
  rw [rankingRateDistortion_def, uniformTopKSource_def,
    show (topKDistortion : KSubset U k → KSubset U k → ℝ) =
      InformationTheory.hammingDistortion (KSubset U k) from rfl,
    rateDistortion_uniformFintype_hamming_eq_zero_of_ge hε', zero_div]

/-- At zero distortion `ε = 0`, the per-concept ranking rate-distortion equals
$\frac{1}{|V|} \log \binom{|U|}{k}$. -/
@[simp]
theorem rankingRateDistortion_zero (U : Type*) [Fintype U] [DecidableEq U] (k : ℕ)
    [Nonempty (KSubset U k)] (numConcepts : ℕ) :
    rankingRateDistortion U k numConcepts 0 =
      Real.log ((Fintype.card U).choose k) / numConcepts := by
  rcases lt_or_ge ((Fintype.card U).choose k) 2 with hlt | hge
  · have hpos : 0 < (Fintype.card U).choose k := by
      rw [← card_kSubset (U := U) k]; exact Fintype.card_pos
    have h1 : (Fintype.card U).choose k = 1 := by omega
    have hε : 1 - ((Fintype.card U).choose k : ℝ)⁻¹ ≤ 0 := by rw [h1]; norm_num
    rw [rankingRateDistortion_eq_zero_of_ge U k numConcepts hε, h1, Nat.cast_one, Real.log_one,
      zero_div]
  · have hM : (2 : ℝ) ≤ (Fintype.card U).choose k := by exact_mod_cast hge
    have hε1 : (0 : ℝ) ≤ 1 - ((Fintype.card U).choose k : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
    rw [rankingRateDistortion_eq_of_le U k numConcepts hge le_rfl hε1]; simp

/-- Lower scaling bound at zero distortion: for `1 ≤ k ≤ Fintype.card U`,
$\frac{k \log(|U| / k)}{|V|} \le R(0)$. -/
theorem mul_log_div_le_rankingRateDistortion_zero (U : Type*) [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 1 ≤ k) (hkU : k ≤ Fintype.card U) [Nonempty (KSubset U k)]
    (numConcepts : ℕ) :
    (k : ℝ) * Real.log ((Fintype.card U : ℝ) / k) / numConcepts ≤
      rankingRateDistortion U k numConcepts 0 := by
  rw [rankingRateDistortion_zero]
  exact div_le_div_of_nonneg_right (mul_log_div_le_log_choose hk hkU) (Nat.cast_nonneg numConcepts)

/-- In the binary neighborhood case `(Fintype.card U).choose k = 2` and `0 ≤ ε ≤ 1 / 2`, the
term `ε * Real.log (2 - 1)` vanishes and
$R(\varepsilon) = \frac{1}{|V|}(\log \binom{|U|}{k} - H(\varepsilon))$. -/
theorem rankingRateDistortion_of_choose_eq_two (U : Type*) [Fintype U] [DecidableEq U] (k : ℕ)
    [Nonempty (KSubset U k)] (numConcepts : ℕ)
    (hcard : (Fintype.card U).choose k = 2) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    rankingRateDistortion U k numConcepts ε =
      (Real.log ((Fintype.card U).choose k) - Real.binEntropy ε) / numConcepts := by
  have hε1' : ε ≤ 1 - ((Fintype.card U).choose k : ℝ)⁻¹ := by rw [hcard]; norm_num; exact hε1
  rw [rankingRateDistortion_eq_of_le U k numConcepts (by omega) hε0 hε1', hcard]; norm_num

/-- **Counterexample to unadjusted binary-entropy ranking rate-distortion formula**: on
`U = Fin 3`, `k = 1`, `numConcepts = 1` (where $\binom{3}{1} = 3$), at both $\varepsilon = 1$ and
$\varepsilon = 2/3$, the true rate-distortion function `rankingRateDistortion (Fin 3) 1 1 ε` is
`0`, whereas $(\log \binom{3}{1} - H(\varepsilon)) / 1$ is strictly positive. -/
theorem erratum_thm6_2_eq429_counterexample :
    let _ : Nonempty (KSubset (Fin 3) 1) := nonempty_kSubset_of_le (by decide)
    (rankingRateDistortion (Fin 3) 1 1 1 = 0 ∧
      0 < (Real.log ((Fintype.card (Fin 3)).choose 1) - Real.binEntropy 1) / (1 : ℕ) ∧
      rankingRateDistortion (Fin 3) 1 1 1 ≠
        (Real.log ((Fintype.card (Fin 3)).choose 1) - Real.binEntropy 1) / (1 : ℕ)) ∧
    (rankingRateDistortion (Fin 3) 1 1 (2 / 3) = 0 ∧
      0 < (Real.log ((Fintype.card (Fin 3)).choose 1) - Real.binEntropy (2 / 3)) / (1 : ℕ) ∧
      rankingRateDistortion (Fin 3) 1 1 (2 / 3) ≠
        (Real.log ((Fintype.card (Fin 3)).choose 1) - Real.binEntropy (2 / 3)) / (1 : ℕ)) := by
  intro _
  have hchoose : (Fintype.card (Fin 3)).choose 1 = 3 := by decide
  have hr1 : rankingRateDistortion (Fin 3) 1 1 1 = 0 :=
    rankingRateDistortion_eq_zero_of_ge (Fin 3) 1 1 (by rw [hchoose]; norm_num)
  have hr23 : rankingRateDistortion (Fin 3) 1 1 (2 / 3) = 0 :=
    rankingRateDistortion_eq_zero_of_ge (Fin 3) 1 1 (by rw [hchoose]; norm_num)
  have hpos1 :
      0 < (Real.log ((Fintype.card (Fin 3)).choose 1) - Real.binEntropy 1) / (1 : ℕ) := by
    rw [hchoose, Real.binEntropy_one, Nat.cast_one, sub_zero, div_one]
    exact Real.log_pos (by norm_num)
  have hpos23 :
      0 < (Real.log ((Fintype.card (Fin 3)).choose 1) - Real.binEntropy (2 / 3)) / (1 : ℕ) := by
    rw [hchoose, Nat.cast_one, div_one, sub_pos]
    exact Real.binEntropy_le_log_two.trans_lt (Real.log_lt_log (by norm_num) (by norm_num))
  exact ⟨⟨hr1, hpos1, by linarith⟩, ⟨hr23, hpos23, by linarith⟩⟩

/-- **Counterexample to $(1 - H(\varepsilon)) \log \binom{N}{k}$ lower bound**: on `U = Fin 4`,
`k = 2`, `numConcepts = 1` (where $\binom{4}{2} = 6$) and $\varepsilon = 5/6$, the true
rate-distortion value is `0`, whereas $(1 - H(5/6)) \log \binom{4}{2}$ is strictly positive. -/
theorem erratum_thm6_2_eq449_counterexample :
    let _ : Nonempty (KSubset (Fin 4) 2) := nonempty_kSubset_of_le (by decide)
    rankingRateDistortion (Fin 4) 2 1 (5 / 6) = 0 ∧
      0 < (1 - Real.binEntropy (5 / 6)) * Real.log ((Fintype.card (Fin 4)).choose 2) ∧
      ¬ ((1 - Real.binEntropy (5 / 6)) * Real.log ((Fintype.card (Fin 4)).choose 2) ≤
        rankingRateDistortion (Fin 4) 2 1 (5 / 6)) := by
  intro _
  have hchoose : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  have hr : rankingRateDistortion (Fin 4) 2 1 (5 / 6) = 0 :=
    rankingRateDistortion_eq_zero_of_ge (Fin 4) 2 1 (by rw [hchoose]; norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by
    have hexp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    exact (Real.log_lt_log (by norm_num) hexp).trans_eq (Real.log_exp 1)
  have hpos :
      0 < (1 - Real.binEntropy (5 / 6)) * Real.log ((Fintype.card (Fin 4)).choose 2) := by
    rw [hchoose]
    exact mul_pos (sub_pos.mpr (Real.binEntropy_le_log_two.trans_lt hlog2_lt_one))
      (Real.log_pos (by norm_num))
  exact ⟨hr, hpos, by linarith⟩

/-- For all `0 ≤ ε` and `1 ≤ Fintype.card U`, the per-concept ranking rate-distortion is at most
$\frac{k \log |U|}{|V|}$. -/
theorem rankingRateDistortion_le_mul_log_div (U : Type*) [Fintype U] [DecidableEq U] (k : ℕ)
    [Nonempty (KSubset U k)] (numConcepts : ℕ) (hU : 1 ≤ Fintype.card U) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    rankingRateDistortion U k numConcepts ε ≤
      (k : ℝ) * Real.log (Fintype.card U) / numConcepts := by
  let W₀ : InformationTheory.DiscreteChannel (KSubset U k) (KSubset U k) := fun R ↦ PMF.pure R
  have hW₀ : W₀ ∈ InformationTheory.rdFeasibleChannels (uniformTopKSource U k)
      topKDistortion 0 := by
    rw [InformationTheory.mem_rdFeasibleChannels_iff,
      InformationTheory.expectedDistortion_idChannel]
    simp [topKDistortion_self]
  have hrd_le : InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion ε ≤
      (k : ℝ) * Real.log (Fintype.card U) :=
    calc InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion ε
        ≤ InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion 0 :=
          InformationTheory.rateDistortion_le_rateDistortion_zero hW₀ hε0
      _ ≤ InformationTheory.channelMutualInfoNat (uniformTopKSource U k) W₀ :=
          InformationTheory.rateDistortion_zero_le hW₀
      _ = Real.log ((Fintype.card U).choose k) := by
          rw [InformationTheory.channelMutualInfoNat_idChannel,
            pmfShannonEntropyReal_uniformTopKSource]
      _ ≤ (k : ℝ) * Real.log (Fintype.card U) := log_choose_le_mul_log hU
  rw [rankingRateDistortion_def]
  exact div_le_div_of_nonneg_right hrd_le (Nat.cast_nonneg numConcepts)

/-- **Zero-distortion total ranking rate lower bound (Corollary 6.3)**: for
`1 ≤ k < Fintype.card U`, $\log |U| \le R(p_{\mathrm{unif}}, d_k, 0)$ via
$|U| \le \binom{|U|}{k}$. -/
theorem log_card_le_rateDistortion_zero_of_lt (U : Type*) [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 1 ≤ k) (hkU : k < Fintype.card U) [Nonempty (KSubset U k)] :
    Real.log (Fintype.card U) ≤
      InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion 0 := by
  have hU_pos : (0 : ℝ) < Fintype.card U := by exact_mod_cast (by omega : 0 < Fintype.card U)
  have hle : (Fintype.card U : ℝ) ≤ ((Fintype.card U).choose k : ℝ) := by
    exact_mod_cast self_le_choose hk hkU
  have hr0 : InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion 0 =
      Real.log ((Fintype.card U).choose k) := by
    have h := rankingRateDistortion_zero U k 1
    rw [rankingRateDistortion_def, Nat.cast_one, div_one, div_one] at h
    exact h
  rw [hr0]
  exact Real.log_le_log hU_pos hle

/-- **REWA inverse-capacity vs. total ranking rate-distortion comparison (Corollary 6.3)**: for
$0 < p_0 < 1$, witness-set cardinality $L \in \mathbb{N}$ with $0 < \Delta \le L$, and
$1 \le k < |U|$, with $\rho = \Delta / L$,
$$\frac{\log |U|}{C(\rho)} \le \frac{R(p_{\mathrm{unif}}, d_k, 0)}{C(\rho)} \le
  \frac{1}{2(1 - p_0)^2} \frac{L^2}{\Delta^2} R(p_{\mathrm{unif}}, d_k, 0).$$ -/
theorem rewa_inverse_capacity_le_total_rateDistortion_zero (U : Type*) [Fintype U] [DecidableEq U]
    {k : ℕ} [Nonempty (KSubset U k)] {p₀ : unitInterval} {L : ℕ} {Δ : ℝ}
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ))
    (hk : 1 ≤ k) (hkU : k < Fintype.card U) :
    let ρ : unitInterval :=
      ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
        (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩
    Real.log (Fintype.card U) / effectiveHashCapacity p₀ ρ ≤
        InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion 0 /
          effectiveHashCapacity p₀ ρ ∧
      Real.log (Fintype.card U) / effectiveHashCapacity p₀ ρ ≤
        (1 / (2 * (1 - (p₀ : ℝ)) ^ 2)) * ((L : ℝ) ^ 2 / Δ ^ 2) *
          InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion 0 := by
  intro ρ
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hlog_le := log_card_le_rateDistortion_zero_of_lt U hk hkU
  have hfirst := div_le_div_of_nonneg_right hlog_le (effectiveHashCapacity_nonneg p₀ ρ)
  have h1p₀ : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr hp₀1
  have hquad := two_mul_one_sub_sq_mul_div_sq_le_effectiveHashCapacity hp₀0 hp₀1 hL hΔ.le hΔL
  have hquad_pos : 0 < 2 * (1 - (p₀ : ℝ)) ^ 2 * (Δ / (L : ℝ)) ^ 2 :=
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos h1p₀)) (sq_pos_of_pos (div_pos hΔ hL_pos))
  have hinv_le :
      (effectiveHashCapacity p₀ ρ)⁻¹ ≤
        (1 / (2 * (1 - (p₀ : ℝ)) ^ 2)) * ((L : ℝ) ^ 2 / Δ ^ 2) := by
    have hle := inv_anti₀ hquad_pos hquad
    rwa [show (2 * (1 - (p₀ : ℝ)) ^ 2 * (Δ / (L : ℝ)) ^ 2)⁻¹ =
      (1 / (2 * (1 - (p₀ : ℝ)) ^ 2)) * ((L : ℝ) ^ 2 / Δ ^ 2) by
      field_simp [h1p₀.ne', hL_pos.ne', hΔ.ne']] at hle
  have hU_ge1 : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast (by omega : 1 ≤ Fintype.card U)
  have hr0_nn : 0 ≤ InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion 0 :=
    (Real.log_nonneg hU_ge1).trans hlog_le
  refine ⟨hfirst, hfirst.trans ?_⟩
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hinv_le hr0_nn).trans_eq (by ring)

/-- **Rate-distortion upper bound via REWA hash-capacity budget (Corollary 6.3)**: for
$0 < p_0 < 1$, witness-set cardinality $L \in \mathbb{N}$ with $0 < \Delta \le L$, $1 \le |U|$,
and $0 \le \varepsilon$, using the $\chi^2$ capacity upper bound
$C(\Delta / L) \le \frac{1 - p_0}{p_0} (\Delta / L)^2$,
$$R(p_{\mathrm{unif}}, d_k, \varepsilon) \le
  k \left(\frac{1 - p_0}{p_0} \frac{\Delta^2}{L^2}\right) \frac{\log |U|}{C(\Delta / L)}.$$ -/
theorem rateDistortion_le_mul_effectiveHashCapacity_budget (U : Type*) [Fintype U] [DecidableEq U]
    (k : ℕ) [Nonempty (KSubset U k)] {p₀ : unitInterval} {L : ℕ} {Δ ε : ℝ}
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ))
    (hU : 1 ≤ Fintype.card U) (hε0 : 0 ≤ ε) :
    let ρ : unitInterval :=
      ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
        (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩
    InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion ε ≤
      (k : ℝ) * (((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (Δ / (L : ℝ)) ^ 2) *
        (Real.log (Fintype.card U) / effectiveHashCapacity p₀ ρ) := by
  intro ρ
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hrd1 := rankingRateDistortion_le_mul_log_div U k 1 hU hε0
  rw [rankingRateDistortion_def, Nat.cast_one, div_one, div_one] at hrd1
  have hcap_pos := effectiveHashCapacity_pos (ρ := ρ) hp₀0 hp₀1 (div_pos hΔ hL_pos)
  have hone_le := (one_le_div hcap_pos).mpr
    (effectiveHashCapacity_le_one_sub_div_mul_div_sq hp₀0 hp₀1 hL hΔ.le hΔL)
  have hU_ge1 : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast hU
  have hklog_nn : 0 ≤ (k : ℝ) * Real.log (Fintype.card U) :=
    mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hU_ge1)
  calc InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion ε
      ≤ (k : ℝ) * Real.log (Fintype.card U) * 1 := by linarith
    _ ≤ (k : ℝ) * Real.log (Fintype.card U) *
          ((((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (Δ / (L : ℝ)) ^ 2) / effectiveHashCapacity p₀ ρ) :=
        mul_le_mul_of_nonneg_left hone_le hklog_nn
    _ = (k : ℝ) * (((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (Δ / (L : ℝ)) ^ 2) *
          (Real.log (Fintype.card U) / effectiveHashCapacity p₀ ρ) := by ring

/-- **Per-concept $|V|$-scaled REWA inverse-capacity comparison (Corollary 6.3)**: for
$0 < p_0 < 1$, witness-set cardinality $L \in \mathbb{N}$ with $0 < \Delta \le L$,
$1 \le k < |U|$, and $0 < |V|$,
$$\frac{\log |U|}{C(\Delta / L)} \le
  |V| \cdot \frac{1}{2(1 - p_0)^2} \frac{L^2}{\Delta^2} R(0).$$ -/
theorem rewa_inverse_capacity_le_mul_rankingRateDistortion_zero (U : Type*) [Fintype U]
    [DecidableEq U] {k : ℕ} [Nonempty (KSubset U k)] {numConcepts : ℕ}
    {p₀ : unitInterval} {L : ℕ} {Δ : ℝ} (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1)
    (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ)) (hk : 1 ≤ k) (hkU : k < Fintype.card U)
    (hV : 0 < numConcepts) :
    let ρ : unitInterval :=
      ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
        (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩
    Real.log (Fintype.card U) / effectiveHashCapacity p₀ ρ ≤
      (numConcepts : ℝ) * (1 / (2 * (1 - (p₀ : ℝ)) ^ 2)) * ((L : ℝ) ^ 2 / Δ ^ 2) *
        rankingRateDistortion U k numConcepts 0 := by
  intro ρ
  have htot :=
    (rewa_inverse_capacity_le_total_rateDistortion_zero U hp₀0 hp₀1 hL hΔ hΔL hk hkU).2
  have hV_ne : (numConcepts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  rw [rankingRateDistortion_def]
  exact htot.trans_eq (by field_simp [hV_ne])

end RankingRateDistortion

/-! ### Section 7: The Shannon–REWA Dictionary (`\ref{tab:dictionary}`) -/

section ShannonRewaDictionary

/-- **The Shannon–REWA Dictionary (Table 1)**: unites the main correspondences between REWA
witness systems and Shannon information theory across `WitnessSpace`, `OverlapIsomorphism`,
`HashChannelCapacity`, and `RateDistortionRanking` (witness entropy, canonical
`Finset.jaccardSimilarity` bridge and Jaccard overlap-information isomorphism, similarity and
information gap preservation, hash-channel output law, Z-channel mutual-information conservation
identity, quadratic capacity sandwich, exact ranking rate-distortion, and inverse-capacity
comparisons). -/
theorem shannonRewaDictionary (V Ω U : Type*)
    [Fintype Ω] [DecidableEq Ω] [Fintype U] [DecidableEq U]
    (W : V → Finset Ω) {L : ℕ} (hL : 0 < L) (hcard : ∀ v : V, (W v).card = L)
    {q : V} {Nk : Finset V} {Δ : ℝ} (hgap : HasOverlapGap W q Nk Δ)
    {u w : V} (hu : u ∈ Nk) (hw : w ∉ Nk)
    {m : ℕ} {B : PMF (V → Fin m → Bool)} {α β : ℝ} (hB : IsREWAEncoding W B α β)
    {p₀ : unitInterval} (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hΔL : Δ ≤ (L : ℝ))
    {k : ℕ} [Nonempty (KSubset U k)] (hk : 1 ≤ k) (hkU : k < Fintype.card U)
    (numConcepts : ℕ) (hV : 0 < numConcepts) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - ((Fintype.card U).choose k : ℝ)⁻¹) :
    let ρ : unitInterval :=
      ⟨Δ / (L : ℝ), div_nonneg hgap.pos.le (Nat.cast_nonneg L),
        (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩
    (∀ v : V,
      witnessEntropy (booleanWitnessPMF (W v) (Finset.card_pos.mp ((hcard v).symm ▸ hL))) =
        Real.log L) ∧
      (jaccardOverlap W q u = Finset.jaccardSimilarity (W q) (W u) ∧
        normalizedOverlapInfo W q u = overlapInfoIsoFun (jaccardOverlap W q u) ∧
        normalizedOverlapInfo W q u =
          overlapInfoIsoFun (Finset.jaccardSimilarity (W q) (W u))) ∧
      α * Δ ≤ expectedBinarySimilarity B q u - expectedBinarySimilarity B q w ∧
      (0 < Δ / (2 * (L : ℝ) - witnessOverlapReal W q w) ∧
        Δ / (2 * (L : ℝ) - witnessOverlapReal W q w) ≤
          normalizedOverlapInfo W q u - normalizedOverlapInfo W q w) ∧
      InformationTheory.channelOutputPMF (bernoulliBoolPMF ρ) (hashChannel p₀) =
        bernoulliBoolPMF (neighborCollisionParam p₀ ρ) ∧
      InformationTheory.channelMutualInfoNat (bernoulliBoolPMF ρ) (hashChannel p₀) +
          effectiveHashCapacity p₀ ρ =
        (Δ / (L : ℝ)) * Real.log (1 / (p₀ : ℝ)) ∧
      (2 * (1 - (p₀ : ℝ)) ^ 2 * (Δ / (L : ℝ)) ^ 2 ≤ effectiveHashCapacity p₀ ρ ∧
        effectiveHashCapacity p₀ ρ ≤ ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (Δ / (L : ℝ)) ^ 2) ∧
      rankingRateDistortion U k numConcepts ε =
        (Real.log ((Fintype.card U).choose k) - Real.binEntropy ε -
          ε * Real.log (((Fintype.card U).choose k : ℝ) - 1)) / numConcepts ∧
      Real.log (Fintype.card U) / effectiveHashCapacity p₀ ρ ≤
        (1 / (2 * (1 - (p₀ : ℝ)) ^ 2)) * ((L : ℝ) ^ 2 / Δ ^ 2) *
          InformationTheory.rateDistortion (uniformTopKSource U k) topKDistortion 0 ∧
      Real.log (Fintype.card U) / effectiveHashCapacity p₀ ρ ≤
        (numConcepts : ℝ) * (1 / (2 * (1 - (p₀ : ℝ)) ^ 2)) * ((L : ℝ) ^ 2 / Δ ^ 2) *
          rankingRateDistortion U k numConcepts 0 := by
  intro ρ
  have hq_ne : (W q).Nonempty := Finset.card_pos.mp ((hcard q).symm ▸ hL)
  have hu_ne : (W u).Nonempty := Finset.card_pos.mp ((hcard u).symm ▸ hL)
  have hgap_info :=
    hgap.normalizedOverlapInfo_gap_bounds hu hw (hcard q) (hcard u) (hcard w) hL
  have hchoose : 2 ≤ (Fintype.card U).choose k := (by omega : 2 ≤ Fintype.card U).trans
    (self_le_choose hk hkU)
  refine ⟨fun v ↦ by rw [witnessEntropy_booleanWitnessPMF, hcard v],
    ⟨jaccardOverlap_eq_jaccardSimilarity_of_nonempty W q u (hq_ne.mono Finset.subset_union_left),
      by rw [normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccard W q u hq_ne hu_ne,
        jaccardOverlap_def],
      normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccardSimilarity W q u hq_ne hu_ne⟩,
    hB.mul_gap_le_expectedBinarySimilarity_sub hgap hu hw,
    ⟨hgap_info.1, hgap_info.2.1.trans hgap_info.2.2.1⟩,
    channelOutputPMF_bernoulliBoolPMF_hashChannel p₀ ρ,
    channelMutualInfoNat_add_effectiveHashCapacity ρ hp₀0 hp₀1,
    ⟨two_mul_one_sub_sq_mul_div_sq_le_effectiveHashCapacity hp₀0 hp₀1 hL hgap.pos.le hΔL,
      effectiveHashCapacity_le_one_sub_div_mul_div_sq hp₀0 hp₀1 hL hgap.pos.le hΔL⟩,
    rankingRateDistortion_eq_of_le U k numConcepts hchoose hε0 hε1,
    (rewa_inverse_capacity_le_total_rateDistortion_zero U hp₀0 hp₀1 hL hgap.pos hΔL hk hkU).2,
    rewa_inverse_capacity_le_mul_rankingRateDistortion_zero U hp₀0 hp₀1 hL hgap.pos hΔL
      hk hkU hV⟩

/-- **Standing-hypothesis non-vacuity for `shannonRewaDictionary`**: all hypotheses of
`shannonRewaDictionary` are jointly satisfiable on a concrete non-degenerate finite witness space
(`V = Fin 3`, `Ω = Fin 6`, `U = Fin 4`, `L = 3`, `Δ = 1`, `p₀ = 1 / 4`, `k = 1`,
`numConcepts = 3`, `ε = 1 / 4`). -/
theorem exists_shannonRewaDictionary_witness :
    ∃ (W : Fin 3 → Finset (Fin 6)) (L : ℕ) (q : Fin 3) (Nk : Finset (Fin 3)) (Δ : ℝ)
      (u w : Fin 3) (B : PMF (Fin 3 → Fin 6 → Bool)) (α β : ℝ) (p₀ : unitInterval)
      (k : ℕ) (_ : Nonempty (KSubset (Fin 4) k)) (numConcepts : ℕ) (ε : ℝ),
      Function.Injective W ∧ 0 < L ∧ (∀ v : Fin 3, (W v).card = L) ∧
      HasOverlapGap W q Nk Δ ∧ u ∈ Nk ∧ w ∉ Nk ∧
      IsREWAEncoding W B α β ∧
      0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ Δ ≤ (L : ℝ) ∧
      1 ≤ k ∧ k < Fintype.card (Fin 4) ∧
      0 < numConcepts ∧ 0 ≤ ε ∧ ε ≤ 1 - ((Fintype.card (Fin 4)).choose k : ℝ)⁻¹ := by
  let W : Fin 3 → Finset (Fin 6) := ![{0, 1, 2}, {1, 2, 3}, {2, 4, 5}]
  have hinj : Function.Injective W := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  have hov00 : witnessOverlapReal W 0 0 = 3 := by
    rw [witnessOverlapReal_def, show (W 0 ∩ W 0).card = 3 by decide, Nat.cast_ofNat]
  have hov01 : witnessOverlapReal W 0 1 = 2 := by
    rw [witnessOverlapReal_def, show (W 0 ∩ W 1).card = 2 by decide, Nat.cast_ofNat]
  have hov02 : witnessOverlapReal W 0 2 = 1 := by
    rw [witnessOverlapReal_def, show (W 0 ∩ W 2).card = 1 by decide, Nat.cast_one]
  have hgap : HasOverlapGap W 0 {0, 1} 1 := by
    rw [hasOverlapGap_iff]
    refine ⟨zero_lt_one, fun a ha b hb ↦ ?_⟩
    fin_cases b <;> dsimp at hb ⊢
    · exact absurd (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hb
    · exact absurd (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hb
    · fin_cases a <;> dsimp at ha ⊢
      · rw [hov00, hov02]; norm_num
      · rw [hov01, hov02]; norm_num
      · exact absurd ha (by decide)
  let p₀ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hne : Nonempty (KSubset (Fin 4) 1) := nonempty_kSubset_of_le (by decide)
  refine ⟨W, 3, 0, {0, 1}, 1, 1, 2, indicatorREWAEncoder W, 1, 0, p₀, 1, hne, 3, 1 / 4,
    hinj, by decide, by decide, hgap, by decide, by decide, isREWAEncoding_indicatorREWAEncoder W,
    by norm_num [p₀], by norm_num [p₀], by norm_num, by decide, by decide, by decide, by norm_num,
    ?_⟩
  rw [show (Fintype.card (Fin 4)).choose 1 = 4 by decide]; norm_num

end ShannonRewaDictionary

end Papers.arxiv_2512_00378

end
