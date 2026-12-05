module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Castello, Paolo Santonastaso, Martin
   Scotti, "The maximum number of nonzero weights of linear rank-metric codes",
   arXiv:2512.13162 (v1), https://arxiv.org/abs/2512.13162. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13162.BlockPower

/-!
# The Small-Length Regime ($n \le m$) for Linear Rank-Metric Codes

This module formalizes under standard Lean axioms the complete determination of the maximum
number of nonzero rank weights $L_{\mathrm{rk}}(n, m, k, q)$ in the small-length regime $n \le m$,
together with explicit optimal block-power code constructions, combinatorial super-increasing
weight bounds, full weight spectrum characterizations, minimum-distance bounds, and concrete
worked examples from Castello, Santonastaso, and Scotti, *The maximum number of nonzero weights of
linear rank-metric codes* (`arXiv:2512.13162v1`).

## Main declarations

* `Papers.arxiv_2512_13162.smallLengthParam`,
  `Papers.arxiv_2512_13162.smallLengthParam_eq_rat_floor`,
  `Papers.arxiv_2512_13162.smallLengthParam_eq_one_iff`:
  the threshold parameter $s = \max\{\lfloor n / 2^{k - 1} \rfloor, 1\}$ and its rational floor and
  regime characterizations.
* `Papers.arxiv_2512_13162.rankWeightSpectrum_blockPowerCode_pair`,
  `Papers.arxiv_2512_13162.ncard_rankWeightSpectrum_blockPowerCode_pair_le`,
  `Papers.arxiv_2512_13162.rankWeightSpectrum_blockPowerCode_four_three`:
  the rank-weight spectrum $\{b, a, a + 1, \dots, n\}$ for $k = 2$ block-power codes, its
  maximization at $\Psi(n, 2) = (\lceil n / 2 \rceil, \lfloor n / 2 \rfloor)$, and the $[7, 2, 3]$
  example with $\mathbf{n} = (4, 3)$.
* `Papers.arxiv_2512_13162.smallLengthShift`, `Papers.arxiv_2512_13162.smallLengthTuple`,
  `Papers.arxiv_2512_13162.smallLengthCode`,
  `Papers.arxiv_2512_13162.rankWeightSpectrum_smallLengthCode`,
  `Papers.arxiv_2512_13162.rankWeightSpectrum_blockPowerCode_smallLengthTuple`,
  `Papers.arxiv_2512_13162.sub_smallLengthParam_le_maxCodeWeightSpectrumSize`,
  `Papers.arxiv_2512_13162.sub_smallLengthParam_le_maxNumRankWeights`:
  the shift index $z$, block-length tuple $\mathbf{n}$, and optimal $[n, k]_{q^m/q}$ code
  $\mathcal{C}_{x, \mathbf{n}}$ with consecutive rank-weight spectrum $[s, n]$ of cardinality
  $n - s + 1$, together with the worked $(8, 3)$ and $(6, 4)$ examples and lower bounds on
  $L_{\mathrm{rk}}(n, m, k, q)$.
* `Papers.arxiv_2512_13162.exists_superIncreasing_of_ncard_ge`,
  `Papers.arxiv_2512_13162.linearIndependent_of_rankWeight_gt_sum`,
  `Papers.arxiv_2512_13162.ncard_rankWeightSpectrum_le_sub_smallLengthParam`,
  `Papers.arxiv_2512_13162.maxCodeWeightSpectrumSize_le_sub_smallLengthParam`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_le_sub_smallLengthParam`:
  existence of $k + 1$ super-increasing elements in subsets of $\{1, \dots, n\}$ of size at least
  $n - s + 2$, linear independence of codewords with super-increasing rank weights, and matching
  upper bounds on $L_{\mathrm{rk}}(n, m, k, q)$.
* `Papers.arxiv_2512_13162.maxCodeWeightSpectrumSize_eq_of_le_finrank`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_eq_of_le`,
  `Papers.arxiv_2512_13162.isLRkOptimal_smallLengthCode`,
  `Papers.arxiv_2512_13162.exists_isFWSRankCode_iff_lt_two_pow`,
  `Papers.arxiv_2512_13162.exists_isNondegenerate_isFWSRankCode_iff_lt_two_pow`,
  `Papers.arxiv_2512_13162.minRankDist_le_smallLengthParam_of_isLRkOptimal`:
  exact formula $L_{\mathrm{rk}}(n, m, k, q) = n - s + 1$ for $n \le m$,
  $L_{\mathrm{rk}}$-optimality of $\mathcal{C}_{x, \mathbf{n}}$, characterization $n < 2^k$ of full
  weight spectrum codes with the $(7, 3)$ and $(7, 4)$ examples, and the bound
  $d(\mathcal{C}) \le s$ for optimal codes.

## Source correspondence

* `main.tex`, Section 3 (`lines 492–571`): `smallLengthParam`,
  `rankWeightSpectrum_blockPowerCode_pair`,
  `ncard_rankWeightSpectrum_blockPowerCode_pair_le`, `rankWeightSpectrum_blockPowerCode_four_three`.
* `main.tex`, Section 3 (`lines 583–822`): `smallLengthShift`,
  `smallLengthTuple`, `smallLengthCode`, `rankWeightSpectrum_smallLengthCode`,
  `rankWeightSpectrum_blockPowerCode_smallLengthTuple`,
  `sub_smallLengthParam_le_maxCodeWeightSpectrumSize`, `sub_smallLengthParam_le_maxNumRankWeights`.
* `main.tex`, Section 3 (`lines 830–933`): `exists_superIncreasing_of_ncard_ge`,
  `linearIndependent_of_rankWeight_gt_sum`, `maxNumRankWeights_le_sub_smallLengthParam`,
  `maxNumRankWeights_eq_of_le`, `exists_isFWSRankCode_iff_lt_two_pow`,
  `minRankDist_le_smallLengthParam_of_isLRkOptimal`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2512_13162

/-! ### 1. The Small-Length Parameter $s = \max\{\lfloor n / 2^{k - 1} \rfloor, 1\}$ -/

/-- The parameter $s = \max\{\lfloor n / 2^{k - 1} \rfloor, 1\}$ governing the small-length regime
$n \le m$. -/
def smallLengthParam (n k : ℕ) : ℕ :=
  max (n / 2 ^ (k - 1)) 1

/-- Unfolding characterization of `smallLengthParam`. -/
theorem smallLengthParam_def (n k : ℕ) :
    smallLengthParam n k = max (n / 2 ^ (k - 1)) 1 := by rfl

/-- `smallLengthParam n k` is always at least `1`. -/
@[simp]
theorem one_le_smallLengthParam (n k : ℕ) : 1 ≤ smallLengthParam n k :=
  le_max_right _ _

/-- When `2 ^ (k - 1) ≤ n`, `smallLengthParam n k = n / 2 ^ (k - 1)`. -/
@[simp]
theorem smallLengthParam_of_two_pow_le {n k : ℕ} (hn : 2 ^ (k - 1) ≤ n) :
    smallLengthParam n k = n / 2 ^ (k - 1) := by
  rw [smallLengthParam_def, max_eq_left]
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hn)

/-- When `1 ≤ k` and `n < 2 ^ k`, `smallLengthParam n k = 1`. -/
@[simp]
theorem smallLengthParam_of_lt_two_pow {n k : ℕ} (hk : 1 ≤ k) (hn : n < 2 ^ k) :
    smallLengthParam n k = 1 := by
  rw [smallLengthParam_def, max_eq_right]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega))

/-- For `1 ≤ k`, `smallLengthParam n k = 1` if and only if `n < 2 ^ k`. -/
theorem smallLengthParam_eq_one_iff {n k : ℕ} (hk : 1 ≤ k) :
    smallLengthParam n k = 1 ↔ n < 2 ^ k := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [smallLengthParam_def, max_eq_right_iff, ← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  omega

/-- Whenever `1 ≤ n`, `smallLengthParam n k ≤ n`. -/
theorem smallLengthParam_le_self {n k : ℕ} (hn : 1 ≤ n) : smallLengthParam n k ≤ n :=
  max_le (Nat.div_le_self _ _) hn

/-- Exact agreement of `smallLengthParam n k` with $\max\{\lfloor n / 2^{k - 1} \rfloor, 1\}$ over
`ℚ`. -/
theorem smallLengthParam_eq_rat_floor (n k : ℕ) :
    smallLengthParam n k = max ⌊(n : ℚ) / (2 : ℚ) ^ (k - 1)⌋₊ 1 := by
  have hfl : ⌊(n : ℚ) / (2 : ℚ) ^ (k - 1)⌋₊ = n / 2 ^ (k - 1) := by
    simpa using (psiPartition_last_eq_floor (u := n) (v := k - 1 + 1) (by omega)).symm.trans
      (psiPartition_last (u := n) (v := k - 1 + 1) (by omega))
  rw [smallLengthParam_def, hfl]

/-! ### 2. Dimension $k = 2$ Block-Power Codes and Concrete Example $(n, k) = (7, 2)$ -/

private lemma map_mulLeft_pow_sup_powerSpan (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] (x : E) {a b j : ℕ} (hjb : j ≤ b) (hbja : b ≤ j + a) :
    Submodule.map (LinearMap.mulLeft F (x ^ j)) (powerSpan F x a) ⊔ powerSpan F x b =
      powerSpan F x (j + a) := by
  have hset : ((LinearMap.mulLeft F (x ^ j)) '' Set.range (powerVec x a)) ∪
      Set.range (powerVec x b) = Set.range (powerVec x (j + a)) := by
    ext y
    simp only [Set.mem_union, Set.mem_image, Set.mem_range, LinearMap.mulLeft_apply, powerVec_apply]
    refine ⟨?_, ?_⟩
    · rintro (⟨_, ⟨r, rfl⟩, rfl⟩ | ⟨r, rfl⟩)
      · exact ⟨⟨j + (r : ℕ), by omega⟩, by rw [← pow_add]⟩
      · exact ⟨⟨(r : ℕ), by omega⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      by_cases hlt : (t : ℕ) < b
      · exact Or.inr ⟨⟨(t : ℕ), hlt⟩, rfl⟩
      · exact Or.inl ⟨x ^ ((t : ℕ) - j), ⟨⟨(t : ℕ) - j, by omega⟩, rfl⟩,
          by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
  rw [powerSpan_def, powerSpan_def, powerSpan_def, entrySpan_def, entrySpan_def, entrySpan_def,
    LinearMap.map_span, ← Submodule.span_union, hset]

private lemma entrySpan_pair (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] (x : E)
    {a b n : ℕ} (hn : ∑ i : Fin 2, ![a, b] i = n) (c₀ c₁ : E) :
    entrySpan F (![c₀, c₁] ᵥ* blockPowerMatrix x ![a, b] hn) =
      Submodule.map (LinearMap.mulLeft F c₀) (powerSpan F x a) ⊔
        Submodule.map (LinearMap.mulLeft F c₁) (powerSpan F x b) := by
  rw [entrySpan_vecMul_blockPowerMatrix]
  refine le_antisymm (iSup_le fun i ↦ by fin_cases i <;> [exact le_sup_left; exact le_sup_right])
    (sup_le ?_ ?_)
  · simpa using le_iSup (fun i : Fin 2 ↦
      Submodule.map (LinearMap.mulLeft F (![c₀, c₁] i)) (powerSpan F x (![a, b] i))) 0
  · simpa using le_iSup (fun i : Fin 2 ↦
      Submodule.map (LinearMap.mulLeft F (![c₀, c₁] i)) (powerSpan F x (![a, b] i))) 1

/-- For a two-block power code $\mathcal{C}_{x, (a, b)}$ with $1 \le b \le a$, $a + b = n$, and
$n \le [E : F]$ generated by a primitive element $x$, the rank-weight spectrum is
$\{b\} \cup [a, n]$. -/
theorem rankWeightSpectrum_blockPowerCode_pair (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) {a b n : ℕ} (hb1 : 1 ≤ b) (hba : b ≤ a)
    (hn : ∑ i : Fin 2, ![a, b] i = n) (hnm : n ≤ Module.finrank F E) :
    rankWeightSpectrum F (blockPowerCode x ![a, b] hn) = insert b (Set.Icc a n) := by
  have hab : a + b = n := by simpa [Fin.sum_univ_two] using hn
  have hns_le : ∀ i : Fin 2, ![a, b] i ≤ Module.finrank F E := fun i ↦ by
    fin_cases i <;> simp <;> omega
  refine Set.Subset.antisymm ?_ ?_
  · intro w hw
    obtain ⟨c, hc, hne, rfl⟩ := (mem_rankWeightSpectrum_iff F).mp hw
    rw [blockPowerCode_def, Matrix.mem_generatedBy_iff] at hc
    obtain ⟨α, rfl⟩ := hc
    by_cases hα0 : α 0 = 0
    · have hα_eq : α = ![0, α 1] := by ext i; fin_cases i <;> simp [hα0]
      have hα1 : α 1 ≠ 0 := fun h0 ↦ hne (by
        rw [show α = 0 by ext i; fin_cases i <;> [exact hα0; exact h0], zero_vecMul])
      have hspan : entrySpan F (α ᵥ* blockPowerMatrix x ![a, b] hn) =
          Submodule.map (LinearMap.mulLeft F (α 1)) (powerSpan F x b) := by
        conv_lhs => rw [hα_eq]
        rw [entrySpan_pair, LinearMap.mulLeft_zero_eq_zero, Submodule.map_zero, bot_sup_eq]
      rw [rankWeight_def, hspan, finrank_map_mulLeft_of_ne_zero F hα1,
        finrank_powerSpan hx (by omega)]
      exact Set.mem_insert b _
    · exact Set.mem_insert_of_mem b
        ⟨le_rankWeight_vecMul_blockPowerMatrix_of_ne_zero F hx hns_le hn hα0,
          rankWeight_le_length F _⟩
  · intro w hw
    rw [mem_rankWeightSpectrum_iff]
    rcases Set.eq_or_mem_of_mem_insert hw with hwb | ⟨hwa, hwn⟩
    · subst hwb
      let c := (![0, 1] : Fin 2 → E) ᵥ* blockPowerMatrix x ![a, w] hn
      have hwt : rankWeight F c = w := by
        rw [rankWeight_def, entrySpan_pair, LinearMap.mulLeft_zero_eq_zero, Submodule.map_zero,
          bot_sup_eq, LinearMap.mulLeft_one, Submodule.map_id, finrank_powerSpan hx (by omega)]
      have hc_mem : c ∈ blockPowerCode x ![a, w] hn := by
        rw [blockPowerCode_def, Matrix.mem_generatedBy_iff]; exact ⟨![0, 1], rfl⟩
      exact ⟨c, hc_mem, by rw [← rankWeight_pos_iff F, hwt]; omega, hwt⟩
    · let j := w - a
      let c := (![x ^ j, 1] : Fin 2 → E) ᵥ* blockPowerMatrix x ![a, b] hn
      have hspan : entrySpan F c = powerSpan F x w := by
        rw [entrySpan_pair, LinearMap.mulLeft_one, Submodule.map_id,
          map_mulLeft_pow_sup_powerSpan F x (by omega) (by omega), show j + a = w by omega]
      have hwt : rankWeight F c = w := by
        rw [rankWeight_def, hspan, finrank_powerSpan hx (by omega)]
      have hc_mem : c ∈ blockPowerCode x ![a, b] hn := by
        rw [blockPowerCode_def, Matrix.mem_generatedBy_iff]; exact ⟨![x ^ j, 1], rfl⟩
      exact ⟨c, hc_mem, by rw [← rankWeight_pos_iff F, hwt]; omega, hwt⟩

private lemma ncard_Icc_eq (a b : ℕ) (h : a ≤ b) : (Set.Icc a b).ncard = b - a + 1 := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- For any two-block decomposition $a + b = n$ with $1 \le b \le a$ and $n \le [E : F]$, the
spectrum size of $\mathcal{C}_{x, (a, b)}$ is maximized at $\Psi(n, 2) = (\lceil n / 2 \rceil,
\lfloor n / 2 \rfloor)$, attaining $n - \lfloor n / 2 \rfloor + 1$. -/
theorem ncard_rankWeightSpectrum_blockPowerCode_pair_le (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) {a b n : ℕ} (hb1 : 1 ≤ b) (hba : b ≤ a)
    (hn : ∑ i : Fin 2, ![a, b] i = n) (hnm : n ≤ Module.finrank F E) :
    (rankWeightSpectrum F (blockPowerCode x ![a, b] hn)).ncard ≤
      (rankWeightSpectrum F
        (blockPowerCode x (psiPartition n 2) (sum_psiPartition n (by decide)))).ncard := by
  have hab : a + b = n := by simpa [Fin.sum_univ_two] using hn
  have hspec_psi : rankWeightSpectrum F
      (blockPowerCode x (psiPartition n 2) (sum_psiPartition n (by decide))) =
      Set.Icc (n / 2) n := by
    have h := rankWeightSpectrum_blockPowerCode_psiPartition F hx (u := n) (v := 2) (by decide)
      (by simp; omega) (fun i ↦ (psiPartition_le_self n 2 i).trans hnm)
      (sum_psiPartition n (by decide))
    simpa [min_eq_left hnm] using h
  rw [rankWeightSpectrum_blockPowerCode_pair F hx hb1 hba hn hnm, hspec_psi,
    ncard_Icc_eq (n / 2) n (Nat.div_le_self n 2)]
  by_cases hlt : b < a
  · have hb_not_mem : b ∉ Set.Icc a n := by simp [hlt]
    rw [Set.ncard_insert_of_notMem hb_not_mem (Set.finite_Icc a n), ncard_Icc_eq a n (by omega)]
    omega
  · have hba_eq : b = a := by omega
    subst hba_eq
    have hmem : b ∈ Set.Icc b n := ⟨le_rfl, by omega⟩
    rw [Set.insert_eq_of_mem hmem, ncard_Icc_eq b n (by omega)]
    omega

/-- Worked $[7, 2, 3]$ example with $\mathbf{n} = (4, 3) = \Psi(7, 2)$: the rank-weight spectrum is
$\{3, 4, 5, 6, 7\}$ of cardinality $5 = 7 - s + 1$. -/
theorem rankWeightSpectrum_blockPowerCode_four_three (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) (hm : 7 ≤ Module.finrank F E) :
    rankWeightSpectrum F (blockPowerCode x ![4, 3] (n := 7) (by decide)) = {3, 4, 5, 6, 7} ∧
      (rankWeightSpectrum F (blockPowerCode x ![4, 3] (n := 7) (by decide))).ncard =
        7 - smallLengthParam 7 2 + 1 := by
  have hspec := rankWeightSpectrum_blockPowerCode_pair F hx (a := 4) (b := 3) (n := 7)
    (by decide) (by decide) (by decide) hm
  have hset : insert 3 (Set.Icc 4 7) = ({3, 4, 5, 6, 7} : Set ℕ) := by
    ext w; simp only [Set.mem_insert_iff, Set.mem_Icc, Set.mem_singleton_iff]; omega
  refine ⟨hset ▸ hspec, ?_⟩
  rw [hspec, Set.ncard_insert_of_notMem (by simp) (Set.finite_Icc 4 7),
    ncard_Icc_eq 4 7 (by decide)]
  decide

/-! ### 3. General Small-Length Construction: Shift $z$, Tuple $\mathbf{n}$, and Code -/

/-- The minimal shift
$z = \min\{0 \le i \le k - 1 : \lfloor (n - i) / 2^{k - i - 1} \rfloor \ge 1\}$
used to partition length $n$ into $k$ blocks when $n \le m$. -/
def smallLengthShift (n k : ℕ) : ℕ :=
  sInf { i : ℕ | i ≤ k - 1 ∧ 1 ≤ (n - i) / 2 ^ (k - i - 1) }

/-- Unfolding characterization of `smallLengthShift`. -/
theorem smallLengthShift_def (n k : ℕ) :
    smallLengthShift n k = sInf { i : ℕ | i ≤ k - 1 ∧ 1 ≤ (n - i) / 2 ^ (k - i - 1) } := by rfl

/-- Equivalence between the integer quotient threshold `1 ≤ (n - i) / 2 ^ (k - i - 1)` and the
rational inequality `1 ≤ ((n : ℚ) - i) / 2 ^ (k - i - 1)`. -/
theorem one_le_sub_div_two_pow_iff_rat (n k i : ℕ) :
    1 ≤ (n - i) / 2 ^ (k - i - 1) ↔
      (1 : ℚ) ≤ ((n : ℚ) - (i : ℚ)) / (2 : ℚ) ^ (k - i - 1) := by
  have hpos_q : (0 : ℚ) < (2 : ℚ) ^ (k - i - 1) := by positivity
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), one_mul, le_div_iff₀ hpos_q, one_mul]
  by_cases hin : i ≤ n
  · rw [← Nat.cast_sub hin]
    exact_mod_cast Iff.rfl
  · constructor
    · intro h
      have h0 : n - i = 0 := by omega
      have hp := Nat.two_pow_pos (k - i - 1)
      omega
    · intro h
      have hneg : (n : ℚ) - (i : ℚ) < 0 := sub_neg.mpr (by exact_mod_cast not_le.mp hin)
      linarith

/-- Rational formulation of `smallLengthShift`. -/
theorem smallLengthShift_eq_sInf_rat (n k : ℕ) :
    smallLengthShift n k =
      sInf { i : ℕ | i ≤ k - 1 ∧ (1 : ℚ) ≤ ((n : ℚ) - (i : ℚ)) / (2 : ℚ) ^ (k - i - 1) } := by
  rw [smallLengthShift_def]
  congr 1; ext i; simp only [Set.mem_ofPred_eq, one_le_sub_div_two_pow_iff_rat]

private lemma smallLengthShift_set_nonempty {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ({ i : ℕ | i ≤ k - 1 ∧ 1 ≤ (n - i) / 2 ^ (k - i - 1) }).Nonempty := by
  refine ⟨k - 1, le_rfl, ?_⟩
  have h0 : k - (k - 1) - 1 = 0 := by omega
  rw [h0, pow_zero, Nat.div_one]; omega

private lemma smallLengthShift_mem {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    smallLengthShift n k ≤ k - 1 ∧
      1 ≤ (n - smallLengthShift n k) / 2 ^ (k - smallLengthShift n k - 1) :=
  Nat.sInf_mem (smallLengthShift_set_nonempty hk hkn)

/-- `smallLengthShift n k` never exceeds `k - 1`. -/
theorem smallLengthShift_le (n k : ℕ) : smallLengthShift n k ≤ k - 1 := by
  by_cases h : ({ i : ℕ | i ≤ k - 1 ∧ 1 ≤ (n - i) / 2 ^ (k - i - 1) }).Nonempty
  · exact (Nat.sInf_mem h).1
  · rw [smallLengthShift_def, Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]
    exact Nat.zero_le _

/-- Whenever `1 ≤ k ≤ n`, `1 ≤ (n - z) / 2 ^ (k - z - 1)` for `z = smallLengthShift n k`. -/
theorem one_le_div_of_smallLengthShift {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    1 ≤ (n - smallLengthShift n k) / 2 ^ (k - smallLengthShift n k - 1) :=
  (smallLengthShift_mem hk hkn).2

/-- For `1 ≤ k ≤ n`, `smallLengthShift n k = 0` if and only if `2 ^ (k - 1) ≤ n`. -/
theorem smallLengthShift_eq_zero_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    smallLengthShift n k = 0 ↔ 2 ^ (k - 1) ≤ n := by
  refine ⟨fun hz ↦ ?_, fun hn ↦ Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨Nat.zero_le _, ?_⟩)⟩
  · have hmem := one_le_div_of_smallLengthShift hk hkn
    rwa [hz, Nat.sub_zero, Nat.sub_zero, Nat.le_div_iff_mul_le (Nat.two_pow_pos _), one_mul] at hmem
  · rwa [Nat.sub_zero, Nat.sub_zero, Nat.le_div_iff_mul_le (Nat.two_pow_pos _), one_mul]

/-- When `1 ≤ k ≤ n` and `0 < smallLengthShift n k`, the shifted dyadic floor equals `1`. -/
theorem div_eq_one_of_smallLengthShift_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hz : 0 < smallLengthShift n k) :
    (n - smallLengthShift n k) / 2 ^ (k - smallLengthShift n k - 1) = 1 := by
  set z := smallLengthShift n k
  have hz_le : z ≤ k - 1 := smallLengthShift_le n k
  have hge1 : 1 ≤ (n - z) / 2 ^ (k - z - 1) := one_le_div_of_smallLengthShift hk hkn
  by_contra hne
  have hmul : 2 * 2 ^ (k - z - 1) ≤ n - z :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (by omega)
  have hmem_pred : z - 1 ∈ { i : ℕ | i ≤ k - 1 ∧ 1 ≤ (n - i) / 2 ^ (k - i - 1) } := by
    refine ⟨by omega, ?_⟩
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), one_mul,
      show k - (z - 1) - 1 = (k - z - 1) + 1 by omega, pow_succ']
    omega
  have hle_pred : z ≤ z - 1 := Nat.sInf_le hmem_pred
  omega

/-- The block-length tuple $\mathbf{n} \in \mathbb{N}^k$ of the small-length code construction:
$\Psi(n, k)$ when $z = 0$, and $(\Psi(n - z, k - z), 1, \dots, 1)$ when $z > 0$. -/
def smallLengthTuple (n k : ℕ) : Fin k → ℕ :=
  let z := smallLengthShift n k
  fun i ↦ if h : (i : ℕ) < k - z then psiPartition (n - z) (k - z) ⟨i, h⟩ else 1

/-- Pointwise unfolding of `smallLengthTuple`. -/
theorem smallLengthTuple_apply (n k : ℕ) (i : Fin k) :
    smallLengthTuple n k i =
      if h : (i : ℕ) < k - smallLengthShift n k then
        psiPartition (n - smallLengthShift n k) (k - smallLengthShift n k) ⟨i, h⟩
      else 1 := by rfl

/-- When `smallLengthShift n k = 0`, `smallLengthTuple n k` agrees with `psiPartition n k`. -/
theorem smallLengthTuple_of_shift_eq_zero {n k : ℕ} (hz : smallLengthShift n k = 0) :
    smallLengthTuple n k = psiPartition n k := by
  ext i; rw [smallLengthTuple_apply]; simp [hz, i.2]

/-- On the first `k - z` coordinates, `smallLengthTuple n k` agrees with
`psiPartition (n - z) (k - z)`. -/
theorem smallLengthTuple_of_lt {n k : ℕ} {i : Fin k} (hi : (i : ℕ) < k - smallLengthShift n k) :
    smallLengthTuple n k i =
      psiPartition (n - smallLengthShift n k) (k - smallLengthShift n k) ⟨i, hi⟩ := by
  rw [smallLengthTuple_apply]; simp [hi]

/-- On the trailing `z` coordinates, `smallLengthTuple n k` equals `1`. -/
theorem smallLengthTuple_of_ge {n k : ℕ} {i : Fin k} (hi : k - smallLengthShift n k ≤ (i : ℕ)) :
    smallLengthTuple n k i = 1 := by
  rw [smallLengthTuple_apply]; simp [not_lt.mpr hi]

/-- For `1 ≤ k ≤ n`, the entries of `smallLengthTuple n k` sum to `n`. -/
@[simp, grind =]
theorem sum_smallLengthTuple {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i : Fin k, smallLengthTuple n k i = n := by
  set z := smallLengthShift n k
  have hz_le : z ≤ k - 1 := smallLengthShift_le n k
  let e : Fin ((k - z) + z) ≃ Fin k := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have hleft : (∑ i : Fin (k - z), smallLengthTuple n k (e (Fin.castAdd z i))) = n - z := by
    have hcongr : ∀ i : Fin (k - z),
        smallLengthTuple n k (e (Fin.castAdd z i)) = psiPartition (n - z) (k - z) i := fun i ↦ by
      rw [smallLengthTuple_of_lt (by dsimp [e]; exact i.2)]; congr 1
    simp_rw [hcongr]; exact sum_psiPartition (n - z) (by omega)
  have hright : (∑ j : Fin z, smallLengthTuple n k (e (Fin.natAdd (k - z) j))) = z := by
    have hcongr : ∀ j : Fin z, smallLengthTuple n k (e (Fin.natAdd (k - z) j)) = 1 := fun j ↦
      smallLengthTuple_of_ge (by dsimp [e]; omega)
    simp [hcongr]
  rw [hleft, hright]; omega

/-- For `1 ≤ k ≤ n`, every entry of `smallLengthTuple n k` is at least `1`. -/
theorem one_le_smallLengthTuple {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin k) :
    1 ≤ smallLengthTuple n k i := by
  rw [smallLengthTuple_apply]; split_ifs with hi
  · exact one_le_psiPartition (one_le_div_of_smallLengthShift hk hkn) ⟨i, hi⟩
  · exact le_rfl

/-- For `1 ≤ k ≤ n`, every entry of `smallLengthTuple n k` is at most `n`. -/
theorem smallLengthTuple_le_self {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin k) :
    smallLengthTuple n k i ≤ n := by
  rw [smallLengthTuple_apply]; split_ifs with hi
  · exact (psiPartition_le_self _ _ _).trans (Nat.sub_le _ _)
  · omega

/-- For `1 ≤ k ≤ n`, `smallLengthTuple n k` is antitone. -/
theorem antitone_smallLengthTuple {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Antitone (smallLengthTuple n k) := by
  intro i j hij
  have hij_val : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
  by_cases hi : (i : ℕ) < k - smallLengthShift n k <;>
    by_cases hj : (j : ℕ) < k - smallLengthShift n k
  · rw [smallLengthTuple_of_lt hi, smallLengthTuple_of_lt hj]
    exact antitone_psiPartition _ _ (Fin.le_def.mpr hij_val)
  · rw [smallLengthTuple_of_lt hi, smallLengthTuple_of_ge (not_lt.mp hj)]
    exact one_le_psiPartition (one_le_div_of_smallLengthShift hk hkn) ⟨i, hi⟩
  · omega
  · rw [smallLengthTuple_of_ge (not_lt.mp hi), smallLengthTuple_of_ge (not_lt.mp hj)]

/-- For `1 ≤ k ≤ n`, the final entry of `smallLengthTuple n k` equals `smallLengthParam n k`. -/
theorem smallLengthTuple_last {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    smallLengthTuple n k ⟨k - 1, by omega⟩ = smallLengthParam n k := by
  by_cases hz : smallLengthShift n k = 0
  · have h2 : 2 ^ (k - 1) ≤ n := (smallLengthShift_eq_zero_iff hk hkn).mp hz
    rw [smallLengthTuple_of_shift_eq_zero hz, psiPartition_last hk,
      smallLengthParam_of_two_pow_le h2]
  · have hz_pos : 0 < smallLengthShift n k := Nat.pos_of_ne_zero hz
    have hnot : ¬ (2 ^ (k - 1) ≤ n) := by rwa [← smallLengthShift_eq_zero_iff hk hkn]
    have hlt : n < 2 ^ k := by
      have hle : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [smallLengthTuple_of_ge (by dsimp; omega), smallLengthParam_of_lt_two_pow hk hlt]

/-- The explicit $[n, k]$ block-power rank-metric code $\mathcal{C}_{x, \mathbf{n}}$ constructed for
$1 \le k < n$. -/
def smallLengthCode {E : Type*} [Field E] (x : E) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    TauCeti.LinearCode E (Fin n) :=
  blockPowerCode x (smallLengthTuple n k) (sum_smallLengthTuple hk1 hkn.le)

/-- Unfolding characterization of `smallLengthCode`. -/
theorem smallLengthCode_def {E : Type*} [Field E] (x : E) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    smallLengthCode x hk1 hkn =
      blockPowerCode x (smallLengthTuple n k) (sum_smallLengthTuple hk1 hkn.le) := by rfl

/-- `smallLengthCode x hk1 hkn` has `E`-dimension `k`. -/
@[simp]
theorem finrank_smallLengthCode {E : Type*} [Field E] (x : E) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) : Module.finrank E (smallLengthCode x hk1 hkn) = k :=
  finrank_blockPowerCode x (one_le_smallLengthTuple hk1 hkn.le) (sum_smallLengthTuple hk1 hkn.le)

/-- For a primitive generator `x` of `E / F` and `n ≤ [E : F]`, `smallLengthCode x hk1 hkn` is
nondegenerate over `F`. -/
theorem isNondegenerateRankCode_smallLengthCode (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hnm : n ≤ Module.finrank F E) :
    IsNondegenerateRankCode F (smallLengthCode x hk1 hkn) :=
  isNondegenerateRankCode_blockPowerCode F hx (one_le_smallLengthTuple hk1 hkn.le)
    (fun i ↦ (smallLengthTuple_le_self hk1 hkn.le i).trans hnm) (sum_smallLengthTuple hk1 hkn.le)

/-- For a primitive generator `x` of `E / F` and `n ≤ [E : F]`, the minimum rank distance of
`smallLengthCode x hk1 hkn` equals `smallLengthParam n k`. -/
theorem minRankDist_smallLengthCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {x : E} (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ Module.finrank F E) :
    minRankDist F (smallLengthCode x hk1 hkn) = smallLengthParam n k := by
  rw [smallLengthCode_def, minRankDist_blockPowerCode F hx hk1 (one_le_smallLengthTuple hk1 hkn.le)
    (fun i ↦ (smallLengthTuple_le_self hk1 hkn.le i).trans hnm)
    (antitone_smallLengthTuple hk1 hkn.le), smallLengthTuple_last hk1 hkn.le]

/-! ### 4. Consecutive Weight Spectrum of `smallLengthCode`, Examples, and Lower Bounds -/

private lemma powerSpan_one_map_pow (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (x : E) (t : ℕ) :
    Submodule.map (LinearMap.mulLeft F (x ^ t)) (powerSpan F x 1) =
      Submodule.span F ({x ^ t} : Set E) := by
  have hr : Set.range (powerVec x 1) = ({1} : Set E) := by
    ext y; simp [powerVec_apply, eq_comm]
  rw [powerSpan_def, entrySpan_def, hr, LinearMap.map_span]
  simp [LinearMap.mulLeft_apply]

/-- For $1 \le k < n \le [E : F]$ and a primitive element $x$ of $E / F$,
`smallLengthCode x hk1 hkn` has rank-weight spectrum $[s, n]$ where
$s = \mathrm{smallLengthParam}\ n\ k$. -/
theorem rankWeightSpectrum_smallLengthCode (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hnm : n ≤ Module.finrank F E) :
    rankWeightSpectrum F (smallLengthCode x hk1 hkn) = Set.Icc (smallLengthParam n k) n := by
  set z := smallLengthShift n k
  by_cases hz : z = 0
  · have h2 : 2 ^ (k - 1) ≤ n := (smallLengthShift_eq_zero_iff hk1 hkn.le).mp hz
    have hdiv : 1 ≤ n / 2 ^ (k - 1) :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using h2)
    have hcode : smallLengthCode x hk1 hkn =
        blockPowerCode x (psiPartition n k) (sum_psiPartition n hk1) := by
      rw [smallLengthCode_def]; congr 1; exact smallLengthTuple_of_shift_eq_zero hz
    rw [hcode, rankWeightSpectrum_blockPowerCode_psiPartition F hx hk1 hdiv
      (fun i ↦ (psiPartition_le_self n k i).trans hnm) (sum_psiPartition n hk1),
      smallLengthParam_of_two_pow_le h2, min_eq_left hnm]
  · have hz_pos : 0 < z := Nat.pos_of_ne_zero hz
    have hz_le : z ≤ k - 1 := smallLengthShift_le n k
    have hnot : ¬ (2 ^ (k - 1) ≤ n) := by rwa [← smallLengthShift_eq_zero_iff hk1 hkn.le]
    have hlt : n < 2 ^ k := by
      have hle : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [smallLengthParam_of_lt_two_pow hk1 hlt]
    refine Set.Subset.antisymm (rankWeightSpectrum_subset_Icc_length F _) ?_
    have hdiv1 : (n - z) / 2 ^ ((k - z) - 1) = 1 := by
      simpa [show (k - z) - 1 = k - z - 1 by omega] using
        div_eq_one_of_smallLengthShift_pos hk1 hkn.le hz_pos
    have hsum_sub : ∑ i : Fin (k - z), psiPartition (n - z) (k - z) i = n - z :=
      sum_psiPartition (n - z) (by omega)
    rintro w ⟨hw1, hwn⟩
    by_cases hw_sub : w ≤ n - z
    · have hspec_sub : rankWeightSpectrum F
          (blockPowerCode x (psiPartition (n - z) (k - z)) hsum_sub) = Set.Icc 1 (n - z) := by
        have h := rankWeightSpectrum_blockPowerCode_psiPartition F hx (u := n - z) (v := k - z)
          (by omega) (by omega)
          (fun i ↦ (psiPartition_le_self _ _ i).trans ((Nat.sub_le n z).trans hnm)) hsum_sub
        simpa [hdiv1, min_eq_left ((Nat.sub_le n z).trans hnm)] using h
      have hincl := rankWeightSpectrum_blockPowerCode_subset_of_comp_injective F x hsum_sub
        (sum_smallLengthTuple hk1 hkn.le) (Fin.castLE_injective (by omega))
        (fun i ↦ smallLengthTuple_of_lt i.2)
      exact hincl (hspec_sub ▸ ⟨hw1, hw_sub⟩)
    · push Not at hw_sub
      obtain ⟨α', hα'_span⟩ := exists_entrySpan_eq_powerSpan_of_psiPartition F x (u := n - z)
        (v := k - z) (by omega) hsum_sub (w := n - z) (by omega) le_rfl
      rw [entrySpan_vecMul_blockPowerMatrix] at hα'_span
      let r := w - (n - z)
      let α : Fin k → E := fun i ↦
        if hi : (i : ℕ) < k - z then α' ⟨i, hi⟩
        else if (i : ℕ) < (k - z) + r then x ^ ((n - z) + ((i : ℕ) - (k - z)))
        else 0
      let c := α ᵥ* blockPowerMatrix x (smallLengthTuple n k) (sum_smallLengthTuple hk1 hkn.le)
      have hc_span : entrySpan F c = powerSpan F x w := by
        rw [entrySpan_vecMul_blockPowerMatrix]
        refine le_antisymm (iSup_le fun i ↦ ?_) ?_
        · by_cases hi : (i : ℕ) < k - z
          · have hαi : α i = α' ⟨i, hi⟩ := by simp [α, hi]
            rw [hαi, smallLengthTuple_of_lt hi]
            have hle := le_iSup (fun j : Fin (k - z) ↦
              Submodule.map (LinearMap.mulLeft F (α' j))
                (powerSpan F x (psiPartition (n - z) (k - z) j))) ⟨i, hi⟩
            exact hle.trans (hα'_span.le.trans (powerSpan_mono F x (by omega)))
          · by_cases hir : (i : ℕ) < (k - z) + r
            · have hαi : α i = x ^ ((n - z) + ((i : ℕ) - (k - z))) := by simp [α, hi, hir]
              rw [hαi, smallLengthTuple_of_ge (not_lt.mp hi), powerSpan_one_map_pow,
                Submodule.span_singleton_le_iff_mem, powerSpan_def]
              have hidx : (n - z) + ((i : ℕ) - (k - z)) < w := by omega
              simpa [powerVec_apply] using
                mem_entrySpan_self F (powerVec x w) ⟨_, hidx⟩
            · have hαi : α i = 0 := by simp [α, hi, hir]
              simp [hαi]
        · rw [powerSpan_def, entrySpan_def, Submodule.span_le]
          rintro _ ⟨t, rfl⟩
          rw [powerVec_apply]
          by_cases ht : (t : ℕ) < n - z
          · have hmem : x ^ (t : ℕ) ∈ powerSpan F x (n - z) := by
              rw [powerSpan_def]
              simpa [powerVec_apply] using mem_entrySpan_self F (powerVec x (n - z)) ⟨t, ht⟩
            rw [← hα'_span] at hmem
            have hsub_le : (⨆ j : Fin (k - z),
                Submodule.map (LinearMap.mulLeft F (α' j))
                  (powerSpan F x (psiPartition (n - z) (k - z) j))) ≤
                ⨆ m : Fin k,
                  Submodule.map (LinearMap.mulLeft F (α m))
                    (powerSpan F x (smallLengthTuple n k m)) := by
              refine iSup_le fun j ↦ ?_
              let idx : Fin k := Fin.castLE (by omega) j
              have hidx : (idx : ℕ) < k - z := j.2
              have hα_idx : α idx = α' j := by simp [α, idx]
              have hle := le_iSup (fun m : Fin k ↦
                Submodule.map (LinearMap.mulLeft F (α m))
                  (powerSpan F x (smallLengthTuple n k m))) idx
              rwa [hα_idx, smallLengthTuple_of_lt hidx] at hle
            exact hsub_le hmem
          · let idx : Fin k := ⟨(k - z) + ((t : ℕ) - (n - z)), by omega⟩
            have hidx_ge : ¬ ((idx : ℕ) < k - z) := by dsimp [idx]; omega
            have hidx_lt : (idx : ℕ) < (k - z) + r := by dsimp [idx]; omega
            have hα_idx : α idx = x ^ (t : ℕ) := by
              simp only [α, hidx_ge, ↓reduceDIte, hidx_lt, ↓reduceIte, idx]
              congr 1; omega
            have hle := le_iSup (fun m : Fin k ↦
              Submodule.map (LinearMap.mulLeft F (α m))
                (powerSpan F x (smallLengthTuple n k m))) idx
            rw [hα_idx, smallLengthTuple_of_ge (not_lt.mp hidx_ge), powerSpan_one_map_pow] at hle
            exact hle (Submodule.subset_span rfl)
      have hc_wt : rankWeight F c = w := by
        rw [rankWeight_def, hc_span, finrank_powerSpan hx (hwn.trans hnm)]
      have hc_mem : c ∈ smallLengthCode x hk1 hkn := by
        rw [smallLengthCode_def, blockPowerCode_def, Matrix.mem_generatedBy_iff]
        exact ⟨α, rfl⟩
      exact (mem_rankWeightSpectrum_iff F).mpr
        ⟨c, hc_mem, by rw [← rankWeight_pos_iff F, hc_wt]; omega, hc_wt⟩

/-- For $1 \le k \le n \le [E : F]$ and a primitive element $x$ of $E / F$, the block-power code
`blockPowerCode x (smallLengthTuple n k) (sum_smallLengthTuple hk1 hkn)` has rank-weight spectrum
$[s, n]$ where $s = \mathrm{smallLengthParam}\ n\ k$ (covering both $k < n$ and $k = n$). -/
theorem rankWeightSpectrum_blockPowerCode_smallLengthTuple (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hnm : n ≤ Module.finrank F E) :
    rankWeightSpectrum F
        (blockPowerCode x (smallLengthTuple n k) (sum_smallLengthTuple hk1 hkn)) =
      Set.Icc (smallLengthParam n k) n := by
  rcases lt_or_eq_of_le hkn with hlt | rfl
  · simpa [smallLengthCode_def] using rankWeightSpectrum_smallLengthCode F hx hk1 hlt hnm
  · have htop : blockPowerCode x (smallLengthTuple k k) (sum_smallLengthTuple hk1 le_rfl) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_blockPowerCode x (one_le_smallLengthTuple hk1 le_rfl)
          (sum_smallLengthTuple hk1 le_rfl)).trans (Module.finrank_fin_fun E).symm)
    rw [htop, smallLengthParam_of_lt_two_pow hk1 k.lt_two_pow_self]
    refine Set.Subset.antisymm (rankWeightSpectrum_subset_Icc_length F _) ?_
    rintro w ⟨hw1, hwn⟩
    let v : Fin k → E := fun j ↦ if (j : ℕ) < w then x ^ (j : ℕ) else 0
    have hv_span : entrySpan F v = powerSpan F x w := by
      refine le_antisymm ?_ ?_
      · rw [entrySpan_def, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        dsimp only [v]
        split_ifs with hj
        · rw [powerSpan_def]
          simpa [powerVec_apply] using mem_entrySpan_self F (powerVec x w) ⟨j, hj⟩
        · exact Submodule.zero_mem _
      · rw [powerSpan_def, entrySpan_def, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hi : v (Fin.castLE hwn i) = powerVec x w i := by simp [v, powerVec_apply, i.2]
        exact hi ▸ Submodule.subset_span ⟨Fin.castLE hwn i, rfl⟩
    have hv_wt : rankWeight F v = w := by
      rw [rankWeight_def, hv_span, finrank_powerSpan hx (hwn.trans hnm)]
    exact (mem_rankWeightSpectrum_iff F).mpr
      ⟨v, trivial, by rw [← rankWeight_pos_iff F, hv_wt]; omega, hv_wt⟩

/-- The rank-weight spectrum of `smallLengthCode x hk1 hkn` has cardinality
`n - smallLengthParam n k + 1`. -/
theorem ncard_rankWeightSpectrum_smallLengthCode (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hnm : n ≤ Module.finrank F E) :
    (rankWeightSpectrum F (smallLengthCode x hk1 hkn)).ncard = n - smallLengthParam n k + 1 := by
  rw [rankWeightSpectrum_smallLengthCode F hx hk1 hkn hnm,
    ncard_Icc_eq _ _ (smallLengthParam_le_self (by omega))]

/-- Worked $(n, k) = (8, 3)$ example ($z = 0$): `smallLengthTuple 8 3 = ![4, 2, 2]` and the code has
spectrum `Set.Icc 2 8` of cardinality `7`. -/
theorem rankWeightSpectrum_smallLengthCode_eight_three (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) (hm : 8 ≤ Module.finrank F E) :
    smallLengthShift 8 3 = 0 ∧ smallLengthTuple 8 3 = ![4, 2, 2] ∧
      rankWeightSpectrum F (smallLengthCode x (n := 8) (k := 3) (by decide) (by decide)) =
        Set.Icc 2 8 ∧
      (rankWeightSpectrum F (smallLengthCode x (n := 8) (k := 3) (by decide) (by decide))).ncard =
        7 := by
  have hz : smallLengthShift 8 3 = 0 :=
    (smallLengthShift_eq_zero_iff (n := 8) (k := 3) (by decide) (by decide)).mpr (by decide)
  have htup : smallLengthTuple 8 3 = ![4, 2, 2] := by
    rw [smallLengthTuple_of_shift_eq_zero hz]; ext i; fin_cases i <;> simp [psiPartition_apply]
  have hspec := rankWeightSpectrum_smallLengthCode F hx (n := 8) (k := 3) (by decide) (by decide) hm
  have hncard := ncard_rankWeightSpectrum_smallLengthCode F hx (n := 8) (k := 3) (by decide)
    (by decide) hm
  exact ⟨hz, htup, by simpa [show smallLengthParam 8 3 = 2 by decide] using hspec,
    by simpa [show smallLengthParam 8 3 = 2 by decide] using hncard⟩

/-- Worked $(n, k) = (6, 4)$ example ($z = 1$): `smallLengthTuple 6 4 = ![3, 1, 1, 1]` and the code
has spectrum `Set.Icc 1 6` of cardinality `6`. -/
theorem rankWeightSpectrum_smallLengthCode_six_four (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) (hm : 6 ≤ Module.finrank F E) :
    smallLengthShift 6 4 = 1 ∧ smallLengthTuple 6 4 = ![3, 1, 1, 1] ∧
      rankWeightSpectrum F (smallLengthCode x (n := 6) (k := 4) (by decide) (by decide)) =
        Set.Icc 1 6 ∧
      (rankWeightSpectrum F (smallLengthCode x (n := 6) (k := 4) (by decide) (by decide))).ncard =
        6 := by
  have hz0 : smallLengthShift 6 4 ≠ 0 := fun h0 ↦ by
    have := (smallLengthShift_eq_zero_iff (n := 6) (k := 4) (by decide) (by decide)).mp h0; omega
  have hz : smallLengthShift 6 4 = 1 :=
    le_antisymm (Nat.sInf_le ⟨by decide, by decide⟩) (Nat.pos_of_ne_zero hz0)
  have htup : smallLengthTuple 6 4 = ![3, 1, 1, 1] := by
    ext i; rw [smallLengthTuple_apply, hz]; fin_cases i <;> simp [psiPartition_apply]
  have hspec := rankWeightSpectrum_smallLengthCode F hx (n := 6) (k := 4) (by decide) (by decide) hm
  have hncard := ncard_rankWeightSpectrum_smallLengthCode F hx (n := 6) (k := 4) (by decide)
    (by decide) hm
  exact ⟨hz, htup, by simpa [show smallLengthParam 6 4 = 1 by decide] using hspec,
    by simpa [show smallLengthParam 6 4 = 1 by decide] using hncard⟩

/-- Lower bound `n - smallLengthParam n k + 1 ≤ maxCodeWeightSpectrumSize F E n k` over a finite
extension `E / F` when `1 ≤ k ≤ n ≤ [E : F]`. -/
theorem sub_smallLengthParam_le_maxCodeWeightSpectrumSize (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hnm : n ≤ Module.finrank F E) :
    n - smallLengthParam n k + 1 ≤ maxCodeWeightSpectrumSize F E n k := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rcases lt_or_eq_of_le hkn with hlt | rfl
  · obtain ⟨x, hx⟩ := exists_primitiveElement_of_finite F E
    rw [← ncard_rankWeightSpectrum_smallLengthCode F hx hk1 hlt hnm]
    exact ncard_rankWeightSpectrum_le_maxCodeWeightSpectrumSize F
      (finrank_smallLengthCode x hk1 hlt) (isNondegenerateRankCode_smallLengthCode F hx hk1 hlt hnm)
  · rw [smallLengthParam_of_lt_two_pow hk1 k.lt_two_pow_self, maxCodeWeightSpectrumSize_self,
      min_eq_left hnm]
    omega

/-- Lower bound $n - s + 1 \le L_{\mathrm{rk}}(n, m, k, q)$ when `IsPrimePow q` and
`1 ≤ k ≤ n ≤ m`. -/
theorem sub_smallLengthParam_le_maxNumRankWeights {n m k q : ℕ} (hq : IsPrimePow q) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hnm : n ≤ m) :
    n - smallLengthParam n k + 1 ≤ maxNumRankWeights n m k q := by
  obtain ⟨F, E, _, _, _, _, hcard, hdeg⟩ :=
    exists_finiteField_extension hq (hk1.trans (hkn.trans hnm))
  rw [maxNumRankWeights_eq_maxCodeWeightSpectrumSize F E hcard hdeg]
  exact sub_smallLengthParam_le_maxCodeWeightSpectrumSize F E hk1 hkn (hdeg.symm ▸ hnm)

/-! ### 5. Super-Increasing Subsets, Linear Independence, and Small-Length Upper Bounds -/

private lemma geom_sum_two (m : ℕ) : (∑ i ∈ Finset.range m, 2 ^ i) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; have := Nat.two_pow_pos m; omega

/-- **Combinatorial super-increasing selection lemma**: if `1 ≤ k`, `2 ^ k ≤ n`,
`s = n / 2 ^ (k - 1)`, and `S ⊆ Set.Icc 1 n` satisfies `n - s + 2 ≤ S.ncard`, then `S` contains
`k + 1` elements `f 0, ..., f k` with `f j > ∑_{i < j} f i` for all `1 ≤ j ≤ k`, realized in the
dyadic intervals `[f 0 + (2 ^ (j - 1) - 1) * s + 1, 2 ^ (j - 1) * s]`. -/
theorem exists_superIncreasing_of_ncard_ge {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) {S : Set ℕ}
    (hS_sub : S ⊆ Set.Icc 1 n) (hS_card : n - n / 2 ^ (k - 1) + 2 ≤ S.ncard) :
    ∃ f : Fin (k + 1) → ℕ, (∀ j, f j ∈ S) ∧
      (∀ j : Fin (k + 1), 1 ≤ (j : ℕ) →
        f 0 + (2 ^ ((j : ℕ) - 1) - 1) * (n / 2 ^ (k - 1)) + 1 ≤ f j ∧
          f j ≤ 2 ^ ((j : ℕ) - 1) * (n / 2 ^ (k - 1))) ∧
      (∀ j : Fin (k + 1), 1 ≤ (j : ℕ) →
        (∑ i : Fin (k + 1) with i < j, f i) < f j) := by
  classical
  set s := n / 2 ^ (k - 1)
  have hs2 : 2 ≤ s := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  have hs_mul_le : 2 ^ (k - 1) * s ≤ n := mul_comm _ s ▸ Nat.div_mul_le_self n (2 ^ (k - 1))
  have hs₀_mem : sInf S ∈ S := Nat.sInf_mem (Set.nonempty_of_ncard_ne_zero (by omega))
  let s₀ := sInf S
  have hs₀_ge1 : 1 ≤ s₀ := (hS_sub hs₀_mem).1
  have hs₀_lt_s : s₀ < s := by
    have hS_sub_s₀ : S ⊆ Set.Icc s₀ n := fun x hx ↦ ⟨Nat.sInf_le hx, (hS_sub hx).2⟩
    have hle := (Set.ncard_le_ncard hS_sub_s₀ (Set.finite_Icc s₀ n)).trans
      (ncard_Icc_eq s₀ n (hS_sub hs₀_mem).2).le
    omega
  have hex_step : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ∃ x ∈ S, s₀ + (2 ^ (j - 1) - 1) * s + 1 ≤ x ∧ x ≤ 2 ^ (j - 1) * s := by
    intro j hj1 hjk
    let lo := s₀ + (2 ^ (j - 1) - 1) * s + 1
    let hi := 2 ^ (j - 1) * s
    have hpow_pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by decide)
    have hsplit : (2 ^ (j - 1) - 1) * s + s = hi := by
      rw [show (2 ^ (j - 1) - 1) * s + s = ((2 ^ (j - 1) - 1) + 1) * s by ring,
        Nat.sub_add_cancel hpow_pos]
    have hlo_le_hi : lo ≤ hi := by dsimp [lo]; omega
    have hhi_le_n : hi ≤ n :=
      (Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by decide) (by omega))).trans hs_mul_le
    by_contra! hall
    let A := Set.Icc 1 (s₀ - 1)
    let B := Set.Icc lo hi
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
      have := hxA.2; have := hxB.1; dsimp [lo] at *; omega
    have hS_disj : Disjoint S (A ∪ B) := Set.disjoint_left.mpr fun x hxS hxAB ↦ by
      rcases hxAB with hxA | hxB
      · have := Nat.sInf_le hxS; have := hxA.2; omega
      · have := hall x hxS hxB.1; have := hxB.2; omega
    have hAB_sub : A ∪ B ⊆ Set.Icc 1 n := by
      rintro x (hxA | hxB)
      · exact ⟨hxA.1, hxA.2.trans (by omega)⟩
      · exact ⟨by have := hxB.1; dsimp [lo] at *; omega, hxB.2.trans hhi_le_n⟩
    have hA_card : A.ncard = s₀ - 1 := by
      rcases eq_or_lt_of_le hs₀_ge1 with h1 | hgt
      · rw [show A = ∅ by ext x; simp [A, ← h1], Set.ncard_empty]; omega
      · rw [ncard_Icc_eq 1 (s₀ - 1) (by omega)]; omega
    have hB_card : B.ncard = s - s₀ := by rw [ncard_Icc_eq lo hi hlo_le_hi]; dsimp [lo]; omega
    have hAB_card : (A ∪ B).ncard = s - 1 := by
      rw [Set.ncard_union_eq hAB_disj (Set.finite_Icc _ _) (Set.finite_Icc _ _), hA_card, hB_card]
      omega
    have htot := (Set.ncard_le_ncard (Set.union_subset hS_sub hAB_sub) (Set.finite_Icc 1 n)).trans
      (ncard_Icc_eq 1 n (by omega)).le
    rw [Set.ncard_union_eq hS_disj ((Set.finite_Icc 1 n).subset hS_sub)
      ((Set.finite_Icc 1 n).subset hAB_sub), hAB_card] at htot
    omega
  let f : Fin (k + 1) → ℕ := fun j ↦
    if hj : (j : ℕ) = 0 then s₀
    else (hex_step (j : ℕ) (Nat.pos_of_ne_zero hj) (Nat.le_of_lt_succ j.2)).choose
  have hf0 : f 0 = s₀ := by simp [f]
  have hf_mem : ∀ j : Fin (k + 1), f j ∈ S := fun j ↦ by
    dsimp only [f]; split_ifs with hj
    · exact hs₀_mem
    · exact (hex_step (j : ℕ) (Nat.pos_of_ne_zero hj) (Nat.le_of_lt_succ j.2)).choose_spec.1
  have hf_int : ∀ j : Fin (k + 1), 1 ≤ (j : ℕ) →
      f 0 + (2 ^ ((j : ℕ) - 1) - 1) * s + 1 ≤ f j ∧ f j ≤ 2 ^ ((j : ℕ) - 1) * s := by
    intro j hj1
    have hj0 : (j : ℕ) ≠ 0 := by omega
    have hfj : f j = (hex_step (j : ℕ) hj1 (Nat.le_of_lt_succ j.2)).choose := by
      dsimp only [f]; split_ifs with h <;> [exact False.elim (hj0 h); rfl]
    rw [hf0, hfj]
    exact (hex_step (j : ℕ) hj1 (Nat.le_of_lt_succ j.2)).choose_spec.2
  refine ⟨f, hf_mem, hf_int, fun j hj1 ↦ ?_⟩
  have hflt : Finset.univ.filter (fun i : Fin (k + 1) ↦ i < j) =
      insert 0 (Finset.univ.filter (fun i : Fin (k + 1) ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < (j : ℕ))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, Fin.val_zero]
    omega
  rw [hflt, Finset.sum_insert (by simp)]
  have hsum_le : (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < (j : ℕ)),
      f i) ≤ (2 ^ ((j : ℕ) - 1) - 1) * s := by
    calc (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < (j : ℕ)), f i)
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < (j : ℕ)),
            2 ^ ((i : ℕ) - 1) * s := Finset.sum_le_sum fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact (hf_int i hi.1).2
      _ = (∑ m ∈ Finset.range ((j : ℕ) - 1), 2 ^ m) * s := by
          rw [Finset.sum_mul]
          refine Finset.sum_bij (fun i _ ↦ (i : ℕ) - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [Finset.mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            exact Fin.ext (by omega)
          · intro m hm; rw [Finset.mem_range] at hm
            refine ⟨⟨m + 1, by have := j.2; omega⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      _ = (2 ^ ((j : ℕ) - 1) - 1) * s := by rw [geom_sum_two]
  have hj_lo := (hf_int j hj1).1
  omega

/-- **Linear independence of codewords with super-increasing rank weights**: if
`c : Fin r → Fin n → E` consists of nonzero words satisfying
$\mathrm{w}(c_j) > \sum_{i < j} \mathrm{w}(c_i)$ for every `1 ≤ j < r`, then `c` is `E`-linearly
independent. -/
theorem linearIndependent_of_rankWeight_gt_sum (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] {r n : ℕ} {c : Fin r → Fin n → E} (hc_ne : ∀ j : Fin r, c j ≠ 0)
    (hgt : ∀ j : Fin r, 1 ≤ (j : ℕ) →
      (∑ i : Fin r with i < j, rankWeight F (c i)) < rankWeight F (c j)) :
    LinearIndependent E c := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro α hα; by_contra hne; push Not at hne
  let supp := Finset.univ.filter (fun i : Fin r ↦ α i ≠ 0)
  have hsupp_ne : supp.Nonempty :=
    let ⟨i₀, hi₀⟩ := hne; ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let j := supp.max' hsupp_ne
  have hαj : α j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp_ne)).2
  have hgt_zero : ∀ i : Fin r, j < i → α i = 0 := fun i hji ↦ by
    by_contra hαi
    exact not_le_of_gt hji (Finset.le_max' supp i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαi⟩))
  have hsum_split : (∑ i : Fin r, α i • c i) =
      α j • c j + ∑ i : Fin r with i < j, α i • c i := by
    have huniv : (Finset.univ : Finset (Fin r)) =
        insert j (Finset.univ.filter (fun i : Fin r ↦ i ≠ j)) := by
      ext i; by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [huniv, Finset.sum_insert (by simp)]
    congr 1
    refine (Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ne_of_lt hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hnot
      rw [hgt_zero i (lt_of_le_of_ne (not_lt.mp hnot) hi.symm), zero_smul]
  rw [hsum_split] at hα
  have hcj_eq : c j = ∑ i : Fin r with i < j, (-(α j)⁻¹ * α i) • c i := by
    have hsmul : (α j)⁻¹ • (α j • c j + ∑ i : Fin r with i < j, α i • c i) = 0 := by
      rw [hα, smul_zero]
    rw [smul_add, inv_smul_smul₀ hαj, Finset.smul_sum, add_eq_zero_iff_eq_neg,
      ← Finset.sum_neg_distrib] at hsmul
    rw [hsmul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, neg_mul, ← neg_smul]
  by_cases hj0 : (j : ℕ) = 0
  · rw [show Finset.univ.filter (fun i : Fin r ↦ i < j) = ∅ by ext i; simp [Fin.lt_def, hj0],
      Finset.sum_empty] at hcj_eq
    exact hc_ne j hcj_eq
  · have hwt_le : rankWeight F (c j) ≤ ∑ i : Fin r with i < j, rankWeight F (c i) := by
      rw [hcj_eq]
      refine (rankWeight_sum_le F _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      by_cases hsc : -(α j)⁻¹ * α i = 0
      · rw [hsc, zero_smul, rankWeight_zero]; exact Nat.zero_le _
      · rw [rankWeight_smul_of_ne_zero F hsc]
    exact (not_lt_of_ge hwt_le) (hgt j (Nat.pos_of_ne_zero hj0))

/-- Every linear rank-metric code `C ≤ (Fin n → E)` has at most
`n - smallLengthParam n (Module.finrank E C) + 1` distinct nonzero rank weights. -/
theorem ncard_rankWeightSpectrum_le_sub_smallLengthParam (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) :
    (rankWeightSpectrum F C).ncard ≤ n - smallLengthParam n (Module.finrank E C) + 1 := by
  set k := Module.finrank E C
  rcases eq_or_ne k 0 with hk0 | hk_ne
  · rw [Submodule.finrank_eq_zero.mp hk0, rankWeightSpectrum_bot, Set.ncard_empty]; omega
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
    have hkn : k ≤ n := (Submodule.finrank_le C).trans (Module.finrank_fin_fun E).le
    by_cases hlt : n < 2 ^ k
    · rw [smallLengthParam_of_lt_two_pow hk1 hlt]
      have hle := ncard_rankWeightSpectrum_le_length F C; omega
    · push Not at hlt
      rw [smallLengthParam_of_two_pow_le
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans hlt)]
      by_contra! hgt
      obtain ⟨f, hf_mem, -, hf_gt⟩ :=
        exists_superIncreasing_of_ncard_ge hk1 hlt (rankWeightSpectrum_subset_Icc_length F C) hgt
      have hex_c : ∀ j : Fin (k + 1), ∃ v : C, (v : Fin n → E) ≠ 0 ∧
          rankWeight F (v : Fin n → E) = f j := fun j ↦ by
        obtain ⟨v, hv_mem, hv_ne, hv_wt⟩ := (mem_rankWeightSpectrum_iff F).mp (hf_mem j)
        exact ⟨⟨v, hv_mem⟩, hv_ne, hv_wt⟩
      let v : Fin (k + 1) → C := fun j ↦ (hex_c j).choose
      have hv_ne : ∀ j, (v j : Fin n → E) ≠ 0 := fun j ↦ (hex_c j).choose_spec.1
      have hv_wt : ∀ j, rankWeight F (v j : Fin n → E) = f j := fun j ↦ (hex_c j).choose_spec.2
      have hli_amb : LinearIndependent E (fun j ↦ (v j : Fin n → E)) :=
        linearIndependent_of_rankWeight_gt_sum F hv_ne
          (fun j hj1 ↦ by simp_rw [hv_wt]; exact hf_gt j hj1)
      have hcard_le := (LinearIndependent.of_comp C.subtype hli_amb).fintype_card_le_finrank
      rw [Fintype.card_fin] at hcard_le; omega

/-- Upper bound `maxCodeWeightSpectrumSize F E n k ≤ n - smallLengthParam n k + 1`. -/
theorem maxCodeWeightSpectrumSize_le_sub_smallLengthParam (F E : Type*) [Field F] [Field E]
    [Algebra F E] (n k : ℕ) :
    maxCodeWeightSpectrumSize F E n k ≤ n - smallLengthParam n k + 1 := by
  rw [maxCodeWeightSpectrumSize_def]
  rcases (achievableCodeSpectrumSizes F E n k).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne fun s hs ↦ ?_
    rw [achievableCodeSpectrumSizes_def] at hs; rcases hs with ⟨C, hk, -, rfl⟩
    exact hk ▸ ncard_rankWeightSpectrum_le_sub_smallLengthParam F C

/-- Upper bound $L_{\mathrm{rk}}(n, m, k, q) \le n - s + 1$. -/
theorem maxNumRankWeights_le_sub_smallLengthParam (n m k q : ℕ) :
    maxNumRankWeights n m k q ≤ n - smallLengthParam n k + 1 := by
  rw [maxNumRankWeights_def]
  rcases (achievableRankSpectrumSizes n m k q).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne fun s hs ↦ ?_
    rw [achievableRankSpectrumSizes_def] at hs
    rcases hs with ⟨F, E, _, _, _, _, C, -, -, hk, -, rfl⟩
    exact hk ▸ ncard_rankWeightSpectrum_le_sub_smallLengthParam F C

/-! ### 6. Exact Formula for $n \le m$, FWS Characterization, and Optimal Minimum Distance -/

/-- **Exact maximum rank-weight spectrum size for $n \le [E : F]$**: over a finite field extension
`E / F` with `1 ≤ k ≤ n ≤ [E : F]`,
`maxCodeWeightSpectrumSize F E n k = n - smallLengthParam n k + 1`. -/
theorem maxCodeWeightSpectrumSize_eq_of_le_finrank (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ Module.finrank F E) :
    maxCodeWeightSpectrumSize F E n k = n - smallLengthParam n k + 1 :=
  le_antisymm (maxCodeWeightSpectrumSize_le_sub_smallLengthParam F E n k)
    (sub_smallLengthParam_le_maxCodeWeightSpectrumSize F E hk1 hkn hnm)

/-- **Exact value of $L_{\mathrm{rk}}(n, m, k, q)$ in the small-length regime $n \le m$**: when
`IsPrimePow q` and `1 ≤ k ≤ n ≤ m`, $L_{\mathrm{rk}}(n, m, k, q) = n - s + 1$. -/
theorem maxNumRankWeights_eq_of_le {n m k q : ℕ} (hq : IsPrimePow q) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hnm : n ≤ m) :
    maxNumRankWeights n m k q = n - smallLengthParam n k + 1 :=
  le_antisymm (maxNumRankWeights_le_sub_smallLengthParam n m k q)
    (sub_smallLengthParam_le_maxNumRankWeights hq hk1 hkn hnm)

/-- Over a finite field extension `E / F` with primitive generator `x` and `1 ≤ k < n ≤ [E : F]`,
`smallLengthCode x hk1 hkn` is $L_{\mathrm{rk}}$-optimal. -/
theorem isLRkOptimal_smallLengthCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {x : E} (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ Module.finrank F E) :
    IsLRkOptimal F (smallLengthCode x hk1 hkn) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rw [isLRkOptimal_def]
  refine ⟨isNondegenerateRankCode_smallLengthCode F hx hk1 hkn hnm, ?_⟩
  rw [finrank_smallLengthCode, ncard_rankWeightSpectrum_smallLengthCode F hx hk1 hkn hnm,
    maxCodeWeightSpectrumSize_eq_of_le_finrank F E hk1 hkn.le hnm]

/-- When `1 ≤ k < n ≤ [E : F]` and `n < 2 ^ k`, `smallLengthCode x hk1 hkn` is a full weight
spectrum (FWS) code over `F`. -/
theorem isFWSRankCode_smallLengthCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {x : E} (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ Module.finrank F E) (hlt : n < 2 ^ k) :
    IsFWSRankCode F (smallLengthCode x hk1 hkn) := by
  rw [isFWSRankCode_def, rankWeightSpectrum_smallLengthCode F hx hk1 hkn hnm,
    smallLengthParam_of_lt_two_pow hk1 hlt, min_eq_right hnm]

private lemma exists_nondegenerate_fws_self (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ Module.finrank F E) :
    ∃ C : TauCeti.LinearCode E (Fin k),
      Module.finrank E C = k ∧ IsNondegenerateRankCode F C ∧ IsFWSRankCode F C := by
  have hmax : sSup (achievableCodeSpectrumSizes F E k k) = k := by
    rw [← maxCodeWeightSpectrumSize_def, maxCodeWeightSpectrumSize_self, min_eq_left hkm]
  have hne : (achievableCodeSpectrumSizes F E k k).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, csSup_empty, Nat.bot_eq_zero] at hmax; omega
  have hmem := Nat.sSup_mem hne (bddAbove_achievableCodeSpectrumSizes F E k k)
  rw [hmax, achievableCodeSpectrumSizes_def] at hmem
  obtain ⟨C, hfin, hnd, hcard⟩ := hmem
  exact ⟨C, hfin, hnd, (isFWSRankCode_iff_ncard_eq F C).mpr (by rw [← hcard, min_eq_right hkm])⟩

/-- **FWS existence characterization for $n \le [E : F]$ (including degenerate codes)**: over a
finite field extension `E / F` with `1 ≤ k ≤ n ≤ [E : F]`, a `k`-dimensional FWS rank-metric code of
length `n` exists if and only if `n < 2 ^ k`. -/
theorem exists_isFWSRankCode_iff_lt_two_pow (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ Module.finrank F E) :
    (∃ C : TauCeti.LinearCode E (Fin n), Module.finrank E C = k ∧ IsFWSRankCode F C) ↔
      n < 2 ^ k := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  constructor
  · rintro ⟨C, hk, hfws⟩
    have hcard : (rankWeightSpectrum F C).ncard = n := by
      rw [(isFWSRankCode_iff_ncard_eq F C).mp hfws, min_eq_right hnm]
    have hle := ncard_rankWeightSpectrum_le_sub_smallLengthParam F C
    rw [hk, hcard] at hle
    have := smallLengthParam_le_self (k := k) (hk1.trans hkn)
    have := one_le_smallLengthParam n k
    exact (smallLengthParam_eq_one_iff hk1).mp (by omega)
  · intro hlt
    rcases lt_or_eq_of_le hkn with hkn_lt | rfl
    · obtain ⟨x, hx⟩ := exists_primitiveElement_of_finite F E
      exact ⟨smallLengthCode x hk1 hkn_lt, finrank_smallLengthCode x hk1 hkn_lt,
        isFWSRankCode_smallLengthCode F hx hk1 hkn_lt hnm hlt⟩
    · obtain ⟨C, hfin, -, hfws⟩ := exists_nondegenerate_fws_self F E hk1 hnm
      exact ⟨C, hfin, hfws⟩

/-- **Nondegenerate FWS existence characterization for $n \le [E : F]$**: over a finite field
extension `E / F` with `1 ≤ k ≤ n ≤ [E : F]`, a nondegenerate `k`-dimensional FWS rank-metric code
of length `n` exists if and only if `n < 2 ^ k`. -/
theorem exists_isNondegenerate_isFWSRankCode_iff_lt_two_pow (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hnm : n ≤ Module.finrank F E) :
    (∃ C : TauCeti.LinearCode E (Fin n),
        Module.finrank E C = k ∧ IsNondegenerateRankCode F C ∧ IsFWSRankCode F C) ↔
      n < 2 ^ k := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  constructor
  · rintro ⟨C, hk, -, hfws⟩
    exact (exists_isFWSRankCode_iff_lt_two_pow F E hk1 hkn hnm).mp ⟨C, hk, hfws⟩
  · intro hlt
    rcases lt_or_eq_of_le hkn with hkn_lt | rfl
    · obtain ⟨x, hx⟩ := exists_primitiveElement_of_finite F E
      exact ⟨smallLengthCode x hk1 hkn_lt, finrank_smallLengthCode x hk1 hkn_lt,
        isNondegenerateRankCode_smallLengthCode F hx hk1 hkn_lt hnm,
        isFWSRankCode_smallLengthCode F hx hk1 hkn_lt hnm hlt⟩
    · exact exists_nondegenerate_fws_self F E hk1 hnm

/-- Worked FWS example $(n, k) = (7, 3)$ ($z = 0$): `smallLengthTuple 7 3 = ![4, 2, 1]` yields a
full weight spectrum `[7, 3]` code. -/
theorem isFWSRankCode_smallLengthCode_seven_three (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) (hm : 7 ≤ Module.finrank F E) :
    smallLengthShift 7 3 = 0 ∧ smallLengthTuple 7 3 = ![4, 2, 1] ∧
      IsFWSRankCode F (smallLengthCode x (n := 7) (k := 3) (by decide) (by decide)) ∧
      rankWeightSpectrum F (smallLengthCode x (n := 7) (k := 3) (by decide) (by decide)) =
        Set.Icc 1 7 := by
  have hz : smallLengthShift 7 3 = 0 :=
    (smallLengthShift_eq_zero_iff (n := 7) (k := 3) (by decide) (by decide)).mpr (by decide)
  have htup : smallLengthTuple 7 3 = ![4, 2, 1] := by
    rw [smallLengthTuple_of_shift_eq_zero hz]; ext i; fin_cases i <;> simp [psiPartition_apply]
  have hfws := isFWSRankCode_smallLengthCode F hx (n := 7) (k := 3) (by decide) (by decide) hm
    (by decide)
  have hspec := rankWeightSpectrum_smallLengthCode F hx (n := 7) (k := 3) (by decide) (by decide) hm
  exact ⟨hz, htup, hfws, by simpa [show smallLengthParam 7 3 = 1 by decide] using hspec⟩

/-- Worked FWS example $(n, k) = (7, 4)$ ($z = 1$): `smallLengthTuple 7 4 = ![3, 2, 1, 1]` yields a
full weight spectrum `[7, 4]` code. -/
theorem isFWSRankCode_smallLengthCode_seven_four (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) (hm : 7 ≤ Module.finrank F E) :
    smallLengthShift 7 4 = 1 ∧ smallLengthTuple 7 4 = ![3, 2, 1, 1] ∧
      IsFWSRankCode F (smallLengthCode x (n := 7) (k := 4) (by decide) (by decide)) ∧
      rankWeightSpectrum F (smallLengthCode x (n := 7) (k := 4) (by decide) (by decide)) =
        Set.Icc 1 7 := by
  have hz0 : smallLengthShift 7 4 ≠ 0 := fun h0 ↦ by
    have := (smallLengthShift_eq_zero_iff (n := 7) (k := 4) (by decide) (by decide)).mp h0; omega
  have hz : smallLengthShift 7 4 = 1 :=
    le_antisymm (Nat.sInf_le ⟨by decide, by decide⟩) (Nat.pos_of_ne_zero hz0)
  have htup : smallLengthTuple 7 4 = ![3, 2, 1, 1] := by
    ext i; rw [smallLengthTuple_apply, hz]; fin_cases i <;> simp [psiPartition_apply]
  have hfws := isFWSRankCode_smallLengthCode F hx (n := 7) (k := 4) (by decide) (by decide) hm
    (by decide)
  have hspec := rankWeightSpectrum_smallLengthCode F hx (n := 7) (k := 4) (by decide) (by decide) hm
  exact ⟨hz, htup, hfws, by simpa [show smallLengthParam 7 4 = 1 by decide] using hspec⟩

/-- Any $L_{\mathrm{rk}}$-optimal rank-metric code `C ≤ (Fin n → E)` over a finite extension `E / F`
with `n ≤ [E : F]` has minimum rank distance at most `smallLengthParam n (Module.finrank E C)`. -/
theorem minRankDist_le_smallLengthParam_of_isLRkOptimal (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hnm : n ≤ Module.finrank F E) (hopt : IsLRkOptimal F C) :
    minRankDist F C ≤ smallLengthParam n (Module.finrank E C) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨hnd, hopt_card⟩ := (isLRkOptimal_def F C).mp hopt
  rcases eq_or_ne n 0 with rfl | hn0
  · have hemp : rankWeightSpectrum F C = ∅ := Set.eq_empty_of_forall_notMem fun w hw ↦ by
      have hmem := rankWeightSpectrum_subset_Icc_length F C hw; simp at hmem
    rw [minRankDist_def, hemp, Nat.sInf_empty]; exact Nat.zero_le _
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hne_bot : C ≠ ⊥ := ne_bot_of_isNondegenerateRankCode F hn1 hnd
    have hk1 : 1 ≤ Module.finrank E C :=
      (Nat.one_le_iff_ne_zero.mpr (Submodule.finrank_eq_zero.not.mpr hne_bot))
    have hkn : Module.finrank E C ≤ n :=
      (Submodule.finrank_le C).trans (Module.finrank_fin_fun E).le
    have hcard_le := ncard_rankWeightSpectrum_le_sub_minRankDist F hne_bot
    rw [min_eq_right hnm, hopt_card, maxCodeWeightSpectrumSize_eq_of_le_finrank F E hk1 hkn hnm]
      at hcard_le
    have := (rankWeightSpectrum_subset_Icc_length F C
      (minRankDist_mem_rankWeightSpectrum F hne_bot)).2
    have := smallLengthParam_le_self (k := Module.finrank E C) hn1
    omega

end Papers.arxiv_2512_13162
