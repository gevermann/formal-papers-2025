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

public import Papers.arxiv_2507_08599.Defs

import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Preliminaries on Finite-Blocklength Binary Erasure Channels and Problem Formulation

Formalization of the finite-blocklength BEC preliminaries and Polyanskiy–Poor–Verdú bounds from
Section 2 of *Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate
Feedback* (`arXiv:2507.08599v3`):

1. **BEC Block Channel Law and Erasure-Pattern Representation**: transition probability formula for
   `becChannel`, bijection via `erasureMask`, erasure-set sum for `codewordErrProb`, and fiberwise
   reduction to `binomialPMF`.
2. **Block Decoding Error and Optimal Error Properties**: bounds and attainment for `avgErrProb`,
   `maxErrProb`, `becOptAvgErrProb`, and `becOptMaxErrProb`.
3. **Polyanskiy–Poor–Verdú Achievability Upper Bound**: random-coding average-error bound and
   random-linear-code maximum-error bound at dyadic rates $r = k / n$.
4. **Polyanskiy–Poor–Verdú Converse Lower Bound**: finite-blocklength BEC converse lower bound for
   all block codes with $2^{n r} \le M$, together with `sum_range_binomialPMF` and
   `one_sub_two_rpow_le_becOptAvgErrProb`.

## Main declarations

- `Papers.arxiv_2507_08599.toReal_becChannel_apply`,
  `Papers.arxiv_2507_08599.bijOn_erasureMask`,
  `Papers.arxiv_2507_08599.codewordErrProb_eq_sum_erasureSet`,
  `Papers.arxiv_2507_08599.sum_finset_card_eq_binomialPMF`
- `Papers.arxiv_2507_08599.exists_code_avgErrProb_eq_becOptAvgErrProb`,
  `Papers.arxiv_2507_08599.exists_code_maxErrProb_eq_becOptMaxErrProb`,
  `Papers.arxiv_2507_08599.becOptAvgErrProb_le_becOptMaxErrProb`,
  `Papers.arxiv_2507_08599.becOptAvgErrProb_eq_zero_of_nonpos`,
  `Papers.arxiv_2507_08599.becOptMaxErrProb_eq_zero_of_nonpos`
- `Papers.arxiv_2507_08599.exists_code_avgErrProb_le_ppvUpperBound`,
  `Papers.arxiv_2507_08599.becOptAvgErrProb_le_ppvUpperBound`,
  `Papers.arxiv_2507_08599.exists_code_maxErrProb_le_ppvUpperBound`,
  `Papers.arxiv_2507_08599.becOptMaxErrProb_div_nat_le_ppvUpperBound`
- `Papers.arxiv_2507_08599.ppvLowerBound_le_avgErrProb`,
  `Papers.arxiv_2507_08599.ppvLowerBound_le_maxErrProb`,
  `Papers.arxiv_2507_08599.ppvLowerBound_le_becOptAvgErrProb`,
  `Papers.arxiv_2507_08599.ppvLowerBound_le_becOptMaxErrProb`,
  `Papers.arxiv_2507_08599.sum_range_binomialPMF`,
  `Papers.arxiv_2507_08599.one_sub_two_rpow_le_becOptAvgErrProb`

## Source correspondence

- `2_preliminaries_and_problem_statement.tex`:
  `\label{sec:preliminaries_and_problem_formulation}`, `\label{thm:polyanskiy_lb}`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2507_08599

/-! ### 1. BEC Block Channel Law and Erasure-Pattern Representation -/

/-- Decidability of input-output compatibility for BEC channel output sequences. -/
scoped instance instDecidableIsCompatibleOutput {n : ℕ} (x : Fin n → Bool)
    (y : Fin n → Option Bool) : Decidable (IsCompatibleOutput x y) := by
  rw [isCompatibleOutput_def]; exact inferInstance

/-- Exact pointwise formula for the $n$-fold memoryless Binary Erasure Channel transition
probability: `(becChannel n δ x y).toReal` equals $\delta^{|E(y)|} (1 - \delta)^{n - |E(y)|}$ when
`y` is compatible with `x`, and `0` otherwise. -/
theorem toReal_becChannel_apply {n : ℕ} (δ : unitInterval) (x : Fin n → Bool)
    (y : Fin n → Option Bool) :
    (becChannel n δ x y).toReal = if IsCompatibleOutput x y then
        (δ : ℝ) ^ erasureCount y * (1 - (δ : ℝ)) ^ (n - erasureCount y)
      else 0 := by
  have hprod : (becChannel n δ x y).toReal =
      ∏ i : Fin n, (becSingleChannel δ (x i) (y i)).toReal := by
    change (dmcExtend n (becSingleChannel δ) x y).toReal = _
    rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  rw [hprod]; split_ifs with hcomp
  · have hfactor : ∀ i : Fin n, (becSingleChannel δ (x i) (y i)).toReal =
        if i ∈ erasureSet y then (δ : ℝ) else 1 - (δ : ℝ) := fun i ↦ by
      rcases isCompatibleOutput_iff.mp hcomp i with hi | hi
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_erasureSet_iff.mpr hi)), hi,
          toReal_becSingleChannel_apply_none]
      · have hmem : i ∉ erasureSet y := by
          rw [mem_erasureSet_iff, hi]; exact Option.some_ne_none (x i)
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h), hi,
          toReal_becSingleChannel_apply_some_self]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← erasureCount_def]; congr 2
    have hcompl : (Finset.univ.filter fun i : Fin n ↦ i ∉ erasureSet y) = (erasureSet y)ᶜ := by
      ext i; simp
    rw [hcompl, Finset.card_compl, Fintype.card_fin, erasureCount_def]
  · rw [isCompatibleOutput_iff] at hcomp; push Not at hcomp
    obtain ⟨i, hi_none, hi_some⟩ := hcomp
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hyi : y i with
    | none => exact False.elim (hi_none hyi)
    | some b => exact toReal_becSingleChannel_apply_some_ne δ fun h ↦ hi_some (by rw [hyi, h])

/-- For any fixed input codeword `x : Fin n → Bool`, `erasureMask x` is injective. -/
theorem erasureMask_injective {n : ℕ} (x : Fin n → Bool) : Function.Injective (erasureMask x) :=
  Function.LeftInverse.injective (erasureSet_erasureMask x)

/-- For any fixed input codeword `x : Fin n → Bool`, `erasureMask x` restricts to a bijection from
`Set.univ` onto `{y : Fin n → Option Bool | IsCompatibleOutput x y}`. -/
theorem bijOn_erasureMask {n : ℕ} (x : Fin n → Bool) :
    Set.BijOn (erasureMask x) Set.univ {y : Fin n → Option Bool | IsCompatibleOutput x y} :=
  ⟨fun E _ ↦ isCompatibleOutput_erasureMask x E, (erasureMask_injective x).injOn,
    fun y hy ↦ ⟨erasureSet y, Set.mem_univ _, (isCompatibleOutput_iff_eq_erasureMask.mp hy).symm⟩⟩

/-- Erasure-pattern summation formula for the per-codeword block decoding error probability
`codewordErrProb δ C m` over all erasure subsets `E : Finset (Fin n)`. -/
theorem codewordErrProb_eq_sum_erasureSet {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) (m : Fin M) :
    codewordErrProb δ C m = ∑ E : Finset (Fin n),
        if C.decoder (erasureMask (C.encoder m) E) ≠ m then
          (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card)
        else 0 := by
  classical
  rw [codewordErrProb_def, codeWordError_def]; simp_rw [toReal_becChannel_apply]
  let S : Finset (Fin n → Option Bool) :=
    Finset.univ.filter fun y ↦ IsCompatibleOutput (C.encoder m) y
  have hsub : (∑ y : Fin n → Option Bool, if C.decoder y ≠ m then
          if IsCompatibleOutput (C.encoder m) y then
            (δ : ℝ) ^ erasureCount y * (1 - (δ : ℝ)) ^ (n - erasureCount y)
          else 0
        else 0) = ∑ y ∈ S, if C.decoder y ≠ m then
        (δ : ℝ) ^ erasureCount y * (1 - (δ : ℝ)) ^ (n - erasureCount y) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> rfl
  rw [hsub]
  refine Finset.sum_bij' (fun y _ ↦ erasureSet y) (fun E _ ↦ erasureMask (C.encoder m) E)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun E _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCompatibleOutput_erasureMask _ E⟩)
    (fun y hy ↦ (isCompatibleOutput_iff_eq_erasureMask.mp (Finset.mem_filter.mp hy).2).symm)
    (fun E _ ↦ erasureSet_erasureMask _ E) (fun y hy ↦ ?_)
  rw [(isCompatibleOutput_iff_eq_erasureMask.mp (Finset.mem_filter.mp hy).2).symm, erasureCount_def]

/-- Fiberwise grouping of a sum over erasure sets `E : Finset (Fin n)` depending only on `E.card`
into a binomial expectation weighted by `binomialPMF n δ t`. -/
theorem sum_finset_card_eq_binomialPMF (δ : unitInterval) (n : ℕ) (f : ℕ → ℝ) :
    (∑ E : Finset (Fin n), (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) * f E.card) =
      ∑ t ∈ Finset.range (n + 1), binomialPMF n δ t * f t := by
  classical
  have hmaps : ∀ E ∈ (Finset.univ : Finset (Finset (Fin n))), E.card ∈ Finset.range (n + 1) :=
    fun E _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using
      E.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hfilter : (Finset.univ.filter fun E : Finset (Fin n) ↦ E.card = t) =
      Finset.powersetCard t (Finset.univ : Finset (Fin n)) := by
    ext E; simp [Finset.mem_powersetCard]
  have hcongr : (∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) ↦ E.card = t),
        (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) * f E.card) =
      ∑ _E ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
        ((δ : ℝ) ^ t * (1 - (δ : ℝ)) ^ (n - t) * f t) := by
    rw [← hfilter]; exact Finset.sum_congr rfl fun E hE ↦ by rw [(Finset.mem_filter.mp hE).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, binomialPMF_def]; ring

/-! ### 2. Block Decoding Error and Optimal Error Properties -/

/-- Every codeword block decoding error probability `codewordErrProb δ C m` is nonnegative. -/
theorem codewordErrProb_nonneg {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) (m : Fin M) : 0 ≤ codewordErrProb δ C m := by
  rw [codewordErrProb_def]; exact codeWordError_nonneg (becSingleChannel δ) C m

/-- Every codeword block decoding error probability `codewordErrProb δ C m` is at most `1`. -/
theorem codewordErrProb_le_one {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) (m : Fin M) : codewordErrProb δ C m ≤ 1 := by
  rw [codewordErrProb_def]; exact codeWordError_le_one (becSingleChannel δ) C m

/-- The average block decoding error probability `avgErrProb δ C` is always nonnegative. -/
theorem avgErrProb_nonneg {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) : 0 ≤ avgErrProb δ C := by
  rw [avgErrProb_def, avgBlockError_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ codeWordError_nonneg _ C m) (Nat.cast_nonneg M)

/-- The maximum block decoding error probability `maxErrProb δ C` is always nonnegative. -/
theorem maxErrProb_nonneg {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) : 0 ≤ maxErrProb δ C := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [maxErrProb_def, maxBlockError_def, Set.range_eq_empty, Real.sSup_empty]
  · rw [maxErrProb_def]; exact maxBlockError_nonneg (becSingleChannel δ) C hM

/-- The maximum block decoding error probability `maxErrProb δ C` is at most `1`. -/
theorem maxErrProb_le_one {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) : maxErrProb δ C ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [maxErrProb_def, maxBlockError_def, Set.range_eq_empty, Real.sSup_empty]; exact zero_le_one
  · rw [maxErrProb_def]; exact maxBlockError_le_one (becSingleChannel δ) C hM

/-- When `0 < M`, `avgErrProb δ C ≤ maxErrProb δ C`. -/
theorem avgErrProb_le_maxErrProb {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) (hM : 0 < M) :
    avgErrProb δ C ≤ maxErrProb δ C := by
  rw [avgErrProb_def, maxErrProb_def]
  exact avgBlockError_le_maxBlockError (becSingleChannel δ) C hM

/-- The average block decoding error probability `avgErrProb δ C` is at most `1`. -/
theorem avgErrProb_le_one {n M : ℕ} (δ : unitInterval)
    (C : ChannelBlockCode Bool (Option Bool) n M) : avgErrProb δ C ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [avgErrProb_def, avgBlockError_def, Nat.cast_zero, div_zero]; exact zero_le_one
  · exact (avgErrProb_le_maxErrProb δ C hM).trans (maxErrProb_le_one δ C)
private instance instFiniteChannelBlockCode {X Y : Type*} [Finite X] [Finite Y] (n M : ℕ) :
    Finite (ChannelBlockCode X Y n M) :=
  Finite.of_injective (fun C : ChannelBlockCode X Y n M ↦ (C.encoder, C.decoder))
    (fun _ _ h ↦ ChannelBlockCode.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
private lemma defaultCode_nonempty (n M : ℕ) (hM : 0 < M) :
    Nonempty (ChannelBlockCode Bool (Option Bool) n M) :=
  ⟨{ encoder := fun _ _ ↦ false, decoder := fun _ ↦ ⟨0, hM⟩ }⟩

/-- The set of achievable average error probabilities for blocklength `n` and size `M` is finite. -/
theorem finite_range_avgErrProb (δ : unitInterval) (n M : ℕ) :
    (Set.range fun C : ChannelBlockCode Bool (Option Bool) n M ↦ avgErrProb δ C).Finite :=
  Set.finite_range _

/-- The set of achievable maximum error probabilities for blocklength `n` and size `M` is finite. -/
theorem finite_range_maxErrProb (δ : unitInterval) (n M : ℕ) :
    (Set.range fun C : ChannelBlockCode Bool (Option Bool) n M ↦ maxErrProb δ C).Finite :=
  Set.finite_range _
private lemma exists_code_eq_csInf_range (n : ℕ) (r : ℝ)
    (f : ChannelBlockCode Bool (Option Bool) n (msgCount n r) → ℝ) :
    ∃ C : ChannelBlockCode Bool (Option Bool) n (msgCount n r), f C = sInf (Set.range f) := by
  have _ : Nonempty (ChannelBlockCode Bool (Option Bool) n (msgCount n r)) :=
    defaultCode_nonempty n (msgCount n r) (msgCount_pos n r)
  have hfin : (Set.range f).Finite := Set.finite_range f; let s : Finset ℝ := hfin.toFinset
  have hs_ne : s.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr (Set.range_nonempty f)
  have hmin_mem : s.min' hs_ne ∈ Set.range f :=
    (Set.Finite.mem_toFinset hfin).mp (Finset.min'_mem s hs_ne)
  have hleast : IsLeast (Set.range f) (s.min' hs_ne) :=
    ⟨hmin_mem, fun _ ha ↦ Finset.min'_le s _ ((Set.Finite.mem_toFinset hfin).mpr ha)⟩
  rw [hleast.csInf_eq]; exact hmin_mem

/-- The minimum average block error probability `becOptAvgErrProb δ n r` is attained by a concrete
block code of message count `msgCount n r`. -/
theorem exists_code_avgErrProb_eq_becOptAvgErrProb (δ : unitInterval) (n : ℕ) (r : ℝ) :
    ∃ C : ChannelBlockCode Bool (Option Bool) n (msgCount n r),
      avgErrProb δ C = becOptAvgErrProb δ n r := by
  rw [becOptAvgErrProb_def]; exact exists_code_eq_csInf_range n r (avgErrProb δ)

/-- The minimum maximum block error probability `becOptMaxErrProb δ n r` is attained by a concrete
block code of message count `msgCount n r`. -/
theorem exists_code_maxErrProb_eq_becOptMaxErrProb (δ : unitInterval) (n : ℕ) (r : ℝ) :
    ∃ C : ChannelBlockCode Bool (Option Bool) n (msgCount n r),
      maxErrProb δ C = becOptMaxErrProb δ n r := by
  rw [becOptMaxErrProb_def]; exact exists_code_eq_csInf_range n r (maxErrProb δ)

/-- Every code `C` of message count `msgCount n r` satisfies
`becOptAvgErrProb δ n r ≤ avgErrProb δ C`. -/
theorem becOptAvgErrProb_le_avgErrProb (δ : unitInterval) (n : ℕ) (r : ℝ)
    (C : ChannelBlockCode Bool (Option Bool) n (msgCount n r)) :
    becOptAvgErrProb δ n r ≤ avgErrProb δ C := by
  rw [becOptAvgErrProb_def]
  exact csInf_le ⟨0, by rintro _ ⟨C', rfl⟩; exact avgErrProb_nonneg δ C'⟩ ⟨C, rfl⟩

/-- Every code `C` of message count `msgCount n r` satisfies
`becOptMaxErrProb δ n r ≤ maxErrProb δ C`. -/
theorem becOptMaxErrProb_le_maxErrProb (δ : unitInterval) (n : ℕ) (r : ℝ)
    (C : ChannelBlockCode Bool (Option Bool) n (msgCount n r)) :
    becOptMaxErrProb δ n r ≤ maxErrProb δ C := by
  rw [becOptMaxErrProb_def]
  exact csInf_le ⟨0, by rintro _ ⟨C', rfl⟩; exact maxErrProb_nonneg δ C'⟩ ⟨C, rfl⟩

/-- The minimum average block error probability `becOptAvgErrProb δ n r` is nonnegative. -/
theorem becOptAvgErrProb_nonneg (δ : unitInterval) (n : ℕ) (r : ℝ) :
    0 ≤ becOptAvgErrProb δ n r := by
  obtain ⟨C, hC⟩ := exists_code_avgErrProb_eq_becOptAvgErrProb δ n r
  rw [← hC]; exact avgErrProb_nonneg δ C

/-- `becOptAvgErrProb δ n r ≤ becOptMaxErrProb δ n r` for all `δ`, `n`, and `r`. -/
theorem becOptAvgErrProb_le_becOptMaxErrProb (δ : unitInterval) (n : ℕ) (r : ℝ) :
    becOptAvgErrProb δ n r ≤ becOptMaxErrProb δ n r := by
  obtain ⟨C, hC⟩ := exists_code_maxErrProb_eq_becOptMaxErrProb δ n r; rw [← hC]
  exact (becOptAvgErrProb_le_avgErrProb δ n r C).trans
    (avgErrProb_le_maxErrProb δ C (msgCount_pos n r))

/-- The minimum maximum block error probability `becOptMaxErrProb δ n r` is at most `1`. -/
theorem becOptMaxErrProb_le_one (δ : unitInterval) (n : ℕ) (r : ℝ) :
    becOptMaxErrProb δ n r ≤ 1 := by
  obtain ⟨C, hC⟩ := exists_code_maxErrProb_eq_becOptMaxErrProb δ n r
  rw [← hC]; exact maxErrProb_le_one δ C

/-- The minimum average block error probability `becOptAvgErrProb δ n r` is at most `1`. -/
theorem becOptAvgErrProb_le_one (δ : unitInterval) (n : ℕ) (r : ℝ) :
    becOptAvgErrProb δ n r ≤ 1 :=
  (becOptAvgErrProb_le_becOptMaxErrProb δ n r).trans (becOptMaxErrProb_le_one δ n r)

/-- When the rate satisfies `r ≤ 0`, the message count `msgCount n r` equals `1`. -/
theorem msgCount_eq_one_of_nonpos (n : ℕ) {r : ℝ} (hr : r ≤ 0) : msgCount n r = 1 := by
  rw [msgCount_def]
  have hpow : (2 : ℝ) ^ ((n : ℝ) * r) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hr)
  exact max_eq_left (Nat.ceil_le.mpr (by simpa using hpow))

/-- At any nonpositive rate `r ≤ 0`, `becOptMaxErrProb δ n r = 0`. -/
theorem becOptMaxErrProb_eq_zero_of_nonpos (δ : unitInterval) (n : ℕ) {r : ℝ} (hr : r ≤ 0) :
    becOptMaxErrProb δ n r = 0 := by
  have hM1 : msgCount n r = 1 := msgCount_eq_one_of_nonpos n hr
  have hsub : Subsingleton (Fin (msgCount n r)) := by rw [hM1]; infer_instance
  obtain ⟨C⟩ := defaultCode_nonempty n (msgCount n r) (msgCount_pos n r)
  have hmax0 : maxErrProb δ C = 0 := by
    refine le_antisymm ?_ (maxErrProb_nonneg δ C)
    rw [maxErrProb_def, (maxBlockError_le_iff (becSingleChannel δ) C (msgCount_pos n r))]; intro m
    rw [codeWordError_def, Finset.sum_eq_zero fun y _ ↦ by simp [Subsingleton.elim (C.decoder y) m]]
  exact le_antisymm ((becOptMaxErrProb_le_maxErrProb δ n r C).trans_eq hmax0)
    ((becOptAvgErrProb_nonneg δ n r).trans (becOptAvgErrProb_le_becOptMaxErrProb δ n r))

/-- At any nonpositive rate `r ≤ 0`, `becOptAvgErrProb δ n r = 0`. -/
theorem becOptAvgErrProb_eq_zero_of_nonpos (δ : unitInterval) (n : ℕ) {r : ℝ} (hr : r ≤ 0) :
    becOptAvgErrProb δ n r = 0 := le_antisymm ((becOptAvgErrProb_le_becOptMaxErrProb δ n r).trans_eq
    (becOptMaxErrProb_eq_zero_of_nonpos δ n hr)) (becOptAvgErrProb_nonneg δ n r)

/-! ### 3. Polyanskiy–Poor–Verdú Achievability Upper Bound -/

/-- Representation of `ppvUpperBound` in terms of `binomialPMF`. -/
theorem ppvUpperBound_eq_sum_binomialPMF (δ : unitInterval) (n : ℕ) (r : ℝ) :
    ppvUpperBound δ n r = ∑ t ∈ Finset.range (n + 1),
        binomialPMF n δ t * (2 : ℝ) ^ (-max ((n : ℝ) * (1 - r) - (t : ℝ)) 0) := by
  rw [ppvUpperBound_def]; exact Finset.sum_congr rfl fun t _ ↦ by rw [binomialPMF_def]
private lemma ppvUpperBound_eq_sum_finset (δ : unitInterval) (n : ℕ) (r : ℝ) :
    ppvUpperBound δ n r = ∑ E : Finset (Fin n), (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) *
        (2 : ℝ) ^ (-max ((n : ℝ) * (1 - r) - (E.card : ℝ)) 0) := by
  rw [ppvUpperBound_eq_sum_binomialPMF, ← sum_finset_card_eq_binomialPMF δ n
    (fun t : ℕ ↦ (2 : ℝ) ^ (-max ((n : ℝ) * (1 - r) - (t : ℝ)) 0))]
private def compatDecoder {n M : ℕ} (hM : 0 < M) (e : Fin M → (Fin n → Bool))
    (y : Fin n → Option Bool) : Fin M :=
  if h : ∃ m : Fin M, IsCompatibleOutput (e m) y then Classical.choose h else ⟨0, hM⟩
private def compatCode {n M : ℕ} (hM : 0 < M) (e : Fin M → (Fin n → Bool)) :
    ChannelBlockCode Bool (Option Bool) n M := ⟨e, compatDecoder hM e⟩
private lemma exists_ne_agree_of_compatDecoder_ne {n M : ℕ} (hM : 0 < M)
    (e : Fin M → (Fin n → Bool)) (m : Fin M) (E : Finset (Fin n))
    (hne : (compatCode hM e).decoder (erasureMask (e m) E) ≠ m) :
    ∃ m' ∈ Finset.univ.erase m, ∀ i ∈ Eᶜ, e m' i = e m i := by
  have hex : ∃ m' : Fin M, IsCompatibleOutput (e m') (erasureMask (e m) E) :=
    ⟨m, isCompatibleOutput_erasureMask (e m) E⟩
  let m' : Fin M := Classical.choose hex
  have hm'_eq : (compatCode hM e).decoder (erasureMask (e m) E) = m' := by
    change compatDecoder hM e (erasureMask (e m) E) = m'
    dsimp only [compatDecoder, m']; simp only [hex, ↓reduceDIte]
  have hm'_comp : IsCompatibleOutput (e m') (erasureMask (e m) E) := Classical.choose_spec hex
  refine ⟨m', Finset.mem_erase.mpr ⟨hm'_eq ▸ hne, Finset.mem_univ m'⟩, fun i hi ↦ ?_⟩
  have hiE : i ∉ E := Finset.mem_compl.mp hi
  rcases isCompatibleOutput_iff.mp hm'_comp i with hnone | hsome
  · simp [erasureMask_apply, hiE] at hnone
  · simpa [erasureMask_apply, hiE] using hsome.symm
private def agreeEquiv {n M : ℕ} (E : Finset (Fin n)) {m m' : Fin M} (hm' : m' ≠ m) :
    {e : Fin M → (Fin n → Bool) // ∀ i ∈ Eᶜ, e m' i = e m i} × ({i : Fin n // i ∈ Eᶜ} → Bool) ≃
      (Fin M → (Fin n → Bool)) where
  toFun p := Function.update p.1.1 m' (fun i ↦ if hi : i ∈ Eᶜ then p.2 ⟨i, hi⟩ else p.1.1 m' i)
  invFun e' := (⟨Function.update e' m' (fun i ↦ if i ∈ Eᶜ then e' m i else e' m' i), fun i hi ↦ by
      rw [Function.update_self, Function.update_of_ne hm'.symm,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)]⟩, fun i ↦ e' m' i.1)
  left_inv := by
    rintro ⟨⟨e, he⟩, v⟩
    refine Prod.ext (Subtype.ext (funext fun x ↦ funext fun i ↦ ?_)) (funext fun i ↦ ?_)
    · dsimp only; by_cases hx : x = m'
      · subst hx; rw [Function.update_self, Function.update_of_ne hm'.symm]
        by_cases hi : i ∈ Eᶜ
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi), he i hi]
        · simp only [hi, ↓reduceIte, ↓reduceDIte, Function.update_self]
      · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    · dsimp only; simp only [Function.update_self, i.2, ↓reduceDIte]
  right_inv e' := by
    funext x i; dsimp only; by_cases hx : x = m'
    · subst hx
      by_cases hi : i ∈ Eᶜ <;> simp only [hi, ↓reduceIte, ↓reduceDIte, Function.update_self]
    · rw [Function.update_of_ne hx, Function.update_of_ne hx]
private lemma card_compl_fun_bool {n : ℕ} (E : Finset (Fin n)) :
    Fintype.card ({i : Fin n // i ∈ Eᶜ} → Bool) = 2 ^ (n - E.card) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
private lemma card_filter_agree_mul_two_pow {n M : ℕ} (E : Finset (Fin n)) {m m' : Fin M}
    (hm' : m' ≠ m) :
    ((Finset.univ.filter fun e : Fin M → (Fin n → Bool) ↦ ∀ i ∈ Eᶜ, e m' i = e m i).card : ℝ) *
        (2 : ℝ) ^ (n - E.card) = (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) := by
  have hcard := Fintype.card_congr (agreeEquiv E hm')
  rw [Fintype.card_prod, Fintype.card_subtype, card_compl_fun_bool] at hcard
  exact_mod_cast hcard
private lemma card_le_card_mul_rpow_neg_max {α β : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (r : ℝ) (E : Finset (Fin n)) (bad : Finset α) (idx : Finset β)
    (fib : β → Finset α) (hsub : bad ⊆ idx.biUnion fib)
    (hidx : (idx.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r))
    (hfib : ∀ b ∈ idx, ((fib b).card : ℝ) * (2 : ℝ) ^ (n - E.card) = (Fintype.card α : ℝ)) :
    (bad.card : ℝ) ≤
      (Fintype.card α : ℝ) * (2 : ℝ) ^ (-max ((n : ℝ) * (1 - r) - (E.card : ℝ)) 0) := by
  rcases le_total ((n : ℝ) * (1 - r) - (E.card : ℝ)) 0 with hle | hge
  · rw [max_eq_right hle, neg_zero, Real.rpow_zero, mul_one]; exact_mod_cast Finset.card_le_univ bad
  · rw [max_eq_left hge, ← mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n - E.card))]
    have hcard_le : (bad.card : ℝ) ≤ ∑ b ∈ idx, ((fib b).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (bad.card : ℝ) * (2 : ℝ) ^ (n - E.card)
        ≤ (∑ b ∈ idx, ((fib b).card : ℝ)) * (2 : ℝ) ^ (n - E.card) := by gcongr
      _ = ∑ _b ∈ idx, (Fintype.card α : ℝ) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl hfib
      _ = (idx.card : ℝ) * (Fintype.card α : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * r) * (Fintype.card α : ℝ) := by gcongr
      _ = (Fintype.card α : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (1 - r) - (E.card : ℝ))) *
            (2 : ℝ) ^ (n - E.card) := by
          have hcard_le_n : E.card ≤ n := by simpa [Fintype.card_fin] using E.card_le_univ
          rw [mul_comm ((2 : ℝ) ^ ((n : ℝ) * r)), mul_assoc,
            ← Real.rpow_natCast (2 : ℝ) (n - E.card), ← Real.rpow_add two_pos,
            Nat.cast_sub hcard_le_n]; congr 2; ring
private lemma card_filter_compatDecoder_ne_le {n : ℕ} (r : ℝ)
    (m : Fin (msgCount n r)) (E : Finset (Fin n)) :
    ((Finset.univ.filter fun e : Fin (msgCount n r) → (Fin n → Bool) ↦
        (compatCode (msgCount_pos n r) e).decoder (erasureMask (e m) E) ≠ m).card : ℝ) ≤
      (Fintype.card (Fin (msgCount n r) → (Fin n → Bool)) : ℝ) *
        (2 : ℝ) ^ (-max ((n : ℝ) * (1 - r) - (E.card : ℝ)) 0) := by
  classical
  refine card_le_card_mul_rpow_neg_max r E _ (Finset.univ.erase m)
    (fun m' ↦ Finset.univ.filter fun e ↦ ∀ i ∈ Eᶜ, e m' i = e m i)
    (fun e he ↦ ?_) ?_ (fun m' hm' ↦ card_filter_agree_mul_two_pow E (Finset.ne_of_mem_erase hm'))
  · rw [Finset.mem_biUnion]
    obtain ⟨m', hm', hagree⟩ :=
      exists_ne_agree_of_compatDecoder_ne (msgCount_pos n r) e m E (Finset.mem_filter.mp he).2
    exact ⟨m', hm', Finset.mem_filter.mpr ⟨Finset.mem_univ e, hagree⟩⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    exact msgCount_sub_one_le_rpow n r

/-- **Polyanskiy–Poor–Verdú random-coding achievability bound (average error)**: for any erasure
probability `δ`, blocklength `n`, and rate `r`, there exists a block code `C` of message count
`msgCount n r` with `avgErrProb δ C ≤ ppvUpperBound δ n r`. -/
theorem exists_code_avgErrProb_le_ppvUpperBound (δ : unitInterval) (n : ℕ) (r : ℝ) :
    ∃ C : ChannelBlockCode Bool (Option Bool) n (msgCount n r),
      avgErrProb δ C ≤ ppvUpperBound δ n r := by
  classical
  let M := msgCount n r; have hM : 0 < M := msgCount_pos n r
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM; let Enc := Fin M → (Fin n → Bool)
  have _ : Nonempty Enc := ⟨fun _ _ ↦ false⟩
  have hsum_le : (∑ e : Enc, avgErrProb δ (compatCode hM e)) ≤ ∑ _e : Enc, ppvUpperBound δ n r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : (∑ e : Enc, avgErrProb δ (compatCode hM e)) =
        (∑ m : Fin M, ∑ E : Finset (Fin n), (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) *
          ((Finset.univ.filter fun e : Enc ↦
            (compatCode hM e).decoder (erasureMask (e m) E) ≠ m).card : ℝ)) / (M : ℝ) := by
      simp_rw [avgErrProb_def, avgBlockError_def, ← Finset.sum_div, ← codewordErrProb_def,
        codewordErrProb_eq_sum_erasureSet]
      congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm]; rfl
    rw [h1, div_le_iff₀ hM_r]
    calc (∑ m : Fin M, ∑ E : Finset (Fin n), (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) *
            ((Finset.univ.filter fun e : Enc ↦
              (compatCode hM e).decoder (erasureMask (e m) E) ≠ m).card : ℝ))
        ≤ ∑ _m : Fin M, ∑ E : Finset (Fin n), (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) *
            ((Fintype.card Enc : ℝ) * (2 : ℝ) ^ (-max ((n : ℝ) * (1 - r) - (E.card : ℝ)) 0)) := by
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun E _ ↦
            mul_le_mul_of_nonneg_left (card_filter_compatDecoder_ne_le r m E) ?_
          have h1 : 0 ≤ (δ : ℝ) := δ.2.1; have h2 : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr δ.2.2
          positivity
      _ = (Fintype.card Enc : ℝ) * ppvUpperBound δ n r * (M : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ppvUpperBound_eq_sum_finset, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨e, _, he⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_le
  exact ⟨compatCode hM e, he⟩

/-- **Polyanskiy–Poor–Verdú random-coding achievability bound (`becOptAvgErrProb`)**:
`becOptAvgErrProb δ n r ≤ ppvUpperBound δ n r` for all `δ`, `n`, and `r`. -/
theorem becOptAvgErrProb_le_ppvUpperBound (δ : unitInterval) (n : ℕ) (r : ℝ) :
    becOptAvgErrProb δ n r ≤ ppvUpperBound δ n r := by
  obtain ⟨C, hC⟩ := exists_code_avgErrProb_le_ppvUpperBound δ n r
  exact (becOptAvgErrProb_le_avgErrProb δ n r C).trans hC
private def msgVecEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) := Fintype.equivOfCardEq (by simp)
private def linearEncoder {n k : ℕ} (G : Fin n → (Fin k → ZMod 2)) :
    Fin (2 ^ k) → (Fin n → Bool) := fun m i ↦ decide ((∑ j : Fin k, msgVecEquiv k m j * G i j) = 1)
private lemma zmod2_decide_eq_one_inj {a b : ZMod 2} :
    (decide (a = 1) = decide (b = 1)) ↔ a = b := by revert a b; decide
private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by revert a ha; decide
private def genKernelEquiv {n k : ℕ} (E : Finset (Fin n)) {w : Fin k → ZMod 2} {j₀ : Fin k}
    (hw : w j₀ = 1) :
    {G : Fin n → (Fin k → ZMod 2) // ∀ i ∈ Eᶜ, (∑ j : Fin k, w j * G i j) = 0} ×
        ({i : Fin n // i ∈ Eᶜ} → ZMod 2) ≃ (Fin n → (Fin k → ZMod 2)) where
  toFun p i := if hi : i ∈ Eᶜ then Function.update (p.1.1 i) j₀ (p.2 ⟨i, hi⟩) else p.1.1 i
  invFun G' := (⟨fun i ↦ if i ∈ Eᶜ then
        Function.update (G' i) j₀ (-∑ j ∈ Finset.univ.erase j₀, w j * G' i j)
      else G' i, fun i hi ↦ by
        dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self, hw, one_mul]
        have hsum : (∑ j ∈ Finset.univ.erase j₀,
            w j * Function.update (G' i) j₀ (-∑ l ∈ Finset.univ.erase j₀, w l * G' i l) j) =
            ∑ j ∈ Finset.univ.erase j₀, w j * G' i j := Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hsum, neg_add_cancel]⟩, fun i ↦ G' i.1 j₀)
  left_inv := by
    rintro ⟨⟨G, hG⟩, v⟩
    refine Prod.ext (Subtype.ext (funext fun i ↦ funext fun j ↦ ?_)) (funext fun i ↦ ?_)
    · dsimp only; by_cases hi : i ∈ Eᶜ
      · simp only [hi, ↓reduceIte, ↓reduceDIte, Function.update_idem]
        have hsum : (∑ l ∈ Finset.univ.erase j₀, w l * Function.update (G i) j₀ (v ⟨i, hi⟩) l) =
            ∑ l ∈ Finset.univ.erase j₀, w l * G i l := Finset.sum_congr rfl fun l hl ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        have hGi : G i j₀ = -∑ l ∈ Finset.univ.erase j₀, w l * G i l := by
          have h0 := hG i hi
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hw, one_mul] at h0
          exact eq_neg_of_add_eq_zero_left h0
        rw [hsum, ← hGi, Function.update_eq_self]
      · simp only [hi, ↓reduceIte, ↓reduceDIte]
    · dsimp only; simp only [i.2, ↓reduceDIte, Function.update_self]
  right_inv G' := by funext i j; dsimp only; by_cases hi : i ∈ Eᶜ <;> simp [hi]
private lemma card_filter_genKernel_mul_two_pow {n k : ℕ} (E : Finset (Fin n))
    {w : Fin k → ZMod 2} (hw : w ≠ 0) :
    ((Finset.univ.filter fun G : Fin n → (Fin k → ZMod 2) ↦
        ∀ i ∈ Eᶜ, (∑ j : Fin k, w j * G i j) = 0).card : ℝ) * (2 : ℝ) ^ (n - E.card) =
      (Fintype.card (Fin n → (Fin k → ZMod 2)) : ℝ) := by
  have hex : ∃ j₀ : Fin k, w j₀ ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  have hcard := Fintype.card_congr (genKernelEquiv E (zmod2_eq_one_of_ne_zero hj₀))
  have hcompl : Fintype.card ({i : Fin n // i ∈ Eᶜ} → ZMod 2) = 2 ^ (n - E.card) := by
    rw [Fintype.card_fun, ZMod.card 2, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  rw [Fintype.card_prod, Fintype.card_subtype, hcompl] at hcard
  exact_mod_cast hcard
private def kernelBad {n k : ℕ} (G : Fin n → (Fin k → ZMod 2)) (E : Finset (Fin n)) : Prop :=
  ∃ w ∈ (Finset.univ : Finset (Fin k → ZMod 2)).erase 0, ∀ i ∈ Eᶜ, (∑ j : Fin k, w j * G i j) = 0
private instance instDecidableKernelBad {n k : ℕ} (G : Fin n → (Fin k → ZMod 2))
    (E : Finset (Fin n)) : Decidable (kernelBad G E) := by unfold kernelBad; exact inferInstance
private lemma maxErrProb_linearCode_le_sum_kernelBad {n k : ℕ} (δ : unitInterval)
    (G : Fin n → (Fin k → ZMod 2)) :
    maxErrProb δ (compatCode (pow_pos Nat.zero_lt_two k) (linearEncoder G)) ≤ ∑ E : Finset (Fin n),
        if kernelBad G E then (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) else 0 := by
  have hM : 0 < 2 ^ k := pow_pos Nat.zero_lt_two k
  rw [maxErrProb_def, (maxBlockError_le_iff (becSingleChannel δ) _ hM)]
  intro m; rw [← codewordErrProb_def, codewordErrProb_eq_sum_erasureSet]
  refine Finset.sum_le_sum fun E _ ↦ ?_
  change (if (compatCode hM (linearEncoder G)).decoder (erasureMask (linearEncoder G m) E) ≠ m then
      (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) else 0) ≤ _
  by_cases hne :
      (compatCode hM (linearEncoder G)).decoder (erasureMask (linearEncoder G m) E) ≠ m
  · have hbad : kernelBad G E := by
      obtain ⟨m', hm', hagree⟩ := exists_ne_agree_of_compatDecoder_ne hM (linearEncoder G) m E hne
      let w : Fin k → ZMod 2 := msgVecEquiv k m' - msgVecEquiv k m
      have hw_ne : w ≠ 0 :=
        sub_ne_zero.mpr ((msgVecEquiv k).injective.ne (Finset.ne_of_mem_erase hm'))
      refine ⟨w, Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_univ w⟩, fun i hi ↦ ?_⟩
      have hi_eq := zmod2_decide_eq_one_inj.mp (hagree i hi)
      dsimp only [w, Pi.sub_apply]; simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hi_eq
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hne),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hbad)]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]; split_ifs
    · have h1 : 0 ≤ (δ : ℝ) := δ.2.1; have h2 : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr δ.2.2
      positivity
    · exact le_rfl
private lemma card_filter_kernelBad_le {n k : ℕ} (hn : 0 < n) (E : Finset (Fin n)) :
    ((Finset.univ.filter fun G : Fin n → (Fin k → ZMod 2) ↦ kernelBad G E).card : ℝ) ≤
      (Fintype.card (Fin n → (Fin k → ZMod 2)) : ℝ) *
        (2 : ℝ) ^ (-max ((n : ℝ) * (1 - (k : ℝ) / (n : ℝ)) - (E.card : ℝ)) 0) := by
  classical
  refine card_le_card_mul_rpow_neg_max ((k : ℝ) / (n : ℝ)) E _
    ((Finset.univ : Finset (Fin k → ZMod 2)).erase 0)
    (fun w ↦ Finset.univ.filter fun G ↦ ∀ i ∈ Eᶜ, (∑ j : Fin k, w j * G i j) = 0)
    (fun G hG ↦ ?_) ?_
    (fun w hw ↦ card_filter_genKernel_mul_two_pow E (Finset.ne_of_mem_erase hw))
  · rw [Finset.mem_biUnion]
    obtain ⟨w, hw, hsum⟩ := (Finset.mem_filter.mp hG).2
    exact ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hsum⟩⟩
  · have hle_nat : ((Finset.univ : Finset (Fin k → ZMod 2)).erase 0).card ≤
        Fintype.card (Fin k → ZMod 2) := Finset.card_le_univ _
    rw [Fintype.card_fun, ZMod.card 2, Fintype.card_fin] at hle_nat
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ ((n : ℝ) * ((k : ℝ) / (n : ℝ))) := by
      rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne', Real.rpow_natCast]
    rw [← hpow]; exact_mod_cast hle_nat

/-- **Polyanskiy–Poor–Verdú achievability bound (maximum error at dyadic rates)**: for any erasure
probability `δ`, blocklength `n > 0`, and dimension `k`, there exists a `(n, 2 ^ k, ε)` BEC block
code `C` satisfying `maxErrProb δ C ≤ ppvUpperBound δ n (k / n)`. -/
theorem exists_code_maxErrProb_le_ppvUpperBound (δ : unitInterval) (n k : ℕ) (hn : 0 < n) :
    ∃ C : ChannelBlockCode Bool (Option Bool) n (2 ^ k), IsBECCode δ (maxErrProb δ C) C ∧
        maxErrProb δ C ≤ ppvUpperBound δ n ((k : ℝ) / (n : ℝ)) := by
  classical
  have hM : 0 < 2 ^ k := pow_pos Nat.zero_lt_two k; let Gen := Fin n → (Fin k → ZMod 2)
  have _ : Nonempty Gen := ⟨fun _ _ ↦ 0⟩
  have hsum_le : (∑ G : Gen, maxErrProb δ (compatCode hM (linearEncoder G))) ≤
      ∑ _G : Gen, ppvUpperBound δ n ((k : ℝ) / (n : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (∑ G : Gen, maxErrProb δ (compatCode hM (linearEncoder G)))
        ≤ ∑ G : Gen, ∑ E : Finset (Fin n),
            if kernelBad G E then (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) else 0 :=
          Finset.sum_le_sum fun G _ ↦ maxErrProb_linearCode_le_sum_kernelBad δ G
      _ = ∑ E : Finset (Fin n), (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) *
            ((Finset.univ.filter fun G : Gen ↦ kernelBad G E).card : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
      _ ≤ ∑ E : Finset (Fin n), (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) *
            ((Fintype.card Gen : ℝ) *
              (2 : ℝ) ^ (-max ((n : ℝ) * (1 - (k : ℝ) / (n : ℝ)) - (E.card : ℝ)) 0)) := by
          refine Finset.sum_le_sum fun E _ ↦
            mul_le_mul_of_nonneg_left (card_filter_kernelBad_le hn E) ?_
          have h1 : 0 ≤ (δ : ℝ) := δ.2.1; have h2 : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr δ.2.2
          positivity
      _ = (Fintype.card Gen : ℝ) * ppvUpperBound δ n ((k : ℝ) / (n : ℝ)) := by
          rw [ppvUpperBound_eq_sum_finset, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨G, _, hG⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_le
  exact ⟨compatCode hM (linearEncoder G), ⟨hM, rfl⟩, hG⟩

/-- **Polyanskiy–Poor–Verdú achievability bound (`becOptMaxErrProb` at dyadic rates)**: for `0 < n`,
`becOptMaxErrProb δ n (k / n) ≤ ppvUpperBound δ n (k / n)`. -/
theorem becOptMaxErrProb_div_nat_le_ppvUpperBound (δ : unitInterval) (n k : ℕ) (hn : 0 < n) :
    becOptMaxErrProb δ n ((k : ℝ) / (n : ℝ)) ≤ ppvUpperBound δ n ((k : ℝ) / (n : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_code_maxErrProb_le_ppvUpperBound δ n k hn
  rw [becOptMaxErrProb_def, msgCount_div_nat n k hn]
  exact (csInf_le ⟨0, by rintro _ ⟨C', rfl⟩; exact maxErrProb_nonneg δ C'⟩
    (Set.mem_range_self C)).trans hC

/-! ### 4. Polyanskiy–Poor–Verdú Converse Lower Bound -/

/-- Representation of `ppvLowerBound` in terms of `binomialPMF`. -/
theorem ppvLowerBound_eq_sum_binomialPMF (δ : unitInterval) (n : ℕ) (r : ℝ) :
    ppvLowerBound δ n r = ∑ t ∈ Finset.Ico (⌊(n : ℝ) * (1 - r)⌋₊ + 1) (n + 1),
        binomialPMF n δ t * (1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ t) := by
  rw [ppvLowerBound_def]; exact Finset.sum_congr rfl fun t _ ↦ by rw [binomialPMF_def]
private lemma card_filter_decoder_eq_le_two_pow {n M : ℕ}
    (C : ChannelBlockCode Bool (Option Bool) n M) (E : Finset (Fin n)) :
    (Finset.univ.filter fun m : Fin M ↦
      C.decoder (erasureMask (C.encoder m) E) = m).card ≤ 2 ^ (n - E.card) := by
  let S : Finset (Fin M) :=
    Finset.univ.filter fun m : Fin M ↦ C.decoder (erasureMask (C.encoder m) E) = m
  let rest : Fin M → ({i : Fin n // i ∈ Eᶜ} → Bool) := fun m i ↦ C.encoder m i.1
  have hinj : Set.InjOn rest S := fun m₁ hm₁ m₂ hm₂ hrest ↦ by
    have hmask : erasureMask (C.encoder m₁) E = erasureMask (C.encoder m₂) E := by
      ext i; by_cases hi : i ∈ E
      · simp [erasureMask_apply, hi]
      · have hbit : C.encoder m₁ i = C.encoder m₂ i :=
          congrFun hrest ⟨i, Finset.mem_compl.mpr hi⟩
        simp [erasureMask_apply, hi, hbit]
    rw [← (Finset.mem_filter.mp hm₁).2, ← (Finset.mem_filter.mp hm₂).2, hmask]
  exact (Finset.card_le_card_of_injOn rest (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
    (card_compl_fun_bool E)
private lemma sum_range_binomialPMF_max_sub_le_avgErrProb (δ : unitInterval) {n M : ℕ}
    (hM : 0 < M) {r : ℝ} (hr : (2 : ℝ) ^ ((n : ℝ) * r) ≤ (M : ℝ))
    (C : ChannelBlockCode Bool (Option Bool) n M) :
    (∑ t ∈ Finset.range (n + 1),
        binomialPMF n δ t * max 0 (1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ t)) ≤
      avgErrProb δ C := by
  classical
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM; rw [← sum_finset_card_eq_binomialPMF δ n
    (fun t : ℕ ↦ max 0 (1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ t))]
  have havg : avgErrProb δ C =
      ∑ E : Finset (Fin n), (δ : ℝ) ^ E.card * (1 - (δ : ℝ)) ^ (n - E.card) *
        (((Finset.univ.filter fun m : Fin M ↦
          C.decoder (erasureMask (C.encoder m) E) ≠ m).card : ℝ) / (M : ℝ)) := by
    rw [avgErrProb_def, avgBlockError_def]
    simp_rw [← codewordErrProb_def, codewordErrProb_eq_sum_erasureSet]
    rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
  rw [havg]
  refine Finset.sum_le_sum fun E _ ↦ mul_le_mul_of_nonneg_left (max_le (by positivity) ?_) ?_
  · let good := Finset.univ.filter fun m : Fin M ↦ C.decoder (erasureMask (C.encoder m) E) = m
    let bad := Finset.univ.filter fun m : Fin M ↦ C.decoder (erasureMask (C.encoder m) E) ≠ m
    have hpart_r : (good.card : ℝ) + (bad.card : ℝ) = (M : ℝ) := by
      exact_mod_cast (by
        simpa [good, bad, Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
            (p := fun m : Fin M ↦ C.decoder (erasureMask (C.encoder m) E) = m) :
        good.card + bad.card = M)
    have hgood_le : (good.card : ℝ) ≤ (2 : ℝ) ^ (n - E.card) := by
      exact_mod_cast card_filter_decoder_eq_le_two_pow C E
    have hbad_ge : (M : ℝ) - (2 : ℝ) ^ (n - E.card) ≤ (bad.card : ℝ) := by linarith
    have hcard_le_n : E.card ≤ n := by simpa [Fintype.card_fin] using E.card_le_univ
    have hpow_ratio : (2 : ℝ) ^ (n - E.card) / (M : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ E.card := by
      refine (div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos two_pos _) hr).trans_eq ?_
      rw [← Real.rpow_natCast (2 : ℝ) (n - E.card), ← Real.rpow_natCast (2 : ℝ) E.card,
        ← Real.rpow_sub two_pos, ← Real.rpow_sub two_pos, Nat.cast_sub hcard_le_n]
      congr 1; ring
    calc 1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ E.card
        ≤ 1 - (2 : ℝ) ^ (n - E.card) / (M : ℝ) := by linarith
      _ = ((M : ℝ) - (2 : ℝ) ^ (n - E.card)) / (M : ℝ) := by rw [sub_div, div_self hM_r.ne']
      _ ≤ (bad.card : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right hbad_ge hM_r.le
  · have h1 : 0 ≤ (δ : ℝ) := δ.2.1; have h2 : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr δ.2.2
    positivity

/-- **Polyanskiy–Poor–Verdú converse lower bound (average error)**: for any block code `C` of
blocklength `n` and codebook size `M > 0` with `2 ^ (n * r) ≤ M`,
`ppvLowerBound δ n r ≤ avgErrProb δ C`. -/
theorem ppvLowerBound_le_avgErrProb (δ : unitInterval) {n M : ℕ} (hM : 0 < M) {r : ℝ}
    (hr : (2 : ℝ) ^ ((n : ℝ) * r) ≤ (M : ℝ))
    (C : ChannelBlockCode Bool (Option Bool) n M) :
    ppvLowerBound δ n r ≤ avgErrProb δ C := by
  refine ( ?_ : ppvLowerBound δ n r ≤ ∑ t ∈ Finset.range (n + 1),
        binomialPMF n δ t * max 0 (1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ t)).trans
    (sum_range_binomialPMF_max_sub_le_avgErrProb δ hM hr C)
  rw [ppvLowerBound_eq_sum_binomialPMF]
  have hsub : Finset.Ico (⌊(n : ℝ) * (1 - r)⌋₊ + 1) (n + 1) ⊆ Finset.range (n + 1) :=
    fun _ ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
  refine (Finset.sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_left (le_max_right 0 _) (binomialPMF_nonneg n δ t)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
    mul_nonneg (binomialPMF_nonneg n δ t) (le_max_left 0 _)

/-- **Polyanskiy–Poor–Verdú converse lower bound (maximum error)**: for any block code `C` of
blocklength `n` and codebook size `M > 0` with `2 ^ (n * r) ≤ M`,
`ppvLowerBound δ n r ≤ maxErrProb δ C`. -/
theorem ppvLowerBound_le_maxErrProb (δ : unitInterval) {n M : ℕ} (hM : 0 < M) {r : ℝ}
    (hr : (2 : ℝ) ^ ((n : ℝ) * r) ≤ (M : ℝ))
    (C : ChannelBlockCode Bool (Option Bool) n M) :
    ppvLowerBound δ n r ≤ maxErrProb δ C :=
  (ppvLowerBound_le_avgErrProb δ hM hr C).trans (avgErrProb_le_maxErrProb δ C hM)

/-- **Polyanskiy–Poor–Verdú converse lower bound (`becOptAvgErrProb`)**:
`ppvLowerBound δ n r ≤ becOptAvgErrProb δ n r` for all `δ`, `n`, and `r`. -/
theorem ppvLowerBound_le_becOptAvgErrProb (δ : unitInterval) (n : ℕ) (r : ℝ) :
    ppvLowerBound δ n r ≤ becOptAvgErrProb δ n r := by
  obtain ⟨C, hC⟩ := exists_code_avgErrProb_eq_becOptAvgErrProb δ n r
  rw [← hC]; exact ppvLowerBound_le_avgErrProb δ (msgCount_pos n r) (rpow_le_msgCount n r) C

/-- **Polyanskiy–Poor–Verdú converse lower bound (`becOptMaxErrProb`)**:
`ppvLowerBound δ n r ≤ becOptMaxErrProb δ n r` for all `δ`, `n`, and `r`. -/
theorem ppvLowerBound_le_becOptMaxErrProb (δ : unitInterval) (n : ℕ) (r : ℝ) :
    ppvLowerBound δ n r ≤ becOptMaxErrProb δ n r :=
  (ppvLowerBound_le_becOptAvgErrProb δ n r).trans (becOptAvgErrProb_le_becOptMaxErrProb δ n r)

/-- The binomial probabilities `binomialPMF n δ t` sum to `1` over `Finset.range (n + 1)`. -/
theorem sum_range_binomialPMF (n : ℕ) (δ : unitInterval) :
    ∑ t ∈ Finset.range (n + 1), binomialPMF n δ t = 1 := by
  have h1 : ((δ : ℝ) + (1 - (δ : ℝ))) ^ n = 1 := by ring
  rw [add_pow] at h1; rw [← h1]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [binomialPMF_def]; ring

/-- Elementary converse bound `1 - 2 ^ (n * (1 - r)) ≤ becOptAvgErrProb δ n r`. -/
theorem one_sub_two_rpow_le_becOptAvgErrProb (δ : unitInterval) (n : ℕ) (r : ℝ) :
    1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) ≤ becOptAvgErrProb δ n r := by
  obtain ⟨C, hC⟩ := exists_code_avgErrProb_eq_becOptAvgErrProb δ n r; rw [← hC]
  calc 1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r))
      = ∑ t ∈ Finset.range (n + 1), binomialPMF n δ t * (1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r))) := by
        rw [← Finset.sum_mul, sum_range_binomialPMF, one_mul]
    _ ≤ ∑ t ∈ Finset.range (n + 1),
          binomialPMF n δ t * max 0 (1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ t) := by
        refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (binomialPMF_nonneg n δ t)
        have hdiv : (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - r)) :=
          div_le_self (Real.rpow_nonneg two_pos.le _) (one_le_pow₀ one_le_two)
        exact (by linarith : 1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) ≤
          1 - (2 : ℝ) ^ ((n : ℝ) * (1 - r)) / (2 : ℝ) ^ t).trans (le_max_right 0 _)
    _ ≤ avgErrProb δ C :=
        sum_range_binomialPMF_max_sub_le_avgErrProb δ (msgCount_pos n r) (rpow_le_msgCount n r) C

end Papers.arxiv_2507_08599

end
