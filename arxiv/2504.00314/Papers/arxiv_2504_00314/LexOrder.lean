module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2504_00314.Classical
public import Papers.arxiv_2504_00314.WellOrder
import Mathlib.Tactic.IntervalCases

/-!
# Least Upper Bound Iteration, Theorem 6.1, and Second Proof of Theorem 2.2

This module completes Section 6 and provides the independent second proof of Theorem 2.2 of
Sungkon Chang, *"The Chung-Graham Expansion"* (`arXiv:2504.00314v1`), without invoking the greedy
algorithm of Section 4.

## Main declarations

* `one_add_evalSeq_of_inE0`, `one_add_evalSeq_of_concatSeq_maximalSeq`,
  `one_add_evalSeq_lubSeq`: increment identities `1 + eval ε = eval (lub ε)`.
* `isChungGraham_iterate_lubSeq`, `evalSeq_iterate_lubSeq`,
  `toColex_iterate_lubSeq_strictMono`, `iterate_lubSeq_injective`, `exists_iterate_lubSeq_eq`,
  `range_iterate_lubSeq_eq_isChungGraham`, `iterate_lubSeq_evalSeq`: Theorem 6.1 and
  exhaustiveness of `{(lubSeq d)^[n] 0 | n ∈ ℕ}`.
* `evalSeq_bijective_on_chungGraham`, `chungGrahamOrderIso`, `existsUnique_chungGraham_lex_nat`,
  `existsUnique_chungGraham_lex`, `existsUnique_classicalChungGraham_lex`: bijectivity of
  evaluation, order isomorphism with `ℕ`, and the second proof of Theorem 2.2.
* `example_lubSeq_iter_five_four`: concrete `d = 4` `lub^5` / `lub` carry transition example.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`):
  * Section 5 (`\label{eq:656}`, lines 660–671) — `example_lubSeq_iter_five_four`.
  * Section 6 (lines 804–808, 845–878) — increment laws,
    exhaustiveness $\mathcal{F} = \{\lub^n(0) : n \in \mathbb{N}_0\}$, Theorem 6.1,
    `evalSeq_bijective_on_chungGraham`, `chungGrahamOrderIso`, and
    the second proof of Theorem 2.2.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2504_00314

private theorem two_le_of_pos_of_even {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) : 2 ≤ d := by
  rcases hd_even with ⟨k, rfl⟩
  omega

/-! ### Increment formulas, well-ordered enumeration, and second proof of Theorem 2.2 -/

/-- For `τ ∈ InE0 d` (positive even `d`), `1 + evalSeq (fibStepSeq d) τ = evalSeq (fibStepSeq d)
(lubSeq d τ)`. -/
theorem one_add_evalSeq_of_inE0 {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {τ : ℕ →₀ ℕ} (hτ : InE0 d τ) :
    1 + evalSeq (fibStepSeq d) τ = evalSeq (fibStepSeq d) (lubSeq d τ) := by
  rw [lubSeq_of_inE0 hd_pos hd_even hτ, evalSeq_add, evalSeq_single, fibStepSeq_zero, mul_one,
    add_comm]

private theorem evalSeq_eq_evalSeq_maximalSeq_add_filter {d n : ℕ}
    {ε : ℕ →₀ ℕ} (h : StartsWithMaximal d n ε) :
    evalSeq (fibStepSeq d) ε =
      evalSeq (fibStepSeq d) (maximalSeq d n) + evalSeq (fibStepSeq d) (ε.filter (n ≤ ·)) := by
  have hsplit : ε = maximalSeq d n + ε.filter (n ≤ ·) := by
    ext k
    rw [Finsupp.add_apply]
    by_cases hk : k < n
    · rw [Finsupp.filter_apply_neg (n ≤ ·) ε (Nat.not_le_of_lt hk), h.apply hk, add_zero]
    · have hnk : n ≤ k := Nat.le_of_not_lt hk
      rw [maximalSeq_apply_of_le hnk, Finsupp.filter_apply_pos (n ≤ ·) ε hnk, zero_add]
  conv_lhs => rw [hsplit]
  rw [evalSeq_add]

private theorem one_add_evalSeq_of_startsWithMaximal {d n : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {ε : ℕ →₀ ℕ} (h : StartsWithMaximal d n ε) :
    1 + evalSeq (fibStepSeq d) ε = evalSeq (fibStepSeq d) (lubSeq d ε) := by
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  rw [evalSeq_eq_evalSeq_maximalSeq_add_filter h, lubSeq_of_startsWithMaximal hd h,
    evalSeq_add, evalSeq_single, one_mul]
  have hcarry := one_add_evalSeq_maximalSeq hd_pos hd_even h.one_le
  omega

/-- For positive even `d`, `n ≥ 1`, and `ε = β^{(n)} ∨ μ` where `μ` is a concatenation of upper
proper blocks, `1 + evalSeq (fibStepSeq d) ε` equals both the shifted tail expansion and
`evalSeq (fibStepSeq d) (lubSeq d ε)`. -/
theorem one_add_evalSeq_of_concatSeq_maximalSeq {d n : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    (hn : 1 ≤ n) (ζs : List (ℕ →₀ ℕ)) :
    let ε := concatSeq (maximalSeq d n) (ζs.foldr concatSeq 0)
    1 + evalSeq (fibStepSeq d) ε =
        (1 + ε n) * fibStepSeq d n +
          ∑ k ∈ Finset.Ico (n + 1) (seqOrd ε), ε k * fibStepSeq d k ∧
      1 + evalSeq (fibStepSeq d) ε = evalSeq (fibStepSeq d) (lubSeq d ε) := by
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  intro ε
  have hstart : StartsWithMaximal d n ε := startsWithMaximal_iff.mpr ⟨hn, fun k hk ↦ by
    rw [show ε = concatSeq (maximalSeq d n) (ζs.foldr concatSeq 0) from rfl,
      concatSeq_apply_lt _ _ (by rwa [seqOrd_maximalSeq hd hn])]⟩
  have hcarry := one_add_evalSeq_of_startsWithMaximal hd_pos hd_even hstart
  refine ⟨?_, hcarry⟩
  rw [hcarry, lubSeq_of_startsWithMaximal hd hstart, evalSeq_add, evalSeq_single, one_mul]
  have hzero_below : ∀ k ∈ Finset.range n, ε.filter (n ≤ ·) k * fibStepSeq d k = 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finsupp.filter_apply_neg (n ≤ ·) ε (Nat.not_le_of_lt hk), zero_mul]
  have hfilter_eq : ∀ k, n ≤ k → ε.filter (n ≤ ·) k = ε k := fun k hk ↦
    Finsupp.filter_apply_pos (n ≤ ·) ε hk
  rcases lt_or_ge (seqOrd ε) (n + 1) with hord | hord
  · have hεn : ε n = 0 := apply_eq_zero_of_seqOrd_le (by omega)
    have hfilt0 : ε.filter (n ≤ ·) = 0 := by
      ext k
      by_cases hk : n ≤ k
      · rw [hfilter_eq k hk, apply_eq_zero_of_seqOrd_le (by omega), Finsupp.coe_zero, Pi.zero_apply]
      · rw [Finsupp.filter_apply_neg (n ≤ ·) ε hk, Finsupp.coe_zero, Pi.zero_apply]
    have hIco : Finset.Ico (n + 1) (seqOrd ε) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hfilt0, evalSeq_zero, zero_add, hIco, Finset.sum_empty, add_zero, hεn, add_zero, one_mul]
  · rw [evalSeq_eq_sum_range (fibStepSeq d) (N := seqOrd ε) (fun k hk ↦ by
        by_cases hnk : n ≤ k
        · rw [hfilter_eq k hnk, apply_eq_zero_of_seqOrd_le hk]
        · exact Finsupp.filter_apply_neg (n ≤ ·) ε hnk),
      ← Finset.sum_range_add_sum_Ico _ hord, Finset.sum_range_succ,
      Finset.sum_eq_zero hzero_below, zero_add, hfilter_eq n le_rfl]
    have htail : ∑ k ∈ Finset.Ico (n + 1) (seqOrd ε), ε.filter (n ≤ ·) k * fibStepSeq d k =
        ∑ k ∈ Finset.Ico (n + 1) (seqOrd ε), ε k * fibStepSeq d k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [hfilter_eq k (by omega)]
    rw [htail]
    ring

/-- Universal increment formula for positive even `d`: every `ε : ℕ →₀ ℕ` obeys
`1 + evalSeq (fibStepSeq d) ε = evalSeq (fibStepSeq d) (lubSeq d ε)`. -/
theorem one_add_evalSeq_lubSeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    (ε : ℕ →₀ ℕ) :
    1 + evalSeq (fibStepSeq d) ε = evalSeq (fibStepSeq d) (lubSeq d ε) := by
  classical
  by_cases h : ∃ n, StartsWithMaximal d n ε
  · obtain ⟨n, hn⟩ := h
    exact one_add_evalSeq_of_startsWithMaximal hd_pos hd_even hn
  · push Not at h
    rw [lubSeq_of_not_startsWithMaximal h, evalSeq_add, evalSeq_single, fibStepSeq_zero, mul_one,
      add_comm]

/-- Every iterate `(lubSeq d)^[n] 0` satisfies `IsChungGraham d` when `d` is positive and even. -/
theorem isChungGraham_iterate_lubSeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (n : ℕ) :
    IsChungGraham d ((lubSeq d)^[n] 0) := by
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  induction n with
  | zero => simp [isChungGraham_zero hd]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isChungGraham_lubSeq hd_pos hd_even ih

/-- For positive even `d` and all `n : ℕ`, `evalSeq (fibStepSeq d) ((lubSeq d)^[n] 0) = n`. -/
theorem evalSeq_iterate_lubSeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (n : ℕ) :
    evalSeq (fibStepSeq d) ((lubSeq d)^[n] 0) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← one_add_evalSeq_lubSeq hd_pos hd_even ((lubSeq d)^[n] 0),
      ih]
    ring

/-- For `2 ≤ d`, the enumeration `n ↦ toColex ((lubSeq d)^[n] 0)` is strictly monotone. -/
theorem toColex_iterate_lubSeq_strictMono {d : ℕ} (hd : 2 ≤ d) :
    StrictMono (fun n ↦ toColex ((lubSeq d)^[n] 0)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  exact toColex_lt_lubSeq hd ((lubSeq d)^[n] 0)

/-- Injectivity of `n ↦ (lubSeq d)^[n] 0` for `2 ≤ d`. -/
theorem iterate_lubSeq_injective {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (fun n ↦ (lubSeq d)^[n] 0) := by
  intro m n heq
  exact (toColex_iterate_lubSeq_strictMono hd).injective (congrArg toColex heq)

/-- Exhaustiveness of `lubSeq` iteration: for positive even `d`, every sequence `ε` satisfying
`IsChungGraham d` equals `(lubSeq d)^[n] 0` for some `n : ℕ`. -/
theorem exists_iterate_lubSeq_eq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) :
    ∃ n : ℕ, (lubSeq d)^[n] 0 = ε := by
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  by_contra hnot
  let S : Set (ℕ →₀ ℕ) := {σ | IsChungGraham d σ ∧ ∀ n : ℕ, (lubSeq d)^[n] 0 ≠ σ}
  have hSne : S.Nonempty := ⟨ε, hε, fun n heq ↦ hnot ⟨n, heq⟩⟩
  obtain ⟨m, ⟨hmCG, hm_not⟩, hm_min⟩ :=
    exists_minimal_isChungGraham_of_nonempty (by omega : 1 ≤ d) (S := S) (fun _ h ↦ h.1) hSne
  have hm_ne0 : m ≠ 0 := fun h0 ↦ hm_not 0 (by simpa using h0.symm)
  let B : Set (ℕ →₀ ℕ) := {τ | IsChungGraham d τ ∧ toColex τ < toColex m}
  have hB_fin : B.Finite := finite_isChungGraham_colex_lt (by omega : 1 ≤ d) m
  have h0_lt_m : toColex (0 : ℕ →₀ ℕ) < toColex m := by
    rw [toColex_lt_iff]
    let k := seqOrd m - 1
    refine ⟨k, fun j hjk ↦ ?_, ?_⟩
    · have hj_ord : seqOrd m ≤ j := by
        have hm1 : 1 ≤ seqOrd m := one_le_seqOrd m
        omega
      rw [Finsupp.coe_zero, Pi.zero_apply, apply_eq_zero_of_seqOrd_le hj_ord]
    · rw [Finsupp.coe_zero, Pi.zero_apply]
      exact Nat.pos_of_ne_zero (apply_seqOrd_sub_one_ne_zero hm_ne0)
  have hBne : hB_fin.toFinset.Nonempty := by
    refine ⟨0, hB_fin.mem_toFinset.mpr ⟨isChungGraham_zero hd, h0_lt_m⟩⟩
  let Bcol : Finset (Colex (ℕ →₀ ℕ)) := hB_fin.toFinset.image toColex
  have hBcol_ne : Bcol.Nonempty := hBne.image toColex
  let τc := Bcol.max' hBcol_ne
  have hτc_mem : τc ∈ Bcol := Finset.max'_mem Bcol hBcol_ne
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := Finset.mem_image.mp hτc_mem
  rw [hB_fin.mem_toFinset] at hτ_mem
  have hτCG : IsChungGraham d τ := hτ_mem.1
  have hτ_lt : toColex τ < toColex m := hτ_mem.2
  have hτ_in_iter : ∃ n : ℕ, (lubSeq d)^[n] 0 = τ := by
    by_contra hτ_not
    have hτS : τ ∈ S := ⟨hτCG, fun n heq ↦ hτ_not ⟨n, heq⟩⟩
    exact absurd (hm_min τ hτS) (not_le_of_gt hτ_lt)
  obtain ⟨n, hn⟩ := hτ_in_iter
  have hlub : IsLubIn {σ | IsChungGraham d σ} τ m := by
    rw [isLubIn_iff]
    refine ⟨hmCG, hτ_lt, fun σ hσ hτσ ↦ ?_⟩
    by_contra hnot_le
    have hσ_lt : toColex σ < toColex m := lt_of_not_ge hnot_le
    have hσ_mem : toColex σ ∈ Bcol :=
      Finset.mem_image_of_mem toColex (hB_fin.mem_toFinset.mpr ⟨hσ, hσ_lt⟩)
    have hle_max : toColex σ ≤ τc := Finset.le_max' Bcol (toColex σ) hσ_mem
    rw [← hτ_eq] at hle_max
    exact absurd hτσ (not_lt_of_ge hle_max)
  have hm_eq : m = lubSeq d τ := (isLubIn_chungGraham_iff hd_pos hd_even hτCG).mp hlub
  have hm_iter : (lubSeq d)^[n + 1] 0 = m := by
    rw [Function.iterate_succ_apply', hn, ← hm_eq]
  exact hm_not (n + 1) hm_iter

/-- Set equality $\mathcal{F} = \{\mathrm{lub}^n(0) : n \in \mathbb{N}_0\}$ for positive even
`d`. -/
theorem range_iterate_lubSeq_eq_isChungGraham {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) :
    Set.range (fun n ↦ (lubSeq d)^[n] 0) = {ε : ℕ →₀ ℕ | IsChungGraham d ε} := by
  ext ε
  exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ isChungGraham_iterate_lubSeq hd_pos hd_even n,
    fun hε ↦ exists_iterate_lubSeq_eq hd_pos hd_even hε⟩

/-- Evaluating `ε` and iterating `lubSeq d` from `0` recovers `ε` whenever `IsChungGraham d ε`. -/
theorem iterate_lubSeq_evalSeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) :
    (lubSeq d)^[evalSeq (fibStepSeq d) ε] 0 = ε := by
  obtain ⟨n, rfl⟩ := exists_iterate_lubSeq_eq hd_pos hd_even hε
  rw [evalSeq_iterate_lubSeq hd_pos hd_even n]

/-- Bijectivity of `evalSeq (fibStepSeq d)` on `{ε : ℕ →₀ ℕ // IsChungGraham d ε}` for positive
even `d`. -/
theorem evalSeq_bijective_on_chungGraham {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) :
    Function.Bijective (fun ε : {ε : ℕ →₀ ℕ // IsChungGraham d ε} ↦
      evalSeq (fibStepSeq d) ε.1) := by
  constructor
  · intro ε₁ ε₂ heq
    dsimp only at heq
    apply Subtype.ext
    rw [← iterate_lubSeq_evalSeq hd_pos hd_even ε₁.2,
      ← iterate_lubSeq_evalSeq hd_pos hd_even ε₂.2, heq]
  · intro n
    exact ⟨⟨(lubSeq d)^[n] 0, isChungGraham_iterate_lubSeq hd_pos hd_even n⟩,
      evalSeq_iterate_lubSeq hd_pos hd_even n⟩

/-- Order isomorphism between `(ℕ, ≤)` and `{ε : Colex (ℕ →₀ ℕ) // IsChungGraham d (ofColex ε)}`
for positive even `d`, induced by `n ↦ toColex ((lubSeq d)^[n] 0)` and `evalSeq (fibStepSeq d)`.
-/
@[expose] noncomputable def chungGrahamOrderIso {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) :
    ℕ ≃o {ε : Colex (ℕ →₀ ℕ) // IsChungGraham d (ofColex ε)} where
  toFun n := ⟨toColex ((lubSeq d)^[n] 0), isChungGraham_iterate_lubSeq hd_pos hd_even n⟩
  invFun ε := evalSeq (fibStepSeq d) (ofColex ε.1)
  left_inv n := evalSeq_iterate_lubSeq hd_pos hd_even n
  right_inv ε := Subtype.ext (toColex.symm.injective (by
    simpa using iterate_lubSeq_evalSeq hd_pos hd_even ε.2))
  map_rel_iff' := by
    intro m n
    exact (toColex_iterate_lubSeq_strictMono (two_le_of_pos_of_even hd_pos hd_even)).le_iff_le

/-- Forward evaluation of `chungGrahamOrderIso`. -/
@[simp]
theorem chungGrahamOrderIso_apply {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (n : ℕ) :
    ((chungGrahamOrderIso hd_pos hd_even n : Colex (ℕ →₀ ℕ))) = toColex ((lubSeq d)^[n] 0) :=
  rfl

/-- Inverse evaluation of `chungGrahamOrderIso`. -/
@[simp]
theorem chungGrahamOrderIso_symm_apply {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    (ε : {ε : Colex (ℕ →₀ ℕ) // IsChungGraham d (ofColex ε)}) :
    (chungGrahamOrderIso hd_pos hd_even).symm ε = evalSeq (fibStepSeq d) (ofColex ε.1) :=
  rfl

/-- Second proof of unique generalized Chung–Graham expansion for every `n : ℕ` (positive even
`d`), proved via well-ordering and `lubSeq` iteration. -/
theorem existsUnique_chungGraham_lex_nat {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (n : ℕ) :
    ∃! ε : ℕ →₀ ℕ, IsChungGraham d ε ∧ evalSeq (fibStepSeq d) ε = n := by
  refine ⟨(lubSeq d)^[n] 0,
    ⟨isChungGraham_iterate_lubSeq hd_pos hd_even n, evalSeq_iterate_lubSeq hd_pos hd_even n⟩,
    ?_⟩
  rintro ε ⟨hε, heval⟩
  rw [← iterate_lubSeq_evalSeq hd_pos hd_even hε, heval]

/-- Second proof of unique generalized Chung–Graham expansion for every positive integer `n`,
proved via well-ordering and `lubSeq` iteration. -/
theorem existsUnique_chungGraham_lex {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {n : ℕ} (hn : 0 < n) :
    ∃! ε : ℕ →₀ ℕ, IsChungGraham d ε ∧ evalSeq (fibStepSeq d) ε = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact existsUnique_chungGraham_lex_nat hd_pos hd_even (m + 1)

/-- Second proof of classical Chung–Graham unique expansion (`d = 2`), proved via well-ordering
and `lubSeq` iteration. -/
theorem existsUnique_classicalChungGraham_lex {n : ℕ} (hn : 0 < n) :
    ∃! ε : ℕ →₀ ℕ, IsClassicalChungGraham ε ∧ evalSeq (fibStepSeq 2) ε = n := by
  simpa only [isClassicalChungGraham_iff_isChungGraham_two] using
    existsUnique_chungGraham_lex (by decide) ⟨1, rfl⟩ hn

/-- Concrete `d = 4` carry transition example:
`lub^5 (0, 5, 6, 0, 5, 6) = (5, 5, 6, 0, 5, 6) ∈ InE0 4`, and
`lub (5, 5, 6, 0, 5, 6) = (6, 5, 6, 0, 5, 6) ∉ InE0 4`. -/
theorem example_lubSeq_iter_five_four :
    (lubSeq 4)^[5] (ofTuple [0, 5, 6, 0, 5, 6]) = ofTuple [5, 5, 6, 0, 5, 6] ∧
      InE0 4 (ofTuple [5, 5, 6, 0, 5, 6]) ∧
      lubSeq 4 (ofTuple [5, 5, 6, 0, 5, 6]) = ofTuple [6, 5, 6, 0, 5, 6] ∧
      ¬ InE0 4 (ofTuple [6, 5, 6, 0, 5, 6]) := by
  have hd_pos : 0 < 4 := by decide
  have hd_even : Even 4 := ⟨2, rfl⟩
  have hin : ∀ c ≤ 5, InE0 4 (ofTuple [c, 5, 6, 0, 5, 6]) := by
    intro c hc
    have hA4 : paramA 4 = 6 := paramA_four
    have hB4 : paramB 4 = 7 := paramB_four
    rw [inE0_iff]
    refine ⟨[c, 5, 6], [[0, 5, 6]], ?_, ?_, by simp⟩
    · exact (isLowerProperTuple_iff (by decide : 2 ≤ 4)).mpr
        (Or.inr ⟨1, c, by rw [hB4]; omega, by rw [hA4]; simp⟩)
    · intro b hb
      rw [List.mem_singleton.mp hb, isUpperProperTuple_iff (by decide : 2 ≤ 4)]
      exact Or.inr ⟨1, 0, by rw [hA4]; decide, by rw [hA4]; simp⟩
  have hstep : ∀ c ≤ 5,
      lubSeq 4 (ofTuple [c, 5, 6, 0, 5, 6]) = ofTuple [c + 1, 5, 6, 0, 5, 6] := by
    intro c hc
    rw [lubSeq_of_inE0 hd_pos hd_even (hin c hc)]
    ext k
    rw [Finsupp.add_apply, Finsupp.single_apply]
    rcases lt_or_ge k 6 with hk6 | hk6
    · interval_cases k <;> simp [add_comm]
    · simp [ofTuple_apply, show ¬ k < 6 by omega, show 0 ≠ k by omega]
  have h5 : (lubSeq 4)^[5] (ofTuple [0, 5, 6, 0, 5, 6]) = ofTuple [5, 5, 6, 0, 5, 6] := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      hstep 0 (by decide), hstep 1 (by decide), hstep 2 (by decide),
      hstep 3 (by decide), hstep 4 (by decide)]
  refine ⟨h5, hin 5 le_rfl, hstep 5 le_rfl, ?_⟩
  intro h0
  have hnot := ((inE0_iff_isChungGraham_and_not_startsWithMaximal hd_pos hd_even).mp h0).2 3
  apply hnot
  rw [startsWithMaximal_iff]
  refine ⟨by decide, fun k hk ↦ ?_⟩
  have hA4 : paramA 4 = 6 := paramA_four
  have hB4 : paramB 4 = 7 := paramB_four
  interval_cases k
  · simp [maximalSeq_apply_zero_of_two_le (by decide : 2 ≤ 3), hB4]
  · simp [maximalSeq_apply_of_one_le_lt (by decide : 1 ≤ 1) (by decide : 1 < 3 - 1), hA4]
  · have h2 : maximalSeq 4 3 2 = paramA 4 := by
      rw [show (2 : ℕ) = 3 - 1 by rfl, maximalSeq_apply_pred_of_two_le (by decide : 2 ≤ 3)]
    simp [h2, hA4]

end Papers.arxiv_2504_00314

end
