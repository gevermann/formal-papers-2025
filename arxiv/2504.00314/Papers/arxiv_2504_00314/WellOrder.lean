module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2504_00314.Blocks
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Well-Ordering of Chung–Graham Sequences and Least Upper Bound Operator

This module formalizes the colexicographic well-ordering principle for generalized Chung–Graham
sequences and the explicit least upper bound operator `lubSeq` from Section 6 of Sungkon Chang,
*"The Chung-Graham Expansion"* (`arXiv:2504.00314v1`).

## Main declarations

* `finite_colex_le_of_bounded`, `finite_isChungGraham_colex_le`, `finite_isChungGraham_colex_lt`,
  `wellFounded_isChungGraham_colex`, `exists_minimal_isChungGraham_of_nonempty`: finiteness of
  colexicographic initial segments and well-ordering of `IsChungGraham d` for `1 ≤ d`.
* `exists_isChungGraham_toColex_lt`, `exists_isLubIn_chungGraham`: unboundedness of
  `IsChungGraham d` and existence of least upper bounds for `2 ≤ d`.
* `lubSeq`: explicit least upper bound operator on `IsChungGraham d`, with `lubSeq_def`,
  `lubSeq_of_startsWithMaximal`, `lubSeq_of_not_startsWithMaximal`, `lubSeq_of_inE0`,
  `lubSeq_of_concatSeq_maximalSeq`, and coordinate evaluation lemmas.
* `isChungGraham_lubSeq`, `toColex_lt_lubSeq`, `isLubIn_chungGraham_lubSeq`,
  `isLubIn_chungGraham_iff`, `isLubIn_chungGraham_of_inE0`,
  `isLubIn_chungGraham_of_concatSeq_maximalSeq`, `example_lubSeq_four`: closure, least upper bound
  optimality, and concrete `d = 4` carry example.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`), Section 6
  (`\label{sec:expansions}`, lines 799–841):
  * Bounded entries, finite initial segments, well-ordering of $\mathcal{F}$, and existence of
    $\lub(\epsilon)$ (lines 799–803) — `finite_colex_le_of_bounded`,
    `finite_isChungGraham_colex_lt`, `wellFounded_isChungGraham_colex`,
    `exists_isLubIn_chungGraham`.
  * Carry-over formulas `\label{eq:carried-over-0}`, and example at `d = 4` (lines 812–841) —
    `lubSeq`,
    `lubSeq_of_inE0`, `lubSeq_of_concatSeq_maximalSeq`, `isLubIn_chungGraham_lubSeq`,
    `isLubIn_chungGraham_of_inE0`, `isLubIn_chungGraham_of_concatSeq_maximalSeq`,
    `example_lubSeq_four`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2504_00314

private theorem two_le_of_pos_of_even {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) : 2 ≤ d := by
  rcases hd_even with ⟨k, rfl⟩
  omega

/-! ### Bounded-entry finiteness and well-ordering under colexicographic order -/

/-- The set of coefficient sequences with all entries bounded by `M` and colexicographically at
most `ε` is finite. -/
theorem finite_colex_le_of_bounded {M : ℕ} (ε : ℕ →₀ ℕ) :
    {τ : ℕ →₀ ℕ | (∀ k, τ k ≤ M) ∧ toColex τ ≤ toColex ε}.Finite := by
  let S := {τ : ℕ →₀ ℕ | (∀ k, τ k ≤ M) ∧ toColex τ ≤ toColex ε}
  let f : S → (Fin (seqOrd ε) → Fin (M + 1)) :=
    fun τ i ↦ ⟨τ.1 i.1, Nat.lt_succ_of_le (τ.2.1 i.1)⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨τ₁, hM₁, hle₁⟩ ⟨τ₂, hM₂, hle₂⟩ heq
    apply Subtype.ext
    ext k
    by_cases hk : k < seqOrd ε
    · have hk_eq := congrArg (fun g : Fin (seqOrd ε) → Fin (M + 1) ↦ (g ⟨k, hk⟩).1) heq
      simpa [f] using hk_eq
    · have hk_ge : seqOrd ε ≤ k := Nat.le_of_not_lt hk
      have hord₁ : seqOrd τ₁ ≤ seqOrd ε := seqOrd_le_of_toColex_le hle₁
      have hord₂ : seqOrd τ₂ ≤ seqOrd ε := seqOrd_le_of_toColex_le hle₂
      rw [apply_eq_zero_of_seqOrd_le (hord₁.trans hk_ge),
        apply_eq_zero_of_seqOrd_le (hord₂.trans hk_ge)]
  have : Finite S := Finite.of_injective f hf_inj
  exact Set.toFinite S

/-- For `1 ≤ d`, the set of sequences satisfying `IsChungGraham d` and colexicographically at most
`ε` is finite. -/
theorem finite_isChungGraham_colex_le {d : ℕ} (hd : 1 ≤ d) (ε : ℕ →₀ ℕ) :
    {τ : ℕ →₀ ℕ | IsChungGraham d τ ∧ toColex τ ≤ toColex ε}.Finite := by
  refine (finite_colex_le_of_bounded (M := paramB d) ε).subset ?_
  intro τ ⟨hτ, hle⟩
  exact ⟨fun k ↦ hτ.apply_le_paramB hd k, hle⟩

/-- For `1 ≤ d`, the set of sequences satisfying `IsChungGraham d` and colexicographically
strictly below `ε` is finite. -/
theorem finite_isChungGraham_colex_lt {d : ℕ} (hd : 1 ≤ d) (ε : ℕ →₀ ℕ) :
    {τ : ℕ →₀ ℕ | IsChungGraham d τ ∧ toColex τ < toColex ε}.Finite := by
  refine (finite_isChungGraham_colex_le hd ε).subset ?_
  intro τ ⟨hτ, hlt⟩
  exact ⟨hτ, hlt.le⟩

/-- For `1 ≤ d`, the strict colexicographic order on `{ε : ℕ →₀ ℕ // IsChungGraham d ε}` is
well-founded. -/
theorem wellFounded_isChungGraham_colex {d : ℕ} (hd : 1 ≤ d) :
    WellFounded (fun τ₁ τ₂ : {ε : ℕ →₀ ℕ // IsChungGraham d ε} ↦ toColex τ₁.1 < toColex τ₂.1) := by
  classical
  let countBelow : {ε : ℕ →₀ ℕ // IsChungGraham d ε} → ℕ :=
    fun ε ↦ (finite_isChungGraham_colex_lt hd ε.1).toFinset.card
  refine WellFounded.intro fun x ↦ ?_
  suffices h : ∀ n : ℕ, ∀ y : {ε : ℕ →₀ ℕ // IsChungGraham d ε}, countBelow y ≤ n →
      Acc (fun τ₁ τ₂ : {ε : ℕ →₀ ℕ // IsChungGraham d ε} ↦ toColex τ₁.1 < toColex τ₂.1) y from
    h (countBelow x) x le_rfl
  intro n
  induction n with
  | zero =>
    intro y hy
    refine Acc.intro y fun z hz ↦ ?_
    have hz_mem : z.1 ∈ (finite_isChungGraham_colex_lt hd y.1).toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨z.2, hz⟩
    have hpos : 0 < countBelow y := Finset.card_pos.mpr ⟨z.1, hz_mem⟩
    omega
  | succ n ih =>
    intro y hy
    refine Acc.intro y fun z hz ↦ ?_
    have hssub : (finite_isChungGraham_colex_lt hd z.1).toFinset ⊂
        (finite_isChungGraham_colex_lt hd y.1).toFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨z.1, ?_, ?_⟩
        · rw [Set.Finite.mem_toFinset]
          exact ⟨z.2, hz⟩
        · rw [Set.Finite.mem_toFinset]
          intro ⟨_, hlt⟩
          exact lt_irrefl _ hlt
      · intro w hw
        rw [Set.Finite.mem_toFinset] at hw ⊢
        exact ⟨hw.1, hw.2.trans hz⟩
    have hcard_lt : countBelow z < countBelow y := Finset.card_lt_card hssub
    exact ih z (by omega)

/-- Every nonempty subset of `{ε | IsChungGraham d ε}` (`1 ≤ d`) admits a colexicographically
least element. -/
theorem exists_minimal_isChungGraham_of_nonempty {d : ℕ} (hd : 1 ≤ d) {S : Set (ℕ →₀ ℕ)}
    (hS : ∀ ε ∈ S, IsChungGraham d ε) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ τ ∈ S, toColex m ≤ toColex τ := by
  let T : Set {ε : ℕ →₀ ℕ // IsChungGraham d ε} := {x | x.1 ∈ S}
  have hTne : T.Nonempty := by
    obtain ⟨ε, hε⟩ := hne
    exact ⟨⟨ε, hS ε hε⟩, hε⟩
  obtain ⟨m, hmT, hm_min⟩ := (wellFounded_isChungGraham_colex hd).has_min T hTne
  refine ⟨m.1, hmT, fun τ hτ ↦ ?_⟩
  by_contra hnot
  have hlt : toColex τ < toColex m.1 := lt_of_not_ge hnot
  exact hm_min ⟨τ, hS τ hτ⟩ hτ hlt

private theorem isChungGraham_single_one {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    IsChungGraham d (Finsupp.single k 1) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  rw [isChungGraham_iff]
  refine ⟨⟨?_, fun i _ ↦ ?_⟩, fun m _ hm _ ↦ ?_, fun i j _ _ hi _ ↦ ?_⟩
  · simp only [Finsupp.single_apply]
    split_ifs <;> omega
  · simp only [Finsupp.single_apply]
    split_ifs <;> omega
  · simp only [Finsupp.single_apply] at hm
    split_ifs at hm <;> omega
  · simp only [Finsupp.single_apply] at hi
    split_ifs at hi <;> omega

/-- For `2 ≤ d`, every coefficient sequence `ε` has a strictly larger sequence in
`IsChungGraham d` under colexicographic order. -/
theorem exists_isChungGraham_toColex_lt {d : ℕ} (hd : 2 ≤ d) (ε : ℕ →₀ ℕ) :
    ∃ τ, IsChungGraham d τ ∧ toColex ε < toColex τ := by
  refine ⟨Finsupp.single (seqOrd ε) 1, isChungGraham_single_one hd (seqOrd ε), ?_⟩
  apply toColex_lt_of_seqOrd_lt
  rw [seqOrd_single one_ne_zero]
  exact Nat.lt_succ_self (seqOrd ε)

/-- For `2 ≤ d`, every coefficient sequence `ε` admits a least upper bound in
`{σ | IsChungGraham d σ}` under colexicographic order. -/
theorem exists_isLubIn_chungGraham {d : ℕ} (hd : 2 ≤ d) (ε : ℕ →₀ ℕ) :
    ∃ τ, IsLubIn {σ | IsChungGraham d σ} ε τ := by
  have hSne : ({σ : ℕ →₀ ℕ | IsChungGraham d σ ∧ toColex ε < toColex σ}).Nonempty :=
    exists_isChungGraham_toColex_lt hd ε
  obtain ⟨τ, ⟨hτCG, hτlt⟩, hτmin⟩ :=
    exists_minimal_isChungGraham_of_nonempty (by omega : 1 ≤ d)
      (S := {σ | IsChungGraham d σ ∧ toColex ε < toColex σ}) (fun _ h ↦ h.1) hSne
  exact ⟨τ, isLubIn_iff.mpr ⟨hτCG, hτlt, fun σ hσ hlt ↦ hτmin σ ⟨hσ, hlt⟩⟩⟩

/-! ### Explicit `lubSeq` operator and carry-over formulas -/

/-- Explicit least upper bound operator $\mathrm{lub}(\epsilon)$ on Chung–Graham sequences: if
`ε` shares a prefix of length `n ≥ 1` with `maximalSeq d n`, it zeroes positions `< n` and
increments position `n`; otherwise it increments position `0`. -/
@[expose] noncomputable def lubSeq (d : ℕ) (ε : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  @dite (ℕ →₀ ℕ) (∃ n, StartsWithMaximal d n ε) (Classical.propDecidable _)
    (fun h ↦ let n := Classical.choose h; ε.filter (n ≤ ·) + Finsupp.single n 1)
    (fun _ ↦ ε + Finsupp.single 0 1)

/-- Explicit unfolding equation for `lubSeq`. -/
theorem lubSeq_def (d : ℕ) (ε : ℕ →₀ ℕ) :
    lubSeq d ε =
      @dite (ℕ →₀ ℕ) (∃ n, StartsWithMaximal d n ε) (Classical.propDecidable _)
        (fun h ↦ let n := Classical.choose h; ε.filter (n ≤ ·) + Finsupp.single n 1)
        (fun _ ↦ ε + Finsupp.single 0 1) :=
  rfl

/-- Explicit carry-over formula for `lubSeq d ε` when `StartsWithMaximal d n ε` holds and
`2 ≤ d`. -/
theorem lubSeq_of_startsWithMaximal {d n : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ}
    (h : StartsWithMaximal d n ε) :
    lubSeq d ε = ε.filter (n ≤ ·) + Finsupp.single n 1 := by
  have hex : ∃ m, StartsWithMaximal d m ε := ⟨n, h⟩
  rw [lubSeq_def, dite_eq_left hex]
  have hm : Classical.choose hex = n :=
    StartsWithMaximal.unique hd (Classical.choose_spec hex) h
  simp only [hm]

/-- Explicit successor formula for `lubSeq d ε` when `ε` agrees with no `maximalSeq d n`. -/
theorem lubSeq_of_not_startsWithMaximal {d : ℕ} {ε : ℕ →₀ ℕ}
    (h : ∀ n, ¬ StartsWithMaximal d n ε) :
    lubSeq d ε = ε + Finsupp.single 0 1 := by
  have hnot : ¬ ∃ n, StartsWithMaximal d n ε := fun ⟨n, hn⟩ ↦ h n hn
  rw [lubSeq_def, dite_eq_right hnot]

/-- For `τ ∈ InE0 d` (positive even `d`), `lubSeq d τ` increments entry `0` by `1`. -/
theorem lubSeq_of_inE0 {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) {τ : ℕ →₀ ℕ}
    (hτ : InE0 d τ) :
    lubSeq d τ = τ + Finsupp.single 0 1 :=
  lubSeq_of_not_startsWithMaximal
    ((inE0_iff_isChungGraham_and_not_startsWithMaximal hd_pos hd_even).mp hτ).2

/-- For positive even `d`, `n ≥ 1`, and a concatenation `ε = β^{(n)} ∨ μ` of `maximalSeq d n`
with upper proper blocks, `lubSeq d ε` zeroes indices `< n` and increments index `n` by `1`. -/
theorem lubSeq_of_concatSeq_maximalSeq {d n : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    (hn : 1 ≤ n) (ζs : List (ℕ →₀ ℕ)) :
    let ε := concatSeq (maximalSeq d n) (ζs.foldr concatSeq 0)
    lubSeq d ε = ε.filter (n ≤ ·) + Finsupp.single n 1 := by
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  intro ε
  refine lubSeq_of_startsWithMaximal hd (startsWithMaximal_iff.mpr ⟨hn, fun k hk ↦ ?_⟩)
  rw [show ε = concatSeq (maximalSeq d n) (ζs.foldr concatSeq 0) from rfl,
    concatSeq_apply_lt _ _ (by rwa [seqOrd_maximalSeq hd hn])]

/-- Pointwise evaluation of `lubSeq d τ` for `τ ∈ InE0 d`. -/
theorem lubSeq_apply_of_inE0 {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) {τ : ℕ →₀ ℕ}
    (hτ : InE0 d τ) (k : ℕ) :
    lubSeq d τ k = if k = 0 then 1 + τ 0 else τ k := by
  rw [lubSeq_of_inE0 hd_pos hd_even hτ, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hk : k = 0
  · subst hk
    simp [add_comm]
  · simp [hk, Ne.symm hk]

/-- Pointwise evaluation of `lubSeq d ε` when `StartsWithMaximal d n ε` (`2 ≤ d`). -/
theorem lubSeq_apply_of_startsWithMaximal {d n : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ}
    (h : StartsWithMaximal d n ε) (k : ℕ) :
    lubSeq d ε k = if k < n then 0 else if k = n then 1 + ε n else ε k := by
  rw [lubSeq_of_startsWithMaximal hd h, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hk_lt : k < n
  · rw [Finsupp.filter_apply_neg (n ≤ ·) ε (Nat.not_le_of_lt hk_lt)]
    simp [hk_lt, show n ≠ k by omega]
  · rw [Finsupp.filter_apply_pos (n ≤ ·) ε (Nat.le_of_not_lt hk_lt)]
    by_cases hk_eq : k = n <;> simp [hk_lt, hk_eq, Ne.symm, add_comm]

private theorem isChungGraham_add_single_zero_of_not_starts {d : ℕ} (hd : 2 ≤ d)
    {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) (hnot : ∀ n, ¬ StartsWithMaximal d n ε) :
    IsChungGraham d (ε + Finsupp.single 0 1) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  have hε0_lt : ε 0 < paramB d := by
    have hle := hε.apply_zero_le
    refine lt_of_le_of_ne hle fun heq ↦ hnot 1 (startsWithMaximal_iff.mpr ⟨le_rfl, fun k hk ↦ ?_⟩)
    have hk0 : k = 0 := by omega
    subst hk0
    rw [heq, maximalSeq_apply_zero_one]
  let τ : ℕ →₀ ℕ := ε + Finsupp.single 0 1
  have happly : ∀ k, τ k = if k = 0 then ε 0 + 1 else ε k := by
    intro k
    rw [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hk : k = 0
    · subst hk
      simp
    · simp [hk, Ne.symm hk]
  change IsChungGraham d τ
  rw [isChungGraham_iff] at hε ⊢
  refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun m hm1 hm hmid ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
  · rw [happly 0]
    simp
    omega
  · rw [happly k]
    simp [show k ≠ 0 by omega, hε.1.2 k hk]
  · rw [happly m] at hm
    simp only [show m ≠ 0 by omega, ↓reduceIte] at hm
    have hmid' : ∀ k, 1 ≤ k → k < m → ε k = paramA d - 1 := fun k hk1 hkm ↦ by
      have hk' := hmid k hk1 hkm
      rw [happly k] at hk'
      simpa [show k ≠ 0 by omega] using hk'
    have h0_lt := hε.2.1 m hm1 hm hmid'
    have h0_ne : ε 0 ≠ paramB d - 1 := by
      intro heq
      refine hnot (m + 1) (startsWithMaximal_iff.mpr ⟨by omega, fun k hkm ↦ ?_⟩)
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [heq, maximalSeq_apply_zero_of_two_le (by omega)]
      · rcases lt_trichotomy k m with hlt | rfl | hgt
        · rw [hmid' k hk1 hlt, maximalSeq_apply_of_one_le_lt hk1 (by omega)]
        · have hlast : maximalSeq d (k + 1) k = paramA d := by
            simpa using maximalSeq_apply_pred_of_two_le (d := d) (n := k + 1) (by omega)
          rw [hm, hlast]
        · omega
    rw [happly 0]
    simp
    omega
  · rw [happly k] at hk
    rw [happly j] at hj
    simp only [show k ≠ 0 by omega, show j ≠ 0 by omega, ↓reduceIte] at hk hj
    obtain ⟨c, hkc, hcj, hc⟩ := hε.2.2 k j hk1 hkj hk hj
    refine ⟨c, hkc, hcj, ?_⟩
    rw [happly c]
    simpa [show c ≠ 0 by omega] using hc

private theorem apply_lt_paramA_of_startsWithMaximal {d n : ℕ} (hd : 2 ≤ d)
    {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) (h : StartsWithMaximal d n ε) :
    ε n < paramA d := by
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  have hle : ε n ≤ paramA d := hε.apply_le_paramA h.one_le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rcases eq_or_lt_of_le h.one_le with hn1 | hn2
  · have h0 : ε 0 = paramB d := by
      rw [h.apply h.pos, ← hn1, maximalSeq_apply_zero_one]
    have hm1 : ε 1 = paramA d := by simpa [← hn1] using heq
    have hlt := (isChungGraham_iff.mp hε).2.1 1 le_rfl hm1 (fun k hk1 hklt ↦ by omega)
    omega
  · have hprev : ε (n - 1) = paramA d := by
      rw [h.apply (by omega), maximalSeq_apply_pred_of_two_le hn2]
    obtain ⟨c, hc1, hc2, _⟩ :=
      (isChungGraham_iff.mp hε).2.2 (n - 1) n (by omega) (by omega) hprev heq
    omega

private theorem isChungGraham_shiftCarry_of_startsWithMaximal {d n : ℕ} (hd : 2 ≤ d)
    {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) (h : StartsWithMaximal d n ε) :
    IsChungGraham d (ε.filter (n ≤ ·) + Finsupp.single n 1) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  have hεn_lt : ε n < paramA d := apply_lt_paramA_of_startsWithMaximal hd hε h
  let τ := ε.filter (n ≤ ·) + Finsupp.single n 1
  have happly : ∀ k, τ k = if k < n then 0 else if k = n then ε n + 1 else ε k := by
    intro k
    rw [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hk_lt : k < n
    · rw [Finsupp.filter_apply_neg (n ≤ ·) ε (Nat.not_le_of_lt hk_lt), zero_add]
      simp [hk_lt, show n ≠ k by omega]
    · rw [Finsupp.filter_apply_pos (n ≤ ·) ε (Nat.le_of_not_lt hk_lt)]
      by_cases hk_eq : k = n <;> simp [hk_lt, hk_eq, Ne.symm]
  change IsChungGraham d τ
  rw [isChungGraham_iff]
  refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun m _ _ _ ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
  · rw [happly 0]
    simp [h.pos]
  · rw [happly k]
    split_ifs with hk_lt hk_eq
    · exact Nat.zero_le _
    · omega
    · exact hε.apply_le_paramA hk
  · rw [happly 0]
    simp only [h.pos, ↓reduceIte]
    omega
  · have hge_n : ∀ {i : ℕ}, τ i = paramA d → n ≤ i := by
      intro i hi
      by_contra hlt
      rw [happly i] at hi
      simp only [Nat.lt_of_not_le hlt, ↓reduceIte] at hi
      omega
    have hk_ge : n ≤ k := hge_n hk
    have hj_lt_not : ¬ j < n := Nat.not_lt.mpr (hk_ge.trans hkj.le)
    have hj_ne : j ≠ n := by omega
    have hj_eq : ε j = paramA d := by
      rw [happly j] at hj
      simpa [hj_lt_not, hj_ne] using hj
    rcases eq_or_lt_of_le hk_ge with hnk_eq | hnk
    · have hk_eq' : ε n + 1 = paramA d := by
        rw [happly k, ← hnk_eq] at hk
        simpa using hk
      by_contra hnone
      push Not at hnone
      have hmid_ge : ∀ c, k < c → c < j → paramA d - 1 ≤ ε c := by
        intro c hkc hcj
        have hτc : paramA d - 1 ≤ τ c := by
          have hτ_gt : paramA d - 2 < τ c := hnone c hkc hcj
          omega
        rw [happly c] at hτc
        simpa [show ¬ c < n by omega, show c ≠ n by omega] using hτc
      let S : Finset ℕ := (Finset.Ioc k j).filter (fun c ↦ ε c = paramA d)
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkj, le_rfl⟩, hj_eq⟩
      let m := S.min' ⟨j, hjS⟩
      have hmS : m ∈ S := Finset.min'_mem S ⟨j, hjS⟩
      rw [Finset.mem_filter, Finset.mem_Ioc] at hmS
      have hkm : k < m := hmS.1.1
      have hmj : m ≤ j := hmS.1.2
      have hmA : ε m = paramA d := hmS.2
      have hmid_eq : ∀ c, k < c → c < m → ε c = paramA d - 1 := by
        intro c hkc hcm
        have hge := hmid_ge c hkc (hcm.trans_le hmj)
        have hle : ε c ≤ paramA d := hε.apply_le_paramA (by omega)
        have hne : ε c ≠ paramA d := fun hcA ↦ by
          have hcS : c ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkc, hcm.le.trans hmj⟩, hcA⟩
          exact absurd (Finset.min'_le S c hcS) (by omega)
        omega
      rcases eq_or_lt_of_le h.one_le with hk1_eq | hk2_le
      · have hm_gt1 : 1 < m := by omega
        have hmid1 : ∀ c, 1 ≤ c → c < m → ε c = paramA d - 1 := fun c hc1 hcm ↦ by
          rcases eq_or_lt_of_le hc1 with rfl | hc2
          · have hk1_val : ε 1 + 1 = paramA d := by rwa [← hk1_eq] at hk_eq'
            omega
          · exact hmid_eq c (by omega) hcm
        have h0_lt := (isChungGraham_iff.mp hε).2.1 m (by omega) hmA hmid1
        have h0_eq : ε 0 = paramB d := by
          rw [h.apply h.pos, ← hk1_eq, maximalSeq_apply_zero_one]
        omega
      · have hprev : ε (n - 1) = paramA d := by
          rw [h.apply (by omega), maximalSeq_apply_pred_of_two_le hk2_le]
        obtain ⟨c, hc1, hc2, hc⟩ :=
          (isChungGraham_iff.mp hε).2.2 (n - 1) m (by omega) (by omega) hprev hmA
        rcases eq_or_lt_of_le (by omega : n ≤ c) with rfl | hnc
        · omega
        · have hcm := hmid_eq c (by omega) hc2
          omega
    · have hk_eq : ε k = paramA d := by
        rw [happly k] at hk
        simpa [show ¬ k < n by omega, show k ≠ n by omega] using hk
      obtain ⟨c, hkc, hcj, hc⟩ := (isChungGraham_iff.mp hε).2.2 k j hk1 hkj hk_eq hj_eq
      refine ⟨c, hkc, hcj, ?_⟩
      rw [happly c]
      simpa [show ¬ c < n by omega, show c ≠ n by omega] using hc

/-- For positive even `d`, `lubSeq d` preserves `IsChungGraham d`. -/
theorem isChungGraham_lubSeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) : IsChungGraham d (lubSeq d ε) := by
  classical
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  by_cases h : ∃ n, StartsWithMaximal d n ε
  · obtain ⟨n, hn⟩ := h
    rw [lubSeq_of_startsWithMaximal hd hn]
    exact isChungGraham_shiftCarry_of_startsWithMaximal hd hε hn
  · push Not at h
    rw [lubSeq_of_not_startsWithMaximal h]
    exact isChungGraham_add_single_zero_of_not_starts hd hε h

/-- `lubSeq d ε` is always strictly greater than `ε` in colexicographic order (`2 ≤ d`). -/
theorem toColex_lt_lubSeq {d : ℕ} (hd : 2 ≤ d) (ε : ℕ →₀ ℕ) :
    toColex ε < toColex (lubSeq d ε) := by
  classical
  rw [toColex_lt_iff]
  by_cases h : ∃ n, StartsWithMaximal d n ε
  · obtain ⟨n, hn⟩ := h
    refine ⟨n, fun k hnk ↦ ?_, ?_⟩
    · rw [lubSeq_apply_of_startsWithMaximal hd hn k]
      simp [show ¬ k < n by omega, show k ≠ n by omega]
    · rw [lubSeq_apply_of_startsWithMaximal hd hn n]
      simp
  · push Not at h
    refine ⟨0, fun k hk0 ↦ ?_, ?_⟩
    · rw [lubSeq_of_not_startsWithMaximal h, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (by omega), add_zero]
    · rw [lubSeq_of_not_startsWithMaximal h, Finsupp.add_apply, Finsupp.single_eq_same]
      omega

/-- For positive even `d` and `IsChungGraham d ε`, `lubSeq d ε` is the colexicographic least upper
bound of `ε` in `{σ | IsChungGraham d σ}`. -/
theorem isLubIn_chungGraham_lubSeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) :
    IsLubIn {σ | IsChungGraham d σ} ε (lubSeq d ε) := by
  classical
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  rw [isLubIn_iff]
  refine ⟨isChungGraham_lubSeq hd_pos hd_even hε, toColex_lt_lubSeq hd ε, fun σ hσ hlt ↦ ?_⟩
  obtain ⟨l, heq_tail, hl_lt⟩ := toColex_lt_iff.mp hlt
  by_cases h : ∃ n, StartsWithMaximal d n ε
  · obtain ⟨n, hn⟩ := h
    have hn_le_l : n ≤ l := by
      by_contra hl_lt_n
      have hln : l < n := Nat.lt_of_not_le hl_lt_n
      let σ' := σ.filter (· < n)
      have hσ' : IsChungGraham d σ' := isChungGraham_filter_lt hd hn.one_le hσ
      have hord' : seqOrd σ' ≤ n := seqOrd_filter_lt_le σ hn.one_le
      have hle_max : toColex σ' ≤ toColex (maximalSeq d n) :=
        toColex_le_maximalSeq hd_pos hd_even hn.one_le hσ' hord'
      have hmax_lt : toColex (maximalSeq d n) < toColex σ' := by
        rw [toColex_lt_iff]
        refine ⟨l, fun k hkl ↦ ?_, ?_⟩
        · by_cases hkn : k < n
          · rw [← hn.apply hkn, Finsupp.filter_apply_pos (· < n) σ hkn, heq_tail k hkl]
          · have hnk : n ≤ k := Nat.le_of_not_lt hkn
            rw [maximalSeq_apply_of_le hnk, Finsupp.filter_apply_neg (· < n) σ hkn]
        · rw [← hn.apply hln, Finsupp.filter_apply_pos (· < n) σ hln]
          exact hl_lt
      exact absurd hmax_lt (not_lt_of_ge hle_max)
    rcases eq_or_lt_of_le hn_le_l with hnl | hn_lt_l
    · by_cases h_all_eq : lubSeq d ε = σ
      · rw [h_all_eq]
      · rcases eq_or_lt_of_le (show ε l + 1 ≤ σ l from hl_lt) with h_eq_l | h_lt_l
        · rw [toColex_le_iff]
          right
          let S : Finset ℕ := (Finset.range l).filter (fun k ↦ lubSeq d ε k ≠ σ k)
          have hS : S.Nonempty := by
            by_contra hS_empty
            rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
            apply h_all_eq
            ext k
            rcases lt_trichotomy k l with hkl | rfl | hlk
            · by_contra hne
              have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkl, hne⟩
              rw [hS_empty] at hmem
              exact Finset.notMem_empty k hmem
            · rw [lubSeq_apply_of_startsWithMaximal hd hn k, ← hnl]
              simp only [lt_irrefl, ↓reduceIte]
              rw [hnl]
              omega
            · rw [lubSeq_apply_of_startsWithMaximal hd hn k]
              simp only [show ¬ k < n by omega, show k ≠ n by omega, ↓reduceIte]
              exact heq_tail k hlk
          let q := S.max' hS
          have hqS := Finset.mem_filter.mp (Finset.max'_mem S hS)
          have hql : q < l := Finset.mem_range.mp hqS.1
          have hq_zero : lubSeq d ε q = 0 := by
            rw [lubSeq_apply_of_startsWithMaximal hd hn q]
            simp [show q < n by omega]
          have hq_pos : 0 < σ q := by
            have hne := hqS.2
            rw [hq_zero] at hne
            exact Nat.pos_of_ne_zero (Ne.symm hne)
          refine ⟨q, fun k hqk ↦ ?_, by omega⟩
          rcases lt_trichotomy k l with hkl | rfl | hlk
          · by_contra hne
            have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkl, hne⟩
            have hle_q := Finset.le_max' S k hmem
            omega
          · rw [lubSeq_apply_of_startsWithMaximal hd hn k, ← hnl]
            simp only [lt_irrefl, ↓reduceIte]
            rw [hnl]
            omega
          · rw [lubSeq_apply_of_startsWithMaximal hd hn k]
            simp only [show ¬ k < n by omega, show k ≠ n by omega, ↓reduceIte]
            exact heq_tail k hlk
        · refine le_of_lt (toColex_lt_iff.mpr ⟨l, fun k hkl ↦ ?_, ?_⟩)
          · rw [lubSeq_apply_of_startsWithMaximal hd hn k]
            simp only [show ¬ k < n by omega, show k ≠ n by omega, ↓reduceIte]
            exact heq_tail k hkl
          · rw [lubSeq_apply_of_startsWithMaximal hd hn l, ← hnl]
            simp only [lt_irrefl, ↓reduceIte]
            rw [hnl]
            omega
    · refine le_of_lt (toColex_lt_iff.mpr ⟨l, fun k hkl ↦ ?_, ?_⟩)
      · rw [lubSeq_apply_of_startsWithMaximal hd hn k]
        simp only [show ¬ k < n by omega, show k ≠ n by omega, ↓reduceIte]
        exact heq_tail k hkl
      · rw [lubSeq_apply_of_startsWithMaximal hd hn l]
        simpa [show ¬ l < n by omega, show l ≠ n by omega] using hl_lt
  · push Not at h
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · by_cases heq_zero : ε 0 + 1 = σ 0
      · have heq : lubSeq d ε = σ := by
          ext k
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · rw [lubSeq_of_not_startsWithMaximal h, Finsupp.add_apply, Finsupp.single_eq_same]
            exact heq_zero
          · rw [lubSeq_of_not_startsWithMaximal h, Finsupp.add_apply,
              Finsupp.single_eq_of_ne hk_pos.ne', add_zero]
            exact heq_tail k hk_pos
        rw [heq]
      · refine le_of_lt (toColex_lt_iff.mpr ⟨0, fun k hk0 ↦ ?_, ?_⟩)
        · rw [lubSeq_of_not_startsWithMaximal h, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hk0.ne', add_zero]
          exact heq_tail k hk0
        · rw [lubSeq_of_not_startsWithMaximal h, Finsupp.add_apply, Finsupp.single_eq_same]
          omega
    · refine le_of_lt (toColex_lt_iff.mpr ⟨l, fun k hkl ↦ ?_, ?_⟩)
      · rw [lubSeq_of_not_startsWithMaximal h, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (by omega), add_zero]
        exact heq_tail k hkl
      · rw [lubSeq_of_not_startsWithMaximal h, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hl_pos.ne', add_zero]
        exact hl_lt

/-- Uniqueness characterization of least upper bounds in `{σ | IsChungGraham d σ}`: for
positive even `d` and `IsChungGraham d ε`, `τ` is the least upper bound of `ε` iff `τ = lubSeq d
ε`. -/
theorem isLubIn_chungGraham_iff {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {ε τ : ℕ →₀ ℕ} (hε : IsChungGraham d ε) :
    IsLubIn {σ | IsChungGraham d σ} ε τ ↔ τ = lubSeq d ε := by
  refine ⟨fun h ↦ h.unique (isLubIn_chungGraham_lubSeq hd_pos hd_even hε), fun h ↦ ?_⟩
  subst h
  exact isLubIn_chungGraham_lubSeq hd_pos hd_even hε

/-- For `τ ∈ InE0 d` (positive even `d`), `τ + Finsupp.single 0 1` is the colexicographic least
upper bound of `τ` in `{σ | IsChungGraham d σ}`. -/
theorem isLubIn_chungGraham_of_inE0 {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {τ : ℕ →₀ ℕ} (hτ : InE0 d τ) :
    IsLubIn {σ | IsChungGraham d σ} τ (τ + Finsupp.single 0 1) := by
  have hcg := (inE_iff_isChungGraham hd_pos hd_even τ).mp hτ.inE
  rw [← lubSeq_of_inE0 hd_pos hd_even hτ]
  exact isLubIn_chungGraham_lubSeq hd_pos hd_even hcg

/-- For positive even `d`, `n ≥ 1`, and a concatenation `ε = β^{(n)} ∨ μ` of `maximalSeq d n`
with upper proper blocks `ζs`, `ε.filter (n ≤ ·) + Finsupp.single n 1` is the least upper bound
of `ε` in `{σ | IsChungGraham d σ}`. -/
theorem isLubIn_chungGraham_of_concatSeq_maximalSeq {d n : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    (hn : 1 ≤ n) {ζs : List (ℕ →₀ ℕ)} (hζs : ∀ ζ ∈ ζs, IsUpperProperBlock d ζ) :
    let ε := concatSeq (maximalSeq d n) (ζs.foldr concatSeq 0)
    IsLubIn {σ | IsChungGraham d σ} ε (ε.filter (n ≤ ·) + Finsupp.single n 1) := by
  intro ε
  have hE : InE d ε := inE_iff_concatSeq.mpr (Or.inr ⟨n, hn, ζs, hζs, rfl⟩)
  have hcg : IsChungGraham d ε := (inE_iff_isChungGraham hd_pos hd_even ε).mp hE
  rw [← lubSeq_of_concatSeq_maximalSeq hd_pos hd_even hn ζs]
  exact isLubIn_chungGraham_lubSeq hd_pos hd_even hcg

/-- Concrete example at `d = 4`: `lubSeq 4 (6, 5, 6, 0, 5, 6) = (0, 0, 0, 1, 5, 6)`. -/
theorem example_lubSeq_four :
    lubSeq 4 (ofTuple [6, 5, 6, 0, 5, 6]) = ofTuple [0, 0, 0, 1, 5, 6] ∧
      IsLubIn {σ | IsChungGraham 4 σ}
        (ofTuple [6, 5, 6, 0, 5, 6]) (ofTuple [0, 0, 0, 1, 5, 6]) := by
  let ε := ofTuple [6, 5, 6, 0, 5, 6]
  let τ := ofTuple [0, 0, 0, 1, 5, 6]
  have hd_pos : 0 < 4 := by decide
  have hd_even : Even 4 := ⟨2, rfl⟩
  have hstart : StartsWithMaximal 4 3 ε := by
    rw [startsWithMaximal_iff]
    refine ⟨by decide, fun k hk ↦ ?_⟩
    have hA4 : paramA 4 = 6 := paramA_four
    have hB4 : paramB 4 = 7 := paramB_four
    interval_cases k
    · simp [ε, maximalSeq_apply_zero_of_two_le (by decide : 2 ≤ 3), hB4]
    · simp [ε, maximalSeq_apply_of_one_le_lt (by decide : 1 ≤ 1) (by decide : 1 < 3 - 1), hA4]
    · have h2 : maximalSeq 4 3 2 = paramA 4 := by
        rw [show (2 : ℕ) = 3 - 1 by rfl, maximalSeq_apply_pred_of_two_le (by decide : 2 ≤ 3)]
      simp [ε, h2, hA4]
  have heq : lubSeq 4 ε = τ := by
    ext k
    rw [lubSeq_apply_of_startsWithMaximal (by decide) hstart k]
    rcases lt_or_ge k 6 with hk6 | hk6
    · interval_cases k <;> simp [ε, τ]
    · simp [ε, τ, show ¬ k < 3 by omega, show k ≠ 3 by omega, show ¬ k < 6 by omega]
  have hcg : IsChungGraham 4 ε := by
    rw [← inE_iff_isChungGraham hd_pos hd_even]
    refine inE_iff_concatSeq.mpr (Or.inr ⟨3, by decide, [ofTuple [0, 5, 6]], ?_, ?_⟩)
    · intro ζ hζ
      rw [List.mem_singleton.mp hζ]
      refine isUpperProperBlock_iff.mpr
        ⟨[0, 5, 6], (isUpperProperTuple_iff (by decide : 2 ≤ 4)).mpr ?_, rfl⟩
      exact Or.inr ⟨1, 0, by rw [paramA_four]; decide, by rw [paramA_four]; simp⟩
    · simp only [List.foldr_cons, List.foldr_nil, concatSeq_zero_right]
      ext k
      rw [concatSeq_apply, seqOrd_maximalSeq (by decide) (by decide : 1 ≤ 3)]
      rcases lt_or_ge k 6 with hk6 | hk6
      · have hA4 : paramA 4 = 6 := paramA_four
        have hB4 : paramB 4 = 7 := paramB_four
        interval_cases k
        · simp [ε, maximalSeq_apply_zero_of_two_le (by decide : 2 ≤ 3), hB4]
        · simp [ε, maximalSeq_apply_of_one_le_lt (by decide : 1 ≤ 1) (by decide : 1 < 3 - 1), hA4]
        · have h2 : maximalSeq 4 3 2 = paramA 4 := by
            rw [show (2 : ℕ) = 3 - 1 by rfl, maximalSeq_apply_pred_of_two_le (by decide : 2 ≤ 3)]
          simp [ε, h2, hA4]
        · simp [ε]
        · simp [ε]
        · simp [ε]
      · simp [ε, show ¬ k < 3 by omega, show ¬ k < 6 by omega, show ¬ k - 3 < 3 by omega]
  refine ⟨heq, ?_⟩
  change IsLubIn {σ | IsChungGraham 4 σ} ε τ
  rw [← heq]
  exact isLubIn_chungGraham_lubSeq hd_pos hd_even hcg

end Papers.arxiv_2504_00314

end
