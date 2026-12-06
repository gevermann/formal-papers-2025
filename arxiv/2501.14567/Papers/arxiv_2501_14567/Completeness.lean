module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, "A countable Boolean
   algebra that is Reichenbach's common cause complete", arXiv:2501.14567 (v1),
   https://arxiv.org/abs/2501.14567v1. Original paper copyright (c) 2025 Dominika Burešová, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_14567.CommonCause
public import Papers.arxiv_2501_14567.IntervalCardinality

/-!
# Common Cause Completeness of Subfield Half-Open Interval Algebras

This module proves Reichenbach common cause completeness for subfield half-open interval Boolean
algebras `(intervalSubalgebra K, intervalProb K)` on `(0, 1]` from Section 3 of Dominika Burešová,
*"A countable Boolean algebra that is Reichenbach's common cause complete"* (`arXiv:2501.14567v1`),
deduces the main countable and uncountable existence theorems, and provides concrete interval
witnesses illustrating the standing-assumption boundary conditions in the comparable-event and
union-versus-meet regimes:

1. **General subfield interval common cause completeness**: for every subfield `K : Subfield ℝ`,
   `(intervalSubalgebra K, intervalProb K)` is nontrivially common cause complete
   (`intervalProb_isCommonCauseComplete`, `not_isTriviallyCommonCauseComplete_intervalProb`,
   `intervalProb_isNontriviallyCommonCauseComplete`), combining subfield Darboux divisibility at
   the Reichenbach target below `a ⊓ b` when `a` and `b` are incomparable with strictly
   intermediate midpoint elements when `a < b` or `b < a`.
2. **Countable non-`σ`-complete rational interval example**: specialization to `K = ⊥`
   (`ratIntervalProb_isCommonCauseComplete`, `not_isTriviallyCommonCauseComplete_ratIntervalProb`,
   `ratIntervalProb_isNontriviallyCommonCauseComplete`), the main countable existence theorem
   (`exists_countable_nontriviallyCommonCauseComplete`), and a combined witness theorem recording
   countability, infinitude, atomlessness, strict positivity, nontrivial common cause completeness,
   and failure of `σ`-completeness (`ratIntervalSubalgebra_summary`,
   `exists_countable_nonSigmaComplete_nontriviallyCommonCauseComplete`).
3. **Concrete interval counterexamples on `(ratIntervalSubalgebra, ratIntervalProb)`**: explicit
   rational intervals `quarterInterval = (0, 1/4]`, `halfInterval = (0, 1/2]`,
   `threeEighthsInterval = (0, 3/8]`, and `secondQuarterInterval = (1/4, 1/2]` witnessing that for
   strictly comparable positively correlated events `a < b`, the Reichenbach target equals
   `p (a ⊓ b) = p a` so no `c ≤ a ⊓ b` is a distinct common cause while `a < c < b` succeeds
   (`not_isCommonCause_quarterInterval_halfInterval`), and that weakening `c ≤ a ⊓ b` to
   `c ≤ a ⊔ b` fails positive statistical relevance (`(RCCP3)`) even at the Reichenbach target
   measure (`not_isCommonCause_secondQuarterInterval`).
4. **Uncountable proper dense subfield interval algebras**: existence of a proper dense subfield
   `K < ⊤` of `ℝ` whose interval Boolean algebra is uncountable and nontrivially common cause
   complete (`exists_proper_uncountable_dense_subfield_nontriviallyCCC`,
   `exists_uncountable_nontriviallyCommonCauseComplete`).

## Main declarations

- `Papers.arxiv_2501_14567.intervalProb_isCommonCauseComplete`,
  `Papers.arxiv_2501_14567.not_isTriviallyCommonCauseComplete_intervalProb`,
  `Papers.arxiv_2501_14567.intervalProb_isNontriviallyCommonCauseComplete`
- `Papers.arxiv_2501_14567.ratIntervalProb_isCommonCauseComplete`,
  `Papers.arxiv_2501_14567.not_isTriviallyCommonCauseComplete_ratIntervalProb`,
  `Papers.arxiv_2501_14567.ratIntervalProb_isNontriviallyCommonCauseComplete`,
  `Papers.arxiv_2501_14567.exists_countable_nontriviallyCommonCauseComplete`,
  `Papers.arxiv_2501_14567.ratIntervalSubalgebra_summary`,
  `Papers.arxiv_2501_14567.exists_countable_nonSigmaComplete_nontriviallyCommonCauseComplete`
- `Papers.arxiv_2501_14567.quarterInterval`, `Papers.arxiv_2501_14567.halfInterval`,
  `Papers.arxiv_2501_14567.threeEighthsInterval`,
  `Papers.arxiv_2501_14567.secondQuarterInterval`,
  `Papers.arxiv_2501_14567.not_isCommonCause_quarterInterval_halfInterval`,
  `Papers.arxiv_2501_14567.not_isCommonCause_secondQuarterInterval`
- `Papers.arxiv_2501_14567.exists_proper_uncountable_dense_subfield_nontriviallyCCC`,
  `Papers.arxiv_2501_14567.exists_uncountable_nontriviallyCommonCauseComplete`

## Source correspondence

- `main.tex` (`arXiv:2501.14567v1`, Sections 1 and 3):
  - Section 1 (`main.tex` lines 89–96, non-necessity of `σ`-completeness for nontrivial common
    cause completeness): `ratIntervalSubalgebra_summary`,
    `exists_countable_nonSigmaComplete_nontriviallyCommonCauseComplete`.
  - Section 3, Proposition 3.5 and Construction 3.6 (`main.tex` lines 219–224):
    `intervalProb_isCommonCauseComplete`, `not_isTriviallyCommonCauseComplete_intervalProb`,
    `intervalProb_isNontriviallyCommonCauseComplete`, `ratIntervalProb_isCommonCauseComplete`,
    `not_isTriviallyCommonCauseComplete_ratIntervalProb`,
    `ratIntervalProb_isNontriviallyCommonCauseComplete`,
    `exists_countable_nontriviallyCommonCauseComplete`.
  - Section 3, uncountable dense division-subring remark (`main.tex` lines 225–228):
    `exists_proper_uncountable_dense_subfield_nontriviallyCCC`,
    `exists_uncountable_nontriviallyCommonCauseComplete`.

## Formalization Notes

1. **Comparable events `a < b` in Proposition 3.4 (`arXiv:2501.14567v1`, `main.tex` lines
   193–212)**:
   On `(ratIntervalSubalgebra, ratIntervalProb)`, the intervals `quarterInterval = (0, 1/4]` and
   `halfInterval = (0, 1/2]` satisfy `quarterInterval ≠ halfInterval`,
   `ratIntervalProb.cov quarterInterval halfInterval = 1 / 8 > 0`,
   `quarterInterval ≤ quarterInterval ⊓ halfInterval`, and
   `ratIntervalProb quarterInterval =
     reichenbachTarget ratIntervalProb quarterInterval halfInterval = 1 / 4`, yet `quarterInterval`
   is not distinct from the first event and in fact no `c ≤ quarterInterval ⊓ halfInterval` is a
   Reichenbach common cause, whereas the strictly intermediate interval
   `threeEighthsInterval = (0, 3/8]` is a Reichenbach common cause
   (`not_isCommonCause_quarterInterval_halfInterval`).
2. **Typographical `c ≤ a ∨ b` vs. `c ≤ a ∧ b` in Construction 3.6 (`arXiv:2501.14567v1`,
   `main.tex` line 223)**:
   Construction 3.6 notes `v ≤ p(a ∧ b)` and then writes `c ≤ a ∨ b` with `p(c) = v`. Replacing the
   intended bound `c ≤ a ∧ b` by `c ≤ a ∨ b` does not suffice: for `quarterInterval = (0, 1/4]` and
   `halfInterval = (0, 1/2]`, the disjoint subinterval `secondQuarterInterval = (1/4, 1/2]`
   satisfies `secondQuarterInterval ≤ quarterInterval ⊔ halfInterval` and
   `ratIntervalProb secondQuarterInterval =
     reichenbachTarget ratIntervalProb quarterInterval halfInterval = 1 / 4`, yet
   `ratIntervalProb.condProb quarterInterval secondQuarterInterval = 0 < 1 / 3 =
     ratIntervalProb.condProb quarterInterval secondQuarterIntervalᶜ`, violating `(RCCP3)`
   (`not_isCommonCause_secondQuarterInterval`). Using `c ≤ a ∧ b` for incomparable pairs (together
   with `a < c < b` / `b < c < a` for comparable pairs) completes the proof of Proposition 3.5
   (`intervalProb_isCommonCauseComplete`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_14567

open BooleanAlgebra

/-! ### Common cause completeness for subfield interval Boolean algebras -/

private lemma exists_strict_between_of_lt {K : Subfield ℝ} {x y : intervalSubalgebra K}
    (hxy : x < y) :
    ∃ c : intervalSubalgebra K, x < c ∧ c < y := by
  have hp := intervalProb_isStrictlyPositive K
  have hdiff_ne : y \ x ≠ ⊥ := fun h ↦ hxy.not_ge (sdiff_eq_bot_iff.mp h)
  have hdiff_pos : 0 < intervalProb K (y \ x) := hp.map_pos_iff.mpr hdiff_ne
  have hvK : intervalProb K (y \ x) / 2 ∈ K :=
    K.div_mem (intervalProb_mem_subfield K (y \ x)) (ofNat_mem K 2)
  obtain ⟨d, hd_le, hd_prob⟩ :=
    exists_le_and_intervalProb_eq K (y \ x) hvK (by linarith) (by linarith)
  have hdisj_xd : Disjoint x d := (disjoint_sdiff_self_right : Disjoint x (y \ x)).mono_right hd_le
  have hcy_le : x ⊔ d ≤ y := sup_le hxy.le (hd_le.trans sdiff_le)
  have hc_prob : intervalProb K (x ⊔ d) = intervalProb K x + intervalProb K (y \ x) / 2 := by
    rw [(intervalProb K).map_sup_disjoint hdisj_xd, hd_prob]
  have hy_prob : intervalProb K (y \ x) = intervalProb K y - intervalProb K x :=
    (intervalProb K).map_sdiff_of_le hxy.le
  refine ⟨x ⊔ d, ?_, ?_⟩
  · exact (intervalProb K).lt_of_le_of_map_lt le_sup_left (by linarith)
  · exact (intervalProb K).lt_of_le_of_map_lt hcy_le (by linarith)

/-- For every subfield `K : Subfield ℝ`, the restricted Lebesgue probability measure
`intervalProb K` on `intervalSubalgebra K` is Reichenbach common cause complete. -/
theorem intervalProb_isCommonCauseComplete (K : Subfield ℝ) :
    IsCommonCauseComplete (intervalProb K) := by
  rw [isCommonCauseComplete_iff]
  intro a b hab hcov
  have hp := intervalProb_isStrictlyPositive K
  by_cases hab_le : a ≤ b
  · obtain ⟨c, hac, hcb⟩ := exists_strict_between_of_lt (lt_of_le_of_ne hab_le hab)
    exact ⟨c, isCommonCause_of_lt_of_lt_of_strictPos hp hcov hac hcb⟩
  · by_cases hba_le : b ≤ a
    · obtain ⟨c, hbc, hca⟩ := exists_strict_between_of_lt (lt_of_le_of_ne hba_le hab.symm)
      have hcov' : 0 < (intervalProb K).cov b a := (intervalProb K).cov_comm a b ▸ hcov
      exact ⟨c, (isCommonCause_of_lt_of_lt_of_strictPos hp hcov' hbc hca).symm⟩
    · have hinf_lt_a : a ⊓ b < a :=
        lt_of_le_of_ne inf_le_left fun h ↦ hab_le (inf_eq_left.mp h)
      have hinf_lt_b : a ⊓ b < b :=
        lt_of_le_of_ne inf_le_right fun h ↦ hba_le (inf_eq_right.mp h)
      have hpa : intervalProb K (a ⊓ b) < intervalProb K a := hp.strictMono hinf_lt_a
      have hpb : intervalProb K (a ⊓ b) < intervalProb K b := hp.strictMono hinf_lt_b
      have hvK : reichenbachTarget (intervalProb K) a b ∈ K := by
        rw [reichenbachTarget_def]
        exact K.div_mem
          (K.sub_mem (intervalProb_mem_subfield K (a ⊓ b))
            (K.mul_mem (intervalProb_mem_subfield K a) (intervalProb_mem_subfield K b)))
          (K.sub_mem
            (K.sub_mem (K.add_mem (one_mem K) (intervalProb_mem_subfield K (a ⊓ b)))
              (intervalProb_mem_subfield K a))
            (intervalProb_mem_subfield K b))
      obtain ⟨hv_pos, hv_le⟩ := reichenbachTarget_pos_and_le (intervalProb K) hcov
      obtain ⟨c, hc_le, hc_prob⟩ :=
        exists_le_and_intervalProb_eq K (a ⊓ b) hvK hv_pos.le hv_le
      exact ⟨c, isCommonCause_of_le_inf_of_map_inf_lt (intervalProb K) hab hcov hpa hpb hc_le
        hc_prob⟩

/-- For every subfield `K : Subfield ℝ`, `intervalProb K` is not trivially common cause complete,
witnessed by the overlapping intervals `(0, 1/2]` and `(1/4, 5/8]` of covariance `1 / 16 > 0`. -/
theorem not_isTriviallyCommonCauseComplete_intervalProb (K : Subfield ℝ) :
    ¬ IsTriviallyCommonCauseComplete (intervalProb K) := by
  rw [not_isTriviallyCommonCauseComplete_iff]
  have h0K : (0 : ℝ) ∈ K := zero_mem K
  have h12K : (1 / 2 : ℝ) ∈ K := K.div_mem (one_mem K) (ofNat_mem K 2)
  have h14K : (1 / 4 : ℝ) ∈ K := K.div_mem (one_mem K) (ofNat_mem K 4)
  have h58K : (5 / 8 : ℝ) ∈ K := K.div_mem (ofNat_mem K 5) (ofNat_mem K 8)
  let a : intervalSubalgebra K :=
    intervalElem K 0 (1 / 2) h0K h12K le_rfl (by norm_num) (by norm_num)
  let b : intervalSubalgebra K :=
    intervalElem K (1 / 4) (5 / 8) h14K h58K (by norm_num) (by norm_num) (by norm_num)
  have hab_inf :
      a ⊓ b =
        intervalElem K (max 0 (1 / 4)) (min (1 / 2) (5 / 8))
          (by rcases max_choice (0 : ℝ) (1 / 4) with hm | hm <;> rwa [hm])
          (by rcases min_choice (1 / 2 : ℝ) (5 / 8) with hm | hm <;> rwa [hm])
          (le_max_left 0 (1 / 4)) (by norm_num)
          ((min_le_left (1 / 2) (5 / 8)).trans (by norm_num)) :=
    intervalElem_inf_intervalElem K h0K h12K h14K h58K le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcov : (intervalProb K).cov a b = 1 / 16 := by
    rw [ProbMeasure.cov_def, hab_inf]
    simp only [a, b, intervalProb_intervalElem]
    norm_num
  have hne : a ≠ b := by
    intro heq
    have hp := congrArg (intervalProb K) heq
    simp only [a, b, intervalProb_intervalElem] at hp
    norm_num at hp
  exact ⟨a, b, hne, by linarith⟩

/-- For every subfield `K : Subfield ℝ`, `(intervalSubalgebra K, intervalProb K)` is nontrivially
Reichenbach common cause complete. -/
theorem intervalProb_isNontriviallyCommonCauseComplete (K : Subfield ℝ) :
    IsNontriviallyCommonCauseComplete (intervalProb K) :=
  (isNontriviallyCommonCauseComplete_iff (intervalProb K)).mpr
    ⟨intervalProb_isCommonCauseComplete K, not_isTriviallyCommonCauseComplete_intervalProb K⟩

/-! ### Countable rational interval algebra and main existence theorems -/

/-- Restricted Lebesgue probability `ratIntervalProb` on the countable rational half-open interval
Boolean algebra `ratIntervalSubalgebra` is Reichenbach common cause complete. -/
theorem ratIntervalProb_isCommonCauseComplete : IsCommonCauseComplete ratIntervalProb :=
  intervalProb_isCommonCauseComplete ⊥

/-- Restricted Lebesgue probability `ratIntervalProb` on `ratIntervalSubalgebra` is not trivially
common cause complete. -/
theorem not_isTriviallyCommonCauseComplete_ratIntervalProb :
    ¬ IsTriviallyCommonCauseComplete ratIntervalProb :=
  not_isTriviallyCommonCauseComplete_intervalProb ⊥

/-- The countable rational half-open interval Boolean algebra `(ratIntervalSubalgebra,
ratIntervalProb)` is nontrivially Reichenbach common cause complete. -/
theorem ratIntervalProb_isNontriviallyCommonCauseComplete :
    IsNontriviallyCommonCauseComplete ratIntervalProb :=
  intervalProb_isNontriviallyCommonCauseComplete ⊥

/-- Existence of a countable Boolean algebra equipped with a finitely additive probability measure
that is nontrivially Reichenbach common cause complete. -/
theorem exists_countable_nontriviallyCommonCauseComplete :
    ∃ (B : Type) (_ : BooleanAlgebra B),
      Countable B ∧ ∃ p : ProbMeasure B, IsNontriviallyCommonCauseComplete p :=
  ⟨ratIntervalSubalgebra, inferInstance, inferInstance, ratIntervalProb,
    ratIntervalProb_isNontriviallyCommonCauseComplete⟩

/-- Combined structural summary for `(ratIntervalSubalgebra, ratIntervalProb)`: it is countable,
infinite, atomless, strictly positive, nontrivially Reichenbach common cause complete, and not
`σ`-complete. -/
theorem ratIntervalSubalgebra_summary :
    Countable ratIntervalSubalgebra ∧
      Infinite ratIntervalSubalgebra ∧
      BooleanAlgebra.IsAtomless ratIntervalSubalgebra ∧
      ratIntervalProb.IsStrictlyPositive ∧
      IsNontriviallyCommonCauseComplete ratIntervalProb ∧
      ∃ S : Set ratIntervalSubalgebra,
        S.Countable ∧ S.Nonempty ∧ ¬ ∃ u : ratIntervalSubalgebra, IsLUB S u :=
  ⟨inferInstance, inferInstance, inferInstance, intervalProb_isStrictlyPositive ⊥,
    ratIntervalProb_isNontriviallyCommonCauseComplete,
    not_exists_countable_isLUB_ratIntervalSubalgebra⟩

/-- Existence of a countable, infinite, atomless, non-`σ`-complete Boolean algebra carrying a
strictly positive finitely additive probability measure that is nontrivially Reichenbach common
cause complete. -/
theorem exists_countable_nonSigmaComplete_nontriviallyCommonCauseComplete :
    ∃ (B : Type) (_ : BooleanAlgebra B) (p : ProbMeasure B),
      Countable B ∧
        Infinite B ∧
        BooleanAlgebra.IsAtomless B ∧
        p.IsStrictlyPositive ∧
        IsNontriviallyCommonCauseComplete p ∧
        ∃ S : Set B, S.Countable ∧ S.Nonempty ∧ ¬ ∃ u : B, IsLUB S u :=
  ⟨ratIntervalSubalgebra, inferInstance, ratIntervalProb, ratIntervalSubalgebra_summary⟩

/-! ### Concrete interval counterexamples for comparable pairs and union bounds -/

/-- The rational half-open interval `(0, 1/4]` in `ratIntervalSubalgebra`. -/
@[nolint defsWithUnderscore]
noncomputable def quarterInterval : ratIntervalSubalgebra :=
  intervalElem ⊥ 0 (1 / 4) (zero_mem ⊥) (Subfield.div_mem ⊥ (one_mem ⊥) (ofNat_mem ⊥ 4))
    le_rfl (by norm_num) (by norm_num)

/-- The rational half-open interval `(0, 1/2]` in `ratIntervalSubalgebra`. -/
@[nolint defsWithUnderscore]
noncomputable def halfInterval : ratIntervalSubalgebra :=
  intervalElem ⊥ 0 (1 / 2) (zero_mem ⊥) (Subfield.div_mem ⊥ (one_mem ⊥) (ofNat_mem ⊥ 2))
    le_rfl (by norm_num) (by norm_num)

/-- The rational half-open interval `(0, 3/8]` in `ratIntervalSubalgebra`. -/
@[nolint defsWithUnderscore]
noncomputable def threeEighthsInterval : ratIntervalSubalgebra :=
  intervalElem ⊥ 0 (3 / 8) (zero_mem ⊥) (Subfield.div_mem ⊥ (ofNat_mem ⊥ 3) (ofNat_mem ⊥ 8))
    le_rfl (by norm_num) (by norm_num)

/-- The rational half-open interval `(1/4, 1/2]` in `ratIntervalSubalgebra`. -/
@[nolint defsWithUnderscore]
noncomputable def secondQuarterInterval : ratIntervalSubalgebra :=
  intervalElem ⊥ (1 / 4) (1 / 2)
    (Subfield.div_mem ⊥ (one_mem ⊥) (ofNat_mem ⊥ 4))
    (Subfield.div_mem ⊥ (one_mem ⊥) (ofNat_mem ⊥ 2))
    (by norm_num) (by norm_num) (by norm_num)

/-- Definitional unfolding of `quarterInterval`. -/
lemma quarterInterval_def :
    quarterInterval =
      intervalElem ⊥ 0 (1 / 4) (zero_mem ⊥) (Subfield.div_mem ⊥ (one_mem ⊥) (ofNat_mem ⊥ 4))
        le_rfl (by norm_num) (by norm_num) := by
  delta quarterInterval; rfl

/-- Definitional unfolding of `halfInterval`. -/
lemma halfInterval_def :
    halfInterval =
      intervalElem ⊥ 0 (1 / 2) (zero_mem ⊥) (Subfield.div_mem ⊥ (one_mem ⊥) (ofNat_mem ⊥ 2))
        le_rfl (by norm_num) (by norm_num) := by
  delta halfInterval; rfl

/-- Definitional unfolding of `threeEighthsInterval`. -/
lemma threeEighthsInterval_def :
    threeEighthsInterval =
      intervalElem ⊥ 0 (3 / 8) (zero_mem ⊥) (Subfield.div_mem ⊥ (ofNat_mem ⊥ 3) (ofNat_mem ⊥ 8))
        le_rfl (by norm_num) (by norm_num) := by
  delta threeEighthsInterval; rfl

/-- Definitional unfolding of `secondQuarterInterval`. -/
lemma secondQuarterInterval_def :
    secondQuarterInterval =
      intervalElem ⊥ (1 / 4) (1 / 2)
        (Subfield.div_mem ⊥ (one_mem ⊥) (ofNat_mem ⊥ 4))
        (Subfield.div_mem ⊥ (one_mem ⊥) (ofNat_mem ⊥ 2))
        (by norm_num) (by norm_num) (by norm_num) := by
  delta secondQuarterInterval; rfl

/-- Restricted Lebesgue probability of `quarterInterval` equals `1 / 4`. -/
lemma ratIntervalProb_quarterInterval : ratIntervalProb quarterInterval = 1 / 4 := by
  change intervalProb ⊥ quarterInterval = 1 / 4
  rw [quarterInterval_def, intervalProb_intervalElem]
  norm_num

/-- Restricted Lebesgue probability of `halfInterval` equals `1 / 2`. -/
lemma ratIntervalProb_halfInterval : ratIntervalProb halfInterval = 1 / 2 := by
  change intervalProb ⊥ halfInterval = 1 / 2
  rw [halfInterval_def, intervalProb_intervalElem]
  norm_num

/-- Restricted Lebesgue probability of `threeEighthsInterval` equals `3 / 8`. -/
lemma ratIntervalProb_threeEighthsInterval : ratIntervalProb threeEighthsInterval = 3 / 8 := by
  change intervalProb ⊥ threeEighthsInterval = 3 / 8
  rw [threeEighthsInterval_def, intervalProb_intervalElem]
  norm_num

/-- Restricted Lebesgue probability of `secondQuarterInterval` equals `1 / 4`. -/
lemma ratIntervalProb_secondQuarterInterval : ratIntervalProb secondQuarterInterval = 1 / 4 := by
  change intervalProb ⊥ secondQuarterInterval = 1 / 4
  rw [secondQuarterInterval_def, intervalProb_intervalElem]
  norm_num

private lemma quarterInterval_le_halfInterval : quarterInterval ≤ halfInterval :=
  intervalElem_le_intervalElem ⊥ _ _ _ _ le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) le_rfl (by norm_num)

private lemma quarterInterval_lt_threeEighthsInterval :
    quarterInterval < threeEighthsInterval := by
  have hle : quarterInterval ≤ threeEighthsInterval :=
    intervalElem_le_intervalElem ⊥ _ _ _ _ le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) le_rfl (by norm_num)
  refine ratIntervalProb.lt_of_le_of_map_lt hle ?_
  rw [ratIntervalProb_quarterInterval, ratIntervalProb_threeEighthsInterval]
  norm_num

private lemma threeEighthsInterval_lt_halfInterval :
    threeEighthsInterval < halfInterval := by
  have hle : threeEighthsInterval ≤ halfInterval :=
    intervalElem_le_intervalElem ⊥ _ _ _ _ le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) le_rfl (by norm_num)
  refine ratIntervalProb.lt_of_le_of_map_lt hle ?_
  rw [ratIntervalProb_threeEighthsInterval, ratIntervalProb_halfInterval]
  norm_num

/-- Concrete comparable-pair counterexample on `(ratIntervalSubalgebra, ratIntervalProb)`:
`quarterInterval = (0, 1/4]` and `halfInterval = (0, 1/2]` are distinct and positively correlated,
and `quarterInterval ≤ quarterInterval ⊓ halfInterval` attains the exact Reichenbach target measure
`1 / 4`, yet `quarterInterval` is not a Reichenbach common cause (indeed, no
`c ≤ quarterInterval ⊓ halfInterval` is a common cause), whereas the strictly intermediate interval
`threeEighthsInterval = (0, 3/8]` is a Reichenbach common cause. -/
theorem not_isCommonCause_quarterInterval_halfInterval :
    quarterInterval ≠ halfInterval ∧
      0 < ratIntervalProb.cov quarterInterval halfInterval ∧
      quarterInterval ≤ quarterInterval ⊓ halfInterval ∧
      ratIntervalProb quarterInterval =
        (ratIntervalProb (quarterInterval ⊓ halfInterval) -
          ratIntervalProb quarterInterval * ratIntervalProb halfInterval) /
          (1 + ratIntervalProb (quarterInterval ⊓ halfInterval) -
            ratIntervalProb quarterInterval - ratIntervalProb halfInterval) ∧
      ¬ IsCommonCause ratIntervalProb quarterInterval halfInterval quarterInterval ∧
      (∀ c : ratIntervalSubalgebra,
        c ≤ quarterInterval ⊓ halfInterval →
          ¬ IsCommonCause ratIntervalProb quarterInterval halfInterval c) ∧
      IsCommonCause ratIntervalProb quarterInterval halfInterval threeEighthsInterval := by
  have hle := quarterInterval_le_halfInterval
  have hinf : quarterInterval ⊓ halfInterval = quarterInterval := inf_eq_left.mpr hle
  have hne : quarterInterval ≠ halfInterval := by
    intro h
    have hp := congrArg ratIntervalProb h
    rw [ratIntervalProb_quarterInterval, ratIntervalProb_halfInterval] at hp
    norm_num at hp
  have hcov_eq : ratIntervalProb.cov quarterInterval halfInterval = 1 / 8 := by
    rw [ProbMeasure.cov_def, hinf, ratIntervalProb_quarterInterval, ratIntervalProb_halfInterval]
    norm_num
  have hcov_pos : 0 < ratIntervalProb.cov quarterInterval halfInterval := by linarith
  have htarget :
      ratIntervalProb quarterInterval =
        (ratIntervalProb (quarterInterval ⊓ halfInterval) -
          ratIntervalProb quarterInterval * ratIntervalProb halfInterval) /
          (1 + ratIntervalProb (quarterInterval ⊓ halfInterval) -
            ratIntervalProb quarterInterval - ratIntervalProb halfInterval) := by
    rw [hinf, ratIntervalProb_quarterInterval, ratIntervalProb_halfInterval]
    norm_num
  have hno_sub :
      ∀ c : ratIntervalSubalgebra,
        c ≤ quarterInterval ⊓ halfInterval →
          ¬ IsCommonCause ratIntervalProb quarterInterval halfInterval c := by
    intro c hc_le hcc
    have hc_gt :=
      (lt_and_lt_of_isCommonCause_of_le_of_strictPos (intervalProb_isStrictlyPositive ⊥) hle hcc).1
    exact (hc_le.trans_eq hinf).not_gt hc_gt
  have hcc_mid :
      IsCommonCause ratIntervalProb quarterInterval halfInterval threeEighthsInterval :=
    isCommonCause_of_lt_of_lt_of_strictPos (intervalProb_isStrictlyPositive ⊥) hcov_pos
      quarterInterval_lt_threeEighthsInterval threeEighthsInterval_lt_halfInterval
  exact ⟨hne, hcov_pos, hinf.symm.le, htarget, hno_sub quarterInterval hinf.symm.le, hno_sub,
    hcc_mid⟩

/-- Concrete counterexample showing that replacing `c ≤ a ⊓ b` by `c ≤ a ⊔ b` at the Reichenbach
target measure fails to produce a common cause: `secondQuarterInterval = (1/4, 1/2]` satisfies
`secondQuarterInterval ≤ quarterInterval ⊔ halfInterval` and has probability equal to
`reichenbachTarget ratIntervalProb quarterInterval halfInterval = 1 / 4`, yet
`ratIntervalProb.condProb quarterInterval secondQuarterInterval ≤
  ratIntervalProb.condProb quarterInterval secondQuarterIntervalᶜ` (`0 ≤ 1 / 3`), so
`secondQuarterInterval` is not a Reichenbach common cause of `quarterInterval` and
`halfInterval`. -/
theorem not_isCommonCause_secondQuarterInterval :
    secondQuarterInterval ≤ quarterInterval ⊔ halfInterval ∧
      ratIntervalProb secondQuarterInterval =
        reichenbachTarget ratIntervalProb quarterInterval halfInterval ∧
      ratIntervalProb.condProb quarterInterval secondQuarterInterval ≤
        ratIntervalProb.condProb quarterInterval secondQuarterIntervalᶜ ∧
      ¬ IsCommonCause ratIntervalProb quarterInterval halfInterval secondQuarterInterval := by
  have hle_half : secondQuarterInterval ≤ halfInterval :=
    intervalElem_le_intervalElem ⊥ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hle_sup : secondQuarterInterval ≤ quarterInterval ⊔ halfInterval :=
    hle_half.trans le_sup_right
  have hinf_qh : quarterInterval ⊓ halfInterval = quarterInterval :=
    inf_eq_left.mpr quarterInterval_le_halfInterval
  have htarget :
      ratIntervalProb secondQuarterInterval =
        reichenbachTarget ratIntervalProb quarterInterval halfInterval := by
    rw [reichenbachTarget_def, hinf_qh, ratIntervalProb_quarterInterval,
      ratIntervalProb_halfInterval, ratIntervalProb_secondQuarterInterval]
    norm_num
  have hdisj : Disjoint quarterInterval secondQuarterInterval :=
    disjoint_intervalElem_of_le ⊥ _ _ _ _ le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hcond_zero : ratIntervalProb.condProb quarterInterval secondQuarterInterval = 0 :=
    ratIntervalProb.condProb_eq_zero_of_disjoint hdisj
  have hcond_le :
      ratIntervalProb.condProb quarterInterval secondQuarterInterval ≤
        ratIntervalProb.condProb quarterInterval secondQuarterIntervalᶜ := by
    rw [hcond_zero]
    exact ratIntervalProb.condProb_nonneg quarterInterval secondQuarterIntervalᶜ
  refine ⟨hle_sup, htarget, hcond_le, fun hcc ↦ ?_⟩
  exact not_lt_of_ge hcond_le hcc.condProb_lt_left

/-! ### Uncountable proper dense subfield interval algebras -/

/-- There exists a proper subfield `K < ⊤` of `ℝ` whose half-open interval Boolean algebra
`intervalSubalgebra K` is uncountable and whose restricted Lebesgue probability measure
`intervalProb K` is nontrivially Reichenbach common cause complete. -/
theorem exists_proper_uncountable_dense_subfield_nontriviallyCCC :
    ∃ K : Subfield ℝ,
      K < ⊤ ∧
        Dense (K : Set ℝ) ∧
        ¬ Countable (intervalSubalgebra K) ∧
        IsNontriviallyCommonCauseComplete (intervalProb K) := by
  obtain ⟨K, hKlt, hKdense, hKuncount⟩ := exists_proper_uncountable_dense_subfield_real
  exact ⟨K, hKlt, hKdense, uncountable_intervalSubalgebra_of_not_countable hKuncount,
    intervalProb_isNontriviallyCommonCauseComplete K⟩

/-- Existence of an uncountable Boolean algebra equipped with a finitely additive probability
measure that is nontrivially Reichenbach common cause complete. -/
theorem exists_uncountable_nontriviallyCommonCauseComplete :
    ∃ (B : Type) (_ : BooleanAlgebra B),
      ¬ Countable B ∧ ∃ p : ProbMeasure B, IsNontriviallyCommonCauseComplete p := by
  obtain ⟨K, _, _, hBuncount, hBccc⟩ :=
    exists_proper_uncountable_dense_subfield_nontriviallyCCC
  exact ⟨intervalSubalgebra K, inferInstance, hBuncount, intervalProb K, hBccc⟩

end Papers.arxiv_2501_14567
