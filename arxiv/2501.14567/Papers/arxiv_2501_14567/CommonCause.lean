module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, "A countable Boolean
   algebra that is Reichenbach's common cause complete", arXiv:2501.14567 (v1),
   https://arxiv.org/abs/2501.14567v1. Original paper copyright (c) 2025 Dominika Burešová, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Order.BooleanAlgebra.Probability

/-!
# Reichenbach Common Causes and Screening-Off Criteria

This module formalizes the foundational notions and algebraic criteria for Reichenbach's Principle
of the Common Cause on Boolean algebras equipped with finitely additive probability measures from
Sections 2 and 3 of Dominika Burešová, *"A countable Boolean algebra that is Reichenbach's common
cause complete"* (`arXiv:2501.14567v1`):

1. **Reichenbach common causes and common cause completeness**: the four-condition common-cause
   relation `IsCommonCause`, Reichenbach's covariance positivity theorem `IsCommonCause.cov_pos`,
   the strict upper-bound observation `map_lt_one_and_lt_one_of_cov_pos`, and the completeness
   predicates `IsCommonCauseComplete`, `IsTriviallyCommonCauseComplete`, and
   `IsNontriviallyCommonCauseComplete`.
2. **Sub-intersection common-cause criteria and Reichenbach target bounds**: conditional
   independence at `c` and probability raising for `c ≤ a ⊓ b` (`condProb_eq_and_lt_of_le_inf`),
   the Reichenbach target value `reichenbachTarget` together with its positivity, `p (a ⊓ b)` upper
   bound (`reichenbachTarget_pos_and_le`, `div_cov_pos_and_le_map_inf`), gap identity
   (`map_inf_sub_reichenbachTarget`), and strict-inequality criterion
   (`reichenbachTarget_lt_map_inf_iff`), and the full four-condition screening-off theorem when
   `p c` attains the Reichenbach target (`condProb_reichenbach_of_le_inf_of_map_eq`,
   `isCommonCause_of_le_inf_of_map_eq`, `isCommonCause_of_le_inf_of_map_eq_iff`,
   `isCommonCause_of_le_inf_of_map_inf_lt`).
3. **Comparable-pair common causes**: intermediate elements `a ≤ c ≤ b` with `p a < p c < p b` as
   common causes when `0 < p.cov a b` (`isCommonCause_of_le_of_le_of_map_lt`,
   `isCommonCause_of_lt_of_lt_of_strictPos`) and the converse order forced on any common cause of
   `a ≤ b` under strict positivity (`lt_and_lt_of_isCommonCause_of_le_of_strictPos`).

## Main declarations

- `Papers.arxiv_2501_14567.IsCommonCause`, `Papers.arxiv_2501_14567.IsCommonCause.symm`,
  `Papers.arxiv_2501_14567.IsCommonCause.cov_pos`,
  `Papers.arxiv_2501_14567.map_lt_one_and_lt_one_of_cov_pos`
- `Papers.arxiv_2501_14567.IsCommonCauseComplete`,
  `Papers.arxiv_2501_14567.IsTriviallyCommonCauseComplete`,
  `Papers.arxiv_2501_14567.IsTriviallyCommonCauseComplete.isCommonCauseComplete`,
  `Papers.arxiv_2501_14567.IsNontriviallyCommonCauseComplete`
- `Papers.arxiv_2501_14567.condProb_eq_and_lt_of_le_inf`,
  `Papers.arxiv_2501_14567.condProb_inf_eq_mul_of_le_inf`,
  `Papers.arxiv_2501_14567.condProb_lt_left_of_le_inf`,
  `Papers.arxiv_2501_14567.condProb_lt_right_of_le_inf`
- `Papers.arxiv_2501_14567.reichenbachTarget`,
  `Papers.arxiv_2501_14567.reichenbachTarget_pos_and_le`,
  `Papers.arxiv_2501_14567.div_cov_pos_and_le_map_inf`,
  `Papers.arxiv_2501_14567.map_inf_sub_reichenbachTarget`,
  `Papers.arxiv_2501_14567.reichenbachTarget_lt_map_inf_iff`
- `Papers.arxiv_2501_14567.condProb_reichenbach_of_le_inf_of_map_eq`,
  `Papers.arxiv_2501_14567.isCommonCause_of_le_inf_of_map_eq`,
  `Papers.arxiv_2501_14567.isCommonCause_of_le_inf_of_map_eq_iff`,
  `Papers.arxiv_2501_14567.isCommonCause_of_le_inf_of_map_inf_lt`
- `Papers.arxiv_2501_14567.isCommonCause_of_le_of_le_of_map_lt`,
  `Papers.arxiv_2501_14567.isCommonCause_of_lt_of_lt_of_strictPos`,
  `Papers.arxiv_2501_14567.lt_and_lt_of_isCommonCause_of_le_of_strictPos`

## Source correspondence

- `main.tex` (`arXiv:2501.14567v1`, Sections 2–3, lines 99–212):
  - Section 2, Definition 2.1 (`main.tex` lines 102–106): `BooleanAlgebra.ProbMeasure.cov`
    (from `PaperLib.Order.BooleanAlgebra.Probability`).
  - Section 2, Definition 2.2 (`eqn:RCCP1`–`eqn:RCCP4`, `main.tex` lines 108–132):
    `IsCommonCause`, `IsCommonCauseComplete`.
  - Section 2, covariance positivity and upper-bound remarks (`main.tex` lines 134–135):
    `IsCommonCause.cov_pos`, `map_lt_one_and_lt_one_of_cov_pos`.
  - Section 2, Definition 2.3 (`triv`, `main.tex` lines 137–140):
    `IsTriviallyCommonCauseComplete`, `IsTriviallyCommonCauseComplete.isCommonCauseComplete`,
    `IsNontriviallyCommonCauseComplete`.
  - Section 3, Proposition 3.1 (`main.tex` lines 145–157):
    `condProb_eq_and_lt_of_le_inf`, `condProb_inf_eq_mul_of_le_inf`,
    `condProb_lt_left_of_le_inf`, `condProb_lt_right_of_le_inf`.
  - Section 3, Proposition 3.2 (`3.2`) and Note 3.3 (`main.tex` lines 160–190):
    `reichenbachTarget`, `reichenbachTarget_pos_and_le`, `div_cov_pos_and_le_map_inf`,
    `map_inf_sub_reichenbachTarget`, `reichenbachTarget_lt_map_inf_iff`.
  - Section 3, Proposition 3.4 (`main.tex` lines 193–212) and comparable-pair companion criteria:
    `condProb_reichenbach_of_le_inf_of_map_eq`, `isCommonCause_of_le_inf_of_map_eq`,
    `isCommonCause_of_le_inf_of_map_eq_iff`, `isCommonCause_of_le_inf_of_map_inf_lt`,
    `isCommonCause_of_le_of_le_of_map_lt`, `isCommonCause_of_lt_of_lt_of_strictPos`,
    `lt_and_lt_of_isCommonCause_of_le_of_strictPos`.

## Formalization Notes

1. **Distinctness in Proposition 3.4 (`arXiv:2501.14567v1`, `main.tex` lines 193–212)**:
   Proposition 3.4 states that if $\mathrm{cov}_p(a, b) > 0$, $c \le a \wedge b$, and
   $p(c) = \frac{p(a \wedge b) - p(a)p(b)}{1 + p(a \wedge b) - p(a) - p(b)}$, then $c$ is a common
   cause of $a, b$. Its proof establishes condition (RCCP2), which together with Proposition 3.1
   yields all four Reichenbach conditions (RCCP1)–(RCCP4) unconditionally
   (`condProb_reichenbach_of_le_inf_of_map_eq`). Because Definition 2.2 requires $a, b, c$ to be
   pairwise distinct, when $a < b$ the target value equals $p(a \wedge b) = p(a)$, so under strict
   positivity $c \le a \wedge b = a$ forces $c = a$
   (`lt_and_lt_of_isCommonCause_of_le_of_strictPos`); in that comparable regime any strictly
   intermediate element $a < c < b$ serves as a common cause instead
   (`isCommonCause_of_lt_of_lt_of_strictPos`), whereas whenever $p(a \wedge b) < p(a)$ and
   $p(a \wedge b) < p(b)$ with $a \ne b$, distinctness $c \ne a$ and $c \ne b$ holds automatically
   (`isCommonCause_of_le_inf_of_map_inf_lt`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_14567

open BooleanAlgebra

/-! ### Reichenbach common causes and common cause completeness -/

section CommonCauseDefs

variable {B : Type*} [BooleanAlgebra B]

/-- Reichenbach common cause relation on a Boolean algebra with probability measure `p`: `c` is a
common cause of `a` and `b` if `a, b, c` are pairwise distinct, both `c` and `cᶜ` have strictly
positive probability, `c` and `cᶜ` screen off `a` from `b` (`p(a ⊓ b | c) = p(a | c) * p(b | c)`
and `p(a ⊓ b | cᶜ) = p(a | cᶜ) * p(b | cᶜ)`), and `c` raises the conditional probability of both
`a` and `b` (`p(a | cᶜ) < p(a | c)` and `p(b | cᶜ) < p(b | c)`). -/
@[nolint defsWithUnderscore]
def IsCommonCause (p : ProbMeasure B) (a b c : B) : Prop :=
  a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
    0 < p c ∧ 0 < p cᶜ ∧
    p.condProb (a ⊓ b) c = p.condProb a c * p.condProb b c ∧
    p.condProb (a ⊓ b) cᶜ = p.condProb a cᶜ * p.condProb b cᶜ ∧
    p.condProb a cᶜ < p.condProb a c ∧
    p.condProb b cᶜ < p.condProb b c

lemma isCommonCause_def (p : ProbMeasure B) (a b c : B) :
    IsCommonCause p a b c =
      (a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
        0 < p c ∧ 0 < p cᶜ ∧
        p.condProb (a ⊓ b) c = p.condProb a c * p.condProb b c ∧
        p.condProb (a ⊓ b) cᶜ = p.condProb a cᶜ * p.condProb b cᶜ ∧
        p.condProb a cᶜ < p.condProb a c ∧
        p.condProb b cᶜ < p.condProb b c) := by delta IsCommonCause; rfl

@[simp, grind =]
lemma isCommonCause_iff (p : ProbMeasure B) (a b c : B) :
    IsCommonCause p a b c ↔
      a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
        0 < p c ∧ 0 < p cᶜ ∧
        p.condProb (a ⊓ b) c = p.condProb a c * p.condProb b c ∧
        p.condProb (a ⊓ b) cᶜ = p.condProb a cᶜ * p.condProb b cᶜ ∧
        p.condProb a cᶜ < p.condProb a c ∧
        p.condProb b cᶜ < p.condProb b c := Iff.rfl

namespace IsCommonCause

/-- Events `a` and `b` admitting a common cause are distinct. -/
lemma ne {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) : a ≠ b :=
  (isCommonCause_iff p a b c).mp h |>.1

/-- A common cause `c` of `a` and `b` is distinct from `a`. -/
lemma ne_left {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) : c ≠ a :=
  (isCommonCause_iff p a b c).mp h |>.2.1

/-- A common cause `c` of `a` and `b` is distinct from `b`. -/
lemma ne_right {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) : c ≠ b :=
  (isCommonCause_iff p a b c).mp h |>.2.2.1

/-- Every common cause `c` has strictly positive probability `0 < p c`. -/
lemma map_pos {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) : 0 < p c :=
  (isCommonCause_iff p a b c).mp h |>.2.2.2.1

/-- The complement `cᶜ` of every common cause `c` has strictly positive probability `0 < p cᶜ`. -/
lemma map_compl_pos {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) : 0 < p cᶜ :=
  (isCommonCause_iff p a b c).mp h |>.2.2.2.2.1

/-- Conditional independence (screening off) of `a` and `b` given a common cause `c`. -/
lemma condProb_inf {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) :
    p.condProb (a ⊓ b) c = p.condProb a c * p.condProb b c :=
  (isCommonCause_iff p a b c).mp h |>.2.2.2.2.2.1

/-- Conditional independence (screening off) of `a` and `b` given the complement `cᶜ` of a common
cause `c`. -/
lemma condProb_inf_compl {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) :
    p.condProb (a ⊓ b) cᶜ = p.condProb a cᶜ * p.condProb b cᶜ :=
  (isCommonCause_iff p a b c).mp h |>.2.2.2.2.2.2.1

/-- Positive statistical relevance of a common cause `c` for the first event `a`. -/
lemma condProb_lt_left {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) :
    p.condProb a cᶜ < p.condProb a c :=
  (isCommonCause_iff p a b c).mp h |>.2.2.2.2.2.2.2.1

/-- Positive statistical relevance of a common cause `c` for the second event `b`. -/
lemma condProb_lt_right {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) :
    p.condProb b cᶜ < p.condProb b c :=
  (isCommonCause_iff p a b c).mp h |>.2.2.2.2.2.2.2.2

/-- Symmetry of the common cause relation in the correlated events `a` and `b`. -/
theorem symm {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) :
    IsCommonCause p b a c :=
  (isCommonCause_iff p b a c).mpr
    ⟨h.ne.symm, h.ne_right, h.ne_left, h.map_pos, h.map_compl_pos,
      by rw [inf_comm, h.condProb_inf, mul_comm],
      by rw [inf_comm, h.condProb_inf_compl, mul_comm],
      h.condProb_lt_right, h.condProb_lt_left⟩

/-- Reichenbach's covariance positivity theorem: if `a` and `b` admit a common cause `c`, then
their covariance `p.cov a b` is strictly positive. -/
theorem cov_pos {p : ProbMeasure B} {a b c : B} (h : IsCommonCause p a b c) :
    0 < p.cov a b := by
  rw [p.cov_eq_of_cond_indep h.map_pos h.map_compl_pos h.condProb_inf h.condProb_inf_compl]
  exact mul_pos
    (mul_pos (mul_pos h.map_pos h.map_compl_pos) (sub_pos.mpr h.condProb_lt_left))
    (sub_pos.mpr h.condProb_lt_right)

end IsCommonCause

/-- Symmetry equivalence for `IsCommonCause` in the first two arguments. -/
theorem isCommonCause_comm (p : ProbMeasure B) (a b c : B) :
    IsCommonCause p a b c ↔ IsCommonCause p b a c :=
  ⟨IsCommonCause.symm, IsCommonCause.symm⟩

/-- Any two positively correlated events `a` and `b` (`0 < p.cov a b`) each have probability
strictly less than `1`. -/
theorem map_lt_one_and_lt_one_of_cov_pos (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    p a < 1 ∧ p b < 1 :=
  ⟨p.map_lt_one_left_of_cov_pos hcov, p.map_lt_one_right_of_cov_pos hcov⟩

/-- Common cause completeness (CCC): every pair of distinct positively correlated events in `B`
admits a Reichenbach common cause in `B`. -/
@[nolint defsWithUnderscore]
def IsCommonCauseComplete (p : ProbMeasure B) : Prop :=
  ∀ ⦃a b : B⦄, a ≠ b → 0 < p.cov a b → ∃ c : B, IsCommonCause p a b c

lemma isCommonCauseComplete_def (p : ProbMeasure B) :
    IsCommonCauseComplete p =
      (∀ ⦃a b : B⦄, a ≠ b → 0 < p.cov a b → ∃ c : B, IsCommonCause p a b c) := by
  delta IsCommonCauseComplete; rfl

@[simp, grind =]
lemma isCommonCauseComplete_iff (p : ProbMeasure B) :
    IsCommonCauseComplete p ↔
      ∀ a b : B, a ≠ b → 0 < p.cov a b → ∃ c : B, IsCommonCause p a b c :=
  ⟨fun h a b hab hcov ↦ @h a b hab hcov, fun h a b hab hcov ↦ h a b hab hcov⟩

/-- Trivial common cause completeness: no pair of distinct events in `B` has strictly positive
covariance (`p.cov a b ≤ 0` for all `a ≠ b`). -/
@[nolint defsWithUnderscore]
def IsTriviallyCommonCauseComplete (p : ProbMeasure B) : Prop :=
  ∀ ⦃a b : B⦄, a ≠ b → p.cov a b ≤ 0

lemma isTriviallyCommonCauseComplete_def (p : ProbMeasure B) :
    IsTriviallyCommonCauseComplete p = (∀ ⦃a b : B⦄, a ≠ b → p.cov a b ≤ 0) := by
  delta IsTriviallyCommonCauseComplete; rfl

@[simp, grind =]
lemma isTriviallyCommonCauseComplete_iff (p : ProbMeasure B) :
    IsTriviallyCommonCauseComplete p ↔ ∀ a b : B, a ≠ b → p.cov a b ≤ 0 :=
  ⟨fun h a b hab ↦ @h a b hab, fun h a b hab ↦ h a b hab⟩

/-- Failure of trivial common cause completeness is equivalent to the existence of two distinct
positively correlated events. -/
theorem not_isTriviallyCommonCauseComplete_iff (p : ProbMeasure B) :
    ¬ IsTriviallyCommonCauseComplete p ↔ ∃ a b : B, a ≠ b ∧ 0 < p.cov a b := by
  rw [isTriviallyCommonCauseComplete_iff]
  push Not
  rfl

/-- Every trivially common cause complete probability measure is vacuously common cause complete. -/
theorem IsTriviallyCommonCauseComplete.isCommonCauseComplete {p : ProbMeasure B}
    (h : IsTriviallyCommonCauseComplete p) : IsCommonCauseComplete p :=
  (isCommonCauseComplete_iff p).mpr fun _ _ hab hcov ↦
    absurd hcov (not_lt_of_ge ((isTriviallyCommonCauseComplete_iff p).mp h _ _ hab))

/-- Nontrivial common cause completeness: `(B, p)` is common cause complete and admits at least one
pair of distinct positively correlated events. -/
@[nolint defsWithUnderscore]
def IsNontriviallyCommonCauseComplete (p : ProbMeasure B) : Prop :=
  IsCommonCauseComplete p ∧ ¬ IsTriviallyCommonCauseComplete p

lemma isNontriviallyCommonCauseComplete_def (p : ProbMeasure B) :
    IsNontriviallyCommonCauseComplete p =
      (IsCommonCauseComplete p ∧ ¬ IsTriviallyCommonCauseComplete p) := by
  delta IsNontriviallyCommonCauseComplete; rfl

@[simp, grind =]
lemma isNontriviallyCommonCauseComplete_iff (p : ProbMeasure B) :
    IsNontriviallyCommonCauseComplete p ↔
      IsCommonCauseComplete p ∧ ¬ IsTriviallyCommonCauseComplete p := Iff.rfl

/-- Explicit witness characterization of `IsNontriviallyCommonCauseComplete`. -/
theorem isNontriviallyCommonCauseComplete_iff_exists (p : ProbMeasure B) :
    IsNontriviallyCommonCauseComplete p ↔
      IsCommonCauseComplete p ∧ ∃ a b : B, a ≠ b ∧ 0 < p.cov a b := by
  rw [isNontriviallyCommonCauseComplete_iff, not_isTriviallyCommonCauseComplete_iff]

end CommonCauseDefs

/-! ### Sub-intersection screening-off and Reichenbach target bounds -/

section SubIntersectionAndTarget

variable {B : Type*} [BooleanAlgebra B]

/-- Any event `c ≤ a ⊓ b` of strictly positive probability screens off `a` from `b` given `c`,
with both sides of `p(a ⊓ b | c) = p(a | c) * p(b | c)` equal to `1`. -/
theorem condProb_inf_eq_mul_of_le_inf (p : ProbMeasure B) {a b c : B}
    (hc_le : c ≤ a ⊓ b) (hc_pos : 0 < p c) :
    p.condProb (a ⊓ b) c = p.condProb a c * p.condProb b c := by
  rw [p.condProb_eq_one_of_le hc_le hc_pos,
    p.condProb_eq_one_of_le (hc_le.trans inf_le_left) hc_pos,
    p.condProb_eq_one_of_le (hc_le.trans inf_le_right) hc_pos, mul_one]

private lemma condProb_lt_of_le_of_lt_one (p : ProbMeasure B) {x c : B}
    (hc_le : c ≤ x) (hx_lt : p x < 1) (hc_pos : 0 < p c) :
    p.condProb x cᶜ < p.condProb x c := by
  have hc_lt_one : p c < 1 := (p.mono hc_le).trans_lt hx_lt
  have hc_compl_pos : 0 < p cᶜ := p.map_compl_pos_iff.mpr hc_lt_one
  have hpart : p (x ⊓ cᶜ) = p x - p c := by
    have h := p.map_inf_add_map_inf_compl x c
    rw [inf_eq_right.mpr hc_le] at h
    linarith
  rw [p.condProb_eq_one_of_le hc_le hc_pos, ProbMeasure.condProb_def, hpart,
    div_lt_one hc_compl_pos, p.map_compl]
  linarith

/-- If `c ≤ a ⊓ b`, `0 < p.cov a b`, and `0 < p c`, then `c` strictly raises the conditional
probability of `a` (`p(a | cᶜ) < p(a | c)`). -/
theorem condProb_lt_left_of_le_inf (p : ProbMeasure B) {a b c : B}
    (hc_le : c ≤ a ⊓ b) (hcov : 0 < p.cov a b) (hc_pos : 0 < p c) :
    p.condProb a cᶜ < p.condProb a c :=
  condProb_lt_of_le_of_lt_one p (hc_le.trans inf_le_left)
    (p.map_lt_one_left_of_cov_pos hcov) hc_pos

/-- If `c ≤ a ⊓ b`, `0 < p.cov a b`, and `0 < p c`, then `c` strictly raises the conditional
probability of `b` (`p(b | cᶜ) < p(b | c)`). -/
theorem condProb_lt_right_of_le_inf (p : ProbMeasure B) {a b c : B}
    (hc_le : c ≤ a ⊓ b) (hcov : 0 < p.cov a b) (hc_pos : 0 < p c) :
    p.condProb b cᶜ < p.condProb b c :=
  condProb_lt_of_le_of_lt_one p (hc_le.trans inf_le_right)
    (p.map_lt_one_right_of_cov_pos hcov) hc_pos

/-- Whenever `c ≤ a ⊓ b`, `0 < p.cov a b`, and `0 < p c`, the complement `cᶜ` has strictly positive
probability, `c` screens off `a` from `b` (`p(a ⊓ b | c) = p(a | c) * p(b | c)`), and `c` strictly
raises the conditional probabilities of both `a` and `b`. -/
theorem condProb_eq_and_lt_of_le_inf (p : ProbMeasure B) {a b c : B}
    (hc_le : c ≤ a ⊓ b) (hcov : 0 < p.cov a b) (hc_pos : 0 < p c) :
    0 < p cᶜ ∧
      p.condProb (a ⊓ b) c = p.condProb a c * p.condProb b c ∧
      p.condProb a cᶜ < p.condProb a c ∧
      p.condProb b cᶜ < p.condProb b c := by
  have hc_lt_one : p c < 1 :=
    (p.mono (hc_le.trans inf_le_left)).trans_lt (p.map_lt_one_left_of_cov_pos hcov)
  exact ⟨p.map_compl_pos_iff.mpr hc_lt_one,
    condProb_inf_eq_mul_of_le_inf p hc_le hc_pos,
    condProb_lt_left_of_le_inf p hc_le hcov hc_pos,
    condProb_lt_right_of_le_inf p hc_le hcov hc_pos⟩

/-- Reichenbach target probability `(p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b)` for a
sub-intersection common cause `c ≤ a ⊓ b` of positively correlated events `a` and `b`. -/
@[nolint defsWithUnderscore]
noncomputable def reichenbachTarget (p : ProbMeasure B) (a b : B) : ℝ :=
  (p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b)

lemma reichenbachTarget_def (p : ProbMeasure B) (a b : B) :
    reichenbachTarget p a b = (p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b) := by
  delta reichenbachTarget; rfl

/-- Symmetry of `reichenbachTarget` in `a` and `b`. -/
lemma reichenbachTarget_comm (p : ProbMeasure B) (a b : B) :
    reichenbachTarget p a b = reichenbachTarget p b a := by
  rw [reichenbachTarget_def, reichenbachTarget_def, inf_comm]
  congr 1 <;> ring

/-- Expression of `reichenbachTarget` with numerator `p.cov a b`. -/
lemma reichenbachTarget_eq_cov_div (p : ProbMeasure B) (a b : B) :
    reichenbachTarget p a b = p.cov a b / (1 + p (a ⊓ b) - p a - p b) := by
  rw [reichenbachTarget_def, ProbMeasure.cov_def]

/-- Expression of `reichenbachTarget` as `p.cov a b / p (aᶜ ⊓ bᶜ)`. -/
lemma reichenbachTarget_eq_cov_div_compl (p : ProbMeasure B) (a b : B) :
    reichenbachTarget p a b = p.cov a b / p (aᶜ ⊓ bᶜ) := by
  rw [reichenbachTarget_eq_cov_div, p.map_compl_inf_compl]

/-- Exact algebraic gap between `p (a ⊓ b)` and `reichenbachTarget p a b` when `0 < p.cov a b`:
`p (a ⊓ b) - reichenbachTarget p a b =
  (p a - p (a ⊓ b)) * (p b - p (a ⊓ b)) / (1 + p (a ⊓ b) - p a - p b)`. -/
theorem map_inf_sub_reichenbachTarget (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    p (a ⊓ b) - reichenbachTarget p a b =
      (p a - p (a ⊓ b)) * (p b - p (a ⊓ b)) / (1 + p (a ⊓ b) - p a - p b) := by
  have hd : 1 + p (a ⊓ b) - p a - p b ≠ 0 := (p.one_add_map_inf_sub_pos_of_cov_pos hcov).ne'
  rw [reichenbachTarget_def]
  field_simp [hd]
  ring

/-- For positively correlated events `a` and `b` (`0 < p.cov a b`), the Reichenbach target satisfies
`0 < reichenbachTarget p a b` and `reichenbachTarget p a b ≤ p (a ⊓ b)`. -/
theorem reichenbachTarget_pos_and_le (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    0 < reichenbachTarget p a b ∧ reichenbachTarget p a b ≤ p (a ⊓ b) := by
  have hd : 0 < 1 + p (a ⊓ b) - p a - p b := p.one_add_map_inf_sub_pos_of_cov_pos hcov
  refine ⟨?_, ?_⟩
  · rw [reichenbachTarget_eq_cov_div]
    exact div_pos hcov hd
  · have ha : 0 ≤ p a - p (a ⊓ b) := sub_nonneg.mpr (p.mono inf_le_left)
    have hb : 0 ≤ p b - p (a ⊓ b) := sub_nonneg.mpr (p.mono inf_le_right)
    have hgap : 0 ≤ p (a ⊓ b) - reichenbachTarget p a b := by
      rw [map_inf_sub_reichenbachTarget p hcov]
      exact div_nonneg (mul_nonneg ha hb) hd.le
    linarith

/-- Whenever `0 < p.cov a b`, the fraction
`(p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b)` is strictly positive and bounded above by
`p (a ⊓ b)`. -/
theorem div_cov_pos_and_le_map_inf (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    0 < (p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b) ∧
      (p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b) ≤ p (a ⊓ b) :=
  reichenbachTarget_pos_and_le p hcov

/-- When `0 < p.cov a b`, the Reichenbach target is strictly smaller than `p (a ⊓ b)` if and only
if `p (a ⊓ b) < p a` and `p (a ⊓ b) < p b`. -/
theorem reichenbachTarget_lt_map_inf_iff (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    reichenbachTarget p a b < p (a ⊓ b) ↔ p (a ⊓ b) < p a ∧ p (a ⊓ b) < p b := by
  have hd : 0 < 1 + p (a ⊓ b) - p a - p b := p.one_add_map_inf_sub_pos_of_cov_pos hcov
  have ha : 0 ≤ p a - p (a ⊓ b) := sub_nonneg.mpr (p.mono inf_le_left)
  have hb : 0 ≤ p b - p (a ⊓ b) := sub_nonneg.mpr (p.mono inf_le_right)
  rw [← sub_pos, map_inf_sub_reichenbachTarget p hcov, div_pos_iff_of_pos_right hd]
  refine ⟨fun hprod ↦ ⟨?_, ?_⟩,
    fun ⟨hlt_a, hlt_b⟩ ↦ mul_pos (sub_pos.mpr hlt_a) (sub_pos.mpr hlt_b)⟩
  · contrapose! hprod
    have heq : p a - p (a ⊓ b) = 0 := le_antisymm (sub_nonpos.mpr hprod) ha
    rw [heq, zero_mul]
  · contrapose! hprod
    have heq : p b - p (a ⊓ b) = 0 := le_antisymm (sub_nonpos.mpr hprod) hb
    rw [heq, mul_zero]

/-- Full four-condition Reichenbach screening-off theorem for sub-intersection witnesses: if
`0 < p.cov a b`, `c ≤ a ⊓ b`, and
`p c = (p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b)`, then `0 < p c`, `0 < p cᶜ`, both `c`
and `cᶜ` screen off `a` from `b`, and `c` strictly raises the conditional probabilities of `a` and
`b`. -/
theorem condProb_reichenbach_of_le_inf_of_map_eq (p : ProbMeasure B) {a b c : B}
    (hcov : 0 < p.cov a b) (hc_le : c ≤ a ⊓ b)
    (hc_eq : p c = (p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b)) :
    0 < p c ∧ 0 < p cᶜ ∧
      p.condProb (a ⊓ b) c = p.condProb a c * p.condProb b c ∧
      p.condProb (a ⊓ b) cᶜ = p.condProb a cᶜ * p.condProb b cᶜ ∧
      p.condProb a cᶜ < p.condProb a c ∧
      p.condProb b cᶜ < p.condProb b c := by
  have hc_pos : 0 < p c := hc_eq ▸ (div_cov_pos_and_le_map_inf p hcov).1
  obtain ⟨hc_compl_pos, hrccp1, hrccp3, hrccp4⟩ :=
    condProb_eq_and_lt_of_le_inf p hc_le hcov hc_pos
  refine ⟨hc_pos, hc_compl_pos, hrccp1, ?_, hrccp3, hrccp4⟩
  have hd : 1 + p (a ⊓ b) - p a - p b ≠ 0 := (p.one_add_map_inf_sub_pos_of_cov_pos hcov).ne'
  have hlin : p c * (1 + p (a ⊓ b) - p a - p b) = p (a ⊓ b) - p a * p b :=
    (eq_div_iff hd).mp hc_eq
  have hab_c' : p ((a ⊓ b) ⊓ cᶜ) = p (a ⊓ b) - p c := by
    have h := p.map_inf_add_map_inf_compl (a ⊓ b) c
    rw [inf_eq_right.mpr hc_le] at h
    linarith
  have ha_c' : p (a ⊓ cᶜ) = p a - p c := by
    have h := p.map_inf_add_map_inf_compl a c
    rw [inf_eq_right.mpr (hc_le.trans inf_le_left)] at h
    linarith
  have hb_c' : p (b ⊓ cᶜ) = p b - p c := by
    have h := p.map_inf_add_map_inf_compl b c
    rw [inf_eq_right.mpr (hc_le.trans inf_le_right)] at h
    linarith
  have hc1 : 1 - p c ≠ 0 := by
    rw [← p.map_compl c]
    exact hc_compl_pos.ne'
  rw [ProbMeasure.condProb_def, ProbMeasure.condProb_def, ProbMeasure.condProb_def,
    hab_c', ha_c', hb_c', p.map_compl c]
  field_simp [hc1]
  have hid : (p (a ⊓ b) - p c) * (1 - p c) - (p a - p c) * (p b - p c) =
      (p (a ⊓ b) - p a * p b) - p c * (1 + p (a ⊓ b) - p a - p b) := by ring
  linarith

/-- Sharp common-cause theorem for sub-intersection witnesses: if `a, b, c` are pairwise distinct,
`0 < p.cov a b`, `c ≤ a ⊓ b`, and
`p c = (p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b)`, then `c` is a common cause of `a`
and `b`. -/
theorem isCommonCause_of_le_inf_of_map_eq (p : ProbMeasure B) {a b c : B}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hcov : 0 < p.cov a b) (hc_le : c ≤ a ⊓ b)
    (hc_eq : p c = (p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b)) :
    IsCommonCause p a b c := by
  obtain ⟨hc_pos, hc_compl_pos, h1, h2, h3, h4⟩ :=
    condProb_reichenbach_of_le_inf_of_map_eq p hcov hc_le hc_eq
  exact (isCommonCause_iff p a b c).mpr ⟨hab, hca, hcb, hc_pos, hc_compl_pos, h1, h2, h3, h4⟩

/-- Equivalence characterizing when a sub-intersection Reichenbach-target witness `c ≤ a ⊓ b`
satisfies `IsCommonCause p a b c`: it holds if and only if `a, b, c` are pairwise distinct. -/
theorem isCommonCause_of_le_inf_of_map_eq_iff (p : ProbMeasure B) {a b c : B}
    (hcov : 0 < p.cov a b) (hc_le : c ≤ a ⊓ b)
    (hc_eq : p c = (p (a ⊓ b) - p a * p b) / (1 + p (a ⊓ b) - p a - p b)) :
    IsCommonCause p a b c ↔ a ≠ b ∧ c ≠ a ∧ c ≠ b :=
  ⟨fun h ↦ ⟨h.ne, h.ne_left, h.ne_right⟩,
    fun ⟨hab, hca, hcb⟩ ↦ isCommonCause_of_le_inf_of_map_eq p hab hca hcb hcov hc_le hc_eq⟩

/-- When `a ≠ b`, `0 < p.cov a b`, `p (a ⊓ b) < p a`, and `p (a ⊓ b) < p b`, any `c ≤ a ⊓ b` with
`p c = reichenbachTarget p a b` is automatically distinct from `a` and `b` and hence is a common
cause of `a` and `b`. -/
theorem isCommonCause_of_le_inf_of_map_inf_lt (p : ProbMeasure B) {a b c : B}
    (hab : a ≠ b) (hcov : 0 < p.cov a b) (ha : p (a ⊓ b) < p a) (hb : p (a ⊓ b) < p b)
    (hc_le : c ≤ a ⊓ b) (hc_eq : p c = reichenbachTarget p a b) :
    IsCommonCause p a b c := by
  have hc_le_inf : p c ≤ p (a ⊓ b) := hc_eq ▸ (reichenbachTarget_pos_and_le p hcov).2
  have hca : c ≠ a := fun h ↦ (hc_le_inf.trans_lt ha).ne (congrArg p h)
  have hcb : c ≠ b := fun h ↦ (hc_le_inf.trans_lt hb).ne (congrArg p h)
  exact isCommonCause_of_le_inf_of_map_eq p hab hca hcb hcov hc_le hc_eq

end SubIntersectionAndTarget

/-! ### Comparable-pair common causes -/

section ComparablePairs

variable {B : Type*} [BooleanAlgebra B]

/-- For comparable positively correlated events `a ≤ b`, any intermediate event `a ≤ c ≤ b` with
`p a < p c < p b` is a Reichenbach common cause of `a` and `b`. -/
theorem isCommonCause_of_le_of_le_of_map_lt (p : ProbMeasure B) {a b c : B}
    (hcov : 0 < p.cov a b) (hac : a ≤ c) (hcb : c ≤ b)
    (hpa : p a < p c) (hpb : p c < p b) :
    IsCommonCause p a b c := by
  have ha_pos : 0 < p a := p.map_pos_left_of_cov_pos hcov
  have hb_lt_one : p b < 1 := p.map_lt_one_right_of_cov_pos hcov
  have hc_pos : 0 < p c := ha_pos.trans hpa
  have hc_compl_pos : 0 < p cᶜ := p.map_compl_pos_iff.mpr (hpb.trans hb_lt_one)
  have hab_inf : a ⊓ b = a := inf_eq_left.mpr (hac.trans hcb)
  have hdisj_ac' : Disjoint a cᶜ := disjoint_compl_right.mono_left hac
  have hcond_ac' : p.condProb a cᶜ = 0 := p.condProb_eq_zero_of_disjoint hdisj_ac'
  have hcond_bc : p.condProb b c = 1 := p.condProb_eq_one_of_le hcb hc_pos
  have hcond_ac_pos : 0 < p.condProb a c := by
    rw [ProbMeasure.condProb_def, inf_eq_left.mpr hac]
    exact div_pos ha_pos hc_pos
  have hcond_bc'_lt : p.condProb b cᶜ < 1 := by
    have hpart : p (b ⊓ cᶜ) = p b - p c := by
      have h := p.map_inf_add_map_inf_compl b c
      rw [inf_eq_right.mpr hcb] at h
      linarith
    rw [ProbMeasure.condProb_def, hpart, div_lt_one hc_compl_pos, p.map_compl]
    linarith
  exact (isCommonCause_iff p a b c).mpr
    ⟨fun h ↦ (hpa.trans hpb).ne (congrArg p h),
      fun h ↦ hpa.ne' (congrArg p h),
      fun h ↦ hpb.ne (congrArg p h),
      hc_pos, hc_compl_pos,
      by rw [hab_inf, hcond_bc, mul_one],
      by rw [hab_inf, hcond_ac', zero_mul],
      by rwa [hcond_ac'],
      by rwa [hcond_bc]⟩

/-- Under a strictly positive probability measure `p`, if `0 < p.cov a b` and `a < c < b`, then `c`
is a Reichenbach common cause of `a` and `b`. -/
theorem isCommonCause_of_lt_of_lt_of_strictPos {p : ProbMeasure B}
    (hp : p.IsStrictlyPositive) {a b c : B} (hcov : 0 < p.cov a b)
    (hac : a < c) (hcb : c < b) :
    IsCommonCause p a b c :=
  isCommonCause_of_le_of_le_of_map_lt p hcov hac.le hcb.le (hp.strictMono hac) (hp.strictMono hcb)

/-- Under a strictly positive probability measure `p`, every common cause `c` of comparable events
`a ≤ b` satisfies `a < c < b` (in particular, no `c ≤ a ⊓ b = a` can be a common cause when
`a ≤ b`). -/
theorem lt_and_lt_of_isCommonCause_of_le_of_strictPos {p : ProbMeasure B}
    (hp : p.IsStrictlyPositive) {a b c : B} (hab : a ≤ b) (hcc : IsCommonCause p a b c) :
    a < c ∧ c < b := by
  have hab_inf : a ⊓ b = a := inf_eq_left.mpr hab
  have hac_pos : 0 < p.condProb a c := (p.condProb_nonneg a cᶜ).trans_lt hcc.condProb_lt_left
  have hbc_eq_one : p.condProb b c = 1 := by
    have h1 := hcc.condProb_inf
    rw [hab_inf] at h1
    exact mul_left_cancel₀ hac_pos.ne' (h1.symm.trans (mul_one _).symm)
  have hcb_le : c ≤ b := by
    have hmap : p (b ⊓ c) = p c := by
      have hmul := p.mul_condProb b hcc.map_pos
      rw [hbc_eq_one, mul_one] at hmul
      exact hmul.symm
    exact inf_eq_right.mp (hp.eq_of_le_of_map_eq inf_le_right hmap)
  have hbc'_lt_one : p.condProb b cᶜ < 1 :=
    hcc.condProb_lt_right.trans_le (p.condProb_le_one b c)
  have hac'_eq_zero : p.condProb a cᶜ = 0 := by
    have h2 := hcc.condProb_inf_compl
    rw [hab_inf] at h2
    have hzero : p.condProb a cᶜ * (1 - p.condProb b cᶜ) = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hbc'_lt_one.ne')
  have hac_le : a ≤ c := by
    have hmap : p (a ⊓ cᶜ) = 0 := by
      have hmul := p.mul_condProb a hcc.map_compl_pos
      rw [hac'_eq_zero, mul_zero] at hmul
      exact hmul.symm
    exact sdiff_eq_bot_iff.mp ((sdiff_eq a c).trans (hp hmap))
  exact ⟨lt_of_le_of_ne hac_le hcc.ne_left.symm, lt_of_le_of_ne hcb_le hcc.ne_right⟩

end ComparablePairs

end Papers.arxiv_2501_14567
