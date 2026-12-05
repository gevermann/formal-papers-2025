module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chijul B. Tripathy, "The Strong Birthday
   Problem Revisited", arXiv:2510.26056, https://arxiv.org/abs/2510.26056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.Combinatorics.Birthday.Basic
import PaperLib.Probability.Combinatorics.Birthday.Occupancy
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# The Strong Birthday Problem: Definitions, Union Bound, and Thresholds

Formalization of Section 2 and the $r$-generalized strong
birthday event of Chijul B. Tripathy,
*The Strong Birthday Problem Revisited* (`StrongBirthday.tex`).

Given $m$ days and $n$ people assigned via $f : \mathrm{Fin}\, n \to \mathrm{Fin}\, m$,
`birthdayCount f d` counts the people born on day $d$. The strong birthday event
`strongBirthdayEvent` requires every day to have $0$ or $\ge 2$ birthdays (equivalently, every
person shares a birthday with someone else, or `singletonDays f` is empty). We also define the
$r$-generalized event `rStrongBirthdayEvent` and the exact-$k$-singleton event
`exactSingletonEvent`, with uniform-sampling probabilities `sbpProb`, `rSbpProb`, and
`sbpExactSingletonProb`. Using the union bound over `ProbabilityTheory.personMatchEvent`, we prove
`1 - sbpProb m n ≤ n * (1 - 1 / m) ^ (n - 1)`, deduce `sbpProb m n → 1` as `n → ∞`, establish
`sbpMinPop_spec` for `1 ≤ m, γ < 1` and `sbpMinPop_one_spec` for `m = 1, γ ≤ 1`,
and formalize the boundary and non-monotonicity counterexamples at `γ = 1` and `n = 2, 3`.

## Main declarations

- `Papers.arxiv_2510_26056.birthdayCount`, `Papers.arxiv_2510_26056.sum_birthdayCount_eq_card`,
  `Papers.arxiv_2510_26056.birthdayCount_eq_zero_iff`,
  `Papers.arxiv_2510_26056.birthdayCount_pos_iff_exists`,
  `Papers.arxiv_2510_26056.birthdayCount_comp_equiv`: fiberwise birthday counts.
- `Papers.arxiv_2510_26056.singletonDays`, `Papers.arxiv_2510_26056.multiBirthdayDays`,
  `Papers.arxiv_2510_26056.disjoint_multiBirthdayDays_singletonDays`,
  `Papers.arxiv_2510_26056.two_mul_card_multiBirthdayDays_add_card_singletonDays_le`:
  singleton and multi-birthday days and the capacity bound `2 * j + k ≤ |ι|`.
- `Papers.arxiv_2510_26056.strongBirthdayEvent`, `Papers.arxiv_2510_26056.rStrongBirthdayEvent`,
  `Papers.arxiv_2510_26056.exactSingletonEvent`,
  `Papers.arxiv_2510_26056.mem_strongBirthdayEvent_iff_exists_ne`,
  `Papers.arxiv_2510_26056.mem_rStrongBirthdayEvent_iff_card_shared`,
  `Papers.arxiv_2510_26056.strongBirthdayEvent_eq_rStrongBirthdayEvent_two`,
  `Papers.arxiv_2510_26056.strongBirthdayEvent_eq_exactSingletonEvent_zero`: occupancy events.
- `Papers.arxiv_2510_26056.sbpProb`, `Papers.arxiv_2510_26056.sbpExactSingletonProb`,
  `Papers.arxiv_2510_26056.rSbpProb`, `Papers.arxiv_2510_26056.sbpProb_eq_card_div`,
  `Papers.arxiv_2510_26056.sbpExactSingletonProb_eq_card_div`,
  `Papers.arxiv_2510_26056.rSbpProb_eq_card_div`, `Papers.arxiv_2510_26056.sbpProb_nonneg`,
  `Papers.arxiv_2510_26056.sbpProb_le_one`, `Papers.arxiv_2510_26056.sbpProb_eq_rSbpProb_two`,
  `Papers.arxiv_2510_26056.sbpProb_eq_sbpExactSingletonProb_zero`,
  `Papers.arxiv_2510_26056.sbpProb_eq_measureReal_of_iIndepFun`: uniform probabilities and i.i.d.
  transfer.
- `Papers.arxiv_2510_26056.sbpMinPop`, `Papers.arxiv_2510_26056.one_sub_sbpProb_le`,
  `Papers.arxiv_2510_26056.tendsto_sbpProb_atTop`, `Papers.arxiv_2510_26056.exists_sbpProb_ge`,
  `Papers.arxiv_2510_26056.exists_sbpProb_one_ge`, `Papers.arxiv_2510_26056.sbpMinPop_spec`,
  `Papers.arxiv_2510_26056.sbpMinPop_one_spec`: union bound, certainty limit, and minimum
  population.
- `Papers.arxiv_2510_26056.sbpProb_lt_one_of_two_le`,
  `Papers.arxiv_2510_26056.sbpThresholdSet_eq_empty_of_one`,
  `Papers.arxiv_2510_26056.sbpProb_two_eq`, `Papers.arxiv_2510_26056.sbpProb_three_eq`,
  `Papers.arxiv_2510_26056.sbpProb_three_lt_sbpProb_two`,
  `Papers.arxiv_2510_26056.sbpProb_two_two_eq_half_and_two_three_lt_half`: counterexamples.

## Source correspondence

- `StrongBirthday.tex`:
  - `\label{sec:strongbirthdayproblem}` (lines 145--155): `Papers.arxiv_2510_26056.birthdayCount`,
    `Papers.arxiv_2510_26056.sum_birthdayCount_eq_card`,
    `Papers.arxiv_2510_26056.strongBirthdayEvent`,
    `Papers.arxiv_2510_26056.mem_strongBirthdayEvent_iff_exists_ne`,
    `Papers.arxiv_2510_26056.sbpProb`,
    `Papers.arxiv_2510_26056.sbpProb_eq_measureReal_of_iIndepFun`.
  - `\label{eqn:sbp}` (lines 148--150): `Papers.arxiv_2510_26056.sbpMinPop`,
    `Papers.arxiv_2510_26056.sbpMinPop_spec`, `Papers.arxiv_2510_26056.sbpMinPop_one_spec`.
  - `\label{subsec:combinatorialformula}`, `\label{subsec:countingrecurrence}`:
    `Papers.arxiv_2510_26056.singletonDays`, `Papers.arxiv_2510_26056.multiBirthdayDays`,
    `Papers.arxiv_2510_26056.exactSingletonEvent`,
    `Papers.arxiv_2510_26056.sbpExactSingletonProb`,
    `Papers.arxiv_2510_26056.two_mul_card_multiBirthdayDays_add_card_singletonDays_le`.
  - `\label{eqn:sbpProbabilityGeneralizedFormula}` (lines 399--403):
    `Papers.arxiv_2510_26056.rStrongBirthdayEvent`,
    `Papers.arxiv_2510_26056.mem_rStrongBirthdayEvent_iff_card_shared`,
    `Papers.arxiv_2510_26056.rSbpProb`,
    `Papers.arxiv_2510_26056.rSbpProb_eq_card_div`.

## Formalization Notes

- `StrongBirthday.tex` (`\label{eqn:sbp}`, lines 147--150):
  Section 2 allows any $\gamma \in [0, 1]$ in $n_{\min}(m, \gamma) = \min\{n \ge 1 : P(m, n) \ge
  \gamma\}$. However, for every $m \ge 2$ and $n \ge 1$, `sbpProb_lt_one_of_two_le` shows
  $P(m, n) \le 1 - m^{-n} < 1$, so the threshold set at $\gamma = 1$ is empty
  (`sbpThresholdSet_eq_empty_of_one`). Thus $n_{\min}(m, \gamma)$ is attained for all $m \ge 1$
  when $\gamma < 1$, and at $\gamma = 1$ only for $m = 1$ (`sbpMinPop_one_spec`).
- `StrongBirthday.tex` (line 153): binary search on $n$ to locate
  $n_{\min}(m, \gamma)$ tacitly assumes $n \mapsto P(m, n)$ is monotone. For every $m \ge 2$,
  `sbpProb_three_lt_sbpProb_two` gives $P(m, 3) = 1 / m^2 < 1 / m = P(m, 2)$; at $m = 2$,
  `sbpProb 2 2 = 1 / 2` while `sbpProb 2 3 = 1 / 4 < 1 / 2`
  (`sbpProb_two_two_eq_half_and_two_three_lt_half`).
-/

@[expose] public section

open MeasureTheory
open scoped Finset

namespace Papers.arxiv_2510_26056

/-! ### Birthday Multiplicities, Day Partitions, and Events -/

section CountsAndEvents

/-- The number of individuals in `ι` whose birthday under `f : ι → κ` falls on day `d : κ`. -/
def birthdayCount {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ) (d : κ) : ℕ :=
  #{i : ι | f i = d}

/-- Definitional unfolding of `birthdayCount`. -/
theorem birthdayCount_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ) (d : κ) :
    birthdayCount f d = #{i : ι | f i = d} :=
  rfl

/-- Summing the birthday counts over all days `d : κ` recovers the total population `|ι|`. -/
theorem sum_birthdayCount_eq_card {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) :
    ∑ d : κ, birthdayCount f d = Fintype.card ι := by
  simp only [birthdayCount_def]
  rw [Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset κ)) (g := f)]
  simp

@[simp, grind =]
theorem birthdayCount_eq_zero_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (d : κ) :
    birthdayCount f d = 0 ↔ ∀ i : ι, f i ≠ d := by
  simp [birthdayCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

@[simp, grind =]
theorem birthdayCount_pos_iff_exists {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (d : κ) :
    0 < birthdayCount f d ↔ ∃ i : ι, f i = d := by
  simp [birthdayCount_def, Finset.card_pos, Finset.filter_nonempty_iff]

@[simp, grind =]
theorem birthdayCount_comp_equiv {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [DecidableEq κ]
    (f : ι → κ) (e : ι' ≃ ι) (d : κ) :
    birthdayCount (f ∘ e) d = birthdayCount f d := by
  simp only [birthdayCount_def]
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi
    simpa [Finset.mem_filter] using hi
  · intro j hj
    exact ⟨e.symm j, by simpa [Finset.mem_filter] using hj, by simp⟩

/-- The birthday count on any day is at most the total population `|ι|`. -/
theorem birthdayCount_le_card {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ) (d : κ) :
    birthdayCount f d ≤ Fintype.card ι := by
  rw [birthdayCount_def]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- The birthday count on day `f i` exceeds the number of other people sharing `f i` by `1`. -/
theorem birthdayCount_self_eq_succ_card_ne {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (f : ι → κ) (i : ι) :
    birthdayCount f (f i) = #{j : ι | j ≠ i ∧ f j = f i} + 1 := by
  rw [birthdayCount_def]
  have hsplit :
      (Finset.univ.filter fun j : ι ↦ f j = f i) =
        insert i (Finset.univ.filter fun j : ι ↦ j ≠ i ∧ f j = f i) := by
    ext j; by_cases hji : j = i <;> simp [hji]
  rw [hsplit, Finset.card_insert_of_notMem (by simp), add_comm]

/-- The finite set of days in `κ` that receive exactly one birthday under `f : ι → κ`. -/
def singletonDays {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ) :
    Finset κ :=
  Finset.univ.filter fun d : κ ↦ birthdayCount f d = 1

/-- Definitional unfolding of `singletonDays`. -/
theorem singletonDays_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ) :
    singletonDays f = Finset.univ.filter fun d : κ ↦ birthdayCount f d = 1 :=
  rfl

@[simp, grind =]
theorem mem_singletonDays_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : ι → κ} {d : κ} :
    d ∈ singletonDays f ↔ birthdayCount f d = 1 := by
  simp [singletonDays_def]

/-- The finite set of days in `κ` that receive at least two birthdays under `f : ι → κ`. -/
def multiBirthdayDays {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ) :
    Finset κ :=
  Finset.univ.filter fun d : κ ↦ 2 ≤ birthdayCount f d

/-- Definitional unfolding of `multiBirthdayDays`. -/
theorem multiBirthdayDays_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ) :
    multiBirthdayDays f = Finset.univ.filter fun d : κ ↦ 2 ≤ birthdayCount f d :=
  rfl

@[simp, grind =]
theorem mem_multiBirthdayDays_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : ι → κ} {d : κ} :
    d ∈ multiBirthdayDays f ↔ 2 ≤ birthdayCount f d := by
  simp [multiBirthdayDays_def]

/-- Days with at least two birthdays are disjoint from singleton birthday days. -/
theorem disjoint_multiBirthdayDays_singletonDays {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (f : ι → κ) :
    Disjoint (multiBirthdayDays f) (singletonDays f) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  rw [mem_multiBirthdayDays_iff] at hd1
  rw [mem_singletonDays_iff] at hd2
  omega

/-- Capacity inequality: twice the number of multi-birthday days plus the number of singleton days
is at most the total population `|ι|`. -/
theorem two_mul_card_multiBirthdayDays_add_card_singletonDays_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ) :
    2 * #(multiBirthdayDays f) + #(singletonDays f) ≤ Fintype.card ι := by
  have h1 : 2 * #(multiBirthdayDays f) ≤ ∑ d ∈ multiBirthdayDays f, birthdayCount f d := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun d hd ↦ mem_multiBirthdayDays_iff.mp hd
  have h2 : #(singletonDays f) = ∑ d ∈ singletonDays f, birthdayCount f d := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun d hd ↦ (mem_singletonDays_iff.mp hd).symm
  calc
    2 * #(multiBirthdayDays f) + #(singletonDays f)
      ≤ ∑ d ∈ multiBirthdayDays f, birthdayCount f d +
          ∑ d ∈ singletonDays f, birthdayCount f d := by omega
    _ = ∑ d ∈ multiBirthdayDays f ∪ singletonDays f, birthdayCount f d :=
        (Finset.sum_union (disjoint_multiBirthdayDays_singletonDays f)).symm
    _ ≤ ∑ d : κ, birthdayCount f d :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    _ = Fintype.card ι := sum_birthdayCount_eq_card f

/-- The strong birthday event on `ι → κ`: no day `d : κ` has exactly one birthday. -/
def strongBirthdayEvent (ι κ : Type*) [Fintype ι] [DecidableEq κ] : Set (ι → κ) :=
  {f | ∀ d : κ, birthdayCount f d ≠ 1}

/-- Definitional unfolding of `strongBirthdayEvent`. -/
theorem strongBirthdayEvent_def (ι κ : Type*) [Fintype ι] [DecidableEq κ] :
    strongBirthdayEvent ι κ = {f | ∀ d : κ, birthdayCount f d ≠ 1} :=
  rfl

@[simp, grind =]
theorem mem_strongBirthdayEvent_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ] {f : ι → κ} :
    f ∈ strongBirthdayEvent ι κ ↔ ∀ d : κ, birthdayCount f d ≠ 1 :=
  Iff.rfl

/-- The `r`-generalized strong birthday event on `ι → κ`: every day `d : κ` has either `0`
birthdays or at least `r` birthdays. -/
def rStrongBirthdayEvent (r : ℕ) (ι κ : Type*) [Fintype ι] [DecidableEq κ] : Set (ι → κ) :=
  {f | ∀ d : κ, birthdayCount f d = 0 ∨ r ≤ birthdayCount f d}

/-- Definitional unfolding of `rStrongBirthdayEvent`. -/
theorem rStrongBirthdayEvent_def (r : ℕ) (ι κ : Type*) [Fintype ι] [DecidableEq κ] :
    rStrongBirthdayEvent r ι κ = {f | ∀ d : κ, birthdayCount f d = 0 ∨ r ≤ birthdayCount f d} :=
  rfl

@[simp, grind =]
theorem mem_rStrongBirthdayEvent_iff {r : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {f : ι → κ} :
    f ∈ rStrongBirthdayEvent r ι κ ↔ ∀ d : κ, birthdayCount f d = 0 ∨ r ≤ birthdayCount f d :=
  Iff.rfl

/-- The event on `ι → κ` that exactly `k` days have a singleton birthday. -/
def exactSingletonEvent (k : ℕ) (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq κ] :
    Set (ι → κ) :=
  {f | #(singletonDays f) = k}

/-- Definitional unfolding of `exactSingletonEvent`. -/
theorem exactSingletonEvent_def (k : ℕ) (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq κ] :
    exactSingletonEvent k ι κ = {f | #(singletonDays f) = k} :=
  rfl

@[simp, grind =]
theorem mem_exactSingletonEvent_iff {k : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {f : ι → κ} :
    f ∈ exactSingletonEvent k ι κ ↔ #(singletonDays f) = k :=
  Iff.rfl

/-- Equivalence between having no singleton days and every individual sharing a birthday with
at least one other individual. -/
theorem mem_strongBirthdayEvent_iff_exists_ne {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {f : ι → κ} :
    f ∈ strongBirthdayEvent ι κ ↔ ∀ i : ι, ∃ j : ι, j ≠ i ∧ f j = f i := by
  rw [mem_strongBirthdayEvent_iff]
  constructor
  · intro hf i
    have hpos : 0 < birthdayCount f (f i) := (birthdayCount_pos_iff_exists f (f i)).mpr ⟨i, rfl⟩
    have hne1 : birthdayCount f (f i) ≠ 1 := hf (f i)
    have hgt1 : 1 < #(Finset.univ.filter fun j : ι ↦ f j = f i) := by
      rw [← birthdayCount_def]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_cases hai : a = i
    · exact ⟨b, fun hbi ↦ hab (hai.trans hbi.symm), hb⟩
    · exact ⟨a, hai, ha⟩
  · intro hf d hd
    rw [birthdayCount_def, Finset.card_eq_one] at hd
    obtain ⟨i, hi⟩ := hd
    have hfi : f i = d := by
      have himem : i ∈ Finset.univ.filter (fun x : ι ↦ f x = d) := hi ▸ Finset.mem_singleton_self i
      simpa using himem
    obtain ⟨j, hji, hfj⟩ := hf i
    have hjmem : j ∈ Finset.univ.filter (fun x : ι ↦ f x = d) := by simp [hfj.trans hfi]
    rw [hi, Finset.mem_singleton] at hjmem
    exact hji hjmem

/-- For `1 ≤ r`, an assignment lies in `rStrongBirthdayEvent r` if and only if every person's
birthday is shared by at least `r - 1` other people. -/
theorem mem_rStrongBirthdayEvent_iff_card_shared {r : ℕ} (hr : 1 ≤ r) {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] {f : ι → κ} :
    f ∈ rStrongBirthdayEvent r ι κ ↔ ∀ i : ι, r - 1 ≤ #{j : ι | j ≠ i ∧ f j = f i} := by
  rw [mem_rStrongBirthdayEvent_iff]
  constructor
  · intro hf i
    have hpos : birthdayCount f (f i) ≠ 0 :=
      ((birthdayCount_pos_iff_exists f (f i)).mpr ⟨i, rfl⟩).ne'
    have hle : r ≤ birthdayCount f (f i) := (hf (f i)).resolve_left hpos
    rw [birthdayCount_self_eq_succ_card_ne f i] at hle
    omega
  · intro hf d
    by_cases h0 : birthdayCount f d = 0
    · exact Or.inl h0
    · obtain ⟨i, hfi⟩ := (birthdayCount_pos_iff_exists f d).mp (Nat.pos_of_ne_zero h0)
      have hi := hf i
      rw [← hfi, birthdayCount_self_eq_succ_card_ne f i]
      exact Or.inr (by omega)

/-- The strong birthday event coincides with `rStrongBirthdayEvent 2`. -/
theorem strongBirthdayEvent_eq_rStrongBirthdayEvent_two (ι κ : Type*)
    [Fintype ι] [DecidableEq κ] :
    strongBirthdayEvent ι κ = rStrongBirthdayEvent 2 ι κ := by
  ext f
  simp only [mem_strongBirthdayEvent_iff, mem_rStrongBirthdayEvent_iff]
  exact forall_congr' fun d ↦ by omega

/-- The strong birthday event coincides with `exactSingletonEvent 0`. -/
theorem strongBirthdayEvent_eq_exactSingletonEvent_zero (ι κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq κ] :
    strongBirthdayEvent ι κ = exactSingletonEvent 0 ι κ := by
  ext f
  simp only [mem_strongBirthdayEvent_iff, mem_exactSingletonEvent_iff,
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_singletonDays_iff]

end CountsAndEvents

/-! ### Strong Birthday Probabilities under Uniform Sampling -/

section Probabilities

noncomputable section

/-- Probability that in a uniform random assignment of `n` people to `m` days, no day receives
exactly one birthday. -/
def sbpProb (m n : ℕ) : ℝ :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))).real
    (strongBirthdayEvent (Fin n) (Fin m))

/-- Definitional unfolding of `sbpProb`. -/
theorem sbpProb_def (m n : ℕ) :
    sbpProb m n =
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))).real
        (strongBirthdayEvent (Fin n) (Fin m)) :=
  rfl

/-- Probability that in a uniform random assignment of `n` people to `m` days, exactly `k` days
receive a singleton birthday. -/
def sbpExactSingletonProb (m n k : ℕ) : ℝ :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))).real
    (exactSingletonEvent k (Fin n) (Fin m))

/-- Definitional unfolding of `sbpExactSingletonProb`. -/
theorem sbpExactSingletonProb_def (m n k : ℕ) :
    sbpExactSingletonProb m n k =
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))).real
        (exactSingletonEvent k (Fin n) (Fin m)) :=
  rfl

/-- Probability that in a uniform random assignment of `n` people to `m` days, every occupied
day has at least `r` birthdays. -/
def rSbpProb (r m n : ℕ) : ℝ :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))).real
    (rStrongBirthdayEvent r (Fin n) (Fin m))

/-- Definitional unfolding of `rSbpProb`. -/
theorem rSbpProb_def (r m n : ℕ) :
    rSbpProb r m n =
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))).real
        (rStrongBirthdayEvent r (Fin n) (Fin m)) :=
  rfl

private lemma uniformOn_univ_real_filter_eq {m n : ℕ} (hm : 1 ≤ m)
    (P : (Fin n → Fin m) → Prop) [DecidablePred P] :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))).real {f | P f} =
      (#{f : Fin n → Fin m | P f} : ℝ) / (m : ℝ) ^ n := by
  let μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))
  let f₀ : Fin n → Fin m := fun _ ↦ ⟨0, hm⟩
  let _ : Nonempty (Fin n → Fin m) := ⟨f₀⟩
  let _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hpoint : ∀ f : Fin n → Fin m, μ.real {f} = μ.real {f₀} := fun f ↦ by
    have hmap : μ.map (Equiv.swap f f₀) = μ := (Equiv.swap f f₀).map_uniformOn_univ
    rw [Measure.real_def, Measure.real_def]
    have hswap : μ {f} = μ (Equiv.swap f f₀ ⁻¹' {f₀}) := by
      congr 1; ext g; simp [Equiv.swap_apply_eq_iff]
    rw [hswap, ← Measure.map_apply (Measurable.of_discrete) (measurableSet_singleton f₀), hmap]
  have htot : ((m : ℝ) ^ n) * μ.real {f₀} = 1 := by
    have huniv : μ.real (Finset.univ : Finset (Fin n → Fin m)) = 1 := by simp [μ]
    rw [← huniv, ← sum_measureReal_singleton (μ := μ) Finset.univ,
      Finset.sum_congr rfl fun f _ ↦ hpoint f, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hpow : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  have hp : μ.real {f₀} = 1 / (m : ℝ) ^ n := eq_div_of_mul_eq hpow (by linarith)
  have hset : {f : Fin n → Fin m | P f} = ↑(Finset.univ.filter P) := by ext f; simp
  rw [show (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))).real {f | P f} =
      μ.real ↑(Finset.univ.filter P) by rw [hset],
    ← sum_measureReal_singleton (μ := μ) (Finset.univ.filter P),
    Finset.sum_congr rfl fun f _ ↦ (hpoint f).trans hp, Finset.sum_const, nsmul_eq_mul,
    mul_one_div]

/-- Exact counting formula for `sbpProb m n` when `1 ≤ m`. -/
theorem sbpProb_eq_card_div {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    sbpProb m n =
      (#{f : Fin n → Fin m | ∀ d : Fin m, birthdayCount f d ≠ 1} : ℝ) / (m : ℝ) ^ n := by
  rw [sbpProb_def, strongBirthdayEvent_def]
  exact uniformOn_univ_real_filter_eq hm
    (fun f : Fin n → Fin m ↦ ∀ d : Fin m, birthdayCount f d ≠ 1)

/-- Exact counting formula for `sbpExactSingletonProb m n k` when `1 ≤ m`. -/
theorem sbpExactSingletonProb_eq_card_div {m : ℕ} (hm : 1 ≤ m) (n k : ℕ) :
    sbpExactSingletonProb m n k =
      (#{f : Fin n → Fin m | #(singletonDays f) = k} : ℝ) / (m : ℝ) ^ n := by
  rw [sbpExactSingletonProb_def, exactSingletonEvent_def]
  exact uniformOn_univ_real_filter_eq hm (fun f : Fin n → Fin m ↦ #(singletonDays f) = k)

/-- Exact counting formula for `rSbpProb r m n` when `1 ≤ m`. -/
theorem rSbpProb_eq_card_div (r : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    rSbpProb r m n =
      (#{f : Fin n → Fin m | ∀ d : Fin m, birthdayCount f d = 0 ∨ r ≤ birthdayCount f d} : ℝ) /
        (m : ℝ) ^ n := by
  rw [rSbpProb_def, rStrongBirthdayEvent_def]
  exact uniformOn_univ_real_filter_eq hm
    (fun f : Fin n → Fin m ↦ ∀ d : Fin m, birthdayCount f d = 0 ∨ r ≤ birthdayCount f d)

/-- The strong birthday probability `sbpProb m n` is always nonnegative. -/
theorem sbpProb_nonneg (m n : ℕ) : 0 ≤ sbpProb m n :=
  MeasureTheory.measureReal_nonneg

/-- The strong birthday probability `sbpProb m n` is at most `1`. -/
theorem sbpProb_le_one (m n : ℕ) : sbpProb m n ≤ 1 := by
  rw [sbpProb_def]
  by_cases hne : Nonempty (Fin n → Fin m)
  · let μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))
    let _ : IsProbabilityMeasure μ :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    exact (measureReal_mono (μ := μ) (Set.subset_univ _)).trans_eq (by simp [Measure.real_def])
  · rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne),
      ProbabilityTheory.uniformOn_empty_meas]
    simp

/-- `sbpProb m n` equals the `r = 2` case of `rSbpProb r m n`. -/
theorem sbpProb_eq_rSbpProb_two (m n : ℕ) : sbpProb m n = rSbpProb 2 m n := by
  rw [sbpProb_def, rSbpProb_def, strongBirthdayEvent_eq_rStrongBirthdayEvent_two]

/-- `sbpProb m n` equals the `k = 0` case of `sbpExactSingletonProb m n k`. -/
theorem sbpProb_eq_sbpExactSingletonProb_zero (m n : ℕ) :
    sbpProb m n = sbpExactSingletonProb m n 0 := by
  rw [sbpProb_def, sbpExactSingletonProb_def, strongBirthdayEvent_eq_exactSingletonEvent_zero]

/-- Transfer from any mutually independent family `J : Fin n → Ω → Fin m` of uniformly distributed
random variables on an arbitrary measure space `(Ω, P)`. -/
theorem sbpProb_eq_measureReal_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {J : Fin n → Ω → Fin m}
    (hmeas : ∀ i : Fin n, AEMeasurable (J i) P)
    (hind : ProbabilityTheory.iIndepFun J P)
    (hlaw : ∀ i : Fin n, P.map (J i) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) :
    sbpProb m n = P.real {ω | (fun i ↦ J i ω) ∈ strongBirthdayEvent (Fin n) (Fin m)} := by
  have hmap :
      P.map (fun ω i ↦ J i ω) =
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m)) :=
    PaperLib.ProbabilityTheory.map_eq_uniformOn_univ_of_iIndepFun hmeas hind hlaw
  have hpre :
      {ω : Ω | (fun i ↦ J i ω) ∈ strongBirthdayEvent (Fin n) (Fin m)} =
        (fun ω i ↦ J i ω) ⁻¹' strongBirthdayEvent (Fin n) (Fin m) :=
    rfl
  rw [sbpProb_def, hpre, Measure.real_def, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hmeas)
      (Set.toFinite _).measurableSet,
    hmap]

end

end Probabilities

/-! ### Minimum Population, Union Bound, and Asymptotic Certainty -/

section MinimumPopulation

noncomputable section

/-- Minimum population size `n ≥ 1` required so that `sbpProb m n ≥ γ`. -/
def sbpMinPop (m : ℕ) (γ : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ γ ≤ sbpProb m n}

/-- Definitional unfolding of `sbpMinPop`. -/
theorem sbpMinPop_def (m : ℕ) (γ : ℝ) :
    sbpMinPop m γ = sInf {n : ℕ | 1 ≤ n ∧ γ ≤ sbpProb m n} :=
  rfl

/-- Union bound on the failure probability: for `1 ≤ m` and `1 ≤ n`, the probability that at
least one person has a singleton birthday is at most `n * (1 - 1 / m) ^ (n - 1)`. -/
theorem one_sub_sbpProb_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    1 - sbpProb m n ≤ (n : ℝ) * (1 - 1 / (m : ℝ)) ^ (n - 1) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))
  let _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hcompl_eq :
      (strongBirthdayEvent (Fin n) (Fin m))ᶜ =
        ⋃ i ∈ (Finset.univ : Finset (Fin n)),
          (PaperLib.ProbabilityTheory.personMatchEvent (Fin m) i)ᶜ := by
    ext f
    simp only [Set.mem_compl_iff, mem_strongBirthdayEvent_iff_exists_ne, not_forall,
      Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      PaperLib.ProbabilityTheory.mem_personMatchEvent_iff]
  have hmeas : MeasurableSet (strongBirthdayEvent (Fin n) (Fin m)) :=
    (Set.toFinite _).measurableSet
  have hterm :
      ∀ i : Fin n,
        μ.real (PaperLib.ProbabilityTheory.personMatchEvent (Fin m) i)ᶜ =
          (1 - 1 / (m : ℝ)) ^ (n - 1) := by
    intro i
    rw [Measure.real_def,
      PaperLib.ProbabilityTheory.uniformOn_compl_personMatchEvent_toReal (κ := Fin m) i,
      Fintype.card_fin, Fintype.card_fin]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hm, Nat.cast_one]
    field_simp [hm0]
  calc
    1 - sbpProb m n = μ.real (strongBirthdayEvent (Fin n) (Fin m))ᶜ := by
      rw [sbpProb_def, ← probReal_compl_eq_one_sub hmeas]
    _ = μ.real (⋃ i ∈ (Finset.univ : Finset (Fin n)),
        (PaperLib.ProbabilityTheory.personMatchEvent (Fin m) i)ᶜ) := by rw [hcompl_eq]
    _ ≤ ∑ i : Fin n, μ.real (PaperLib.ProbabilityTheory.personMatchEvent (Fin m) i)ᶜ :=
        MeasureTheory.measureReal_biUnion_finset_le Finset.univ _
    _ = (n : ℝ) * (1 - 1 / (m : ℝ)) ^ (n - 1) := by
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]

/-- For every fixed `m ≥ 1`, `sbpProb m n → 1` as `n → ∞`. -/
theorem tendsto_sbpProb_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (sbpProb m) Filter.atTop (nhds 1) := by
  let r : ℝ := 1 - 1 / (m : ℝ)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hr0 : 0 ≤ r := by
    dsimp [r]; rw [sub_nonneg, div_le_one hmpos]; exact hmR
  have hr1 : r < 1 := by
    dsimp [r]; linarith [div_pos one_pos hmpos]
  have hpow_shift : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ (n - 1)) Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hsum :
        Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ k + r ^ k) Filter.atTop (nhds (0 + 0)) :=
      (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    rw [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hlower :
      Filter.Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) * r ^ (n - 1)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow_shift
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by linarith [one_sub_sbpProb_le hm hn]⟩
  · exact Filter.Eventually.of_forall fun n ↦ sbpProb_le_one m n

/-- For every `m ≥ 1` and threshold `γ < 1`, there exists `n ≥ 1` with `γ ≤ sbpProb m n`. -/
theorem exists_sbpProb_ge {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ : γ < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ γ ≤ sbpProb m n := by
  have hev : ∀ᶠ n in Filter.atTop, γ < sbpProb m n :=
    (tendsto_sbpProb_atTop hm).eventually (Ioi_mem_nhds hγ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max N 1, le_max_right N 1, (hN (max N 1) (le_max_left N 1)).le⟩

/-- With `m = 1` day, `sbpProb 1 n = 1` for every `n ≥ 2`. -/
theorem sbpProb_one_of_two_le {n : ℕ} (hn : 2 ≤ n) : sbpProb 1 n = 1 := by
  rw [sbpProb_eq_card_div le_rfl n]
  have hfilt :
      (Finset.univ.filter fun f : Fin n → Fin 1 ↦ ∀ d : Fin 1, birthdayCount f d ≠ 1) =
        Finset.univ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro d
    have hsum := sum_birthdayCount_eq_card f
    have hd0 : d = 0 := Subsingleton.elim d 0
    subst hd0
    have h0 : ∑ x : Fin 1, birthdayCount f x = birthdayCount f 0 := by simp
    rw [h0, Fintype.card_fin] at hsum
    omega
  rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp

/-- With `m = 1` day and any threshold `γ ≤ 1`, there exists `n ≥ 1` with `γ ≤ sbpProb 1 n`. -/
theorem exists_sbpProb_one_ge {γ : ℝ} (hγ : γ ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ γ ≤ sbpProb 1 n :=
  ⟨2, by decide, by rw [sbpProb_one_of_two_le (by decide)]; exact hγ⟩

private lemma sbpMinPop_spec_of_nonempty {m : ℕ} {γ : ℝ}
    (hne : {n : ℕ | 1 ≤ n ∧ γ ≤ sbpProb m n}.Nonempty) :
    1 ≤ sbpMinPop m γ ∧ γ ≤ sbpProb m (sbpMinPop m γ) ∧
      ∀ n : ℕ, 1 ≤ n → γ ≤ sbpProb m n → sbpMinPop m γ ≤ n := by
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2, fun n hn hγn ↦ Nat.sInf_le ⟨hn, hγn⟩⟩

/-- Specification of `sbpMinPop m γ` for `1 ≤ m` and `γ < 1`: it is the least `n ≥ 1` satisfying
`γ ≤ sbpProb m n`. -/
theorem sbpMinPop_spec {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ : γ < 1) :
    1 ≤ sbpMinPop m γ ∧ γ ≤ sbpProb m (sbpMinPop m γ) ∧
      ∀ n : ℕ, 1 ≤ n → γ ≤ sbpProb m n → sbpMinPop m γ ≤ n :=
  sbpMinPop_spec_of_nonempty (exists_sbpProb_ge hm hγ)

/-- Specification of `sbpMinPop 1 γ` for `γ ≤ 1` (including `γ = 1`): it is the least `n ≥ 1`
satisfying `γ ≤ sbpProb 1 n`. -/
theorem sbpMinPop_one_spec {γ : ℝ} (hγ : γ ≤ 1) :
    1 ≤ sbpMinPop 1 γ ∧ γ ≤ sbpProb 1 (sbpMinPop 1 γ) ∧
      ∀ n : ℕ, 1 ≤ n → γ ≤ sbpProb 1 n → sbpMinPop 1 γ ≤ n :=
  sbpMinPop_spec_of_nonempty (exists_sbpProb_one_ge hγ)

end

end MinimumPopulation

/-! ### Exact Small-Population Values and Threshold Counterexamples -/

section Counterexamples

noncomputable section

/-- With `n = 1` person, the strong birthday probability vanishes for every `m`. -/
theorem sbpProb_one_eq (m : ℕ) : sbpProb m 1 = 0 := by
  rw [sbpProb_def]
  have hemp : strongBirthdayEvent (Fin 1) (Fin m) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro f hf
    rw [mem_strongBirthdayEvent_iff_exists_ne] at hf
    obtain ⟨j, hj0, _⟩ := hf 0
    exact hj0 (Subsingleton.elim j 0)
  rw [hemp, measureReal_empty]

/-- Whenever `2 ≤ m` and `1 ≤ n`, `sbpProb m n ≤ 1 - (m : ℝ)⁻¹ ^ n` and in particular
`sbpProb m n < 1`. -/
theorem sbpProb_lt_one_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    sbpProb m n ≤ 1 - (m : ℝ)⁻¹ ^ n ∧ sbpProb m n < 1 := by
  have hm1 : 1 ≤ m := by omega
  let d0 : Fin m := ⟨0, by omega⟩
  let d1 : Fin m := ⟨1, by omega⟩
  have hd01 : d1 ≠ d0 := fun h ↦ by have hv := congrArg Fin.val h; simp [d0, d1] at hv
  let i0 : Fin n := ⟨0, hn⟩
  let f₀ : Fin n → Fin m := fun i ↦ if i = i0 then d0 else d1
  have hcount : birthdayCount f₀ d0 = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ f₀ i = d0) = {i0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f₀]
      split_ifs with hi <;> simp [hi, hd01]
    rw [birthdayCount_def, hfilt, Finset.card_singleton]
  have hf₀_not :
      f₀ ∉ Finset.univ.filter (fun f : Fin n → Fin m ↦ ∀ d : Fin m, birthdayCount f d ≠ 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
    exact ⟨d0, hcount⟩
  have hsub :
      Finset.univ.filter (fun f : Fin n → Fin m ↦ ∀ d : Fin m, birthdayCount f d ≠ 1) ⊆
        Finset.univ.erase f₀ :=
    fun f hf ↦ Finset.mem_erase.mpr ⟨fun h ↦ hf₀_not (h ▸ hf), Finset.mem_univ f⟩
  have hcard_le : #{f : Fin n → Fin m | ∀ d : Fin m, birthdayCount f d ≠ 1} ≤ m ^ n - 1 := by
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ f₀), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin] at h1
  have hm_pow_pos : 0 < (m : ℝ) ^ n := pow_pos (by exact_mod_cast hm1) n
  have hcast :
      (#{f : Fin n → Fin m | ∀ d : Fin m, birthdayCount f d ≠ 1} : ℝ) ≤ (m : ℝ) ^ n - 1 := by
    have h1 :
        (#{f : Fin n → Fin m | ∀ d : Fin m, birthdayCount f d ≠ 1} : ℝ) ≤ ((m ^ n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard_le
    rwa [Nat.cast_sub (Nat.one_le_pow n m hm1), Nat.cast_pow, Nat.cast_one] at h1
  have hle : sbpProb m n ≤ 1 - (m : ℝ)⁻¹ ^ n := by
    rw [sbpProb_eq_card_div hm1 n]
    calc
      (#{f : Fin n → Fin m | ∀ d : Fin m, birthdayCount f d ≠ 1} : ℝ) / (m : ℝ) ^ n
        ≤ ((m : ℝ) ^ n - 1) / (m : ℝ) ^ n := div_le_div_of_nonneg_right hcast hm_pow_pos.le
      _ = 1 - (m : ℝ)⁻¹ ^ n := by rw [inv_pow]; field_simp [hm_pow_pos.ne']
  have hinv_pos : 0 < (m : ℝ)⁻¹ ^ n := pow_pos (inv_pos.mpr (by exact_mod_cast hm1)) n
  exact ⟨hle, by linarith⟩

/-- For `m ≥ 2`, the threshold set at `γ = 1` is empty. -/
theorem sbpThresholdSet_eq_empty_of_one {m : ℕ} (hm : 2 ≤ m) :
    {n : ℕ | 1 ≤ n ∧ (1 : ℝ) ≤ sbpProb m n} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro n ⟨hn, hprob⟩
  exact absurd hprob (not_le_of_gt (sbpProb_lt_one_of_two_le hm hn).2)

/-- For `m ≥ 2`, `sbpMinPop m 1 = 0` by `Nat.sInf` on the empty threshold set. -/
theorem sbpMinPop_eq_zero_of_two_le_one {m : ℕ} (hm : 2 ≤ m) : sbpMinPop m 1 = 0 := by
  rw [sbpMinPop_def, sbpThresholdSet_eq_empty_of_one hm, Nat.sInf_empty]

private lemma card_const_fun_eq {m n : ℕ} (hn : 1 ≤ n) :
    #{f : Fin n → Fin m | ∃ c : Fin m, f = fun _ ↦ c} = m := by
  have himg :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ ∃ c : Fin m, f = fun _ ↦ c) =
        Finset.univ.image (fun (c : Fin m) (_ : Fin n) ↦ c) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ congrFun h ⟨0, hn⟩)]
  simp

/-- Exact formula for `n = 2` people and `m ≥ 1` days: `sbpProb m 2 = 1 / m`. -/
theorem sbpProb_two_eq {m : ℕ} (hm : 1 ≤ m) : sbpProb m 2 = 1 / (m : ℝ) := by
  rw [sbpProb_eq_card_div hm 2]
  have hcongr :
      (Finset.univ.filter fun f : Fin 2 → Fin m ↦ ∀ d : Fin m, birthdayCount f d ≠ 1) =
        Finset.univ.filter (fun f : Fin 2 → Fin m ↦ ∃ c : Fin m, f = fun _ ↦ c) := by
    refine Finset.filter_congr fun f _ ↦ ?_
    rw [← mem_strongBirthdayEvent_iff, mem_strongBirthdayEvent_iff_exists_ne]
    constructor
    · intro hf
      obtain ⟨j, hj0, hfj⟩ := hf 0
      have hj1 : j = 1 := by omega
      subst hj1
      refine ⟨f 0, funext fun i ↦ ?_⟩
      fin_cases i <;> [rfl; exact hfj]
    · rintro ⟨c, rfl⟩ i
      fin_cases i <;> [exact ⟨1, by decide, rfl⟩; exact ⟨0, by decide, rfl⟩]
  rw [hcongr, card_const_fun_eq (by decide)]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0]

/-- Exact formula for `n = 3` people and `m ≥ 1` days: `sbpProb m 3 = 1 / m ^ 2`. -/
theorem sbpProb_three_eq {m : ℕ} (hm : 1 ≤ m) : sbpProb m 3 = 1 / (m : ℝ) ^ 2 := by
  rw [sbpProb_eq_card_div hm 3]
  have hcongr :
      (Finset.univ.filter fun f : Fin 3 → Fin m ↦ ∀ d : Fin m, birthdayCount f d ≠ 1) =
        Finset.univ.filter (fun f : Fin 3 → Fin m ↦ ∃ c : Fin m, f = fun _ ↦ c) := by
    refine Finset.filter_congr fun f _ ↦ ?_
    rw [← mem_strongBirthdayEvent_iff, mem_strongBirthdayEvent_iff_exists_ne]
    constructor
    · intro hf
      obtain ⟨j0, hj0, hfj0⟩ := hf 0
      obtain ⟨j1, hj1, hfj1⟩ := hf 1
      obtain ⟨j2, hj2, hfj2⟩ := hf 2
      have hj0v : j0.val ≠ 0 := Fin.val_ne_of_ne hj0
      have hj1v : j1.val ≠ 1 := Fin.val_ne_of_ne hj1
      have hj2v : j2.val ≠ 2 := Fin.val_ne_of_ne hj2
      have hf01 : f 1 = f 0 := by
        rcases (by omega : j0.val = 1 ∨ j0.val = 2) with h | h
        · rwa [show j0 = 1 from Fin.ext h] at hfj0
        · rw [show j0 = 2 from Fin.ext h] at hfj0
          rcases (by omega : j1.val = 0 ∨ j1.val = 2) with h1 | h1
          · rw [show j1 = 0 from Fin.ext h1] at hfj1; exact hfj1.symm
          · rw [show j1 = 2 from Fin.ext h1] at hfj1; exact hfj1.symm.trans hfj0
      have hf02 : f 2 = f 0 := by
        rcases (by omega : j2.val = 0 ∨ j2.val = 1) with h | h
        · rw [show j2 = 0 from Fin.ext h] at hfj2; exact hfj2.symm
        · rw [show j2 = 1 from Fin.ext h] at hfj2; exact hfj2.symm.trans hf01
      refine ⟨f 0, funext fun i ↦ ?_⟩
      fin_cases i <;> [rfl; exact hf01; exact hf02]
    · rintro ⟨c, rfl⟩ i
      fin_cases i <;> [exact ⟨1, by decide, rfl⟩; exact ⟨0, by decide, rfl⟩;
        exact ⟨0, by decide, rfl⟩]
  rw [hcongr, card_const_fun_eq (by decide)]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0]

/-- Non-monotonicity of `sbpProb m`: for every `m ≥ 2`, `sbpProb m 3 < sbpProb m 2`. -/
theorem sbpProb_three_lt_sbpProb_two {m : ℕ} (hm : 2 ≤ m) : sbpProb m 3 < sbpProb m 2 := by
  have hm1 : 1 ≤ m := by omega
  rw [sbpProb_three_eq hm1, sbpProb_two_eq hm1]
  have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  exact one_div_lt_one_div_of_lt hmpos (by nlinarith)

/-- Explicit non-monotonicity and minimum-population witness at `m = 2`: `sbpProb 2 2 = 1 / 2`,
`sbpProb 2 3 = 1 / 4 < 1 / 2`, and `sbpMinPop 2 (1 / 2) = 2`. -/
theorem sbpProb_two_two_eq_half_and_two_three_lt_half :
    sbpProb 2 2 = 1 / 2 ∧
      sbpProb 2 3 = 1 / 4 ∧
      sbpProb 2 3 < 1 / 2 ∧
      sbpMinPop 2 (1 / 2) = 2 := by
  have h22 : sbpProb 2 2 = 1 / 2 := by rw [sbpProb_two_eq (by decide)]; norm_num
  have h23 : sbpProb 2 3 = 1 / 4 := by rw [sbpProb_three_eq (by decide)]; norm_num
  have hlt : sbpProb 2 3 < 1 / 2 := by rw [h23]; norm_num
  have hmin : sbpMinPop 2 (1 / 2) = 2 := by
    have hspec := sbpMinPop_spec (by decide : 1 ≤ 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hle : sbpMinPop 2 (1 / 2) ≤ 2 := hspec.2.2 2 (by decide) (by rw [h22])
    have hne1 : sbpMinPop 2 (1 / 2) ≠ 1 := by
      intro h1
      have hge := hspec.2.1
      rw [h1, sbpProb_one_eq] at hge
      norm_num at hge
    have h1 : 1 ≤ sbpMinPop 2 (1 / 2) := hspec.1
    omega
  exact ⟨h22, h23, hlt, hmin⟩

end

end Counterexamples

end Papers.arxiv_2510_26056

end
