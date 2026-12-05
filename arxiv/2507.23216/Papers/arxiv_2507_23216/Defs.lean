module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Deora, Pinakpani Pal, "Efficient
   algorithm for linear diophantine equations in two variables", arXiv:2507.23216,
   https://arxiv.org/abs/2507.23216. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Algorithms for Two-Variable Linear Diophantine Equations

This module formalizes the mathematical objects and algorithms from Sections 1–3 of
Mayank Deora and Pinakpani Pal, *"Efficient algorithm for linear diophantine equations in two
variables"* (`arXiv:2507.23216`):

* Equation (1) (`eq1`): the two-variable linear Diophantine equation `a * x + b * y = c` and
  Bézout's solvability criterion.
* Section 2: the Euclidean remainder sequence `euclidSeq a b n` (0-indexed, so `n` corresponds to
  `a_{n+1}` in the paper's 1-indexed notation), floor quotients `euclidQuot a b n` (`q_{n+1}`),
  and the special sets `InSpecialSet a b i c` (`c ∈ c_{i+1}`).
* Section 3.1 (Algorithm 1): the recursive `DEA-R` algorithm `deaR`.
* Section 3.2 (Algorithm 2): the optimized recursive `DEA-OPTD` algorithm `deaOptd`.
* Section 3.3 (Algorithm 3): the iterative `DEA-OPTDI` algorithm `deaOptdi`, modeled faithfully
  via its forward quotient-recording loop `deaOptdiForward` and backward reconstruction loop
  `deaOptdiBackward`.
* Section 3.4: recursive call counters `deaRCalls`, `deaOptdCalls`, and `euclidCalls`, together
  with the Euclidean terminal value `euclidTerminal`.

## Main definitions

* `Papers.arxiv_2507_23216.IsDiophantineSol`
* `Papers.arxiv_2507_23216.euclidSeq`, `Papers.arxiv_2507_23216.euclidQuot`
* `Papers.arxiv_2507_23216.InSpecialSet`, `Papers.arxiv_2507_23216.IsFirstSpecialIndex`
* `Papers.arxiv_2507_23216.deaR`, `Papers.arxiv_2507_23216.deaRVal`
* `Papers.arxiv_2507_23216.deaOptd`
* `Papers.arxiv_2507_23216.deaOptdiForward`, `Papers.arxiv_2507_23216.deaOptdiBackward`,
  `Papers.arxiv_2507_23216.deaOptdi`
* `Papers.arxiv_2507_23216.deaRCalls`, `Papers.arxiv_2507_23216.deaOptdCalls`,
  `Papers.arxiv_2507_23216.euclidCalls`, `Papers.arxiv_2507_23216.euclidTerminal`

## Main results

* `Papers.arxiv_2507_23216.bezout_solvable_iff`: Bézout's criterion for `a * x + b * y = c`.
* `Papers.arxiv_2507_23216.euclidSeq_division`: the division identity
  `a_n = q_n * a_{n+1} + a_{n+2}`.
* `Papers.arxiv_2507_23216.euclidSeq_succ_eq`: shift identity for the Euclidean sequence.
* Equation and characterization lemmas for `deaR`, `deaOptd`, `deaOptdi`, and the call counters.
-/

public section

namespace Papers.arxiv_2507_23216

/-! ### Floor-division helper lemmas -/

private theorem neg_fdiv_neg (a b : ℤ) : (-a).fdiv (-b) = a.fdiv b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      cases m with
      | zero => rfl
      | succ m =>
        cases n with
        | zero => simp [Int.fdiv_zero]
        | succ n => rfl
    | negSucc n =>
      cases m with
      | zero => rfl
      | succ m => rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => simp [Int.fdiv_zero]
      | succ n => rfl
    | negSucc n => rfl

private theorem neg_fmod_neg (a b : ℤ) : (-a).fmod (-b) = -(a.fmod b) := by
  rw [Int.fmod_def, Int.fmod_def, neg_fdiv_neg]
  ring

/-- For any nonzero divisor `b`, the floor remainder `a.fmod b` has strictly smaller magnitude than
`b`. -/
theorem natAbs_fmod_lt (a : ℤ) {b : ℤ} (hb : b ≠ 0) : (a.fmod b).natAbs < b.natAbs := by
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have hpos' : 0 < -b := by omega
    have h1 : 0 ≤ (-a).fmod (-b) := Int.fmod_nonneg_of_pos (-a) hpos'
    have h2 : (-a).fmod (-b) < -b := Int.fmod_lt_of_pos (-a) hpos'
    rw [neg_fmod_neg] at h1 h2
    omega
  · have h1 : 0 ≤ a.fmod b := Int.fmod_nonneg_of_pos a hpos
    have h2 : a.fmod b < b := Int.fmod_lt_of_pos a hpos
    omega

/-- Floor remainder vanishes if and only if the divisor divides the dividend. -/
theorem fmod_eq_zero_iff_dvd (a b : ℤ) : a.fmod b = 0 ↔ b ∣ a := by
  constructor
  · intro h
    refine ⟨a.fdiv b, ?_⟩
    have hd := Int.mul_fdiv_add_fmod a b
    omega
  · rintro ⟨k, rfl⟩
    by_cases hb : b = 0
    · subst hb
      simp
    · have hd := Int.mul_fdiv_add_fmod (b * k) b
      have hlt := natAbs_fmod_lt (b * k) hb
      have hmul : b ∣ (b * k).fmod b := ⟨k - (b * k).fdiv b, by linarith⟩
      rcases hmul with ⟨m, hm⟩
      by_cases hm0 : m = 0
      · subst hm0
        simp [hm]
      · have habs : b.natAbs ≤ ((b * k).fmod b).natAbs := by
          rw [hm, Int.natAbs_mul]
          exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hm0)
        omega

/-- When `b ∣ a`, multiplying `b` by the floor quotient `a.fdiv b` recovers `a`. -/
theorem mul_fdiv_of_dvd {a b : ℤ} (h : b ∣ a) : b * a.fdiv b = a := by
  have hm : a.fmod b = 0 := (fmod_eq_zero_iff_dvd a b).mpr h
  have hd := Int.mul_fdiv_add_fmod a b
  omega

/-- Floor division preserves the greatest common divisor: `gcd a b = gcd b (a.fmod b)`. -/
theorem gcd_fmod (a b : ℤ) : Int.gcd a b = Int.gcd b (a.fmod b) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact Int.natCast_dvd.mp (Int.gcd_dvd_right a b)
    · have h1 : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
      have h2 : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
      have hd := Int.mul_fdiv_add_fmod a b
      have h3 : (Int.gcd a b : ℤ) ∣ a - b * a.fdiv b :=
        Int.dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
      have heq : a - b * a.fdiv b = a.fmod b := by linarith
      rw [heq] at h3
      exact Int.natCast_dvd.mp h3
  · apply Nat.dvd_gcd
    · have h1 : (Int.gcd b (a.fmod b) : ℤ) ∣ b := Int.gcd_dvd_left b (a.fmod b)
      have h2 : (Int.gcd b (a.fmod b) : ℤ) ∣ a.fmod b := Int.gcd_dvd_right b (a.fmod b)
      have hd := Int.mul_fdiv_add_fmod a b
      have h3 : (Int.gcd b (a.fmod b) : ℤ) ∣ b * a.fdiv b + a.fmod b :=
        Int.dvd_add (dvd_mul_of_dvd_left h1 _) h2
      rw [hd] at h3
      exact Int.natCast_dvd.mp h3
    · exact Int.natCast_dvd.mp (Int.gcd_dvd_left b (a.fmod b))

/-! ### Section 1: Two-variable linear Diophantine equations and Bézout's lemma -/

/-- An integer pair `(x, y)` solves the two-variable linear Diophantine equation
`a * x + b * y = c` (Equation (1), `main.tex:86`). -/
def IsDiophantineSol (a b c x y : ℤ) : Prop :=
  a * x + b * y = c

/-- Characterization of `IsDiophantineSol`. -/
theorem isDiophantineSol_iff (a b c x y : ℤ) :
    IsDiophantineSol a b c x y ↔ a * x + b * y = c := by
  rfl

/-- Bézout's lemma (Section 1, `main.tex:89`): the linear Diophantine equation `a * x + b * y = c`
admits an integer solution if and only if `gcd(a, b)` divides `c`. -/
theorem bezout_solvable_iff (a b c : ℤ) :
    (∃ x y : ℤ, IsDiophantineSol a b c x y) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
    rw [isDiophantineSol_iff] at hxy
    rw [← hxy]
    exact Int.dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y)
  · rintro ⟨k, rfl⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    rw [isDiophantineSol_iff]
    have hbez := Int.gcd_eq_gcd_ab a b
    calc
      a * (Int.gcdA a b * k) + b * (Int.gcdB a b * k)
          = (a * Int.gcdA a b + b * Int.gcdB a b) * k := by ring
      _ = (Int.gcd a b : ℤ) * k := by rw [← hbez]

/-- Equivalent phrasing from Section 1 (`main.tex:89`): a solution exists if and only if either
`c = 0` or `gcd(a, b)` divides `c`. -/
theorem bezout_solvable_iff_zero_or_dvd (a b c : ℤ) :
    (∃ x y : ℤ, IsDiophantineSol a b c x y) ↔ c = 0 ∨ (Int.gcd a b : ℤ) ∣ c := by
  rw [bezout_solvable_iff]
  constructor
  · intro h
    exact Or.inr h
  · rintro (rfl | h)
    · exact dvd_zero _
    · exact h

/-! ### Section 2: Euclidean sequence, quotients, and special sets `c_i` -/

/-- The 0-indexed Euclidean remainder sequence starting at `(a, b)` (Section 2, `main.tex:105-111`),
where `euclidSeq a b n` represents `a_{n+1}` in the paper's 1-indexed notation. Once a term reaches
`0`, all subsequent terms remain `0`. -/
def euclidSeq (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n + 2 =>
    if euclidSeq a b (n + 1) = 0 then 0
    else (euclidSeq a b n).fmod (euclidSeq a b (n + 1))

@[simp]
theorem euclidSeq_zero (a b : ℤ) : euclidSeq a b 0 = a := by rfl

@[simp]
theorem euclidSeq_one (a b : ℤ) : euclidSeq a b 1 = b := by rfl

/-- Step equation for `euclidSeq` at indices `n + 2`. -/
theorem euclidSeq_add_two (a b : ℤ) (n : ℕ) :
    euclidSeq a b (n + 2) =
      if euclidSeq a b (n + 1) = 0 then 0
      else (euclidSeq a b n).fmod (euclidSeq a b (n + 1)) := by rfl

/-- When `euclidSeq a b (n + 1) ≠ 0`, the next term is the floor remainder. -/
theorem euclidSeq_add_two_of_ne_zero {a b : ℤ} {n : ℕ} (h : euclidSeq a b (n + 1) ≠ 0) :
    euclidSeq a b (n + 2) = (euclidSeq a b n).fmod (euclidSeq a b (n + 1)) := by
  rw [euclidSeq_add_two, ite_eq_right h]

/-- When `b ≠ 0`, the term at index `2` of `euclidSeq a b` is `a.fmod b`. -/
theorem euclidSeq_two_of_ne_zero {a b : ℤ} (hb : b ≠ 0) : euclidSeq a b 2 = a.fmod b := by
  exact euclidSeq_add_two_of_ne_zero (by simpa using hb)

/-- Once `euclidSeq a b m = 0` for `m ≥ 1`, all subsequent terms vanish. -/
theorem euclidSeq_eq_zero_of_le {a b : ℤ} {m k : ℕ} (hm : 1 ≤ m) (h0 : euclidSeq a b m = 0)
    (hmk : m ≤ k) : euclidSeq a b k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact h0
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk : euclidSeq a b (k' + 1) = 0 := ih (by omega)
      rw [euclidSeq_add_two, ite_eq_left hk]

/-- If `euclidSeq a b (i + 1) ≠ 0`, then every earlier nonzero-position term `j + 1` (`j ≤ i`) is
also nonzero. -/
theorem euclidSeq_ne_zero_of_le {a b : ℤ} {i j : ℕ} (hi : euclidSeq a b (i + 1) ≠ 0) (hji : j ≤ i) :
    euclidSeq a b (j + 1) ≠ 0 := by
  intro hj
  exact hi (euclidSeq_eq_zero_of_le (by omega) hj (by omega))

/-- Shift lemma: when `b ≠ 0`, the tail of `euclidSeq a b` starting at index `1` equals
`euclidSeq b (a.fmod b)`. -/
theorem euclidSeq_succ_eq {a b : ℤ} (hb : b ≠ 0) (n : ℕ) :
    euclidSeq a b (n + 1) = euclidSeq b (a.fmod b) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => rw [euclidSeq_add_two_of_ne_zero (by simpa using hb)]; simp
    | m + 2 =>
      conv_lhs => rw [euclidSeq_add_two]
      conv_rhs => rw [euclidSeq_add_two]
      rw [ih (m + 1) (by omega), ih m (by omega)]

/-- The `n`-th Euclidean floor quotient `q_{n+1} = ⌊a_{n+1} / a_{n+2}⌋` (Section 2,
`main.tex:105-110`). -/
def euclidQuot (a b : ℤ) (n : ℕ) : ℤ :=
  (euclidSeq a b n).fdiv (euclidSeq a b (n + 1))

/-- Base value of `euclidQuot` at index `0`: `q_1 = ⌊a / b⌋`. -/
@[simp]
theorem euclidQuot_zero (a b : ℤ) : euclidQuot a b 0 = a.fdiv b := by
  rfl

/-- Evaluation of `euclidQuot` as floor division of consecutive Euclidean sequence terms. -/
theorem euclidQuot_eq_fdiv (a b : ℤ) (n : ℕ) :
    euclidQuot a b n = (euclidSeq a b n).fdiv (euclidSeq a b (n + 1)) := by
  rfl

/-- Shift lemma for `euclidQuot` when `b ≠ 0`. -/
theorem euclidQuot_succ_eq {a b : ℤ} (hb : b ≠ 0) (n : ℕ) :
    euclidQuot a b (n + 1) = euclidQuot b (a.fmod b) n := by
  simp only [euclidQuot, euclidSeq_succ_eq hb]

/-- Division identity `a_n = q_n * a_{n+1} + a_{n+2}` (Section 2, `main.tex:109`) whenever
`a_{n+1} ≠ 0`. -/
theorem euclidSeq_division {a b : ℤ} {n : ℕ} (h : euclidSeq a b (n + 1) ≠ 0) :
    euclidSeq a b n = euclidQuot a b n * euclidSeq a b (n + 1) + euclidSeq a b (n + 2) := by
  rw [euclidSeq_add_two_of_ne_zero h, euclidQuot]
  have hd := Int.mul_fdiv_add_fmod (euclidSeq a b n) (euclidSeq a b (n + 1))
  linarith

/-- Greatest common divisor is invariant along active steps of `euclidSeq`. -/
theorem gcd_euclidSeq {a b : ℤ} {n : ℕ} (h : euclidSeq a b (n + 1) ≠ 0) :
    Int.gcd (euclidSeq a b n) (euclidSeq a b (n + 1)) = Int.gcd a b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have hb : b ≠ 0 := euclidSeq_ne_zero_of_le h (Nat.zero_le _)
    have h' : euclidSeq b (a.fmod b) (n + 1) ≠ 0 := by
      rwa [← euclidSeq_succ_eq hb]
    rw [euclidSeq_succ_eq hb, euclidSeq_succ_eq hb, ih h', ← gcd_fmod]

/-- Membership in the `i`-th special set `c_{i+1}` (Section 2, `main.tex:112-114`):
`c = a_{i+1} + Q * a_{i+2}` for some integer `Q`. -/
def InSpecialSet (a b : ℤ) (i : ℕ) (c : ℤ) : Prop :=
  ∃ Q : ℤ, c = euclidSeq a b i + Q * euclidSeq a b (i + 1)

/-- `InSpecialSet a b i c` holds if and only if `a_{i+1} ∣ (c - a_i)`. -/
theorem inSpecialSet_iff_dvd (a b : ℤ) (i : ℕ) (c : ℤ) :
    InSpecialSet a b i c ↔ euclidSeq a b (i + 1) ∣ (c - euclidSeq a b i) := by
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, by linarith⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, by linarith⟩

/-- `InSpecialSet a b i c` holds if and only if `(c - a_i).fmod a_{i+1} = 0`. -/
theorem inSpecialSet_iff_fmod_eq_zero (a b : ℤ) (i : ℕ) (c : ℤ) :
    InSpecialSet a b i c ↔ (c - euclidSeq a b i).fmod (euclidSeq a b (i + 1)) = 0 := by
  rw [inSpecialSet_iff_dvd, fmod_eq_zero_iff_dvd]

/-- Specialization of `inSpecialSet_iff_fmod_eq_zero` at index `0`:
`c ∈ c_1 ↔ (c - a) mod b = 0`. -/
theorem inSpecialSet_zero_iff_fmod_eq_zero (a b c : ℤ) :
    InSpecialSet a b 0 c ↔ (c - a).fmod b = 0 := by
  simpa using inSpecialSet_iff_fmod_eq_zero a b 0 c

/-- Shift lemma for `InSpecialSet` when `b ≠ 0`. -/
theorem inSpecialSet_succ_iff {a b : ℤ} (hb : b ≠ 0) (i : ℕ) (c : ℤ) :
    InSpecialSet a b (i + 1) c ↔ InSpecialSet b (a.fmod b) i c := by
  simp only [InSpecialSet, euclidSeq_succ_eq hb]

/-- `IsFirstSpecialIndex a b c i` expresses the standing condition of Sections 3.1–3.2
(`main.tex:125, 159`): `a_{i+1} ≠ 0`, `c ∈ c_{i+1}`, and `c ∉ c_{j+1}` for every `j < i`. -/
def IsFirstSpecialIndex (a b c : ℤ) (i : ℕ) : Prop :=
  euclidSeq a b (i + 1) ≠ 0 ∧ InSpecialSet a b i c ∧ ∀ j < i, ¬ InSpecialSet a b j c

/-- Unpacking characterization of `IsFirstSpecialIndex`. -/
theorem isFirstSpecialIndex_iff (a b c : ℤ) (i : ℕ) :
    IsFirstSpecialIndex a b c i ↔
      euclidSeq a b (i + 1) ≠ 0 ∧ InSpecialSet a b i c ∧ ∀ j < i, ¬ InSpecialSet a b j c := by
  rfl

/-- At a first special index `i`, the divisor `euclidSeq a b (i + 1)` is nonzero. -/
theorem IsFirstSpecialIndex.ne_zero {a b c : ℤ} {i : ℕ} (hi : IsFirstSpecialIndex a b c i) :
    euclidSeq a b (i + 1) ≠ 0 :=
  hi.1

/-- At a first special index `i`, `c` belongs to the `i`-th special set. -/
theorem IsFirstSpecialIndex.mem {a b c : ℤ} {i : ℕ} (hi : IsFirstSpecialIndex a b c i) :
    InSpecialSet a b i c :=
  hi.2.1

/-- At a first special index `i`, `c` does not belong to any earlier special set `j < i`. -/
theorem IsFirstSpecialIndex.not_mem_lt {a b c : ℤ} {i j : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hj : j < i) : ¬ InSpecialSet a b j c :=
  hi.2.2 j hj

/-- Uniqueness of the first special index. -/
theorem isFirstSpecialIndex_unique {a b c : ℤ} {i j : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hj : IsFirstSpecialIndex a b c j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hj.2.2 i hlt hi.2.1
  · exact hi.2.2 j hgt hj.2.1

/-- Shift characterization of `IsFirstSpecialIndex` at `i + 1`. -/
theorem isFirstSpecialIndex_succ_iff {a b c : ℤ} (hb : b ≠ 0) (i : ℕ) :
    IsFirstSpecialIndex a b c (i + 1) ↔
      ¬ InSpecialSet a b 0 c ∧ IsFirstSpecialIndex b (a.fmod b) c i := by
  constructor
  · rintro ⟨hne, hmem, hmin⟩
    refine ⟨hmin 0 (Nat.zero_lt_succ i), ?_, ?_, ?_⟩
    · rwa [← euclidSeq_succ_eq hb]
    · exact (inSpecialSet_succ_iff hb i c).mp hmem
    · intro j hj hmem'
      exact hmin (j + 1) (Nat.succ_lt_succ hj) ((inSpecialSet_succ_iff hb j c).mpr hmem')
  · rintro ⟨h0, hne, hmem, hmin⟩
    refine ⟨?_, (inSpecialSet_succ_iff hb i c).mpr hmem, ?_⟩
    · rwa [euclidSeq_succ_eq hb]
    · intro j hj
      match j with
      | 0 => exact h0
      | j' + 1 =>
        intro hmem'
        exact hmin j' (Nat.lt_of_succ_lt_succ hj) ((inSpecialSet_succ_iff hb j' c).mp hmem')

/-! ### Section 3.1: DEA-R Algorithm (Algorithm 1) -/

/-- The recursive `DEA-R` algorithm (Algorithm 1, `main.tex:128-155`). Returns `none` when `b = 0`
is reached (unsolvable equation), and `some y` with `a * x + b * y = c` for `x = (c - b * y) / a`
when solvable. -/
def deaR (a b c : ℤ) : Option ℤ :=
  if b = 0 then
    none
  else if (c - a).fmod b = 0 then
    some ((c - a).fdiv b)
  else
    match deaR b (a.fmod b) c with
    | none => none
    | some y' => some ((c - y' * a).fdiv b)
termination_by b.natAbs
decreasing_by exact natAbs_fmod_lt a (by assumption)

/-- Base case `b = 0` of `deaR` (lines 2–4 of Algorithm 1). -/
@[simp]
theorem deaR_zero (a c : ℤ) : deaR a 0 c = none := by
  rw [deaR]
  simp

/-- Base case `(c - a).fmod b = 0` of `deaR` (lines 5–7 of Algorithm 1). -/
theorem deaR_of_fmod_eq_zero {a b c : ℤ} (hb : b ≠ 0) (h : (c - a).fmod b = 0) :
    deaR a b c = some ((c - a).fdiv b) := by
  rw [deaR, ite_eq_right hb, ite_eq_left h]

/-- Recursive case of `deaR` (lines 8–10 of Algorithm 1). -/
theorem deaR_of_fmod_ne_zero {a b c : ℤ} (hb : b ≠ 0) (h : (c - a).fmod b ≠ 0) :
    deaR a b c =
      match deaR b (a.fmod b) c with
      | none => none
      | some y' => some ((c - y' * a).fdiv b) := by
  rw [deaR, ite_eq_right hb, ite_eq_right h]
  rfl

/-- Totalized integer value returned by `deaR` at the `n`-th recursive call `(a_{n+1}, a_{n+2}, c)`
(used alongside proofs that `deaR (euclidSeq a b n) (euclidSeq a b (n + 1)) c = some _`). -/
def deaRVal (a b c : ℤ) (n : ℕ) : ℤ :=
  (deaR (euclidSeq a b n) (euclidSeq a b (n + 1)) c).getD 0

/-- When `deaR` at call `n` returns `some v`, `deaRVal` equals `v`. -/
theorem deaRVal_eq_of_eq_some {a b c v : ℤ} {n : ℕ}
    (h : deaR (euclidSeq a b n) (euclidSeq a b (n + 1)) c = some v) :
    deaRVal a b c n = v := by
  rw [deaRVal, h]
  rfl

/-- Shift lemma for `deaRVal` when `b ≠ 0`. -/
theorem deaRVal_succ_eq {a b c : ℤ} (hb : b ≠ 0) (n : ℕ) :
    deaRVal a b c (n + 1) = deaRVal b (a.fmod b) c n := by
  simp only [deaRVal, euclidSeq_succ_eq hb]

/-! ### Section 3.2: DEA-OPTD Algorithm (Algorithm 2) -/

/-- The optimized recursive `DEA-OPTD` algorithm (Algorithm 2, `main.tex:214-243`). Returns `none`
when `b = 0` is reached (no solution), and `some (x, y)` with `a * x + b * y = c` when solvable. -/
def deaOptd (a b c : ℤ) : Option (ℤ × ℤ) :=
  if b = 0 then
    none
  else if (c - a).fmod b = 0 then
    some (1, (c - a).fdiv b)
  else
    match deaOptd b (a.fmod b) c with
    | none => none
    | some (f₁, f₂) => some (f₂, f₁ - f₂ * a.fdiv b)
termination_by b.natAbs
decreasing_by exact natAbs_fmod_lt a (by assumption)

/-- Base case `b = 0` of `deaOptd` (lines 2–4 of Algorithm 2). -/
@[simp]
theorem deaOptd_zero (a c : ℤ) : deaOptd a 0 c = none := by
  rw [deaOptd]
  simp

/-- Base case `(c - a).fmod b = 0` of `deaOptd` (lines 5–6 of Algorithm 2). -/
theorem deaOptd_of_fmod_eq_zero {a b c : ℤ} (hb : b ≠ 0) (h : (c - a).fmod b = 0) :
    deaOptd a b c = some (1, (c - a).fdiv b) := by
  rw [deaOptd, ite_eq_right hb, ite_eq_left h]

/-- Recursive case of `deaOptd` (lines 7–9 of Algorithm 2). -/
theorem deaOptd_of_fmod_ne_zero {a b c : ℤ} (hb : b ≠ 0) (h : (c - a).fmod b ≠ 0) :
    deaOptd a b c =
      match deaOptd b (a.fmod b) c with
      | none => none
      | some (f₁, f₂) => some (f₂, f₁ - f₂ * a.fdiv b) := by
  rw [deaOptd, ite_eq_right hb, ite_eq_right h]
  rfl

/-! ### Section 3.3: DEA-OPTDI Algorithm (Algorithm 3) -/

/-- Forward `while` loop of `DEA-OPTDI` (lines 4–15 of Algorithm 3, `main.tex:260-271`), recording
floor quotients `⌊a / b⌋` into `floorArray` until `(c - a) mod b = 0` or `b = 0`. Returns `none`
when `no_solution = 1` (`b = 0`) and `some (a', b', floorArray)` when `no_solution = 0`. -/
def deaOptdiForward (a b c : ℤ) (floorArray : Array ℤ) : Option (ℤ × ℤ × Array ℤ) :=
  if b = 0 then
    none
  else if (c - a).fmod b = 0 then
    some (a, b, floorArray)
  else
    let floorArray' := floorArray.push (a.fdiv b)
    let b' := a.fmod b
    if b' = 0 then
      none
    else
      deaOptdiForward b b' c floorArray'
termination_by b.natAbs
decreasing_by exact natAbs_fmod_lt a (by assumption)

/-- Base case `b = 0` of `deaOptdiForward`. -/
@[simp]
theorem deaOptdiForward_zero (a c : ℤ) (floorArray : Array ℤ) :
    deaOptdiForward a 0 c floorArray = none := by
  rw [deaOptdiForward]
  simp

/-- Base case `(c - a).fmod b = 0` of `deaOptdiForward`. -/
theorem deaOptdiForward_of_fmod_eq_zero {a b c : ℤ} (hb : b ≠ 0) (h : (c - a).fmod b = 0)
    (floorArray : Array ℤ) :
    deaOptdiForward a b c floorArray = some (a, b, floorArray) := by
  rw [deaOptdiForward, ite_eq_right hb, ite_eq_left h]

/-- Step equation of `deaOptdiForward` when `(c - a).fmod b ≠ 0`. -/
theorem deaOptdiForward_of_fmod_ne_zero {a b c : ℤ} (hb : b ≠ 0) (h : (c - a).fmod b ≠ 0)
    (floorArray : Array ℤ) :
    deaOptdiForward a b c floorArray =
      deaOptdiForward b (a.fmod b) c (floorArray.push (a.fdiv b)) := by
  rw [deaOptdiForward, ite_eq_right hb, ite_eq_right h]
  by_cases hb' : a.fmod b = 0
  · simp [hb']
  · simp [hb']

/-- Backward `while` loop of `DEA-OPTDI` (lines 19–25 of Algorithm 3, `main.tex:275-281`), iterating
`arraysize` downward from `floorArray.size` to `0` and updating
`(f₁, f₂) ↦ (f₂, f₁ - f₂ * floorArray[arraysize - 1])`. -/
def deaOptdiBackward (floorArray : Array ℤ) : ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, f₁, f₂ => (f₁, f₂)
  | k + 1, f₁, f₂ =>
    let q := floorArray[k]?.getD 0
    deaOptdiBackward floorArray k f₂ (f₁ - f₂ * q)

@[simp]
theorem deaOptdiBackward_zero (floorArray : Array ℤ) (f₁ f₂ : ℤ) :
    deaOptdiBackward floorArray 0 f₁ f₂ = (f₁, f₂) := by rfl

@[simp]
theorem deaOptdiBackward_succ (floorArray : Array ℤ) (k : ℕ) (f₁ f₂ : ℤ) :
    deaOptdiBackward floorArray (k + 1) f₁ f₂ =
      deaOptdiBackward floorArray k f₂ (f₁ - f₂ * floorArray[k]?.getD 0) := by rfl

/-- The complete iterative `DEA-OPTDI` algorithm (Algorithm 3, `main.tex:248-289`). -/
def deaOptdi (a b c : ℤ) : Option (ℤ × ℤ) :=
  match deaOptdiForward a b c #[] with
  | none => none
  | some (a', b', floorArray) =>
    some (deaOptdiBackward floorArray floorArray.size 1 ((c - a').fdiv b'))

/-- Semantic evaluation of `deaOptdi` when the forward loop reports no solution (`none`). -/
theorem deaOptdi_eq_none_of_forward_none {a b c : ℤ} (h : deaOptdiForward a b c #[] = none) :
    deaOptdi a b c = none := by
  rw [deaOptdi, h]

/-- Semantic evaluation of `deaOptdi` when the forward loop terminates with
`some (a', b', floorArray)`. -/
theorem deaOptdi_eq_some_of_forward_some {a b c a' b' : ℤ} {floorArray : Array ℤ}
    (h : deaOptdiForward a b c #[] = some (a', b', floorArray)) :
    deaOptdi a b c = some (deaOptdiBackward floorArray floorArray.size 1 ((c - a').fdiv b')) := by
  rw [deaOptdi, h]

/-! ### Section 3.4: Recursive call counters and Euclidean terminal value -/

/-- Number of recursive calls executed by `DEA-R` on input `(a, b, c)` (counting the initial call
as `1`). -/
def deaRCalls (a b c : ℤ) : ℕ :=
  if b = 0 then
    1
  else if (c - a).fmod b = 0 then
    1
  else
    1 + deaRCalls b (a.fmod b) c
termination_by b.natAbs
decreasing_by exact natAbs_fmod_lt a (by assumption)

@[simp]
theorem deaRCalls_zero (a c : ℤ) : deaRCalls a 0 c = 1 := by
  rw [deaRCalls]; simp

/-- Base case `(c - a).fmod b = 0` of `deaRCalls`. -/
theorem deaRCalls_of_fmod_eq_zero {a b c : ℤ} (hb : b ≠ 0) (h : (c - a).fmod b = 0) :
    deaRCalls a b c = 1 := by
  rw [deaRCalls, ite_eq_right hb, ite_eq_left h]

/-- Recursive step of `deaRCalls`. -/
theorem deaRCalls_of_fmod_ne_zero {a b c : ℤ} (hb : b ≠ 0) (h : (c - a).fmod b ≠ 0) :
    deaRCalls a b c = 1 + deaRCalls b (a.fmod b) c := by
  rw [deaRCalls, ite_eq_right hb, ite_eq_right h]

/-- Number of recursive calls executed by `DEA-OPTD` on input `(a, b, c)` (counting the initial call
as `1`). -/
def deaOptdCalls (a b c : ℤ) : ℕ :=
  if b = 0 then
    1
  else if (c - a).fmod b = 0 then
    1
  else
    1 + deaOptdCalls b (a.fmod b) c
termination_by b.natAbs
decreasing_by exact natAbs_fmod_lt a (by assumption)

@[simp]
theorem deaOptdCalls_zero (a c : ℤ) : deaOptdCalls a 0 c = 1 := by
  rw [deaOptdCalls]; simp

/-- Base case `(c - a).fmod b = 0` of `deaOptdCalls`. -/
theorem deaOptdCalls_of_fmod_eq_zero {a b c : ℤ} (hb : b ≠ 0) (h : (c - a).fmod b = 0) :
    deaOptdCalls a b c = 1 := by
  rw [deaOptdCalls, ite_eq_right hb, ite_eq_left h]

/-- Recursive step of `deaOptdCalls`. -/
theorem deaOptdCalls_of_fmod_ne_zero {a b c : ℤ} (hb : b ≠ 0) (h : (c - a).fmod b ≠ 0) :
    deaOptdCalls a b c = 1 + deaOptdCalls b (a.fmod b) c := by
  rw [deaOptdCalls, ite_eq_right hb, ite_eq_right h]

/-- Number of recursive calls executed by the standard recursive Euclidean / Extended Euclidean
algorithm on `(a, b)` until reaching `b = 0` (counting the initial call as `1`). -/
def euclidCalls (a b : ℤ) : ℕ :=
  if b = 0 then
    1
  else
    1 + euclidCalls b (a.fmod b)
termination_by b.natAbs
decreasing_by exact natAbs_fmod_lt a (by assumption)

@[simp]
theorem euclidCalls_zero (a : ℤ) : euclidCalls a 0 = 1 := by
  rw [euclidCalls]; simp

/-- Recursive step of `euclidCalls`. -/
theorem euclidCalls_of_ne_zero {a b : ℤ} (hb : b ≠ 0) :
    euclidCalls a b = 1 + euclidCalls b (a.fmod b) := by
  rw [euclidCalls, ite_eq_right hb]

/-- The terminal value of the first argument `a` reached when the Euclidean recursion hits `b = 0`
(referenced in the `b = 0` message of Algorithms 1–3, `main.tex:138, 226, 268`). -/
def euclidTerminal (a b : ℤ) : ℤ :=
  if b = 0 then
    a
  else
    euclidTerminal b (a.fmod b)
termination_by b.natAbs
decreasing_by exact natAbs_fmod_lt a (by assumption)

@[simp]
theorem euclidTerminal_zero (a : ℤ) : euclidTerminal a 0 = a := by
  rw [euclidTerminal]; simp

/-- Recursive step of `euclidTerminal`. -/
theorem euclidTerminal_of_ne_zero {a b : ℤ} (hb : b ≠ 0) :
    euclidTerminal a b = euclidTerminal b (a.fmod b) := by
  rw [euclidTerminal, ite_eq_right hb]

end Papers.arxiv_2507_23216
