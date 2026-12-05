module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov,
   "A 2-Regular Sequence That Counts The Divisors of n^2 + 1", arXiv:2510.22805 (v1),
   https://arxiv.org/abs/2510.22805v1 (Journal of Integer Sequences 28 (2025), Article 25.6.2).
   Original paper copyright (c) 2025 Anton Shakov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Computability.RegularSequence.Basic
public import PaperLib.Computability.RegularSequence.Closure
public import PaperLib.Computability.RegularSequence.Convolution
public import PaperLib.Computability.RegularSequence.ModularReduction
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Integer Pair Tree and Introductory $2$-Regular Examples

This module formalizes the binary tree of integer pairs $(d, m)$ and the introductory examples
from Section 1 of Anton Shakov, *"A $2$-Regular Sequence That Counts The Divisors of $n^2 + 1$"*
(`arXiv:2510.22805v1`):

- **Introductory $2$-regular examples**:
  - Example 2 (`Papers.arxiv_2510_22805.shakovVal2`,
    `Papers.arxiv_2510_22805.shakovVal2_eq_sSup`,
    `Papers.arxiv_2510_22805.isKRegular_two_shakovVal2`): the $2$-adic valuation
    $v_2(n) = \sup\{k \in \mathbb{N}_0 : 2^k \mid n\}$ (OEIS A007814) with $v_2(2k + 1) = 0$,
    $v_2(2k) = v_2(k) + 1$ ($k \ge 1$), and $v_2(1) = 0$, together with its
    $(\mathbb{Z}, 2)$-regularity.
  - Example 3 (`Papers.arxiv_2510_22805.cantorNoOnes`,
    `Papers.arxiv_2510_22805.one_notMem_digits_three_cantorNoOnes`,
    `Papers.arxiv_2510_22805.image_Ici_one_cantorNoOnes`,
    `Papers.arxiv_2510_22805.isKRegular_two_cantorNoOnes`): the Cantor sequence $c(n)$
    (OEIS A005823) of integers whose base-$3$ expansions contain no $1$s, its recursive
    characterization $c(1) = 0$, $c(2k) = 3 c(k) + 2$ ($k \ge 1$), and
    $c(2k + 1) = 3 c(k + 1)$ ($k \ge 1$), exact enumeration of all $1$-free ternary integers, and
    $(\mathbb{Z}, 2)$-regularity.
- **Integer pair tree (`Lemma 5` and `Lemma 6`)**:
  - The left-child map $L(d, m) = (d, m + d)$ (`Papers.arxiv_2510_22805.shakovLeft`), right-child
    map $R(d, m) = \bigl(((m + d)^2 + 1) / d,\; m + (m^2 + 1) / d\bigr)$
    (`Papers.arxiv_2510_22805.shakovRight`), and reflection involution
    $\iota(d, m) = ((m^2 + 1) / d, m)$ (`Papers.arxiv_2510_22805.shakovReflect`), satisfying
    $R = \iota \circ L \circ \iota$ on divisor pairs
    (`Papers.arxiv_2510_22805.shakovRight_eq_reflect_left_reflect`) and central reflection
    symmetry along binary tree paths (`Papers.arxiv_2510_22805.shakovTreeWalk_map_not`,
    `Papers.arxiv_2510_22805.snd_shakovTreeWalk_map_not`).
  - Binary tree path words `List Bool` acting from root $(1, 0)$
    (`Papers.arxiv_2510_22805.shakovTreeWalk`, `Papers.arxiv_2510_22805.shakovTreeNode` indexed
    in breadth-first order $n \ge 1$).
  - Lemma 5 (`Papers.arxiv_2510_22805.shakovTreeWalk_div_pair`,
    `Papers.arxiv_2510_22805.shakovTreeNode_div_pair`): every pair $(d, m)$ appearing on the
    integer pair tree satisfies $d \ge 1$, $m \ge 0$, and $d \mid m^2 + 1$.
  - Lemma 6 (`Papers.arxiv_2510_22805.existsUnique_shakovTreeWalk`,
    `Papers.arxiv_2510_22805.existsUnique_shakovTreeNode`): every integer pair $(d, m)$ with
    $d \ge 1$, $m \ge 0$, and $d \mid m^2 + 1$ appears on the integer pair tree at a unique path
    from $(1, 0)$ and at a unique positive breadth-first index $n \ge 1$.

## Main declarations

- `Papers.arxiv_2510_22805.isKRegular_iff_linearCombination`
- `Papers.arxiv_2510_22805.shakovVal2`, `Papers.arxiv_2510_22805.shakovVal2_one`,
  `Papers.arxiv_2510_22805.shakovVal2_two_mul`,
  `Papers.arxiv_2510_22805.shakovVal2_two_mul_add_one`,
  `Papers.arxiv_2510_22805.nonempty_pow_two_dvd`,
  `Papers.arxiv_2510_22805.bddAbove_pow_two_dvd`,
  `Papers.arxiv_2510_22805.isGreatest_pow_two_dvd`,
  `Papers.arxiv_2510_22805.shakovVal2_eq_sSup`,
  `Papers.arxiv_2510_22805.isKRegular_two_shakovVal2`
- `Papers.arxiv_2510_22805.cantorNoOnes`, `Papers.arxiv_2510_22805.cantorNoOnes_one`,
  `Papers.arxiv_2510_22805.cantorNoOnes_two_mul`,
  `Papers.arxiv_2510_22805.cantorNoOnes_two_mul_add_one`,
  `Papers.arxiv_2510_22805.one_notMem_digits_three_cantorNoOnes`,
  `Papers.arxiv_2510_22805.image_Ici_one_cantorNoOnes`,
  `Papers.arxiv_2510_22805.strictMonoOn_cantorNoOnes`,
  `Papers.arxiv_2510_22805.isKRegular_two_cantorNoOnes`
- `Papers.arxiv_2510_22805.shakovLeft`, `Papers.arxiv_2510_22805.shakovRight`,
  `Papers.arxiv_2510_22805.shakovReflect`, `Papers.arxiv_2510_22805.shakovReflect_involutive`,
  `Papers.arxiv_2510_22805.shakovRight_eq_reflect_left_reflect`
- `Papers.arxiv_2510_22805.shakovTreeWalk`, `Papers.arxiv_2510_22805.shakovTreeWalk_map_not`,
  `Papers.arxiv_2510_22805.snd_shakovTreeWalk_map_not`,
  `Papers.arxiv_2510_22805.posToTreePath`, `Papers.arxiv_2510_22805.treePathToPos`,
  `Papers.arxiv_2510_22805.shakovTreeNode`, `Papers.arxiv_2510_22805.shakovTreeNode_one`,
  `Papers.arxiv_2510_22805.shakovTreeNode_two_mul`,
  `Papers.arxiv_2510_22805.shakovTreeNode_two_mul_add_one`,
  `Papers.arxiv_2510_22805.shakovTreeNode_first_four_rows`
- `Papers.arxiv_2510_22805.shakovTreeWalk_div_pair`,
  `Papers.arxiv_2510_22805.shakovTreeNode_div_pair`,
  `Papers.arxiv_2510_22805.existsUnique_shakovTreeWalk`,
  `Papers.arxiv_2510_22805.existsUnique_shakovTreeNode`

## Source correspondence

- `main.tex` (`arXiv:2510.22805v1`, Section 1):
  - Definition 1 (`lines 83–92`): imported via `TauCeti.IsKRegular` and
    `TauCeti.isKRegular_iff_exists_linearCombination`, recalled as
    `Papers.arxiv_2510_22805.isKRegular_iff_linearCombination`.
  - Example 2 (`lines 93–102`): `Papers.arxiv_2510_22805.shakovVal2`,
    `Papers.arxiv_2510_22805.nonempty_pow_two_dvd`,
    `Papers.arxiv_2510_22805.bddAbove_pow_two_dvd`,
    `Papers.arxiv_2510_22805.isGreatest_pow_two_dvd`,
    `Papers.arxiv_2510_22805.shakovVal2_eq_sSup`,
    `Papers.arxiv_2510_22805.shakovVal2_two_mul`,
    `Papers.arxiv_2510_22805.shakovVal2_two_mul_add_one`,
    `Papers.arxiv_2510_22805.isKRegular_two_shakovVal2`.
  - Example 3 (`lines 104–113`): `Papers.arxiv_2510_22805.cantorNoOnes`,
    `Papers.arxiv_2510_22805.cantorNoOnes_two_mul`,
    `Papers.arxiv_2510_22805.cantorNoOnes_two_mul_add_one`,
    `Papers.arxiv_2510_22805.one_notMem_digits_three_cantorNoOnes`,
    `Papers.arxiv_2510_22805.image_Ici_one_cantorNoOnes`,
    `Papers.arxiv_2510_22805.isKRegular_two_cantorNoOnes`.
  - Figure 1 & central reflection symmetry (`lines 138–204`):
    `Papers.arxiv_2510_22805.shakovReflect`,
    `Papers.arxiv_2510_22805.shakovReflect_involutive`,
    `Papers.arxiv_2510_22805.shakovRight_eq_reflect_left_reflect`,
    `Papers.arxiv_2510_22805.shakovTreeWalk_map_not`,
    `Papers.arxiv_2510_22805.snd_shakovTreeWalk_map_not`,
    `Papers.arxiv_2510_22805.shakovTreeNode_first_four_rows`.
  - Lemma 5 (`\label{only_div_pairs}`, `lines 205–216`):
    `Papers.arxiv_2510_22805.shakovTreeWalk_div_pair`,
    `Papers.arxiv_2510_22805.shakovTreeNode_div_pair`.
  - Lemma 6 (`\label{unique_lemma}`, `lines 218–232`):
    `Papers.arxiv_2510_22805.existsUnique_shakovTreeWalk`,
    `Papers.arxiv_2510_22805.existsUnique_shakovTreeNode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_22805

open TauCeti PaperLib.Computability

/-- Definition 1 (`main.tex`, lines 83–92): characterization of $(R, k)$-regular sequences via
bounded-exponent $R$-linear combinations. -/
theorem isKRegular_iff_linearCombination {R M : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] {k : ℕ} {s : ℕ → M} :
    IsKRegular R k s ↔
      ∃ E : ℕ, ∀ e > E, ∀ r < k ^ e,
        ∃ (ι : Type) (_ : Fintype ι) (c : ι → R) (f b : ι → ℕ),
          (∀ i, f i ≤ E ∧ b i < k ^ f i) ∧
            ∀ n, s (k ^ e * n + r) = ∑ i, c i • s (k ^ f i * n + b i) :=
  PaperLib.Computability.isKRegular_iff_exists_linearCombination

/-! ### Introductory Examples: $2$-adic valuation and the Cantor sequence -/

section Examples

/-- The $2$-adic valuation sequence $v_2 : \mathbb{N} \to \mathbb{Z}$ (OEIS A007814), extended by
$v_2(0) = 0$ on $\mathbb{N}$. -/
noncomputable def shakovVal2 (n : ℕ) : ℤ :=
  (multiplicity 2 n : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2510_22805.shakovVal2`. -/
theorem shakovVal2_def (n : ℕ) : shakovVal2 n = (multiplicity 2 n : ℤ) := by
  rfl

@[simp, grind =]
theorem shakovVal2_zero : shakovVal2 0 = 0 := by
  simp [shakovVal2_def]

/-- Initial condition $v_2(1) = 0$. -/
@[simp, grind =]
theorem shakovVal2_one : shakovVal2 1 = 0 := by
  simp [shakovVal2_def]

/-- Odd recursion $v_2(2k + 1) = 0$ for all $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem shakovVal2_two_mul_add_one (k : ℕ) : shakovVal2 (2 * k + 1) = 0 := by
  rw [shakovVal2_def, multiplicity_eq_zero_of_not_dvd (by omega)]
  rfl

/-- Even recursion $v_2(2k) = v_2(k) + 1$ for all positive integers $k \ge 1$. -/
theorem shakovVal2_two_mul {k : ℕ} (hk : 1 ≤ k) : shakovVal2 (2 * k) = shakovVal2 k + 1 := by
  have hfin : FiniteMultiplicity 2 (2 * k) := Nat.finiteMultiplicity_iff.mpr ⟨by omega, by omega⟩
  have hfin2 : FiniteMultiplicity 2 2 := Nat.finiteMultiplicity_iff.mpr ⟨by omega, by omega⟩
  rw [shakovVal2_def, shakovVal2_def, multiplicity_mul Nat.prime_two.prime hfin,
    multiplicity_self hfin2]
  omega

/-- Nonemptiness of the set of exponents $\{k \in \mathbb{N} \mid 2^k \mid n\}$ for every
$n \in \mathbb{N}$ ($0$ belongs to the set). -/
theorem nonempty_pow_two_dvd (n : ℕ) : {k : ℕ | 2 ^ k ∣ n}.Nonempty :=
  ⟨0, by simp⟩

/-- Upper boundedness of $\{k \in \mathbb{N} \mid 2^k \mid n\}$ for every positive integer
$n \ge 1$. -/
theorem bddAbove_pow_two_dvd {n : ℕ} (hn : 1 ≤ n) : BddAbove {k : ℕ | 2 ^ k ∣ n} := by
  refine ⟨n, fun k hk ↦ ?_⟩
  have hpow : 2 ^ k ≤ n := Nat.le_of_dvd hn hk
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  omega

/-- For every positive integer $n \ge 1$, `multiplicity 2 n` is the greatest element of
$\{k \in \mathbb{N} \mid 2^k \mid n\}$. -/
theorem isGreatest_pow_two_dvd {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | 2 ^ k ∣ n} (multiplicity 2 n) := by
  refine ⟨pow_multiplicity_dvd 2 n, fun k hk ↦ ?_⟩
  have hfin : FiniteMultiplicity 2 n := Nat.finiteMultiplicity_iff.mpr ⟨by omega, by omega⟩
  exact hfin.pow_dvd_iff_le_multiplicity.mp hk

/-- Supremum characterization of the $2$-adic valuation: for every positive integer $n \ge 1$,
$v_2(n) = \sup \{k \in \mathbb{N} \mid 2^k \mid n\}$. -/
theorem shakovVal2_eq_sSup {n : ℕ} (hn : 1 ≤ n) :
    shakovVal2 n = ((sSup {k : ℕ | 2 ^ k ∣ n} : ℕ) : ℤ) := by
  rw [shakovVal2_def, (isGreatest_pow_two_dvd hn).csSup_eq]

/-- The $2$-adic valuation sequence `shakovVal2` is $(\mathbb{Z}, 2)$-regular. -/
theorem isKRegular_two_shakovVal2 : IsKRegular ℤ 2 shakovVal2 :=
  isKRegular_two_multiplicity

/-- The $1$-indexed $2$-adic valuation $k \mapsto v_2(k + 1)$ is $(\mathbb{Z}, 2)$-regular. -/
theorem isKRegular_two_shakovVal2_succ : IsKRegular ℤ 2 (fun k ↦ shakovVal2 (k + 1)) :=
  isKRegular_two_multiplicity_succ

/-- Helper 0-indexed Cantor sequence $u(m)$ enumerating nonnegative integers whose ternary
expansions contain no digit $1$: $u(0) = 0$, $u(2m) = 3 u(m)$, $u(2m + 1) = 3 u(m) + 2$. -/
def cantorZeroIndexed : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      3 * cantorZeroIndexed ((n + 1) / 2)
    else
      3 * cantorZeroIndexed ((n + 1) / 2) + 2
termination_by n => n

@[simp, grind =]
theorem cantorZeroIndexed_zero : cantorZeroIndexed 0 = 0 := by
  simp [cantorZeroIndexed]

@[simp, grind =]
theorem cantorZeroIndexed_two_mul (m : ℕ) :
    cantorZeroIndexed (2 * m) = 3 * cantorZeroIndexed m := by
  cases m with
  | zero => simp
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, cantorZeroIndexed]
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    simp [hmod, hdiv]

@[simp, grind =]
theorem cantorZeroIndexed_two_mul_add_one (m : ℕ) :
    cantorZeroIndexed (2 * m + 1) = 3 * cantorZeroIndexed m + 2 := by
  rw [cantorZeroIndexed]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [hmod, hdiv]

/-- The $1$-indexed Cantor sequence $c : \mathbb{N} \to \mathbb{N}$ (OEIS A005823), satisfying
$c(0) = 0$, $c(1) = 0$, $c(2k) = 3 c(k) + 2$ ($k \ge 1$), and $c(2k + 1) = 3 c(k + 1)$
($k \ge 1$). -/
def cantorNoOnes (n : ℕ) : ℕ :=
  cantorZeroIndexed (n - 1)

/-- Definitional unfolding of `Papers.arxiv_2510_22805.cantorNoOnes`. -/
theorem cantorNoOnes_def (n : ℕ) : cantorNoOnes n = cantorZeroIndexed (n - 1) := by
  rfl

@[simp, grind =]
theorem cantorNoOnes_zero : cantorNoOnes 0 = 0 := by
  simp [cantorNoOnes_def]

/-- Initial condition $c(1) = 0$. -/
@[simp, grind =]
theorem cantorNoOnes_one : cantorNoOnes 1 = 0 := by
  simp [cantorNoOnes_def]

/-- Even recursion $c(2k) = 3 c(k) + 2$ for all $k \ge 1$. -/
theorem cantorNoOnes_two_mul {k : ℕ} (hk : 1 ≤ k) :
    cantorNoOnes (2 * k) = 3 * cantorNoOnes k + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hidx : 2 * (1 + m) - 1 = 2 * m + 1 := by omega
  have hidx' : 1 + m - 1 = m := by omega
  rw [cantorNoOnes_def, cantorNoOnes_def, hidx, hidx', cantorZeroIndexed_two_mul_add_one]

/-- Odd recursion $c(2k + 1) = 3 c(k + 1)$ for all $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem cantorNoOnes_two_mul_add_one (k : ℕ) :
    cantorNoOnes (2 * k + 1) = 3 * cantorNoOnes (k + 1) := by
  have hidx : 2 * k + 1 - 1 = 2 * k := by omega
  rw [cantorNoOnes_def, cantorNoOnes_def, hidx, Nat.add_sub_cancel, cantorZeroIndexed_two_mul]

private lemma cantorZeroIndexed_eq_zero_iff {m : ℕ} :
    cantorZeroIndexed m = 0 ↔ m = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rw [cantorZeroIndexed_two_mul]
      rcases eq_or_ne q 0 with rfl | hq
      · simp
      · simp [ih q (by omega), hq]
    · rw [cantorZeroIndexed_two_mul_add_one]
      omega

/-- Strict monotonicity of `cantorZeroIndexed` on $\mathbb{N}$. -/
private lemma strictMono_cantorZeroIndexed : StrictMono cantorZeroIndexed := by
  have hlt_succ : ∀ m, cantorZeroIndexed m < cantorZeroIndexed (m + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · rw [cantorZeroIndexed_two_mul, cantorZeroIndexed_two_mul_add_one]
        omega
      · have hsucc : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
        rw [cantorZeroIndexed_two_mul_add_one, hsucc, cantorZeroIndexed_two_mul]
        have hq := ih q (by omega)
        omega
  exact strictMono_nat_of_lt_succ hlt_succ

/-- Strict monotonicity of the Cantor sequence `cantorNoOnes` on
$\{n \in \mathbb{N} \mid n \ge 1\}$. -/
theorem strictMonoOn_cantorNoOnes : StrictMonoOn cantorNoOnes (Set.Ici 1) := by
  intro a ha b hb hab
  rw [cantorNoOnes_def, cantorNoOnes_def]
  exact strictMono_cantorZeroIndexed (by simp only [Set.mem_Ici] at ha hb; omega)

/-- Every term of `cantorNoOnes` has no $1$ in its ternary expansion `Nat.digits 3`. -/
theorem one_notMem_digits_three_cantorNoOnes (n : ℕ) :
    1 ∉ Nat.digits 3 (cantorNoOnes n) := by
  rw [cantorNoOnes_def]
  generalize n - 1 = m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rcases eq_or_ne q 0 with rfl | hq
      · simp
      · have hpos : cantorZeroIndexed q ≠ 0 :=
          mt cantorZeroIndexed_eq_zero_iff.mp hq
        rw [cantorZeroIndexed_two_mul,
          Nat.digits_def' (by omega : 1 < 3) (by positivity : 0 < 3 * cantorZeroIndexed q)]
        have hmod : 3 * cantorZeroIndexed q % 3 = 0 := by omega
        have hdiv : 3 * cantorZeroIndexed q / 3 = cantorZeroIndexed q := by omega
        rw [hmod, hdiv]
        simp [ih q (by omega)]
    · rw [cantorZeroIndexed_two_mul_add_one,
        Nat.digits_def' (by omega : 1 < 3) (by omega : 0 < 3 * cantorZeroIndexed q + 2)]
      have hmod : (3 * cantorZeroIndexed q + 2) % 3 = 2 := by omega
      have hdiv : (3 * cantorZeroIndexed q + 2) / 3 = cantorZeroIndexed q := by omega
      rw [hmod, hdiv]
      simp [ih q (by omega)]

/-- Exact characterization of the Cantor sequence: a nonnegative integer $y$ belongs to
$\{c(n) \mid n \ge 1\}$ if and only if its ternary expansion `Nat.digits 3 y` contains no $1$s. -/
theorem image_Ici_one_cantorNoOnes :
    (cantorNoOnes '' Set.Ici 1) = {y : ℕ | 1 ∉ Nat.digits 3 y} := by
  ext y
  simp only [Set.mem_image, Set.mem_Ici, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, -, rfl⟩
    exact one_notMem_digits_three_cantorNoOnes n
  · induction y using Nat.strong_induction_on with
    | ind y ih =>
      intro hy
      rcases eq_or_ne y 0 with rfl | hy0
      · exact ⟨1, le_rfl, cantorNoOnes_one⟩
      · rw [Nat.digits_def' (by omega : 1 < 3) (Nat.pos_of_ne_zero hy0)] at hy
        simp only [List.mem_cons, not_or] at hy
        obtain ⟨hne1, htail⟩ := hy
        obtain ⟨n, hn1, hny⟩ := ih (y / 3)
          (Nat.div_lt_self (Nat.pos_of_ne_zero hy0) (by omega)) htail
        have hmod : y % 3 = 0 ∨ y % 3 = 2 := by omega
        rcases hmod with hm0 | hm2
        · refine ⟨2 * n - 1, by omega, ?_⟩
          have hidx : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
          have hn' : n - 1 + 1 = n := by omega
          rw [hidx, cantorNoOnes_two_mul_add_one, hn', hny]
          omega
        · refine ⟨2 * n, by omega, ?_⟩
          rw [cantorNoOnes_two_mul hn1, hny]
          omega

/-- The Cantor sequence $n \mapsto (c(n) : \mathbb{Z})$ is $(\mathbb{Z}, 2)$-regular. -/
theorem isKRegular_two_cantorNoOnes :
    IsKRegular ℤ 2 (fun n : ℕ ↦ (cantorNoOnes n : ℤ)) := by
  have hc0 : IsKRegular ℤ 2 (fun m : ℕ ↦ (cantorZeroIndexed m : ℤ)) := by
    let u : ℕ → ℤ := fun m ↦ (cantorZeroIndexed m : ℤ)
    refine isKRegular_of_dyadic_recurrence (E := 2) (N := 0) (by omega) fun r hr ↦ ?_
    have hu0 : u ∈ Submodule.span ℤ (boundedKernel 2 1 u) :=
      Submodule.subset_span (self_mem_boundedKernel 2 1 u)
    have hu1 : (fun m ↦ u (2 * m + 1)) ∈ Submodule.span ℤ (boundedKernel 2 1 u) :=
      Submodule.subset_span (mem_boundedKernel.mpr ⟨1, le_rfl, 1, by omega, by simp [u]⟩)
    have hu2m : ∀ m, u (2 * m) = 3 * u m := fun m ↦ by simp [u]
    have hu2m1 : ∀ m, u (2 * m + 1) = 3 * u m + 2 := fun m ↦ by simp [u]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl
    · refine ⟨9 • u, Submodule.smul_mem _ _ hu0, fun n _ ↦ ?_⟩
      change u (4 * n) = 9 * u n
      have h4 : 4 * n = 2 * (2 * n) := by ring
      rw [h4, hu2m (2 * n), hu2m n]
      ring
    · refine ⟨(fun m ↦ u (2 * m + 1)) + 6 • u,
        Submodule.add_mem _ hu1 (Submodule.smul_mem _ _ hu0), fun n _ ↦ ?_⟩
      change u (4 * n + 1) = u (2 * n + 1) + 6 * u n
      have h4 : 4 * n + 1 = 2 * (2 * n) + 1 := by ring
      rw [h4, hu2m1 (2 * n), hu2m n, hu2m1 n]
      ring
    · refine ⟨3 • (fun m ↦ u (2 * m + 1)), Submodule.smul_mem _ _ hu1, fun n _ ↦ ?_⟩
      change u (4 * n + 2) = 3 * u (2 * n + 1)
      have h4 : 4 * n + 2 = 2 * (2 * n + 1) := by ring
      rw [h4, hu2m (2 * n + 1)]
    · refine ⟨4 • (fun m ↦ u (2 * m + 1)) - 3 • u,
        Submodule.sub_mem _ (Submodule.smul_mem _ _ hu1) (Submodule.smul_mem _ _ hu0),
        fun n _ ↦ ?_⟩
      change u (4 * n + 3) = 4 * u (2 * n + 1) - 3 * u n
      have h4 : 4 * n + 3 = 2 * (2 * n + 1) + 1 := by ring
      rw [h4, hu2m1 (2 * n + 1), hu2m1 n]
      ring
  have hshift := hc0.shiftRightPad 1 0
  refine (isKRegular_congr_of_eventually_eq 1 fun n hn ↦ ?_).mp hshift
  simp [shiftRightPad_of_le hn, cantorNoOnes_def]

/-- The $1$-indexed Cantor sequence $k \mapsto (c(k + 1) : \mathbb{Z})$ is
$(\mathbb{Z}, 2)$-regular. -/
theorem isKRegular_two_cantorNoOnes_succ :
    IsKRegular ℤ 2 (fun k : ℕ ↦ (cantorNoOnes (k + 1) : ℤ)) :=
  isKRegular_two_cantorNoOnes.comp_add_one

end Examples

/-! ### The Integer Pair Tree (`Lemma 5` and `Lemma 6`) -/

section IntegerPairTree

/-- Left-child map $L(d, m) := (d, m + d)$ on $\mathbb{N} \times \mathbb{N}$. -/
def shakovLeft (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, p.2 + p.1)

/-- Right-child map $R(d, m) := \bigl(((m + d)^2 + 1) / d,\; m + (m^2 + 1) / d\bigr)$ on
$\mathbb{N} \times \mathbb{N}$ (exact integer division whenever $d \ge 1$ and $d \mid m^2 + 1$). -/
def shakovRight (p : ℕ × ℕ) : ℕ × ℕ :=
  (((p.2 + p.1) ^ 2 + 1) / p.1, p.2 + (p.2 ^ 2 + 1) / p.1)

/-- Central reflection map $\iota(d, m) := ((m^2 + 1) / d, m)$ on $\mathbb{N} \times \mathbb{N}$. -/
def shakovReflect (p : ℕ × ℕ) : ℕ × ℕ :=
  ((p.2 ^ 2 + 1) / p.1, p.2)

@[simp, grind =]
theorem shakovLeft_apply (d m : ℕ) : shakovLeft (d, m) = (d, m + d) := by
  rfl

@[simp, grind =]
theorem shakovRight_apply (d m : ℕ) :
    shakovRight (d, m) = (((m + d) ^ 2 + 1) / d, m + (m ^ 2 + 1) / d) := by
  rfl

@[simp, grind =]
theorem shakovReflect_apply (d m : ℕ) : shakovReflect (d, m) = ((m ^ 2 + 1) / d, m) := by
  rfl

/-- Divisor preservation under addition: if $d \mid m^2 + 1$, then $d \mid (m + d)^2 + 1$. -/
theorem dvd_add_sq_add_one {d m : ℕ} (hd : d ∣ m ^ 2 + 1) : d ∣ (m + d) ^ 2 + 1 := by
  obtain ⟨q, hq⟩ := hd
  refine ⟨q + 2 * m + d, ?_⟩
  calc
    (m + d) ^ 2 + 1 = (m ^ 2 + 1) + d * (2 * m + d) := by ring
    _ = d * q + d * (2 * m + d) := by rw [hq]
    _ = d * (q + 2 * m + d) := by ring

/-- Exact quotient formula for $((m + d)^2 + 1) / d$ when $d \ge 1$ and $d \mid m^2 + 1$. -/
theorem add_sq_add_one_div {d m : ℕ} (hd0 : 1 ≤ d) (hd : d ∣ m ^ 2 + 1) :
    ((m + d) ^ 2 + 1) / d = (m ^ 2 + 1) / d + 2 * m + d := by
  obtain ⟨q, hq⟩ := hd
  have h1 : (m ^ 2 + 1) / d = q := by
    rw [hq, Nat.mul_div_right q hd0]
  have h2 : (m + d) ^ 2 + 1 = d * (q + 2 * m + d) := by
    calc
      (m + d) ^ 2 + 1 = (m ^ 2 + 1) + d * (2 * m + d) := by ring
      _ = d * q + d * (2 * m + d) := by rw [hq]
      _ = d * (q + 2 * m + d) := by ring
  rw [h2, Nat.mul_div_right _ hd0, h1]

/-- The reflection map $\iota$ preserves $d \ge 1$ and $d \mid m^2 + 1$ on divisor pairs $(d, m)$
with $d \mid m^2 + 1$. -/
theorem shakovReflect_div_pair {d m : ℕ} (hd : d ∣ m ^ 2 + 1) :
    1 ≤ (shakovReflect (d, m)).1 ∧ (shakovReflect (d, m)).1 ∣ (shakovReflect (d, m)).2 ^ 2 + 1 := by
  simp only [shakovReflect_apply]
  have hmul : d * ((m ^ 2 + 1) / d) = m ^ 2 + 1 := Nat.mul_div_cancel' hd
  have hpos : 0 < (m ^ 2 + 1) / d := by
    by_contra h0
    have hz : (m ^ 2 + 1) / d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hmul
    omega
  exact ⟨hpos, ⟨d, by rw [mul_comm, hmul]⟩⟩

/-- On valid divisor pairs $(d, m)$ ($d \mid m^2 + 1$), $\iota(\iota(d, m)) = (d, m)$. -/
theorem shakovReflect_involutive {d m : ℕ} (hd : d ∣ m ^ 2 + 1) :
    shakovReflect (shakovReflect (d, m)) = (d, m) := by
  simp only [shakovReflect_apply, Prod.mk.injEq, and_true]
  have hmul : d * ((m ^ 2 + 1) / d) = m ^ 2 + 1 := Nat.mul_div_cancel' hd
  have hqpos : 0 < (m ^ 2 + 1) / d := by
    by_contra h0
    have hz : (m ^ 2 + 1) / d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hmul
    omega
  calc
    (m ^ 2 + 1) / ((m ^ 2 + 1) / d)
      = (d * ((m ^ 2 + 1) / d)) / ((m ^ 2 + 1) / d) := by rw [hmul]
    _ = d := Nat.mul_div_left d hqpos

/-- Conjugation identity $R(d, m) = (\iota \circ L \circ \iota)(d, m)$ for all pairs $(d, m)$ with
$d \ge 1$ and $d \mid m^2 + 1$. -/
theorem shakovRight_eq_reflect_left_reflect {d m : ℕ} (hd1 : 1 ≤ d) (hd : d ∣ m ^ 2 + 1) :
    shakovRight (d, m) = shakovReflect (shakovLeft (shakovReflect (d, m))) := by
  obtain ⟨q, hq⟩ := hd
  have hdiv_q : (m ^ 2 + 1) / d = q := by
    rw [hq, Nat.mul_div_right q hd1]
  have hq_pos : 0 < q := by
    by_contra h0
    have hz : q = 0 := by omega
    rw [hz, mul_zero] at hq
    omega
  simp only [shakovRight_apply, shakovReflect_apply, shakovLeft_apply, hdiv_q, Prod.mk.injEq,
    and_true]
  have hnum1 : (m + d) ^ 2 + 1 = d * (q + 2 * m + d) := by
    calc
      (m + d) ^ 2 + 1 = (m ^ 2 + 1) + d * (2 * m + d) := by ring
      _ = d * q + d * (2 * m + d) := by rw [hq]
      _ = d * (q + 2 * m + d) := by ring
  have hnum2 : (m + q) ^ 2 + 1 = q * (d + 2 * m + q) := by
    calc
      (m + q) ^ 2 + 1 = (m ^ 2 + 1) + q * (2 * m + q) := by ring
      _ = d * q + q * (2 * m + q) := by rw [hq]
      _ = q * (d + 2 * m + q) := by ring
  rw [hnum1, hnum2, Nat.mul_div_right _ hd1, Nat.mul_div_right _ hq_pos]
  omega

/-- Single-step action of a binary direction (`false` = left child $L$, `true` = right child $R$)
on $\mathbb{N} \times \mathbb{N}$. -/
def shakovStep (b : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if b then shakovRight p else shakovLeft p

@[simp, grind =]
theorem shakovStep_false (p : ℕ × ℕ) : shakovStep false p = shakovLeft p := by
  rfl

@[simp, grind =]
theorem shakovStep_true (p : ℕ × ℕ) : shakovStep true p = shakovRight p := by
  rfl

/-- Walk from a starting pair `p` along a word `w : List Bool` of left (`false`) and right (`true`)
child steps. -/
def shakovWalkFrom (p : ℕ × ℕ) : List Bool → ℕ × ℕ
  | [] => p
  | b :: w => shakovWalkFrom (shakovStep b p) w

@[simp, grind =]
theorem shakovWalkFrom_nil (p : ℕ × ℕ) : shakovWalkFrom p [] = p := by
  rfl

@[simp, grind =]
theorem shakovWalkFrom_cons (p : ℕ × ℕ) (b : Bool) (w : List Bool) :
    shakovWalkFrom p (b :: w) = shakovWalkFrom (shakovStep b p) w := by
  rfl

@[simp, grind =]
theorem shakovWalkFrom_append (p : ℕ × ℕ) (u v : List Bool) :
    shakovWalkFrom p (u ++ v) = shakovWalkFrom (shakovWalkFrom p u) v := by
  induction u generalizing p with
  | nil => simp
  | cons b u ih => exact ih (shakovStep b p)

/-- The pair reached from the root $(1, 0)$ along the path `w : List Bool` in the integer pair
tree. -/
def shakovTreeWalk (w : List Bool) : ℕ × ℕ :=
  shakovWalkFrom (1, 0) w

/-- Definitional unfolding of `Papers.arxiv_2510_22805.shakovTreeWalk`. -/
theorem shakovTreeWalk_def (w : List Bool) : shakovTreeWalk w = shakovWalkFrom (1, 0) w := by
  rfl

@[simp, grind =]
theorem shakovTreeWalk_nil : shakovTreeWalk [] = (1, 0) := by
  simp [shakovTreeWalk_def]

@[simp, grind =]
theorem shakovTreeWalk_append_false (w : List Bool) :
    shakovTreeWalk (w ++ [false]) = shakovLeft (shakovTreeWalk w) := by
  simp [shakovTreeWalk_def]

@[simp, grind =]
theorem shakovTreeWalk_append_true (w : List Bool) :
    shakovTreeWalk (w ++ [true]) = shakovRight (shakovTreeWalk w) := by
  simp [shakovTreeWalk_def]

/-- Breadth-first path word in `List Bool` corresponding to a positive binary tree index $n \ge 1$:
`posToTreePath 1 = []`, `posToTreePath (2 * k) = posToTreePath k ++ [false]`, and
`posToTreePath (2 * k + 1) = posToTreePath k ++ [true]` for $k \ge 1$. -/
def posToTreePath : ℕ → List Bool
  | 0 => []
  | 1 => []
  | n + 2 => posToTreePath ((n + 2) / 2) ++ [decide ((n + 2) % 2 = 1)]
termination_by n => n

@[simp, grind =]
theorem posToTreePath_zero : posToTreePath 0 = [] := by
  simp [posToTreePath]

@[simp, grind =]
theorem posToTreePath_one : posToTreePath 1 = [] := by
  simp [posToTreePath]

/-- For every positive index `k ≥ 1`, the breadth-first path to the left child `2 * k` appends
`false` to `posToTreePath k`. -/
theorem posToTreePath_two_mul {k : ℕ} (hk : 1 ≤ k) :
    posToTreePath (2 * k) = posToTreePath k ++ [false] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : 2 * (1 + m) = (2 * m) + 2 := by omega
  rw [h, posToTreePath]
  have hdiv : (2 * m + 2) / 2 = 1 + m := by omega
  have hmod : (2 * m + 2) % 2 = 0 := by omega
  simp [hdiv, hmod]

/-- For every positive index `k ≥ 1`, the breadth-first path to the right child `2 * k + 1`
appends `true` to `posToTreePath k`. -/
theorem posToTreePath_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    posToTreePath (2 * k + 1) = posToTreePath k ++ [true] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : 2 * (1 + m) + 1 = (2 * m + 1) + 2 := by omega
  rw [h, posToTreePath]
  have hdiv : (2 * m + 1 + 2) / 2 = 1 + m := by omega
  have hmod : (2 * m + 1 + 2) % 2 = 1 := by omega
  simp [hdiv, hmod]

/-- Inverse map converting a binary tree path `w : List Bool` to its breadth-first index $n \ge 1$:
`[] ↦ 1`, `w ++ [false] ↦ 2 * treePathToPos w`, `w ++ [true] ↦ 2 * treePathToPos w + 1`. -/
def treePathToPos : List Bool → ℕ :=
  List.foldl (fun acc b ↦ if b then 2 * acc + 1 else 2 * acc) 1

@[simp, grind =]
theorem treePathToPos_nil : treePathToPos [] = 1 := by
  rfl

@[simp, grind =]
theorem treePathToPos_append_false (w : List Bool) :
    treePathToPos (w ++ [false]) = 2 * treePathToPos w := by
  simp [treePathToPos]

@[simp, grind =]
theorem treePathToPos_append_true (w : List Bool) :
    treePathToPos (w ++ [true]) = 2 * treePathToPos w + 1 := by
  simp [treePathToPos]

/-- Every path word `w` maps to a positive breadth-first index `1 ≤ treePathToPos w`. -/
theorem one_le_treePathToPos (w : List Bool) : 1 ≤ treePathToPos w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    cases b
    · rw [treePathToPos_append_false]; omega
    · rw [treePathToPos_append_true]; omega

/-- Bounds on `treePathToPos w` in terms of the row depth `w.length`:
$2^{|w|} \le \mathrm{treePathToPos}(w) < 2^{|w| + 1}$. -/
theorem treePathToPos_bounds (w : List Bool) :
    2 ^ w.length ≤ treePathToPos w ∧ treePathToPos w < 2 ^ (w.length + 1) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    cases b
    · simp only [List.length_append, List.length_singleton, treePathToPos_append_false]
      rw [pow_succ', pow_succ' 2 (w.length + 1)]
      omega
    · simp only [List.length_append, List.length_singleton, treePathToPos_append_true]
      rw [pow_succ', pow_succ' 2 (w.length + 1)]
      omega

/-- Left-inverse property: `posToTreePath (treePathToPos w) = w` for every path `w : List Bool`. -/
@[simp, grind =]
theorem posToTreePath_treePathToPos (w : List Bool) :
    posToTreePath (treePathToPos w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    have h1 := one_le_treePathToPos w
    cases b
    · rw [treePathToPos_append_false, posToTreePath_two_mul h1, ih]
    · rw [treePathToPos_append_true, posToTreePath_two_mul_add_one h1, ih]

/-- Right-inverse property: `treePathToPos (posToTreePath n) = n` for every $n \ge 1$. -/
@[simp, grind =]
theorem treePathToPos_posToTreePath {n : ℕ} (hn : 1 ≤ n) :
    treePathToPos (posToTreePath n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_eq_of_le hn with hgt | rfl
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk1 : 1 ≤ k := by omega
        rw [posToTreePath_two_mul hk1, treePathToPos_append_false, ih k (by omega) hk1]
      · have hk1 : 1 ≤ k := by omega
        rw [posToTreePath_two_mul_add_one hk1, treePathToPos_append_true, ih k (by omega) hk1]
    · simp

/-- Length of `posToTreePath n` on row $r$ ($2^r \le n < 2^{r+1}$). -/
theorem length_posToTreePath_of_bounds {n r : ℕ} (hlo : 2 ^ r ≤ n) (hhi : n < 2 ^ (r + 1)) :
    (posToTreePath n).length = r := by
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hlo
  have hb := treePathToPos_bounds (posToTreePath n)
  rw [treePathToPos_posToTreePath hn1] at hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (posToTreePath n).length + 1 ≤ r := by omega
    have hpow : 2 ^ ((posToTreePath n).length + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hle
    omega
  · have hle : r + 1 ≤ (posToTreePath n).length := by omega
    have hpow : 2 ^ (r + 1) ≤ 2 ^ (posToTreePath n).length := Nat.pow_le_pow_right (by omega) hle
    omega

/-- The $n$-th node $(d_n, m_n)$ of the integer pair tree in breadth-first order ($n \ge 1$),
with `shakovTreeNode 0 = (1, 0)` by convention. -/
def shakovTreeNode (n : ℕ) : ℕ × ℕ :=
  shakovTreeWalk (posToTreePath n)

/-- Definitional unfolding of `Papers.arxiv_2510_22805.shakovTreeNode`. -/
theorem shakovTreeNode_def (n : ℕ) : shakovTreeNode n = shakovTreeWalk (posToTreePath n) := by
  rfl

@[simp, grind =]
theorem shakovTreeNode_one : shakovTreeNode 1 = (1, 0) := by
  simp [shakovTreeNode_def]

/-- Left-child breadth-first relation `shakovTreeNode (2 * k) = shakovLeft (shakovTreeNode k)`
for $k \ge 1$. -/
theorem shakovTreeNode_two_mul {k : ℕ} (hk : 1 ≤ k) :
    shakovTreeNode (2 * k) = shakovLeft (shakovTreeNode k) := by
  rw [shakovTreeNode_def, posToTreePath_two_mul hk, shakovTreeWalk_append_false,
    ← shakovTreeNode_def]

/-- Right-child breadth-first relation
`shakovTreeNode (2 * k + 1) = shakovRight (shakovTreeNode k)` for $k \ge 1$. -/
theorem shakovTreeNode_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    shakovTreeNode (2 * k + 1) = shakovRight (shakovTreeNode k) := by
  rw [shakovTreeNode_def, posToTreePath_two_mul_add_one hk, shakovTreeWalk_append_true,
    ← shakovTreeNode_def]

/-- Preservation of $d \ge 1$ and $d \mid m^2 + 1$ under `shakovLeft`. -/
theorem shakovLeft_div_pair {d m : ℕ} (hd1 : 1 ≤ d) (hd : d ∣ m ^ 2 + 1) :
    1 ≤ (shakovLeft (d, m)).1 ∧ (shakovLeft (d, m)).1 ∣ (shakovLeft (d, m)).2 ^ 2 + 1 :=
  ⟨hd1, dvd_add_sq_add_one hd⟩

/-- Preservation of $d \ge 1$ and $d \mid m^2 + 1$ under `shakovRight` via
$R = \iota \circ L \circ \iota$. -/
theorem shakovRight_div_pair {d m : ℕ} (hd1 : 1 ≤ d) (hd : d ∣ m ^ 2 + 1) :
    1 ≤ (shakovRight (d, m)).1 ∧ (shakovRight (d, m)).1 ∣ (shakovRight (d, m)).2 ^ 2 + 1 := by
  rw [shakovRight_eq_reflect_left_reflect hd1 hd]
  obtain ⟨hr1, hrd⟩ := shakovReflect_div_pair hd
  obtain ⟨_, hld⟩ := shakovLeft_div_pair hr1 hrd
  exact shakovReflect_div_pair hld

/-- Every pair $(d, m) = \mathrm{shakovTreeWalk}(w)$ on the integer pair tree satisfies $d \ge 1$
and $d \mid m^2 + 1$ (with $m \ge 0$ in $\mathbb{N}$). -/
theorem shakovTreeWalk_div_pair (w : List Bool) :
    1 ≤ (shakovTreeWalk w).1 ∧ (shakovTreeWalk w).1 ∣ (shakovTreeWalk w).2 ^ 2 + 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    obtain ⟨hd1, hd⟩ := ih
    cases b
    · rw [shakovTreeWalk_append_false]
      exact shakovLeft_div_pair hd1 hd
    · rw [shakovTreeWalk_append_true]
      exact shakovRight_div_pair hd1 hd

/-- Central reflection symmetry along binary tree paths: flipping every step `false ↔ true` in `w`
applies the reflection involution $\iota$ to the reached pair. -/
theorem shakovTreeWalk_map_not (w : List Bool) :
    shakovTreeWalk (w.map (!·)) = shakovReflect (shakovTreeWalk w) := by
  induction w using List.reverseRecOn with
  | nil => simp [shakovReflect_apply]
  | append_singleton w b ih =>
    obtain ⟨hd1, hd⟩ := shakovTreeWalk_div_pair w
    rw [List.map_append, List.map_singleton]
    cases b
    · simp only [Bool.not_false, shakovTreeWalk_append_true, shakovTreeWalk_append_false, ih]
      rw [← Prod.eta (shakovTreeWalk w)]
      obtain ⟨hr1, hrd⟩ := shakovReflect_div_pair hd
      rw [← Prod.eta (shakovReflect (_, _))] at hr1 hrd
      rw [← Prod.eta (shakovReflect (_, _)), shakovRight_eq_reflect_left_reflect hr1 hrd,
        Prod.eta (shakovReflect (_, _)), shakovReflect_involutive hd]
    · simp only [Bool.not_true, shakovTreeWalk_append_false, shakovTreeWalk_append_true, ih]
      rw [← Prod.eta (shakovTreeWalk w)]
      obtain ⟨hr1, hrd⟩ := shakovReflect_div_pair hd
      obtain ⟨_, hld⟩ := shakovLeft_div_pair hr1 hrd
      rw [shakovRight_eq_reflect_left_reflect hd1 hd, ← Prod.eta (shakovLeft _),
        shakovReflect_involutive hld]

/-- Invariance of the second component under path reversal `w ↦ w.map (!·)`. -/
theorem snd_shakovTreeWalk_map_not (w : List Bool) :
    (shakovTreeWalk (w.map (!·))).2 = (shakovTreeWalk w).2 := by
  rw [shakovTreeWalk_map_not, ← Prod.eta (shakovTreeWalk w), shakovReflect_apply]

/-- Every breadth-first tree node `shakovTreeNode n` satisfies $d \ge 1$ and $d \mid m^2 + 1$. -/
theorem shakovTreeNode_div_pair (n : ℕ) :
    1 ≤ (shakovTreeNode n).1 ∧ (shakovTreeNode n).1 ∣ (shakovTreeNode n).2 ^ 2 + 1 :=
  shakovTreeWalk_div_pair (posToTreePath n)

/-- Both `shakovLeft` and `shakovRight` strictly increase the second component when $d \ge 1$ and
$d \mid m^2 + 1$. -/
theorem snd_lt_shakovStep {d m : ℕ} (hd1 : 1 ≤ d) (hd : d ∣ m ^ 2 + 1) (b : Bool) :
    m < (shakovStep b (d, m)).2 := by
  cases b
  · simp only [shakovStep_false, shakovLeft_apply]
    omega
  · simp only [shakovStep_true, shakovRight_apply]
    obtain ⟨q, hq⟩ := hd
    have hdiv : (m ^ 2 + 1) / d = q := by rw [hq, Nat.mul_div_right q hd1]
    have hq_pos : 0 < q := by
      by_contra h0
      have hz : q = 0 := by omega
      rw [hz, mul_zero] at hq
      omega
    omega

/-- Complementary-divisor bounds: for all positive integers $d, m \ge 1$ with $d \mid m^2 + 1$,
$\min(d, (m^2 + 1) / d) \le m < \max(d, (m^2 + 1) / d)$. -/
theorem min_le_and_lt_max_of_dvd_sq_add_one {d m : ℕ} (hd1 : 1 ≤ d) (hm1 : 1 ≤ m)
    (hd : d ∣ m ^ 2 + 1) :
    min d ((m ^ 2 + 1) / d) ≤ m ∧ m < max d ((m ^ 2 + 1) / d) := by
  obtain ⟨q, hq⟩ := hd
  have hdiv : (m ^ 2 + 1) / d = q := by rw [hq, Nat.mul_div_right q hd1]
  rw [hdiv]
  rcases le_or_gt d m with hdm | hmd
  · have hqm : m < q := by nlinarith [hm1]
    exact ⟨le_trans (min_le_left d q) hdm, lt_of_lt_of_le hqm (le_max_right d q)⟩
  · have hmq : q ≤ m := by nlinarith [hm1]
    exact ⟨le_trans (min_le_right d q) hmq, lt_of_lt_of_le hmd (le_max_left d q)⟩

/-- Left-child parent inversion: if $d \le m$ with $d \ge 1$ and $d \mid m^2 + 1$, then $(d, m - d)$
is a valid divisor pair with `shakovLeft (d, m - d) = (d, m)` and $m - d < m$. -/
private lemma inv_shakovLeft {d m : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m) (hd : d ∣ m ^ 2 + 1) :
    1 ≤ d ∧ d ∣ (m - d) ^ 2 + 1 ∧ shakovLeft (d, m - d) = (d, m) ∧ m - d < m := by
  obtain ⟨q, hq⟩ := hd
  have hdvd : d ∣ (m - d) ^ 2 + 1 := by
    have h1 : (m - d + d) ^ 2 = m ^ 2 := by rw [Nat.sub_add_cancel hdm]
    have h2 : d * q = (m - d) ^ 2 + 1 + d * (2 * (m - d) + d) := by
      calc
        d * q = m ^ 2 + 1 := hq.symm
        _ = (m - d + d) ^ 2 + 1 := by rw [h1]
        _ = (m - d) ^ 2 + 1 + d * (2 * (m - d) + d) := by ring
    have hle : 2 * (m - d) + d ≤ q := by nlinarith
    refine ⟨q - (2 * (m - d) + d), ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  exact ⟨hd1, hdvd, Prod.ext rfl (Nat.sub_add_cancel hdm), by omega⟩

/-- Right-child parent inversion: if $(m^2 + 1) / d \le m$ with $d \ge 1$ and $d \mid m^2 + 1$,
then there exists a valid divisor pair $(d', m')$ with `shakovRight (d', m') = (d, m)` and
$m' < m$. -/
private lemma inv_shakovRight {d m : ℕ} (hd1 : 1 ≤ d) (hqm : (m ^ 2 + 1) / d ≤ m)
    (hd : d ∣ m ^ 2 + 1) :
    ∃ d' m' : ℕ, 1 ≤ d' ∧ d' ∣ m' ^ 2 + 1 ∧ shakovRight (d', m') = (d, m) ∧ m' < m := by
  obtain ⟨q, hq⟩ := hd
  have hd_copy : d ∣ m ^ 2 + 1 := ⟨q, hq⟩
  have hdiv : (m ^ 2 + 1) / d = q := by rw [hq, Nat.mul_div_right q hd1]
  rw [hdiv] at hqm
  have hq1 : 1 ≤ q := by
    by_contra h0
    have hz : q = 0 := by omega
    rw [hz, mul_zero] at hq
    omega
  have hqdvd : q ∣ m ^ 2 + 1 := ⟨d, by rw [mul_comm, hq]⟩
  obtain ⟨_, hqdvd', hL, hlt⟩ := inv_shakovLeft hq1 hqm hqdvd
  let p'' := shakovReflect (q, m - q)
  obtain ⟨hd'1, hd'dvd⟩ := shakovReflect_div_pair hqdvd'
  refine ⟨p''.1, p''.2, hd'1, hd'dvd, ?_, ?_⟩
  · have heq : (p''.1, p''.2) = p'' := Prod.eta p''
    rw [heq, shakovRight_eq_reflect_left_reflect hd'1 hd'dvd]
    have hinv : shakovReflect p'' = (q, m - q) := shakovReflect_involutive hqdvd'
    rw [hinv, hL]
    have href : (q, m) = shakovReflect (d, m) := by simp [shakovReflect_apply, hdiv]
    rw [href, shakovReflect_involutive hd_copy]
  · simpa [p'', shakovReflect_apply] using hlt

private lemma shakovLeft_eq_imp {d₁ m₁ d m : ℕ}
    (h : shakovLeft (d₁, m₁) = (d, m)) :
    d ≤ m ∧ d₁ = d ∧ m₁ = m - d := by
  simp only [shakovLeft_apply, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨by omega, rfl, by omega⟩

private lemma shakovRight_eq_imp {d₂ m₂ d m : ℕ} (hd2 : 1 ≤ d₂) (hdvd2 : d₂ ∣ m₂ ^ 2 + 1)
    (h : shakovRight (d₂, m₂) = (d, m)) :
    (m ^ 2 + 1) / d ≤ m ∧
      shakovReflect (d₂, m₂) = ((m ^ 2 + 1) / d, m - (m ^ 2 + 1) / d) := by
  rw [shakovRight_eq_reflect_left_reflect hd2 hdvd2] at h
  have h1 := congrArg shakovReflect h
  obtain ⟨hr1, hrd⟩ := shakovReflect_div_pair hdvd2
  have hl_eta : shakovLeft (shakovReflect (d₂, m₂)) =
      ((shakovLeft (shakovReflect (d₂, m₂))).1, (shakovLeft (shakovReflect (d₂, m₂))).2) :=
    (Prod.eta _).symm
  obtain ⟨_, hld⟩ : 1 ≤ (shakovLeft (shakovReflect (d₂, m₂))).1 ∧
      (shakovLeft (shakovReflect (d₂, m₂))).1 ∣
        (shakovLeft (shakovReflect (d₂, m₂))).2 ^ 2 + 1 := by
    have hp := shakovLeft_div_pair hr1 hrd
    simpa [shakovReflect_apply] using hp
  rw [hl_eta, shakovReflect_involutive hld, ← hl_eta] at h1
  have hr_eta : shakovReflect (d₂, m₂) =
      ((shakovReflect (d₂, m₂)).1, (shakovReflect (d₂, m₂)).2) := (Prod.eta _).symm
  have h1' : shakovLeft ((shakovReflect (d₂, m₂)).1, (shakovReflect (d₂, m₂)).2) =
      ((m ^ 2 + 1) / d, m) := by
    rw [← hr_eta, h1, shakovReflect_apply]
  obtain ⟨hqm, heq1, heq2⟩ := shakovLeft_eq_imp h1'
  exact ⟨hqm, by rw [hr_eta, heq1, heq2]⟩

/-- Unique tree-path representation: for every integer pair $(d, m)$ with $d \ge 1$ and
$d \mid m^2 + 1$ (with $m \ge 0$ in $\mathbb{N}$), there exists a unique path `w : List Bool` from
$(1, 0)$ such that `shakovTreeWalk w = (d, m)`. -/
theorem existsUnique_shakovTreeWalk {d m : ℕ} (hd1 : 1 ≤ d) (hd : d ∣ m ^ 2 + 1) :
    ∃! w : List Bool, shakovTreeWalk w = (d, m) := by
  induction m using Nat.strong_induction_on generalizing d with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · have hd_eq : d = 1 := Nat.eq_one_of_dvd_one (by simpa using hd)
      subst hd_eq
      refine ⟨[], shakovTreeWalk_nil, fun w hw ↦ ?_⟩
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton u b _ =>
        obtain ⟨hdu1, hdu⟩ := shakovTreeWalk_div_pair u
        have hlt : (shakovTreeWalk u).2 < (shakovTreeWalk (u ++ [b])).2 := by
          have heq : shakovTreeWalk (u ++ [b]) = shakovStep b (shakovTreeWalk u) := by
            cases b <;> simp
          rw [heq]
          simpa only [Prod.eta] using snd_lt_shakovStep hdu1 hdu b
        rw [hw] at hlt
        simp at hlt
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨hmin, hmax⟩ := min_le_and_lt_max_of_dvd_sq_add_one hd1 hm1 hd
      have hcases : (d ≤ m ∧ m < (m ^ 2 + 1) / d) ∨ ((m ^ 2 + 1) / d ≤ m ∧ m < d) := by
        rcases le_total d ((m ^ 2 + 1) / d) with hle | hge
        · rw [min_eq_left hle] at hmin
          rw [max_eq_right hle] at hmax
          exact Or.inl ⟨hmin, hmax⟩
        · rw [min_eq_right hge] at hmin
          rw [max_eq_left hge] at hmax
          exact Or.inr ⟨hmin, hmax⟩
      rcases hcases with ⟨hdm, hmq⟩ | ⟨hqm, hmd⟩
      · obtain ⟨_, hdvd', hL, hlt⟩ := inv_shakovLeft hd1 hdm hd
        obtain ⟨u, hu, hu_uniq⟩ := ih (m - d) hlt hd1 hdvd'
        have hu_step : shakovTreeWalk (u ++ [false]) = (d, m) := by
          rw [shakovTreeWalk_append_false, hu, hL]
        refine ⟨u ++ [false], hu_step, fun w hw ↦ ?_⟩
        induction w using List.reverseRecOn with
        | nil =>
          rw [shakovTreeWalk_nil] at hw
          simp only [Prod.mk.injEq] at hw
          omega
        | append_singleton v b _ =>
          obtain ⟨hdv1, hdv⟩ := shakovTreeWalk_div_pair v
          cases b
          · rw [shakovTreeWalk_append_false, ← Prod.eta (shakovTreeWalk v)] at hw
            obtain ⟨_, hdv_eq, hmv_eq⟩ := shakovLeft_eq_imp hw
            have hv_pair : shakovTreeWalk v = (d, m - d) := Prod.ext hdv_eq hmv_eq
            rw [hu_uniq v hv_pair]
          · rw [shakovTreeWalk_append_true, ← Prod.eta (shakovTreeWalk v)] at hw
            obtain ⟨hqm', _⟩ := shakovRight_eq_imp hdv1 hdv hw
            omega
      · obtain ⟨d', m', hd'1, hd'dvd, hR, hlt⟩ := inv_shakovRight hd1 hqm hd
        obtain ⟨u, hu, hu_uniq⟩ := ih m' hlt hd'1 hd'dvd
        have hu_step : shakovTreeWalk (u ++ [true]) = (d, m) := by
          rw [shakovTreeWalk_append_true, hu, hR]
        refine ⟨u ++ [true], hu_step, fun w hw ↦ ?_⟩
        induction w using List.reverseRecOn with
        | nil =>
          rw [shakovTreeWalk_nil] at hw
          simp only [Prod.mk.injEq] at hw
          omega
        | append_singleton v b _ =>
          obtain ⟨hdv1, hdv⟩ := shakovTreeWalk_div_pair v
          cases b
          · rw [shakovTreeWalk_append_false, ← Prod.eta (shakovTreeWalk v)] at hw
            obtain ⟨hdm', _, _⟩ := shakovLeft_eq_imp hw
            omega
          · rw [shakovTreeWalk_append_true, ← Prod.eta (shakovTreeWalk v)] at hw
            obtain ⟨_, href_v⟩ := shakovRight_eq_imp hdv1 hdv hw
            obtain ⟨_, href_d'⟩ := shakovRight_eq_imp hd'1 hd'dvd hR
            have hv_eq : shakovTreeWalk v = (d', m') := by
              have h1 := congrArg shakovReflect (href_v.trans href_d'.symm)
              rw [shakovReflect_involutive hdv, shakovReflect_involutive hd'dvd] at h1
              exact (Prod.eta (shakovTreeWalk v)).symm.trans h1
            rw [hu_uniq v hv_eq]

/-- Unique breadth-first index representation: for every integer pair $(d, m)$ with $d \ge 1$ and
$d \mid m^2 + 1$, there exists a unique index $n \ge 1$ such that
`shakovTreeNode n = (d, m)`. -/
theorem existsUnique_shakovTreeNode {d m : ℕ} (hd1 : 1 ≤ d) (hd : d ∣ m ^ 2 + 1) :
    ∃! n : ℕ, 1 ≤ n ∧ shakovTreeNode n = (d, m) := by
  obtain ⟨w, hw, hw_uniq⟩ := existsUnique_shakovTreeWalk hd1 hd
  have hex : 1 ≤ treePathToPos w ∧ shakovTreeNode (treePathToPos w) = (d, m) := by
    refine ⟨one_le_treePathToPos w, ?_⟩
    rw [shakovTreeNode_def, posToTreePath_treePathToPos, hw]
  refine ⟨treePathToPos w, hex, ?_⟩
  rintro n ⟨hn1, hn⟩
  rw [shakovTreeNode_def] at hn
  have hw_eq : posToTreePath n = w := hw_uniq (posToTreePath n) hn
  rw [← hw_eq, treePathToPos_posToTreePath hn1]

/-- Verification of the first four rows (indices `1` through `15`) of Figure 1
(`\label{fig:main_tree}`, `main.tex`, lines 138–201). -/
theorem shakovTreeNode_first_four_rows :
    shakovTreeNode 1 = (1, 0) ∧
      (shakovTreeNode 2 = (1, 1) ∧ shakovTreeNode 3 = (2, 1)) ∧
      (shakovTreeNode 4 = (1, 2) ∧ shakovTreeNode 5 = (5, 3) ∧
        shakovTreeNode 6 = (2, 3) ∧ shakovTreeNode 7 = (5, 2)) ∧
      (shakovTreeNode 8 = (1, 3) ∧ shakovTreeNode 9 = (10, 7) ∧
        shakovTreeNode 10 = (5, 8) ∧ shakovTreeNode 11 = (13, 5) ∧
        shakovTreeNode 12 = (2, 5) ∧ shakovTreeNode 13 = (13, 8) ∧
        shakovTreeNode 14 = (5, 7) ∧ shakovTreeNode 15 = (10, 3)) := by
  have h1 : shakovTreeNode 1 = (1, 0) := shakovTreeNode_one
  have hL : ∀ k, 1 ≤ k → shakovTreeNode (2 * k) = shakovLeft (shakovTreeNode k) :=
    fun _ hk ↦ shakovTreeNode_two_mul hk
  have hR : ∀ k, 1 ≤ k → shakovTreeNode (2 * k + 1) = shakovRight (shakovTreeNode k) :=
    fun _ hk ↦ shakovTreeNode_two_mul_add_one hk
  have h2 : shakovTreeNode 2 = (1, 1) := by simpa [h1] using hL 1 (by norm_num)
  have h3 : shakovTreeNode 3 = (2, 1) := by simpa [h1] using hR 1 (by norm_num)
  have h4 : shakovTreeNode 4 = (1, 2) := by simpa [h2] using hL 2 (by norm_num)
  have h5 : shakovTreeNode 5 = (5, 3) := by simpa [h2] using hR 2 (by norm_num)
  have h6 : shakovTreeNode 6 = (2, 3) := by simpa [h3] using hL 3 (by norm_num)
  have h7 : shakovTreeNode 7 = (5, 2) := by simpa [h3] using hR 3 (by norm_num)
  have h8 : shakovTreeNode 8 = (1, 3) := by simpa [h4] using hL 4 (by norm_num)
  have h9 : shakovTreeNode 9 = (10, 7) := by simpa [h4] using hR 4 (by norm_num)
  have h10 : shakovTreeNode 10 = (5, 8) := by simpa [h5] using hL 5 (by norm_num)
  have h11 : shakovTreeNode 11 = (13, 5) := by simpa [h5] using hR 5 (by norm_num)
  have h12 : shakovTreeNode 12 = (2, 5) := by simpa [h6] using hL 6 (by norm_num)
  have h13 : shakovTreeNode 13 = (13, 8) := by simpa [h6] using hR 6 (by norm_num)
  have h14 : shakovTreeNode 14 = (5, 7) := by simpa [h7] using hL 7 (by norm_num)
  have h15 : shakovTreeNode 15 = (10, 3) := by simpa [h7] using hR 7 (by norm_num)
  exact ⟨h1, ⟨h2, h3⟩, ⟨h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩⟩

end IntegerPairTree

end Papers.arxiv_2510_22805
