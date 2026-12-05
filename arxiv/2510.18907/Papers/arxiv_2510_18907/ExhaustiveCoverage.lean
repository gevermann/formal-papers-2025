module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atanu Manna, Suvra Kanti Chakraborty,
   "Extending Hridaya Kolam to Multiple Loops: A Study of Non-Coprime Dot--Arm Structures",
   arXiv:2510.18907 (v1), https://arxiv.org/abs/2510.18907v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18907.MultiLoopPartition
public import Papers.arxiv_2510_18907.PolarAlgorithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exhaustive Coverage Criterion and Multi-Loop Classification

Formalizes Section 3.1 (Proposition 2, Example 3, and the generated sequence table for
$2 < m, n \le 12$) and Section 4 (Exhaustive vs. Partial Coverage of Dot--Arm Structures) of
Manna and Chakraborty, *Extending Hridaya Kolam to Multiple Loops: A Study of Non-Coprime
Dot--Arm Structures* (`arXiv:2510.18907v1`).

## Main declarations

- `Papers.arxiv_2510_18907.kolamDotArmOrbit`: finite set $P^{(r)}$ of 1-indexed dot-arm
  positions in $\{0, \dots, n - 1\} \times \{1, \dots, m\}$ visited by residue class $r$.
- `Papers.arxiv_2510_18907.card_total_dotArm_visited`: exact count
  $N = d \cdot \mathrm{lcm}(m / d, n) = \frac{m n}{\gcd(m / d, n)}$ of distinct dot-arm
  positions visited across all $d = \gcd(m, n)$ loops.
- `Papers.arxiv_2510_18907.prop2_exhaustive_coverage_iff`: Proposition 2, proving that the
  $d$ modular sequences cover all $m \times n$ dot-arm positions if and only if
  $\gcd(m / \gcd(m, n), n) = 1$.
- `Papers.arxiv_2510_18907.example3_m6_n4_decomposition`: Example 3, decomposing the
  $6 \times 4$ dot-arm grid into two $3 \times 4$ loops (odd/red dots $\{1, 3, 5\}$ and
  even/blue dots $\{2, 4, 6\}$).
- `Papers.arxiv_2510_18907.table_sec3_1_generated_sequences`: verification of all 25 modular
  sequence entries in the table of Section 3.1.
- `Papers.arxiv_2510_18907.section4_1_exhaustive_pairs` and
  `Papers.arxiv_2510_18907.section4_2_partial_pairs`: exhaustive vs. partial coverage
  classification for all 24 visualized $(m, n)$ configurations in Section 4.

## Source correspondence

- `main.tex`, Section 3.1 table (lines 335–386),
  Proposition 2 (lines 400–428), Example 3 (lines 433–521), Section 4.1 (lines 524–620),
  Section 4.2 (lines 622–706).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_18907

/-- The finite set $P^{(r)} = \{(\mathrm{arm}_k^{(r)}, \mathrm{dot}_k^{(r)}) : 0 \le k < L\}
\subseteq \{0, \dots, n - 1\} \times \{1, \dots, m\}$ of 1-indexed dot-arm positions visited by
residue class $r$. -/
@[expose] def kolamDotArmOrbit (m n r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (kolamLoopLen m n)).image (kolamDotArm m n r)

/-- Unfolding lemma for `kolamDotArmOrbit`. -/
theorem kolamDotArmOrbit_def (m n r : ℕ) :
    kolamDotArmOrbit m n r = (Finset.range (kolamLoopLen m n)).image (kolamDotArm m n r) :=
  rfl

/-- Every dot-arm pair `kolamDotArm m n r k` ($k \in \mathbb{N}$) lies inside
`kolamDotArmOrbit m n r`. -/
theorem kolamDotArm_mem_kolamDotArmOrbit {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (r k : ℕ) :
    kolamDotArm m n r k ∈ kolamDotArmOrbit m n r := by
  rw [kolamDotArmOrbit_def, Finset.mem_image]
  refine ⟨k % kolamLoopLen m n, Finset.mem_range.mpr (Nat.mod_lt k (kolamLoopLen_pos hm hn)), ?_⟩
  rw [kolamDotArm_eq_iff hm]
  refine ⟨-(k / kolamLoopLen m n : ℤ), ?_⟩
  have h := Nat.div_add_mod k (kolamLoopLen m n)
  zify [Nat.mod_le k (kolamLoopLen m n)] at h ⊢
  linarith

/-- Every element of `kolamDotArmOrbit m n r` lies in the full dot-arm grid
$\{0, \dots, n - 1\} \times \{1, \dots, m\}$. -/
theorem kolamDotArmOrbit_subset_grid {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (r : ℕ) :
    kolamDotArmOrbit m n r ⊆ Finset.range n ×ˢ Finset.Icc 1 m := by
  intro p hp
  rw [kolamDotArmOrbit_def, Finset.mem_image] at hp
  obtain ⟨k, _, rfl⟩ := hp
  rw [kolamDotArm_def, Finset.mem_product]
  exact ⟨Finset.mem_range.mpr (Nat.mod_lt k hn),
    Finset.mem_Icc.mpr ⟨one_le_kolamModDot hm n r k, kolamModDot_le hm n r k⟩⟩

/-- Distinct residue classes $r_1 \ne r_2 \in \{0, \dots, \gcd(m, n) - 1\}$ visit pairwise
disjoint sets of dot-arm positions. -/
theorem kolamDotArmOrbit_disjoint (m n : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < Nat.gcd m n) (hr₂ : r₂ < Nat.gcd m n) (hne : r₁ ≠ r₂) :
    Disjoint (kolamDotArmOrbit m n r₁) (kolamDotArmOrbit m n r₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [kolamDotArmOrbit_def, Finset.mem_image] at hp₁ hp₂
  obtain ⟨k₁, _, rfl⟩ := hp₁
  obtain ⟨k₂, _, hk₂⟩ := hp₂
  have hdot := congrArg (fun q : ℕ × ℕ => q.2 % Nat.gcd m n) hk₂
  simp only [kolamDotArm_def, kolamModDot_mod_gcd, Nat.mod_eq_of_lt hr₁,
    Nat.mod_eq_of_lt hr₂] at hdot
  exact hne hdot.symm

/-- Each dot-arm orbit `kolamDotArmOrbit m n r` has exact cardinality
$L = \mathrm{lcm}(m / \gcd(m, n), n)$. -/
theorem card_kolamDotArmOrbit {m : ℕ} (hm : 0 < m) (n r : ℕ) :
    (kolamDotArmOrbit m n r).card = kolamLoopLen m n := by
  rw [kolamDotArmOrbit_def, Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro k hk k' hk' heq
    rw [Finset.coe_range, Set.mem_Iio] at hk hk'
    rw [kolamDotArm_eq_iff hm] at heq
    obtain ⟨q, hq⟩ := heq
    set L : ℤ := (kolamLoopLen m n : ℤ)
    have hlt : -L < (k : ℤ) - (k' : ℤ) ∧ (k : ℤ) - (k' : ℤ) < L := by
      constructor <;> omega
    have hq0 : q = 0 := by nlinarith
    subst hq0
    omega

/-! ### Proposition 2: Exact visited count and exhaustive coverage criterion -/

/-- Total number of distinct dot-arm positions visited across all $d = \gcd(m, n)$ modular
sequences equals $N = d \cdot \mathrm{lcm}(m / d, n) = \frac{m n}{\gcd(m / d, n)}$. -/
theorem card_total_dotArm_visited {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ((Finset.range (Nat.gcd m n)).biUnion (kolamDotArmOrbit m n)).card =
      Nat.gcd m n * kolamLoopLen m n ∧
    ((Finset.range (Nat.gcd m n)).biUnion (kolamDotArmOrbit m n)).card *
        Nat.gcd (m / Nat.gcd m n) n = m * n ∧
    ((Finset.range (Nat.gcd m n)).biUnion (kolamDotArmOrbit m n)).card =
      (m * n) / Nat.gcd (m / Nat.gcd m n) n := by
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range (Nat.gcd m n)) (kolamDotArmOrbit m n) := by
    intro r₁ hr₁ r₂ hr₂ hne
    exact kolamDotArmOrbit_disjoint m n
      (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) hne
  have hcard : ((Finset.range (Nat.gcd m n)).biUnion (kolamDotArmOrbit m n)).card =
      Nat.gcd m n * kolamLoopLen m n := by
    rw [Finset.card_biUnion hdisj]
    simp only [card_kolamDotArmOrbit hm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hprod : ((Finset.range (Nat.gcd m n)).biUnion (kolamDotArmOrbit m n)).card *
      Nat.gcd (m / Nat.gcd m n) n = m * n := by
    rw [hcard, kolamLoopLen_def, kolamCycleLen_def]
    calc
      Nat.gcd m n * Nat.lcm (m / Nat.gcd m n) n * Nat.gcd (m / Nat.gcd m n) n =
          Nat.gcd m n * (Nat.gcd (m / Nat.gcd m n) n * Nat.lcm (m / Nat.gcd m n) n) := by ring
      _ = Nat.gcd m n * ((m / Nat.gcd m n) * n) := by
          rw [Nat.gcd_mul_lcm]
      _ = (Nat.gcd m n * (m / Nat.gcd m n)) * n := by ring
      _ = m * n := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
  have hgcd_pos : 0 < Nat.gcd (m / Nat.gcd m n) n := Nat.gcd_pos_of_pos_right _ hn
  refine ⟨hcard, hprod, ?_⟩
  rw [← hprod, Nat.mul_div_cancel _ hgcd_pos]

/-- **Proposition 2 (Exhaustive Coverage Criterion)**: For positive integers $m$ and $n$,
the $d = \gcd(m, n)$ modular sequences visit all $m \times n$ dot-arm positions
$\{0, \dots, n - 1\} \times \{1, \dots, m\}$ (and the sum of their $d$ cycle lengths equals
$m \cdot n$, so every position is visited once per cycle) if and only if
$$\gcd\!\left(\frac{m}{\gcd(m, n)},\, n\right) = 1.$$ -/
theorem prop2_exhaustive_coverage_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (Finset.range (Nat.gcd m n)).biUnion (kolamDotArmOrbit m n) =
      Finset.range n ×ˢ Finset.Icc 1 m ↔
    Nat.gcd (m / Nat.gcd m n) n = 1 := by
  obtain ⟨_, hprod, _⟩ := card_total_dotArm_visited hm hn
  have hsub : (Finset.range (Nat.gcd m n)).biUnion (kolamDotArmOrbit m n) ⊆
      Finset.range n ×ˢ Finset.Icc 1 m := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨r, _, hpr⟩ := hp
    exact kolamDotArmOrbit_subset_grid hm hn r hpr
  have hgrid_card : (Finset.range n ×ˢ Finset.Icc 1 m).card = m * n := by
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
  constructor
  · intro heq
    rw [heq, hgrid_card] at hprod
    have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
    exact Nat.eq_of_mul_eq_mul_left hmn_pos (by simpa using hprod)
  · intro hcop
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcop, mul_one] at hprod
    rw [hgrid_card, hprod]

/-! ### Example 3: Decomposition of $(m, n) = (6, 4)$ into two $3 \times 4$ loops -/

/-- **Example 3**: For $(m, n) = (6, 4)$, $d = \gcd(6, 4) = 2$, $\ell = 3$, and
$\gcd(3, 4) = 1$. The residue class $r = 1$ (red dots $\{1, 3, 5\}$) covers all $3 \times 4 = 12$
odd-level dot-arm positions, the residue class $r = 0$ (blue dots $\{2, 4, 6\}$) covers all
$3 \times 4 = 12$ even-level dot-arm positions, and together they exhaust all $6 \times 4 = 24$
dot-arm positions. -/
theorem example3_m6_n4_decomposition :
    Nat.gcd 6 4 = 2 ∧
    kolamCycleLen 6 4 = 3 ∧
    Nat.gcd (6 / Nat.gcd 6 4) 4 = 1 ∧
    kolamLoopLen 6 4 = 12 ∧
    kolamModOrbit 6 4 1 = {1, 3, 5} ∧
    kolamModOrbit 6 4 0 = {2, 4, 6} ∧
    kolamDotArmOrbit 6 4 1 = Finset.range 4 ×ˢ ({1, 3, 5} : Finset ℕ) ∧
    kolamDotArmOrbit 6 4 0 = Finset.range 4 ×ˢ ({2, 4, 6} : Finset ℕ) ∧
    kolamDotArmOrbit 6 4 0 ∪ kolamDotArmOrbit 6 4 1 = Finset.range 4 ×ˢ Finset.Icc 1 6 := by
  refine ⟨by decide, by decide, by decide, by decide,
    by rw [kolamModOrbit_def]; decide, by rw [kolamModOrbit_def]; decide,
    by decide, by decide, by decide⟩

/-! ### Verification of Section 3.1 Table and Section 4 Classification -/

/-- Helper checking a single row `(m, n, cycles)` of the Section 3.1 table against
`kolamClosedCycle m n r` for $r = 0, \dots, \gcd(m, n) - 1$. -/
@[expose] def matchesSection3TableRow (row : ℕ × ℕ × List (List ℕ)) : Bool :=
  let (m, n, expected) := row
  decide (2 < m ∧ m ≤ 12 ∧ 2 < n ∧ n ≤ 12 ∧ 1 < Nat.gcd m n ∧ ¬ m ∣ n) &&
    ((List.range (Nat.gcd m n)).map (kolamClosedCycle m n) == expected)

/-- The complete 25-row table of generated modular sequences from Section 3.1
(`main.tex:339-385`). -/
@[expose] def section3TableRows : List (ℕ × ℕ × List (List ℕ)) :=
  [ (4, 6, [[4, 2, 4], [1, 3, 1]]),
    (4, 10, [[4, 2, 4], [1, 3, 1]]),
    (6, 3, [[6, 3, 6], [1, 4, 1], [2, 5, 2]]),
    (6, 4, [[6, 4, 2, 6], [1, 5, 3, 1]]),
    (6, 8, [[6, 2, 4, 6], [1, 3, 5, 1]]),
    (6, 9, [[6, 3, 6], [1, 4, 1], [2, 5, 2]]),
    (6, 10, [[6, 4, 2, 6], [1, 5, 3, 1]]),
    (8, 4, [[8, 4, 8], [1, 5, 1], [2, 6, 2], [3, 7, 3]]),
    (8, 6, [[8, 6, 4, 2, 8], [1, 7, 5, 3, 1]]),
    (8, 10, [[8, 2, 4, 6, 8], [1, 3, 5, 7, 1]]),
    (8, 12, [[8, 4, 8], [1, 5, 1], [2, 6, 2], [3, 7, 3]]),
    (9, 3, [[9, 3, 6, 9], [1, 4, 7, 1], [2, 5, 8, 2]]),
    (9, 6, [[9, 6, 3, 9], [1, 7, 4, 1], [2, 8, 5, 2]]),
    (9, 12, [[9, 3, 6, 9], [1, 4, 7, 1], [2, 5, 8, 2]]),
    (10, 4, [[10, 4, 8, 2, 6, 10], [1, 5, 9, 3, 7, 1]]),
    (10, 5, [[10, 5, 10], [1, 6, 1], [2, 7, 2], [3, 8, 3], [4, 9, 4]]),
    (10, 6, [[10, 6, 2, 8, 4, 10], [1, 7, 3, 9, 5, 1]]),
    (10, 8, [[10, 8, 6, 4, 2, 10], [1, 9, 7, 5, 3, 1]]),
    (10, 12, [[10, 2, 4, 6, 8, 10], [1, 3, 5, 7, 9, 1]]),
    (12, 3, [[12, 3, 6, 9, 12], [1, 4, 7, 10, 1], [2, 5, 8, 11, 2]]),
    (12, 4, [[12, 4, 8, 12], [1, 5, 9, 1], [2, 6, 10, 2], [3, 7, 11, 3]]),
    (12, 6, [[12, 6, 12], [1, 7, 1], [2, 8, 2], [3, 9, 3], [4, 10, 4], [5, 11, 5]]),
    (12, 8, [[12, 8, 4, 12], [1, 9, 5, 1], [2, 10, 6, 2], [3, 11, 7, 3]]),
    (12, 9, [[12, 9, 6, 3, 12], [1, 10, 7, 4, 1], [2, 11, 8, 5, 2]]),
    (12, 10, [[12, 10, 8, 6, 4, 2, 12], [1, 11, 9, 7, 5, 3, 1]]) ]

/-- Verification of all 25 rows of the Section 3.1 generated sequence table. -/
theorem table_sec3_1_generated_sequences :
    section3TableRows.all matchesSection3TableRow = true := by
  decide

/-- The 13 exhaustive-coverage $(m, n)$ pairs visualized in Section 4.1 (`main.tex:524-620`). -/
@[expose] def section4ExhaustivePairs : List (ℕ × ℕ) :=
  [(6, 3), (6, 4), (6, 8), (6, 9), (10, 4), (10, 5), (10, 6), (10, 8), (10, 12),
   (12, 3), (12, 4), (12, 8), (12, 9)]

/-- All 13 configurations in Section 4.1 satisfy $1 < \gcd(m, n)$, $m \nmid n$, and
$\gcd(m / \gcd(m, n), n) = 1$, hence achieve exhaustive coverage of all $m \times n$ dot-arm
positions by Proposition 2. -/
theorem section4_1_exhaustive_pairs :
    ∀ p ∈ section4ExhaustivePairs,
      0 < p.1 ∧ 0 < p.2 ∧ 1 < Nat.gcd p.1 p.2 ∧ ¬ p.1 ∣ p.2 ∧
      Nat.gcd (p.1 / Nat.gcd p.1 p.2) p.2 = 1 ∧
      (Finset.range (Nat.gcd p.1 p.2)).biUnion (kolamDotArmOrbit p.1 p.2) =
        Finset.range p.2 ×ˢ Finset.Icc 1 p.1 := by
  have hcond : ∀ p ∈ section4ExhaustivePairs,
      0 < p.1 ∧ 0 < p.2 ∧ 1 < Nat.gcd p.1 p.2 ∧ ¬ p.1 ∣ p.2 ∧
      Nat.gcd (p.1 / Nat.gcd p.1 p.2) p.2 = 1 := by
    decide
  intro p hp
  obtain ⟨hm, hn, hd, hndvd, hcop⟩ := hcond p hp
  exact ⟨hm, hn, hd, hndvd, hcop, (prop2_exhaustive_coverage_iff hm hn).mpr hcop⟩

/-- The 11 partial-coverage $(m, n)$ pairs visualized in Section 4.2 (`main.tex:622-706`). -/
@[expose] def section4PartialPairs : List (ℕ × ℕ) :=
  [(4, 6), (4, 10), (8, 4), (8, 6), (8, 10), (8, 12), (9, 3), (9, 6), (9, 12), (12, 6), (12, 10)]

/-- All 11 configurations in Section 4.2 satisfy $1 < \gcd(m, n)$, $m \nmid n$, and
$\gcd(m / \gcd(m, n), n) \ne 1$, hence leave dot-arm positions unvisited
($N < m \cdot n$). -/
theorem section4_2_partial_pairs :
    ∀ p ∈ section4PartialPairs,
      0 < p.1 ∧ 0 < p.2 ∧ 1 < Nat.gcd p.1 p.2 ∧ ¬ p.1 ∣ p.2 ∧
      Nat.gcd (p.1 / Nat.gcd p.1 p.2) p.2 ≠ 1 ∧
      ((Finset.range (Nat.gcd p.1 p.2)).biUnion (kolamDotArmOrbit p.1 p.2)).card <
        p.1 * p.2 := by
  have hcond : ∀ p ∈ section4PartialPairs,
      0 < p.1 ∧ 0 < p.2 ∧ 1 < Nat.gcd p.1 p.2 ∧ ¬ p.1 ∣ p.2 ∧
      1 < Nat.gcd (p.1 / Nat.gcd p.1 p.2) p.2 := by
    decide
  intro p hp
  obtain ⟨hm, hn, hd, hndvd, hgt⟩ := hcond p hp
  refine ⟨hm, hn, hd, hndvd, by omega, ?_⟩
  obtain ⟨_, hprod, _⟩ := card_total_dotArm_visited hm hn
  set N := ((Finset.range (Nat.gcd p.1 p.2)).biUnion (kolamDotArmOrbit p.1 p.2)).card
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, zero_mul] at hprod
    exact (Nat.mul_pos hm hn).ne hprod
  nlinarith

end Papers.arxiv_2510_18907
