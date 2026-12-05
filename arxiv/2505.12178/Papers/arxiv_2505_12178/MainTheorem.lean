module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Khaitan, Ishan Mata, Bhargav
   Narayanan, "Elementary symmetric polynomials under the fixed point measure",
   arXiv:2505.12178, https://arxiv.org/abs/2505.12178. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12178.MonotoneFlow
public import Papers.arxiv_2505_12178.SmallN

/-!
# Main Fixed-Point Inequality for Elementary Symmetric Polynomials

Completion of the main theorem of *Elementary symmetric polynomials under the fixed point measure*
(`arXiv:2505.12178`) for all $n \ge 2$ by combining the small-$n$ cases ($n = 2, 3$) from
`SmallN` with the monotone-flow proof for $n \ge 4$ from `MonotoneFlow`:

- Nonnegativity of `diffFn n` for $n \ge 2$ and characterization of equality at $\mathbf{1}$ for
  $n \ge 3$.
- The main expectation inequality `sqrtPairExpectation n a ≤ fixedPointExpectation n a`, its
  explicit uniform-measure formulation, its normalized rencontre polynomial reformulation, and
  its matrix permanent lower bound for `diagOnesMatrix n a`.
- Non-vacuity and sharpness witnesses for $n = 2$ (equality off $\mathbf{1}$), $n = 3$ (strict
  inequality), and $n = 4$ (strict inequality at a non-constant nonnegative vector).

## Main declarations

- `Papers.arxiv_2505_12178.diffFn_nonneg`, `Papers.arxiv_2505_12178.diffFn_eq_zero_iff`:
  nonnegativity ($n \ge 2$) and uniqueness of zeros ($n \ge 3$) for $f_n$.
- `Papers.arxiv_2505_12178.fixedPointExpectation_ge_sqrtPairExpectation`,
  `Papers.arxiv_2505_12178.fixedPointExpectation_eq_sqrtPairExpectation_iff`:
  expectation form $R_n(\mathbf{a}) \le L_n(\mathbf{a})$ and equality characterization.
- `Papers.arxiv_2505_12178.main_inequality_uniform_measure`,
  `Papers.arxiv_2505_12178.main_inequality_uniform_measure_eq_iff`:
  explicit uniform-measure sums over $S_n$ and $\binom{[n]}{2}$.
- `Papers.arxiv_2505_12178.rencontre_normElemSymm_ge`:
  rencontre reformulation $\sum_{k=0}^n d(n, k) s_k(\mathbf{a}) \ge s_2(\sqrt{\mathbf{a}})$.
- `Papers.arxiv_2505_12178.sqrtPairExpectation_le_permanent_div_factorial`:
  matrix permanent lower bound $R_n(\mathbf{a}) \le \mathrm{per}(M(\mathbf{a})) / n!$.
- `Papers.arxiv_2505_12178.witness_n2_eq_ne_one`,
  `Papers.arxiv_2505_12178.witness_n3_strict`,
  `Papers.arxiv_2505_12178.witness_n4_strict`: sharpness and non-vacuity witnesses.

## Source correspondence

- `fixed_point_measures.tex`:
  - Section 1: main theorem, uniform-measure form,
    rencontre reformulation, and permanent interpretation.
  - Section 2 (`\label{sec:proof}`, concluding paragraphs): synthesis of $n \ge 4$ with
    $n = 2, 3$.

## Formalization Notes

None in this module; see `MonotoneFlow` for the odd-$n$ middle-index pairing repair.
-/

public section

namespace Papers.arxiv_2505_12178

/-- For $n \ge 2$ and $\mathbf{a} \in \mathbb{R}_{\ge 0}^n$, $f_n(\mathbf{a}) \ge 0$. -/
theorem diffFn_nonneg {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ diffFn n a := by
  obtain rfl | rfl | hn4 : n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  · exact diffFn_two_nonneg ha
  · exact diffFn_three_nonneg ha
  · exact diffFn_nonneg_of_four_le hn4 ha

/-- For $n \ge 3$ and $\mathbf{a} \in \mathbb{R}_{\ge 0}^n$, $f_n(\mathbf{a}) = 0$ if and only
if $a_i = 1$ for all $i$. -/
theorem diffFn_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    diffFn n a = 0 ↔ ∀ i, a i = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact (diffFn_three_eq_zero_iff ha).trans funext_iff
  · exact (diffFn_eq_zero_iff_of_four_le hn4 ha).trans funext_iff

/-- For $n \ge 2$ and $\mathbf{a} \in \mathbb{R}_{\ge 0}^n$,
$R_n(\mathbf{a}) \le L_n(\mathbf{a})$. -/
theorem fixedPointExpectation_ge_sqrtPairExpectation {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    sqrtPairExpectation n a ≤ fixedPointExpectation n a := by
  have h := diffFn_nonneg hn ha
  rw [diffFn_def] at h
  exact sub_nonneg.mp h

/-- For $n \ge 3$ and $\mathbf{a} \in \mathbb{R}_{\ge 0}^n$,
$L_n(\mathbf{a}) = R_n(\mathbf{a})$ if and only if $a_i = 1$ for all $i$. -/
theorem fixedPointExpectation_eq_sqrtPairExpectation_iff {n : ℕ} (hn : 3 ≤ n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    fixedPointExpectation n a = sqrtPairExpectation n a ↔ ∀ i, a i = 1 := by
  rw [← sub_eq_zero, ← diffFn_def, diffFn_eq_zero_iff hn ha]

/-- Uniform-measure formulation of the main inequality for $n \ge 2$ and nonnegative
coordinates $\mathbf{a} \in \mathbb{R}_{\ge 0}^n$. -/
theorem main_inequality_uniform_measure {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    (∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
        Real.sqrt (∏ i ∈ S, a i)) / (n.choose 2 : ℝ) ≤
      (∑ π : Equiv.Perm (Fin n), ∏ i ∈ π.fixedPointFinset, a i) / (n.factorial : ℝ) := by
  rw [← sqrtPairExpectation_eq_sum_powersetCard ha, ← fixedPointExpectation_def]
  exact fixedPointExpectation_ge_sqrtPairExpectation hn ha

/-- Equality characterization in the uniform-measure formulation for $n \ge 3$ and nonnegative
coordinates $\mathbf{a} \in \mathbb{R}_{\ge 0}^n$. -/
theorem main_inequality_uniform_measure_eq_iff {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    (∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
        Real.sqrt (∏ i ∈ S, a i)) / (n.choose 2 : ℝ) =
      (∑ π : Equiv.Perm (Fin n), ∏ i ∈ π.fixedPointFinset, a i) / (n.factorial : ℝ) ↔
      ∀ i, a i = 1 := by
  rw [← sqrtPairExpectation_eq_sum_powersetCard ha, ← fixedPointExpectation_def, eq_comm]
  exact fixedPointExpectation_eq_sqrtPairExpectation_iff hn ha

/-- Rencontre polynomial reformulation: for $n \ge 2$ and $\mathbf{a} \in \mathbb{R}_{\ge 0}^n$,
$s_2(\sqrt{\mathbf{a}}) \le \sum_{k=0}^n d(n, k) s_k(\mathbf{a})$. -/
theorem rencontre_normElemSymm_ge {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    normElemSymm n 2 (fun i ↦ Real.sqrt (a i)) ≤
      ∑ k ∈ Finset.range (n + 1),
        ((n.rencontreNumber k : ℝ) / (n.factorial : ℝ)) * normElemSymm n k a := by
  rw [← sqrtPairExpectation_def, ← fixedPointExpectation_eq_sum_rencontre_normElemSymm]
  exact fixedPointExpectation_ge_sqrtPairExpectation hn ha

/-- Matrix permanent lower bound: for $n \ge 2$ and $\mathbf{a} \in \mathbb{R}_{\ge 0}^n$,
$R_n(\mathbf{a}) \le \mathrm{per}(M(\mathbf{a})) / n!$. -/
theorem sqrtPairExpectation_le_permanent_div_factorial {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    sqrtPairExpectation n a ≤ (diagOnesMatrix n a).permanent / (n.factorial : ℝ) := by
  rw [← fixedPointExpectation_eq_permanent_div_factorial]
  exact fixedPointExpectation_ge_sqrtPairExpectation hn ha

/-- Sharpness of $n \ge 3$ for equality characterization: when $n = 2$, equality
$L_2(\mathbf{a}) = R_2(\mathbf{a})$ holds at a nonnegative vector $\mathbf{a} \neq \mathbf{1}$. -/
theorem witness_n2_eq_ne_one :
    ∃ a : Fin 2 → ℝ,
      (∀ i, 0 ≤ a i) ∧ fixedPointExpectation 2 a = sqrtPairExpectation 2 a ∧ a ≠ fun _ ↦ 1 := by
  obtain ⟨a, ha, hdiff, hne⟩ := exists_diffFn_two_eq_zero_ne_ones
  refine ⟨a, ha, ?_, hne⟩
  rw [diffFn_def, sub_eq_zero] at hdiff
  exact hdiff

/-- Non-vacuity and strict inequality witness for $n = 3$ at $\mathbf{a} = (0, 1, 4)$. -/
theorem witness_n3_strict :
    let a : Fin 3 → ℝ := ![0, 1, 4]
    (∀ i, 0 ≤ a i) ∧ sqrtPairExpectation 3 a < fixedPointExpectation 3 a := by
  intro a
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by
    fin_cases i <;> norm_num [a]
  have hL : fixedPointExpectation 3 a = 7 / 6 := by
    rw [fixedPointExpectation_three]
    norm_num [a]
  have hR : sqrtPairExpectation 3 a = 2 / 3 := by
    rw [sqrtPairExpectation_three ha]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [a, h4]
  refine ⟨ha, ?_⟩
  linarith

/-- Non-vacuity and strict inequality witness for $n = 4$ at the non-constant nonnegative
vector $(0, 4, 4, 4)$. -/
theorem witness_n4_strict :
    let a : Fin 4 → ℝ := fun i ↦ if i.val = 0 then 0 else 4
    (∀ i, 0 ≤ a i) ∧ sqrtPairExpectation 4 a < fixedPointExpectation 4 a := by
  intro a
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by
    dsimp only [a]
    split_ifs <;> norm_num
  have ha0 : a 0 = 0 := by norm_num [a]
  have ha1 : a 1 = 4 := by norm_num [a]
  have ha2 : a 2 = 4 := by norm_num [a]
  have ha3 : a 3 = 4 := by norm_num [a]
  have hi0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have hi1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have hi2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have hi3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  have he2 : elemSymm 4 2 a = 48 := by
    rw [elemSymm_two, Fin.sum_univ_four, hi0, hi1, hi2, hi3, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_singleton,
      Finset.sum_empty, ha0, ha1, ha2, ha3]
    norm_num
  have hL : fixedPointExpectation 4 a = 27 / 8 := by
    rw [fixedPointExpectation_eq_sum_derangement_elemSymm, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hd0 : numDerangements 0 = 1 := numDerangements_zero
    have hd1 : numDerangements 1 = 0 := numDerangements_one
    have hd2 : numDerangements 2 = 1 := rfl
    have hd3 : numDerangements 3 = 2 := rfl
    have hd4 : numDerangements 4 = 9 := rfl
    have hf4 : (4 : ℕ).factorial = 24 := rfl
    rw [show (4 - 4 : ℕ) = 0 by decide, show (4 - 3 : ℕ) = 1 by decide,
      show (4 - 2 : ℕ) = 2 by decide, show (4 - 1 : ℕ) = 3 by decide,
      show (4 - 0 : ℕ) = 4 by decide, hd0, hd1, hd2, hd3, hd4, hf4,
      elemSymm_zero, elemSymm_one, he2, elemSymm_self, Fin.sum_univ_four, Fin.prod_univ_four,
      ha0, ha1, ha2, ha3]
    norm_num
  have hR : sqrtPairExpectation 4 a = 2 := by
    rw [sqrtPairExpectation_eq_sum_lt ha, Fin.sum_univ_four]
    have hc42 : Nat.choose 4 2 = 6 := by decide
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hi0, hi1, hi2, hi3, hc42, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty,
      ha0, ha1, ha2, ha3]
    norm_num [h16]
  refine ⟨ha, ?_⟩
  linarith

end Papers.arxiv_2505_12178
