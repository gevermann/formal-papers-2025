module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilan Adler, Richard M. Karp, Sheldon M.
   Ross, "Improved Bounds on the Probability of a Union and on the Number of Events that Occur",
   arXiv:2505.12243 (v1), https://arxiv.org/abs/2505.12243v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_12243.Identities

/-!
# Coarse and Refined Tail-Maximum Bonferroni Bounds (`arXiv:2505.12243v1` Section 3)

Formalizes Section 3 (first half, up to `thm:r_max`) of Ilan Adler, Richard M. Karp, and Sheldon M.
Ross, *Improved Bounds on the Probability of a Union and on the Number of Events that Occur*
(`arXiv:2505.12243v1`):

- `lem:BB` (Lemma 3): $\mathbb{E}[\binom{X-i}{k+1-i}] \ge \frac{\binom{k+1}{i}}{\binom{n}{i}}
  S_{k+1}$.
- `thm:Benf` (Theorem 3): improved coarse Bonferroni lower (`r + k` odd) and upper (`r + k` even)
  bounds using $S_r, \ldots, S_{k+1}$.
- Section 3 Remarks:
  - Remark 1: extremal tightness when $P(X = n) = 1$, showing $\alpha = \sum_{i=1}^r
    \binom{k-i}{r-i} \frac{\binom{k+1}{i}}{\binom{n}{i}}$ is the most stringent constant of the form
    $\sum_{j=r}^k (-1)^{r+j}\binom{j-1}{r-1} S_j + (-1)^{r+k+1} \alpha S_{k+1}$.
  - Remark 2: exact equivalence with the Galambos–Margaritescu coefficient formula with the
    corrected parity sign $(-1)^{r+k}$ (and an explicit finite witness showing the missing sign when
    `r + k` is odd).
- `eq:r_max`: exact union identity and tail-maximum lower bound for
  $\mathbb{E}[\binom{X-i}{k+1-i}]$.
- `thm:r_max` (Theorem 4): refined lower (`r + k` odd) and upper (`r + k` even) bounds on
  $P(X \ge r)$ using individual $(k+1)$-fold intersection probabilities.

## Main declarations

- `Papers.arxiv_2505_12243.choose_sub_mul_choose_le`
- `Papers.arxiv_2505_12243.expected_sub_choose_ge_ratio_sumInterProb`
- `Papers.arxiv_2505_12243.expected_intChoose_sub_ge_ratio_sumInterProb`
- `Papers.arxiv_2505_12243.bonferroni_benf_lower`
- `Papers.arxiv_2505_12243.bonferroni_benf_upper`
- `Papers.arxiv_2505_12243.bonferroni_benf_eq_of_all_univ`
- `Papers.arxiv_2505_12243.bonferroni_benf_most_stringent`
- `Papers.arxiv_2505_12243.galambos_margaritescu_identity`
- `Papers.arxiv_2505_12243.expected_sub_choose_eq_sum_union`
- `Papers.arxiv_2505_12243.expected_sub_choose_ge_tailMaxInterSum`
- `Papers.arxiv_2505_12243.bonferroni_tailMax_lower`
- `Papers.arxiv_2505_12243.bonferroni_tailMax_upper`

## Source correspondence

- `lem:BB` (`main.tex:137-140`): `expected_sub_choose_ge_ratio_sumInterProb`,
  `expected_intChoose_sub_ge_ratio_sumInterProb`
- `thm:Benf` (`main.tex:145-149`): `bonferroni_benf_lower`, `bonferroni_benf_upper`
- Section 3 Remarks (`main.tex:152-161`): `bonferroni_benf_eq_of_all_univ`,
  `bonferroni_benf_most_stringent`, `galambos_margaritescu_identity`
- `eq:r_max` (`main.tex:184-192`): `expected_sub_choose_eq_sum_union`,
  `expected_sub_choose_ge_tailMaxInterSum`
- `thm:r_max` (`main.tex:196-208`): `bonferroni_tailMax_lower`, `bonferroni_tailMax_upper`

## Formalization Notes

- Section 3, Remark 2 (`main.tex:159`): the printed Galambos–Margaritescu expression omits the
  parity factor $(-1)^{r+k}$, which matches $\sum_{i=1}^r \binom{k-i}{r-i}
  \frac{\binom{k+1}{i}}{\binom{n}{i}}$ when $r + k$ is even and equals its negation when $r + k$ is
  odd. See `galambos_margaritescu_identity` and `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2505_12243

section Lemma3AndTheorem3

/-- Pointwise combinatorial inequality underlying Lemma 3 (`lem:BB`, `main.tex:141-143`):
for `x ≤ n` and `i ≤ k + 1`, $\binom{x-i}{k+1-i}\binom{n}{i} \ge \binom{k+1}{i}\binom{x}{k+1}$.
Note that for `i ≤ k`, `Nat.choose (x - i) (k + 1 - i)` agrees identically with the paper's integer
binomial `intChoose (x - i) (k + 1 - i)`. -/
theorem choose_sub_mul_choose_le {x n k i : ℕ} (hxn : x ≤ n) (hik : i ≤ k) :
    (k + 1).choose i * x.choose (k + 1) ≤ (x - i).choose (k + 1 - i) * n.choose i := by
  have hmul : x.choose (k + 1) * (k + 1).choose i = x.choose i * (x - i).choose (k + 1 - i) :=
    Nat.choose_mul (hik.trans (Nat.le_succ k))
  have hmono : x.choose i ≤ n.choose i := Nat.choose_le_choose i hxn
  calc
    (k + 1).choose i * x.choose (k + 1)
      = x.choose (k + 1) * (k + 1).choose i := by ring
    _ = (x - i).choose (k + 1 - i) * x.choose i := by rw [hmul]; ring
    _ ≤ (x - i).choose (k + 1 - i) * n.choose i := Nat.mul_le_mul_left _ hmono

/-- Multiplicative form of **Lemma 3** (`lem:BB`, valid without denominator restrictions):
for any `i ≤ k`,
$$\binom{n}{i} \mathbb{E}\!\left[\binom{X-i}{k+1-i}\right] \ge \binom{k+1}{i} S_{k+1}.$$ -/
theorem choose_mul_expected_sub_choose_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {k i : ℕ} (hik : i ≤ k) :
    ((k + 1).choose i : ℝ) * sumInterProb P A (k + 1) ≤
      (n.choose i : ℝ) * ∫ ω, (Nat.choose (eventCount A ω - i) (k + 1 - i) : ℝ) ∂P := by
  rw [← integral_eventCount_choose_eq_sumInterProb hA (k + 1), ← integral_const_mul,
    ← integral_const_mul]
  refine integral_mono ?_ ?_ fun ω ↦ ?_
  · exact (integrable_natCast_comp_eventCount hA (fun m ↦ m.choose (k + 1))).const_mul _
  · exact (integrable_natCast_comp_eventCount hA (fun m ↦ (m - i).choose (k + 1 - i))).const_mul _
  · have hxle : eventCount A ω ≤ n := by
      rw [eventCount_apply]
      calc
        ∑ a : Fin n, (A a).indicator 1 ω
          ≤ ∑ _a : Fin n, 1 := Finset.sum_le_sum fun a _ ↦ by
            by_cases h : ω ∈ A a <;> simp [h]
        _ = n := by simp
    have hnat : ((k + 1).choose i * (eventCount A ω).choose (k + 1) : ℝ) ≤
        ((eventCount A ω - i).choose (k + 1 - i) * n.choose i : ℝ) := by
      exact_mod_cast choose_sub_mul_choose_le hxle hik
    linarith

/-- **Lemma 3** (`lem:BB`, `main.tex:137-140`, `Nat.choose` form for `i ≤ k`): For `i ≤ k` and
`i ≤ n`,
$$\mathbb{E}\!\left[\binom{X - i}{k + 1 - i}\right]
  \ge \frac{\binom{k+1}{i}}{\binom{n}{i}} S_{k+1}.$$ -/
theorem expected_sub_choose_ge_ratio_sumInterProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {k i : ℕ} (hik : i ≤ k) (hin : i ≤ n) :
    (((k + 1).choose i : ℝ) / (n.choose i : ℝ)) * sumInterProb P A (k + 1) ≤
      ∫ ω, (Nat.choose (eventCount A ω - i) (k + 1 - i) : ℝ) ∂P := by
  have hpos : (0 : ℝ) < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hin
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm _ (n.choose i : ℝ)]
  exact choose_mul_expected_sub_choose_ge hA hik

/-- **Lemma 3** (`lem:BB`, `main.tex:137-140`, full `intChoose` form for all `i ≤ n`):
Using the paper's integer binomial `intChoose` (`main.tex:63`),
$$\mathbb{E}\!\left[\binom{X - i}{k + 1 - i}\right]
  \ge \frac{\binom{k+1}{i}}{\binom{n}{i}} S_{k+1}$$
holds for every `i ≤ n`, including `i = k + 1`
(where $\binom{X-(k+1)}{0} = \mathbf{1}\{X \ge k+1\}$)
and `i > k + 1` (where both sides vanish). -/
theorem expected_intChoose_sub_ge_ratio_sumInterProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {k i : ℕ} (hin : i ≤ n) :
    (((k + 1).choose i : ℝ) / (n.choose i : ℝ)) * sumInterProb P A (k + 1) ≤
      ∫ ω, (intChoose ((eventCount A ω : ℤ) - (i : ℤ)) ((k : ℤ) + 1 - (i : ℤ)) : ℝ) ∂P := by
  rcases lt_trichotomy i (k + 1) with hik | rfl | hik
  · have hik' : i ≤ k := Nat.lt_succ_iff.mp hik
    have hcongr : ∀ ω,
        (intChoose ((eventCount A ω : ℤ) - (i : ℤ)) ((k : ℤ) + 1 - (i : ℤ)) : ℝ) =
          (Nat.choose (eventCount A ω - i) (k + 1 - i) : ℝ) := fun ω ↦ by
      have heq : intChoose ((eventCount A ω : ℤ) - (i : ℤ)) ((k : ℤ) + 1 - (i : ℤ)) =
          ((eventCount A ω - i).choose (k + 1 - i) : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          intChoose_sub_eq_natChoose (eventCount A ω) i (k + 1) hik
      exact_mod_cast heq
    simp_rw [hcongr]
    exact expected_sub_choose_ge_ratio_sumInterProb hA hik' hin
  · have hpos : (0 : ℝ) < (n.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hin
    have hdiag : ((k + 1).choose (k + 1) : ℝ) = 1 := by simp
    have hcongr : ∀ ω,
        (intChoose ((eventCount A ω : ℤ) - ((k + 1 : ℕ) : ℤ))
          ((k : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)) : ℝ) =
          (((if k + 1 ≤ eventCount A ω then 1 else 0 : ℕ) : ℝ)) := fun ω ↦ by
      have h0 : (k : ℤ) + 1 - ((k + 1 : ℕ) : ℤ) = 0 := by omega
      rw [h0, intChoose_zero_right]
      split_ifs with h1 h2 h2
      · simp
      · omega
      · omega
      · simp
    simp_rw [hcongr]
    rw [hdiag, div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos, mul_comm _ (n.choose (k + 1) : ℝ),
      ← integral_eventCount_choose_eq_sumInterProb hA (k + 1), ← integral_const_mul]
    refine integral_mono
      (integrable_natCast_comp_eventCount hA (fun m ↦ m.choose (k + 1)))
      ((integrable_natCast_comp_eventCount hA
        (fun m ↦ if k + 1 ≤ m then 1 else 0)).const_mul _) fun ω ↦ ?_
    have hxle : eventCount A ω ≤ n := by
      rw [eventCount_apply]
      calc
        ∑ a : Fin n, (A a).indicator 1 ω
          ≤ ∑ _a : Fin n, 1 := Finset.sum_le_sum fun a _ ↦ by
            by_cases h : ω ∈ A a <;> simp [h]
        _ = n := by simp
    split_ifs with hge
    · have hle : ((eventCount A ω).choose (k + 1) : ℝ) ≤ (n.choose (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose (k + 1) hxle
      simp only [Nat.cast_one, mul_one, hle]
    · have hzero : (eventCount A ω).choose (k + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hge)
      simp only [hzero, Nat.cast_zero, mul_zero, le_refl]
  · have hzero1 : (k + 1).choose i = 0 := Nat.choose_eq_zero_of_lt hik
    have hzero2 : ∀ ω,
        (intChoose ((eventCount A ω : ℤ) - (i : ℤ)) ((k : ℤ) + 1 - (i : ℤ)) : ℝ) = 0 := fun ω ↦ by
      have hneg : (k : ℤ) + 1 - (i : ℤ) < 0 := by omega
      rw [intChoose_of_neg_right _ hneg]
      simp
    simp only [hzero1, Nat.cast_zero, zero_div, zero_mul, hzero2, integral_zero, le_refl]

/-- **Theorem 3 (Lower bound, `r + k` odd)** (`thm:Benf`, `main.tex:145-149`):
For `1 ≤ r ≤ k` and `r ≤ n`, when `r + k` is odd,
$$P(X \ge r) \ge \sum_{j=r}^k (-1)^{r+j} \binom{j-1}{r-1} S_j
  + \sum_{i=1}^r \binom{k-i}{r-i} \frac{\binom{k+1}{i}}{\binom{n}{i}} S_{k+1}.$$ -/
theorem bonferroni_benf_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) (hrn : r ≤ n) (hodd : Odd (r + k)) :
    bonferroniPartialSum P A r k +
      ∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : ℝ) *
          ((((k + 1).choose i : ℝ) / (n.choose i : ℝ)) * sumInterProb P A (k + 1)) ≤
      P.real {ω | r ≤ eventCount A ω} := by
  rw [prob_eventCount_ge_eq_partial_add_remainder hA hr hrk]
  have hpow : (-1 : ℝ) ^ (r + k + 1) = 1 := by
    obtain ⟨m, hm⟩ := hodd
    rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
  rw [hpow, one_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_)
  have hir := (Finset.mem_Icc.mp hi).2
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have heq : k - i + 1 = k + 1 - i := by omega
  rw [heq]
  exact expected_sub_choose_ge_ratio_sumInterProb hA (by omega) (hir.trans hrn)

/-- **Theorem 3 (Upper bound, `r + k` even)** (`thm:Benf`, `main.tex:145-149`):
For `1 ≤ r ≤ k` and `r ≤ n`, when `r + k` is even,
$$P(X \ge r) \le \sum_{j=r}^k (-1)^{r+j} \binom{j-1}{r-1} S_j
  - \sum_{i=1}^r \binom{k-i}{r-i} \frac{\binom{k+1}{i}}{\binom{n}{i}} S_{k+1}.$$ -/
theorem bonferroni_benf_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) (hrn : r ≤ n) (heven : Even (r + k)) :
    P.real {ω | r ≤ eventCount A ω} ≤
      bonferroniPartialSum P A r k -
        ∑ i ∈ Finset.Icc 1 r,
          ((k - i).choose (r - i) : ℝ) *
            ((((k + 1).choose i : ℝ) / (n.choose i : ℝ)) * sumInterProb P A (k + 1)) := by
  rw [prob_eventCount_ge_eq_partial_add_remainder hA hr hrk]
  have hpow : (-1 : ℝ) ^ (r + k + 1) = -1 := by
    obtain ⟨m, hm⟩ := heven
    rw [hm, show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow, neg_one_mul, sub_eq_add_neg]
  refine add_le_add le_rfl (neg_le_neg (Finset.sum_le_sum fun i hi ↦ ?_))
  have hir := (Finset.mem_Icc.mp hi).2
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have heq : k - i + 1 = k + 1 - i := by omega
  rw [heq]
  exact expected_sub_choose_ge_ratio_sumInterProb hA (by omega) (hir.trans hrn)

/-- **Section 3 Remark 1 (Extremality at $P(X = n) = 1$)** (`main.tex:155-156`):
When all $n$ events occur almost surely ($A_a = \Omega$, so $X = n$ and $S_j = \binom{n}{j}$),
Theorem 3 holds with exact equality. -/
theorem bonferroni_benf_eq_of_all_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) (hrn : r ≤ n) :
    let A : Fin n → Set Ω := fun _ ↦ Set.univ
    P.real {ω | r ≤ eventCount A ω} = bonferroniPartialSum P A r k +
      (-1 : ℝ) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : ℝ) *
          ((((k + 1).choose i : ℝ) / (n.choose i : ℝ)) * sumInterProb P A (k + 1)) := by
  intro A
  have hA : ∀ a, MeasurableSet (A a) := fun _ ↦ MeasurableSet.univ
  rw [prob_eventCount_ge_eq_partial_add_remainder hA hr hrk]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir := (Finset.mem_Icc.mp hi).2
  congr 1
  have hpos : (0 : ℝ) < (n.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (hir.trans hrn)
  have hev : ∀ ω : Ω, eventCount A ω = n := fun ω ↦ by
    simp [A, eventCount_apply]
  have hS : sumInterProb P A (k + 1) = (n.choose (k + 1) : ℝ) := by
    rw [← integral_eventCount_choose_eq_sumInterProb hA (k + 1)]
    have hfun : (fun ω : Ω ↦ (Nat.choose (eventCount A ω) (k + 1) : ℝ)) =
        fun _ ↦ (n.choose (k + 1) : ℝ) := funext fun ω ↦ by rw [hev ω]
    rw [hfun, integral_const]
    simp
  have hint : ∫ ω, (Nat.choose (eventCount A ω - i) (k - i + 1) : ℝ) ∂P =
      ((n - i).choose (k - i + 1) : ℝ) := by
    have hfun : (fun ω : Ω ↦ (Nat.choose (eventCount A ω - i) (k - i + 1) : ℝ)) =
        fun _ ↦ ((n - i).choose (k - i + 1) : ℝ) := funext fun ω ↦ by rw [hev ω]
    rw [hfun, integral_const]
    simp
  rw [hint, hS, div_mul_eq_mul_div, eq_div_iff hpos.ne']
  have hmul : (n.choose (k + 1) : ℝ) * ((k + 1).choose i : ℝ) =
      (n.choose i : ℝ) * ((n - i).choose (k + 1 - i) : ℝ) := by
    exact_mod_cast Nat.choose_mul (by omega : i ≤ k + 1)
  have heq : k - i + 1 = k + 1 - i := by omega
  rw [heq]
  linarith

/-- **Section 3 Remark 1 (Stringency)** (`main.tex:155-156`): Any constant `α` valid in the lower
(resp. upper) bound of the form $\sum_{j=r}^k (-1)^{r+j}\binom{j-1}{r-1} S_j + (-1)^{r+k+1}
\alpha S_{k+1}$ for all probability spaces (even just `PUnit` with all events `Set.univ`) must
satisfy $\alpha \le \sum_{i=1}^r \binom{k-i}{r-i} \frac{\binom{k+1}{i}}{\binom{n}{i}}$ whenever
`k < n`. -/
theorem bonferroni_benf_most_stringent.{u} {n r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) (hkn : k < n)
    {α : ℝ}
    (hvalid : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : Fin n → Set Ω), (∀ a, MeasurableSet (A a)) →
        ((Odd (r + k) → bonferroniPartialSum P A r k + α * sumInterProb P A (k + 1) ≤
            P.real {ω | r ≤ eventCount A ω}) ∧
         (Even (r + k) → P.real {ω | r ≤ eventCount A ω} ≤
            bonferroniPartialSum P A r k - α * sumInterProb P A (k + 1)))) :
    α ≤ ∑ i ∈ Finset.Icc 1 r,
      ((k - i).choose (r - i) : ℝ) * (((k + 1).choose i : ℝ) / (n.choose i : ℝ)) := by
  let _ : MeasurableSpace PUnit.{u + 1} := ⊤
  have heq := bonferroni_benf_eq_of_all_univ (P := Measure.dirac PUnit.unit)
    (n := n) hr hrk (hrk.trans hkn.le)
  dsimp only at heq
  have hspec := hvalid PUnit.{u + 1} (Measure.dirac PUnit.unit) (fun _ ↦ Set.univ)
    (fun _ ↦ MeasurableSet.univ)
  have hS : sumInterProb (Measure.dirac PUnit.unit) (fun _ : Fin n ↦ Set.univ) (k + 1) =
      (n.choose (k + 1) : ℝ) := by
    rw [← integral_eventCount_choose_eq_sumInterProb (fun _ ↦ MeasurableSet.univ) (k + 1)]
    simp [eventCount_apply]
  have hSpos : (0 : ℝ) < (n.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hsum_eq : ∑ i ∈ Finset.Icc 1 r, ((k - i).choose (r - i) : ℝ) *
        ((((k + 1).choose i : ℝ) / (n.choose i : ℝ)) *
          sumInterProb (Measure.dirac PUnit.unit) (fun _ : Fin n ↦ Set.univ) (k + 1)) =
      (∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : ℝ) * (((k + 1).choose i : ℝ) / (n.choose i : ℝ))) *
        (n.choose (k + 1) : ℝ) := by
    rw [hS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rcases Nat.even_or_odd (r + k) with heven | hodd
  · have hup := hspec.2 heven
    have hpow : (-1 : ℝ) ^ (r + k + 1) = -1 := by
      obtain ⟨m, hm⟩ := heven
      rw [hm, show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [heq, hpow, neg_one_mul, ← sub_eq_add_neg, hsum_eq] at hup
    rw [hS] at hup
    have hmul : α * (n.choose (k + 1) : ℝ) ≤
        (∑ i ∈ Finset.Icc 1 r,
          ((k - i).choose (r - i) : ℝ) * (((k + 1).choose i : ℝ) / (n.choose i : ℝ))) *
          (n.choose (k + 1) : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hSpos
  · have hlo := hspec.1 hodd
    have hpow : (-1 : ℝ) ^ (r + k + 1) = 1 := by
      obtain ⟨m, hm⟩ := hodd
      rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
    rw [heq, hpow, one_mul, hsum_eq] at hlo
    rw [hS] at hlo
    have hmul : α * (n.choose (k + 1) : ℝ) ≤
        (∑ i ∈ Finset.Icc 1 r,
          ((k - i).choose (r - i) : ℝ) * (((k + 1).choose i : ℝ) / (n.choose i : ℝ))) *
          (n.choose (k + 1) : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hSpos

/-- **Section 3 Remark 2 (Galambos–Margaritescu identity, corrected sign)** (`main.tex:158-160`):
For `1 ≤ r ≤ k < n`, the coefficient $\sum_{i=1}^r \binom{k-i}{r-i}
\frac{\binom{k+1}{i}}{\binom{n}{i}}$ equals $(-1)^{r+k} \frac{\sum_{j=0}^{k-r} (-1)^j
\binom{r+j-1}{r-1} \binom{n}{r+j} - 1}{\binom{n}{k+1}}$. Note that the sign $(-1)^{r+k}$ is
missing in the printed text of `main.tex:159`. -/
theorem galambos_margaritescu_identity {n r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) (hkn : k < n) :
    ∑ i ∈ Finset.Icc 1 r,
      ((k - i).choose (r - i) : ℝ) * (((k + 1).choose i : ℝ) / (n.choose i : ℝ)) =
    (-1 : ℝ) ^ (r + k) *
      ((∑ j ∈ Finset.range (k - r + 1),
          (-1 : ℝ) ^ j * ((r + j - 1).choose (r - 1) : ℝ) * (n.choose (r + j) : ℝ) - 1) /
        (n.choose (k + 1) : ℝ)) := by
  have hrn : r ≤ n := hrk.trans hkn.le
  have h1 := indicator_ge_eq_alternating_choose (R := ℝ) hr n
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrn h)] at h1
  have hpart : Finset.Icc r n = Finset.Icc r k ∪ Finset.Icc (k + 1) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc r k) (Finset.Icc (k + 1) n) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hpart, Finset.sum_union hdisj] at h1
  have hfirst : ∑ j ∈ Finset.Icc r k,
      (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) * (n.choose j : ℝ) =
      ∑ j ∈ Finset.range (k - r + 1),
        (-1 : ℝ) ^ j * ((r + j - 1).choose (r - 1) : ℝ) * (n.choose (r + j) : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ j - r) ?_ ?_ ?_ ?_
    · intro j hj; have := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      have := (Finset.mem_Icc.mp hj₁).1; have := (Finset.mem_Icc.mp hj₂).1; omega
    · intro j hj; have := Finset.mem_range.mp hj
      exact ⟨r + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hjr : r ≤ j := (Finset.mem_Icc.mp hj).1
      rw [show r + (j - r) = j by omega]
      congr 2
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hjr
      rw [show r + (u + r) = 2 * r + u by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
        show u + r - r = u by omega]
  have htail : ∑ j ∈ Finset.Icc (k + 1) n,
      (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) * (n.choose j : ℝ) =
      (-1 : ℝ) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : ℝ) * ((n - i).choose (k - i + 1) : ℝ) := by
    have hfac : ∑ j ∈ Finset.Icc (k + 1) n,
        (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) * (n.choose j : ℝ) =
        (-1 : ℝ) ^ r * ∑ j ∈ Finset.Icc (k + 1) n,
          (-1 : ℝ) ^ j * ((j - 1).choose (r - 1) : ℝ) * (n.choose j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]; ring
    rw [hfac, alternating_choose_tail_eq n hr hrk, ← mul_assoc, ← pow_add,
      show r + (k + 1) = r + k + 1 by omega]
  rw [hfirst, htail] at h1
  have hS_pos : (0 : ℝ) < (n.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hdiv : ∑ i ∈ Finset.Icc 1 r,
      ((k - i).choose (r - i) : ℝ) * (((k + 1).choose i : ℝ) / (n.choose i : ℝ)) =
      (∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : ℝ) * ((n - i).choose (k - i + 1) : ℝ)) /
        (n.choose (k + 1) : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir := (Finset.mem_Icc.mp hi).2
    have hni_pos : (0 : ℝ) < (n.choose i : ℝ) := by
      exact_mod_cast Nat.choose_pos (hir.trans hrn)
    have hmul : (n.choose (k + 1) : ℝ) * ((k + 1).choose i : ℝ) =
        (n.choose i : ℝ) * ((n - i).choose (k - i + 1) : ℝ) := by
      have heq : k - i + 1 = k + 1 - i := by omega
      rw [heq]
      exact_mod_cast Nat.choose_mul (by omega : i ≤ k + 1)
    rw [mul_div_assoc', eq_div_iff hS_pos.ne']
    calc
      ((k - i).choose (r - i) : ℝ) * ((k + 1).choose i : ℝ) / (n.choose i : ℝ) *
          (n.choose (k + 1) : ℝ)
        = ((k - i).choose (r - i) : ℝ) *
            (((n.choose (k + 1) : ℝ) * ((k + 1).choose i : ℝ)) / (n.choose i : ℝ)) := by ring
      _ = ((k - i).choose (r - i) : ℝ) *
            (((n.choose i : ℝ) * ((n - i).choose (k - i + 1) : ℝ)) / (n.choose i : ℝ)) := by
            rw [hmul]
      _ = ((k - i).choose (r - i) : ℝ) * ((n - i).choose (k - i + 1) : ℝ) := by
            rw [mul_div_cancel_left₀ _ hni_pos.ne']
  rw [hdiv]
  have hpow2 : (-1 : ℝ) ^ (r + k) * (-1 : ℝ) ^ (r + k + 1) = -1 := by
    rw [← pow_add, show r + k + (r + k + 1) = 2 * (r + k) + 1 by omega, pow_succ, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hpow_mul : (-1 : ℝ) ^ (r + k) * (-1 : ℝ) ^ (r + k) = 1 := by
    rw [← pow_add, show r + k + (r + k) = 2 * (r + k) by omega, pow_mul, neg_one_sq, one_pow]
  have hrel : (-1 : ℝ) ^ (r + k) *
      (∑ j ∈ Finset.range (k - r + 1),
          (-1 : ℝ) ^ j * ((r + j - 1).choose (r - 1) : ℝ) * (n.choose (r + j) : ℝ) - 1) =
      ∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : ℝ) * ((n - i).choose (k - i + 1) : ℝ) := by
    have h1' : (∑ j ∈ Finset.range (k - r + 1),
        (-1 : ℝ) ^ j * ((r + j - 1).choose (r - 1) : ℝ) * (n.choose (r + j) : ℝ) - 1) =
        -((-1 : ℝ) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
          ((k - i).choose (r - i) : ℝ) * ((n - i).choose (k - i + 1) : ℝ)) := by
      linear_combination -h1
    rw [h1']
    calc
      (-1 : ℝ) ^ (r + k) * -((-1 : ℝ) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
          ((k - i).choose (r - i) : ℝ) * ((n - i).choose (k - i + 1) : ℝ))
        = -((-1 : ℝ) ^ (r + k) * (-1 : ℝ) ^ (r + k + 1)) * ∑ i ∈ Finset.Icc 1 r,
            ((k - i).choose (r - i) : ℝ) * ((n - i).choose (k - i + 1) : ℝ) := by ring
      _ = ∑ i ∈ Finset.Icc 1 r,
            ((k - i).choose (r - i) : ℝ) * ((n - i).choose (k - i + 1) : ℝ) := by
            rw [hpow2]; ring
  rw [← hrel]
  ring

/-- Counterexample witness showing the printed Galambos–Margaritescu expression without `(-1)^(r+k)`
has the opposite sign at `n = 3, r = 1, k = 2` (where `r + k = 3` is odd). -/
theorem galambos_margaritescu_printed_sign_counterexample :
    (∑ i ∈ Finset.Icc 1 1,
        ((2 - i).choose (1 - i) : ℝ) * (((2 + 1).choose i : ℝ) / ((3 : ℕ).choose i : ℝ))) = 1 ∧
      ((∑ j ∈ Finset.range (2 - 1 + 1),
          (-1 : ℝ) ^ j * ((1 + j - 1).choose (1 - 1) : ℝ) * ((3 : ℕ).choose (1 + j) : ℝ) - 1) /
        ((3 : ℕ).choose (2 + 1) : ℝ)) = -1 := by
  norm_num [Finset.sum_Icc_succ_top, Finset.sum_range_succ]

end Lemma3AndTheorem3

section TailMaxBounds

private lemma choose_sub_eq_card_powersetCard_tail {n : ℕ} (S : Finset (Fin n))
    {k i : ℕ} (_hi : 1 ≤ i) (hik : i ≤ k) :
    (S.card - i).choose (k + 1 - i) =
      (((Finset.univ : Finset (Fin n)).powersetCard (k + 1 - i)).filter
        fun R ↦ (R ⊆ S) ∧ ∃ T ∈ tailTuples R i, T ⊆ S).card := by
  classical
  set m := k + 1 - i
  have hm_pos : 1 ≤ m := by omega
  have hS : (S.card - i).choose m =
      (Finset.univ.filter fun R : Finset (Fin n) ↦
        R.card = m ∧ R ⊆ S ∧ i ≤ (S.filter fun t ↦ ∀ r ∈ R, r < t).card).card := by
    let S' : Finset (Fin n) := S.filter fun r ↦ i ≤ (S.filter fun t ↦ r < t).card
    have hcard_S' : S'.card = S.card - i := by
      -- Map each element of S to its rank among S via orderIsoOfFin
      let e := S.orderIsoOfFin (rfl : S.card = S.card)
      have heq : S' = (Finset.univ.filter fun j : Fin S.card ↦ (j : ℕ) + i < S.card).image
          (fun j ↦ (e j : Fin n)) := by
        ext x
        simp only [S', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxS, hcnt⟩
          let j := e.symm ⟨x, hxS⟩
          have hjx : (e j : Fin n) = x := by simp [j]
          refine ⟨j, ?_, hjx⟩
          have hmap : (S.filter fun t ↦ x < t).card =
              (Finset.univ.filter fun j' : Fin S.card ↦ j < j').card := by
            refine Finset.card_bij (fun t ht ↦ e.symm ⟨t, (Finset.mem_filter.mp ht).1⟩)
              ?_ ?_ ?_
            · intro t ht
              have htx : x < t := (Finset.mem_filter.mp ht).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← e.lt_iff_lt, OrderIso.apply_symm_apply]
              simpa [j, hjx] using htx
            · intro t₁ ht₁ t₂ ht₂ h
              have := congrArg (fun a ↦ (e a : Fin n)) h
              simpa using this
            · intro j' hj'
              have hjj' : j < j' := (Finset.mem_filter.mp hj').2
              refine ⟨(e j' : Fin n), Finset.mem_filter.mpr ⟨(e j').2, ?_⟩, by simp⟩
              rw [← hjx]
              exact e.strictMono hjj'
          have hfin : (Finset.univ.filter fun j' : Fin S.card ↦ j < j').card =
              S.card - 1 - (j : ℕ) := by
            have hbi : Finset.univ.filter (fun j' : Fin S.card ↦ j < j') =
                Finset.Ioi j := by ext a; simp
            rw [hbi, Fin.card_Ioi]
          rw [hmap, hfin] at hcnt
          omega
        · rintro ⟨j, hj, rfl⟩
          refine ⟨(e j).2, ?_⟩
          have hmap : (S.filter fun t ↦ (e j : Fin n) < t).card =
              (Finset.univ.filter fun j' : Fin S.card ↦ j < j').card := by
            refine Finset.card_bij (fun t ht ↦ e.symm ⟨t, (Finset.mem_filter.mp ht).1⟩)
              ?_ ?_ ?_
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← e.lt_iff_lt, OrderIso.apply_symm_apply]
              exact (Finset.mem_filter.mp ht).2
            · intro t₁ ht₁ t₂ ht₂ h
              have := congrArg (fun a ↦ (e a : Fin n)) h
              simpa using this
            · intro j' hj'
              refine ⟨(e j' : Fin n), Finset.mem_filter.mpr
                ⟨(e j').2, e.strictMono (Finset.mem_filter.mp hj').2⟩, by simp⟩
          have hfin : (Finset.univ.filter fun j' : Fin S.card ↦ j < j').card =
              S.card - 1 - (j : ℕ) := by
            have hbi : Finset.univ.filter (fun j' : Fin S.card ↦ j < j') =
                Finset.Ioi j := by ext a; simp
            rw [hbi, Fin.card_Ioi]
          rw [hmap, hfin]
          omega
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ e.injective (Subtype.ext h))]
      have hbi : Finset.univ.filter (fun j : Fin S.card ↦ (j : ℕ) + i < S.card) =
          Finset.univ.filter (fun j : Fin S.card ↦ (j : ℕ) < S.card - i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbi]
      have him : (Finset.univ.filter fun j : Fin S.card ↦ (j : ℕ) < S.card - i).card =
          S.card - i := by
        calc
          (Finset.univ.filter fun j : Fin S.card ↦ (j : ℕ) < S.card - i).card
            = (Finset.univ : Finset (Fin (S.card - i))).card := by
                refine Finset.card_bij (fun (b : Fin S.card) hb ↦
                    ⟨b.1, (Finset.mem_filter.mp hb).2⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun a b _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                  (fun a _ ↦ ⟨Fin.castLE (Nat.sub_le S.card i) a,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Fin.ext rfl⟩)
          _ = S.card - i := Finset.card_fin (S.card - i)
      exact him
    rw [← hcard_S', ← Finset.card_powersetCard]
    congr 1
    ext R
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hRS', hcard⟩
      have hRS : R ⊆ S := fun r hr ↦ (Finset.mem_filter.mp (hRS' hr)).1
      refine ⟨hcard, hRS, ?_⟩
      obtain ⟨rmax, hrmax, hmax_le⟩ := Finset.exists_max_image R id
        (Finset.card_pos.mp (by omega))
      have hrmem := Finset.mem_filter.mp (hRS' hrmax)
      refine le_trans hrmem.2 (Finset.card_le_card fun t ht ↦ ?_)
      simp only [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, fun r hr ↦ lt_of_le_of_lt (hmax_le r hr) ht.2⟩
    · rintro ⟨hcard, hRS, hcnt⟩
      refine ⟨fun r hr ↦ Finset.mem_filter.mpr
        ⟨hRS hr, le_trans hcnt (Finset.card_le_card fun t ht ↦ ?_)⟩, hcard⟩
      simp only [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, ht.2 r hr⟩
  rw [hS]
  congr 1
  ext R
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hcard, hRS, hcnt⟩
    refine ⟨⟨Finset.subset_univ R, hcard⟩, hRS, ?_⟩
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcnt
    exact ⟨T, mem_tailTuples_iff.mpr ⟨fun t ht r hr ↦ (Finset.mem_filter.mp (hTsub ht)).2 r hr,
      hTcard⟩, fun t ht ↦ (Finset.mem_filter.mp (hTsub ht)).1⟩
  · rintro ⟨⟨_, hcard⟩, hRS, T, hT, hTS⟩
    refine ⟨hcard, hRS, ?_⟩
    rw [← (mem_tailTuples_iff.mp hT).2]
    exact Finset.card_le_card fun t ht ↦
      Finset.mem_filter.mpr ⟨hTS ht, (mem_tailTuples_iff.mp hT).1 t ht⟩

/-- **Equation (`eq:r_max`) identity** (`main.tex:184-187`): For `1 ≤ i ≤ k`,
$$\mathbb{E}\!\left[\binom{X - i}{k + 1 - i}\right] =
  \sum_{|R| = k + 1 - i} P\!\left(\bigcup_{T \in T(R)} \bigcap_{a \in R \cup T} A_a\right).$$ -/
theorem expected_sub_choose_eq_sum_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {k i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    ∫ ω, (Nat.choose (eventCount A ω - i) (k + 1 - i) : ℝ) ∂P =
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1 - i),
        P.real (⋃ T ∈ tailTuples R i, ⋂ a ∈ R ∪ T, A a) := by
  classical
  have hid : ∀ ω, (Nat.choose (eventCount A ω - i) (k + 1 - i) : ℝ) =
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1 - i),
        (⋃ T ∈ tailTuples R i, ⋂ a ∈ R ∪ T, A a).indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    let S : Finset (Fin n) := Finset.univ.filter fun a ↦ ω ∈ A a
    have hcard : S.card = eventCount A ω := by
      rw [eventCount_apply, Finset.card_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : ω ∈ A a <;> simp [h]
    have hpow := choose_sub_eq_card_powersetCard_tail S hi hik
    rw [hcard] at hpow
    rw [hpow, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    have hiff : ((R ⊆ S) ∧ ∃ T ∈ tailTuples R i, T ⊆ S) ↔
        ω ∈ ⋃ T ∈ tailTuples R i, ⋂ a ∈ R ∪ T, A a := by
      simp only [Set.mem_iUnion, Set.mem_iInter, Finset.mem_union, Finset.subset_iff, S,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hRS, T, hT, hTS⟩
        exact ⟨T, hT, fun a ha ↦ ha.elim (fun haR ↦ hRS haR) (fun haT ↦ hTS haT)⟩
      · rintro ⟨T, hT, hAT⟩
        exact ⟨fun a ha ↦ hAT a (Or.inl ha), T, hT, fun a ha ↦ hAT a (Or.inr ha)⟩
    simp only [Set.indicator_apply, Pi.one_apply]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp
  simp_rw [hid]
  have hm : ∀ R ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1 - i),
      MeasurableSet (⋃ T ∈ tailTuples R i, ⋂ a ∈ R ∪ T, A a) := fun R _ ↦
    Finset.measurableSet_biUnion (tailTuples R i) fun T _ ↦
      Finset.measurableSet_biInter (R ∪ T) fun a _ ↦ hA a
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun R hR ↦ ?_
    simpa only [Pi.one_def] using integral_indicator_one (hm R hR)
  · intro R hR
    exact (integrable_const (1 : ℝ)).indicator (hm R hR)

/-- **Equation (`eq:r_max`) inequality** (`main.tex:188-192`): For `1 ≤ i ≤ k`,
$$\mathbb{E}\!\left[\binom{X - i}{k + 1 - i}\right] \ge
  \sum_{|R| = k + 1 - i} \max_{T \in T(R)} P\!\left(\bigcap_{a \in R \cup T} A_a\right).$$ -/
theorem expected_sub_choose_ge_tailMaxInterSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {k i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    tailMaxInterSum P A k i ≤
      ∫ ω, (Nat.choose (eventCount A ω - i) (k + 1 - i) : ℝ) ∂P := by
  rw [expected_sub_choose_eq_sum_union hA hi hik, tailMaxInterSum_def]
  refine Finset.sum_le_sum fun R _ ↦ ?_
  rw [tailMaxInterProb_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    intro T hT
    refine measureReal_mono (Set.subset_biUnion_of_mem (u := fun T ↦ ⋂ a ∈ R ∪ T, A a) hT)
      (measure_ne_top P _)
  · exact measureReal_nonneg

/-- **Theorem 4 (Lower bound, `r + k` odd)** (`thm:r_max`, `main.tex:196-202`):
For `1 ≤ r ≤ k`, when `r + k` is odd,
$$P(X \ge r) \ge \sum_{j=r}^k (-1)^{r+j} \binom{j-1}{r-1} S_j
  + \sum_{i=1}^r \binom{k-i}{r-i} \mathrm{tailMaxInterSum}\,P\,A\,k\,i.$$ -/
theorem bonferroni_tailMax_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) (hodd : Odd (r + k)) :
    bonferroniPartialSum P A r k +
      ∑ i ∈ Finset.Icc 1 r, ((k - i).choose (r - i) : ℝ) * tailMaxInterSum P A k i ≤
      P.real {ω | r ≤ eventCount A ω} := by
  rw [prob_eventCount_ge_eq_partial_add_remainder hA hr hrk]
  have hpow : (-1 : ℝ) ^ (r + k + 1) = 1 := by
    obtain ⟨m, hm⟩ := hodd
    rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
  rw [hpow, one_mul]
  refine add_le_add (le_rfl) (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_mem := Finset.mem_Icc.mp hi
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have heq : k - i + 1 = k + 1 - i := by omega
  rw [heq]
  exact expected_sub_choose_ge_tailMaxInterSum hA hi_mem.1 (hi_mem.2.trans hrk)

/-- **Theorem 4 (Upper bound, `r + k` even)** (`thm:r_max`, `main.tex:196-207`):
For `1 ≤ r ≤ k`, when `r + k` is even,
$$P(X \ge r) \le \sum_{j=r}^k (-1)^{r+j} \binom{j-1}{r-1} S_j
  - \sum_{i=1}^r \binom{k-i}{r-i} \mathrm{tailMaxInterSum}\,P\,A\,k\,i.$$ -/
theorem bonferroni_tailMax_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) (heven : Even (r + k)) :
    P.real {ω | r ≤ eventCount A ω} ≤
      bonferroniPartialSum P A r k -
        ∑ i ∈ Finset.Icc 1 r, ((k - i).choose (r - i) : ℝ) * tailMaxInterSum P A k i := by
  rw [prob_eventCount_ge_eq_partial_add_remainder hA hr hrk]
  have hpow : (-1 : ℝ) ^ (r + k + 1) = -1 := by
    obtain ⟨m, hm⟩ := heven
    rw [hm, show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow, neg_one_mul, sub_eq_add_neg]
  refine add_le_add (le_rfl) (neg_le_neg (Finset.sum_le_sum fun i hi ↦ ?_))
  have hi_mem := Finset.mem_Icc.mp hi
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have heq : k - i + 1 = k + 1 - i := by omega
  rw [heq]
  exact expected_sub_choose_ge_tailMaxInterSum hA hi_mem.1 (hi_mem.2.trans hrk)

end TailMaxBounds

end Papers.arxiv_2505_12243
