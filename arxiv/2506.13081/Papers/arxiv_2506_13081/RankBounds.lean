module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamolidin K. Abdurakhmanov, "The
   Combinatorial Rank of Subsets: Metric Density in Finite Hamming Spaces", arXiv:2506.13081
   (v1), https://arxiv.org/abs/2506.13081v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13081.Preliminaries

/-!
# Section 3: Upper and Lower Bounds for Combinatorial Rank

This module formalizes Section 3 of Jamolidin K. Abdurakhmanov,
*The Combinatorial Rank of Subsets: Metric Density in Finite Hamming Spaces*, `arXiv:2506.13081v1`:

- **Theorem 3.1 (`\label{thm:main}`, Main Bounds)**: for any subset $A \subseteq E_q^n$ with
  $m = |A| \ge 2$:
  1. If $m / q \ge 1$ and $q \ge 2$:
     $$\frac{2 q D_A}{(q - 1) m^2} \le R(A) \le \frac{D_A}{m - 1}.$$
  2. If $m / q < 1$ and $q > 2$:
     $$\frac{2 (q - 2) D_A}{(m^2 - 2)(q - 2) - (m - 2)^2} \le R(A) \le \frac{D_A}{m - 1}.$$
  Formalized both in real-valued fractional form (`rank_bounds_ge`, `rank_bounds_lt`,
  `main_rank_bounds`) and in division-free natural-number form (`rank_mul_sub_one_le_distanceSum`,
  `two_mul_q_mul_distanceSum_le`, `two_mul_q_sub_two_mul_distanceSum_le`), along with the
  ordered-sum counterparts (`rank_bounds_ordered_ge`, `rank_bounds_ordered_lt`).
- **Example 3.2 (Tightness of bounds)**:
  1. $A = \{(0,0,0,0), (0,1,1,1)\} \subseteq E_2^4$: $|A| = 2$, $R(A) = 3$, $D_A = 3$, and both
     bounds in Theorem 3.1(1) equal $3 = R(A)$ (`tightness_example_one`).
  2. $A = \{(0,0,0), (0,2,2)\} \subseteq E_3^3$: $|A| = 2$, $R(A) = 2$, $D_A = 2$, and both
     bounds in Theorem 3.1(2) equal $2 = R(A)$ (`tightness_example_two`).
- **Compiling counterexamples for ordered-pair sum (`orderedDistanceSum_counterexample`,
  `orderedDistanceSum_counterexample_lt`)**:
  1. On `tightnessEx1 : Finset (Fin 4 → Fin 2)` ($|A| = 2$, $q = 2$, $R(A) = 3$),
     `orderedDistanceSum tightnessEx1 = 6`, so the Theorem 3.1(1) lower-bound expression with
     `orderedDistanceSum` evaluates to $6 \not\le 3 = R(A)$.
  2. On `tightnessEx2 : Finset (Fin 3 → Fin 3)` ($|A| = 2$, $q = 3$, $R(A) = 2$),
     `orderedDistanceSum tightnessEx2 = 4`, so the Theorem 3.1(2) lower-bound expression with
     `orderedDistanceSum` evaluates to $4 \not\le 2 = R(A)$ (see `README.md#formalization-notes`).

## Source correspondence

* `main.tex` (`arXiv:2506.13081v1`, Section 3 `\label{sec:bounds}`):
  - `\label{thm:main}`: `rank_bounds_ge`, `rank_bounds_lt`, `main_rank_bounds`,
    `rank_mul_sub_one_le_distanceSum`, `two_mul_q_mul_distanceSum_le`,
    `two_mul_q_sub_two_mul_distanceSum_le`.
  - Example 3.2: `tightnessEx1`, `tightnessEx2`, `tightness_example_one`,
    `tightness_example_two`.

## Formalization Notes

See `README.md#formalization-notes`, `orderedDistanceSum_counterexample`, and
`orderedDistanceSum_counterexample_lt`.
-/

public section

namespace Papers.arxiv_2506_13081

open Finset Function

/-- Division-free upper bound on combinatorial rank:
`rank A * (A.card - 1) ≤ distanceSum A`. -/
theorem rank_mul_sub_one_le_distanceSum {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    rank A * (A.card - 1) ≤ distanceSum A := by
  rw [rank_def, distanceSum_def]
  exact TauCeti.combinatorialRank_mul_sub_one_le_pairwiseHammingDistSum A

/-- Division-free general lower bound on combinatorial rank:
`2 * q * distanceSum A ≤ rank A * ((q - 1) * A.card ^ 2)`. -/
theorem two_mul_q_mul_distanceSum_le {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    2 * q * distanceSum A ≤ rank A * ((q - 1) * A.card ^ 2) := by
  rw [rank_def, distanceSum_def]
  simpa using TauCeti.two_mul_card_mul_pairwiseHammingDistSum_le A

/-- Division-free small-subset lower bound on combinatorial rank:
for `2 ≤ A.card`, `A.card < q`, and `2 < q`,
`2 * (q - 2) * distanceSum A ≤ rank A * ((A.card ^ 2 - 2) * (q - 2) - (A.card - 2) ^ 2)`. -/
theorem two_mul_q_sub_two_mul_distanceSum_le {n q : ℕ} (A : Finset (Fin n → Fin q))
    (hm : 2 ≤ A.card) (hmq : A.card < q) (hq : 2 < q) :
    2 * (q - 2) * distanceSum A ≤
      rank A * ((A.card ^ 2 - 2) * (q - 2) - (A.card - 2) ^ 2) := by
  rw [rank_def, distanceSum_def]
  have hmq' : A.card < Fintype.card (Fin q) := by simpa using hmq
  have hq' : 2 < Fintype.card (Fin q) := by simpa using hq
  simpa using TauCeti.two_mul_sub_two_mul_pairwiseHammingDistSum_le A hm hmq' hq'

/-- Real-valued bounds on combinatorial rank in the large-subset regime ($m = |A| \ge 2$,
$q \ge 2$, and $m / q \ge 1$):
$$\frac{2 q D_A}{(q - 1) m^2} \le R(A) \le \frac{D_A}{m - 1}.$$ -/
theorem rank_bounds_ge {n q : ℕ} (A : Finset (Fin n → Fin q)) (hm : 2 ≤ A.card)
    (hq : 2 ≤ q) (hmq : 1 ≤ (A.card : ℝ) / (q : ℝ)) :
    (2 * (q : ℝ) * (distanceSum A : ℝ)) / (((q : ℝ) - 1) * (A.card : ℝ) ^ 2) ≤ (rank A : ℝ) ∧
      (rank A : ℝ) ≤ (distanceSum A : ℝ) / ((A.card : ℝ) - 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqm : (q : ℝ) ≤ (A.card : ℝ) := (one_le_div hq_pos).mp hmq
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hm_pos : 1 ≤ A.card := by
    have : (1 : ℝ) ≤ (A.card : ℝ) := by linarith
    exact_mod_cast this
  rw [rank_def, distanceSum_def]
  have hq' : 2 ≤ Fintype.card (Fin q) := by simpa using hq
  refine ⟨?_, TauCeti.combinatorialRank_le_div_real A hm⟩
  simpa using TauCeti.div_le_combinatorialRank_ge_real A hm_pos hq'

/-- Real-valued bounds on combinatorial rank in the small-subset regime ($m = |A| \ge 2$,
$q > 2$, and $m / q < 1$):
$$\frac{2 (q - 2) D_A}{(m^2 - 2)(q - 2) - (m - 2)^2} \le R(A) \le \frac{D_A}{m - 1}.$$ -/
theorem rank_bounds_lt {n q : ℕ} (A : Finset (Fin n → Fin q)) (hm : 2 ≤ A.card)
    (hq : 2 < q) (hmq : (A.card : ℝ) / (q : ℝ) < 1) :
    (2 * ((q : ℝ) - 2) * (distanceSum A : ℝ)) /
        (((A.card : ℝ) ^ 2 - 2) * ((q : ℝ) - 2) - ((A.card : ℝ) - 2) ^ 2) ≤ (rank A : ℝ) ∧
      (rank A : ℝ) ≤ (distanceSum A : ℝ) / ((A.card : ℝ) - 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hmq_nat : A.card < q := by
    have hreal : (A.card : ℝ) < (q : ℝ) := (div_lt_one hq_pos).mp hmq
    exact_mod_cast hreal
  rw [rank_def, distanceSum_def]
  have hmq' : A.card < Fintype.card (Fin q) := by simpa using hmq_nat
  have hq' : 2 < Fintype.card (Fin q) := by simpa using hq
  refine ⟨?_, TauCeti.combinatorialRank_le_div_real A hm⟩
  simpa using TauCeti.div_le_combinatorialRank_lt_real A hm hmq' hq'

/-- Unified real-valued bounds on combinatorial rank covering both $m / q \ge 1$ ($q \ge 2$) and
$m / q < 1$ ($q > 2$) for any subset $A \subseteq E_q^n$ with $m = |A| \ge 2$. -/
theorem main_rank_bounds {n q : ℕ} (A : Finset (Fin n → Fin q)) (hm : 2 ≤ A.card) :
    ((1 ≤ (A.card : ℝ) / (q : ℝ) → 2 ≤ q →
      (2 * (q : ℝ) * (distanceSum A : ℝ)) / (((q : ℝ) - 1) * (A.card : ℝ) ^ 2) ≤ (rank A : ℝ) ∧
        (rank A : ℝ) ≤ (distanceSum A : ℝ) / ((A.card : ℝ) - 1)) ∧
    ((A.card : ℝ) / (q : ℝ) < 1 → 2 < q →
      (2 * ((q : ℝ) - 2) * (distanceSum A : ℝ)) /
          (((A.card : ℝ) ^ 2 - 2) * ((q : ℝ) - 2) - ((A.card : ℝ) - 2) ^ 2) ≤ (rank A : ℝ) ∧
        (rank A : ℝ) ≤ (distanceSum A : ℝ) / ((A.card : ℝ) - 1))) :=
  ⟨fun hmq hq ↦ rank_bounds_ge A hm hq hmq, fun hmq hq ↦ rank_bounds_lt A hm hq hmq⟩

/-- Ordered-pair distance sum counterpart of the large-subset rank bounds (where the numerator
carries $q$ rather than $2q$ because `orderedDistanceSum A = 2 * distanceSum A`). -/
theorem rank_bounds_ordered_ge {n q : ℕ} (A : Finset (Fin n → Fin q)) (hm : 2 ≤ A.card)
    (hq : 2 ≤ q) (hmq : 1 ≤ (A.card : ℝ) / (q : ℝ)) :
    ((q : ℝ) * (orderedDistanceSum A : ℝ)) / (((q : ℝ) - 1) * (A.card : ℝ) ^ 2) ≤ (rank A : ℝ) ∧
      (rank A : ℝ) ≤ (orderedDistanceSum A : ℝ) / (2 * ((A.card : ℝ) - 1)) := by
  have h := rank_bounds_ge A hm hq hmq
  have hord : (orderedDistanceSum A : ℝ) = 2 * (distanceSum A : ℝ) := by
    exact_mod_cast (two_mul_distanceSum_eq_orderedDistanceSum A).symm
  rw [hord]
  constructor
  · have heq : (q : ℝ) * (2 * (distanceSum A : ℝ)) = 2 * (q : ℝ) * (distanceSum A : ℝ) := by ring
    rw [heq]
    exact h.1
  · have hm_pos : (0 : ℝ) < (A.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hm
      linarith
    have heq : (2 * (distanceSum A : ℝ)) / (2 * ((A.card : ℝ) - 1)) =
        (distanceSum A : ℝ) / ((A.card : ℝ) - 1) := by
      field_simp [hm_pos.ne']
    rw [heq]
    exact h.2

/-- Ordered-pair distance sum counterpart of the small-subset rank bounds (where the numerator
carries $q - 2$ rather than $2(q - 2)$ because `orderedDistanceSum A = 2 * distanceSum A`). -/
theorem rank_bounds_ordered_lt {n q : ℕ} (A : Finset (Fin n → Fin q)) (hm : 2 ≤ A.card)
    (hq : 2 < q) (hmq : (A.card : ℝ) / (q : ℝ) < 1) :
    (((q : ℝ) - 2) * (orderedDistanceSum A : ℝ)) /
        (((A.card : ℝ) ^ 2 - 2) * ((q : ℝ) - 2) - ((A.card : ℝ) - 2) ^ 2) ≤ (rank A : ℝ) ∧
      (rank A : ℝ) ≤ (orderedDistanceSum A : ℝ) / (2 * ((A.card : ℝ) - 1)) := by
  have h := rank_bounds_lt A hm hq hmq
  have hord : (orderedDistanceSum A : ℝ) = 2 * (distanceSum A : ℝ) := by
    exact_mod_cast (two_mul_distanceSum_eq_orderedDistanceSum A).symm
  rw [hord]
  constructor
  · have heq : ((q : ℝ) - 2) * (2 * (distanceSum A : ℝ)) =
        2 * ((q : ℝ) - 2) * (distanceSum A : ℝ) := by ring
    rw [heq]
    exact h.1
  · have hm_pos : (0 : ℝ) < (A.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hm
      linarith
    have heq : (2 * (distanceSum A : ℝ)) / (2 * ((A.card : ℝ) - 1)) =
        (distanceSum A : ℝ) / ((A.card : ℝ) - 1) := by
      field_simp [hm_pos.ne']
    rw [heq]
    exact h.2

/-- Explicit binary tightness witness $A = \{(0,0,0,0), (0,1,1,1)\} \subseteq E_2^4$. -/
def tightnessEx1 : Finset (Fin 4 → Fin 2) :=
  {![0, 0, 0, 0], ![0, 1, 1, 1]}

/-- Definitional expansion of `tightnessEx1`. -/
theorem tightnessEx1_def : tightnessEx1 = {![0, 0, 0, 0], ![0, 1, 1, 1]} := by rfl

/-- Explicit ternary tightness witness $A = \{(0,0,0), (0,2,2)\} \subseteq E_3^3$. -/
def tightnessEx2 : Finset (Fin 3 → Fin 3) :=
  {![0, 0, 0], ![0, 2, 2]}

/-- Definitional expansion of `tightnessEx2`. -/
theorem tightnessEx2_def : tightnessEx2 = {![0, 0, 0], ![0, 2, 2]} := by rfl

/-- Exact tightness in regime $m / q \ge 1$: `tightnessEx1` has $|A| = 2$, $R(A) = 3$, $D_A = 3$,
and both the lower and upper bounds equal $3$. -/
theorem tightness_example_one :
    tightnessEx1.card = 2 ∧
      rank tightnessEx1 = 3 ∧
      distanceSum tightnessEx1 = 3 ∧
      (2 * (2 : ℝ) * (distanceSum tightnessEx1 : ℝ)) /
          (((2 : ℝ) - 1) * (tightnessEx1.card : ℝ) ^ 2) = (rank tightnessEx1 : ℝ) ∧
      (distanceSum tightnessEx1 : ℝ) / ((tightnessEx1.card : ℝ) - 1) =
        (rank tightnessEx1 : ℝ) := by
  have hcard : tightnessEx1.card = 2 := by decide
  have hrank : rank tightnessEx1 = 3 := by
    rw [rank_def, TauCeti.combinatorialRank_eq_card_filter]
    decide
  have hdist : distanceSum tightnessEx1 = 3 := by
    rw [distanceSum_def]
    have h2 : TauCeti.pairwiseHammingDistSum tightnessEx1 = 3 := by
      have hord : 2 * TauCeti.pairwiseHammingDistSum tightnessEx1 = 6 := by
        rw [TauCeti.two_mul_pairwiseHammingDistSum]
        decide
      omega
    exact h2
  refine ⟨hcard, hrank, hdist, ?_, ?_⟩
  · rw [hcard, hrank, hdist]
    norm_num
  · rw [hcard, hrank, hdist]
    norm_num

/-- Exact tightness in regime $m / q < 1$: `tightnessEx2` has $|A| = 2$, $R(A) = 2$, $D_A = 2$,
and both the lower and upper bounds equal $2$. -/
theorem tightness_example_two :
    tightnessEx2.card = 2 ∧
      rank tightnessEx2 = 2 ∧
      distanceSum tightnessEx2 = 2 ∧
      (2 * ((3 : ℝ) - 2) * (distanceSum tightnessEx2 : ℝ)) /
          (((tightnessEx2.card : ℝ) ^ 2 - 2) * ((3 : ℝ) - 2) -
            ((tightnessEx2.card : ℝ) - 2) ^ 2) = (rank tightnessEx2 : ℝ) ∧
      (distanceSum tightnessEx2 : ℝ) / ((tightnessEx2.card : ℝ) - 1) =
        (rank tightnessEx2 : ℝ) := by
  have hcard : tightnessEx2.card = 2 := by decide
  have hrank : rank tightnessEx2 = 2 := by
    rw [rank_def, TauCeti.combinatorialRank_eq_card_filter]
    decide
  have hdist : distanceSum tightnessEx2 = 2 := by
    rw [distanceSum_def]
    have h2 : TauCeti.pairwiseHammingDistSum tightnessEx2 = 2 := by
      have hord : 2 * TauCeti.pairwiseHammingDistSum tightnessEx2 = 4 := by
        rw [TauCeti.two_mul_pairwiseHammingDistSum]
        decide
      omega
    exact h2
  refine ⟨hcard, hrank, hdist, ?_, ?_⟩
  · rw [hcard, hrank, hdist]
    norm_num
  · rw [hcard, hrank, hdist]
    norm_num

/-- Disproof of the ordered-pair distance sum lower bound: `tightnessEx1 : Finset (Fin 4 → Fin 2)`
satisfies $n = 4 \ge 2$, $q = 2 \ge 2$, $|A| = 2 \ge 2$, and $|A|/q = 1 \ge 1$, yet under the
ordered-pair distance sum (`orderedDistanceSum tightnessEx1 = 6`), the expression
$\frac{2 q D_A^{\mathrm{ord}}}{(q - 1) m^2}$ evaluates to $6 \not\le 3 = R(A)$. -/
theorem orderedDistanceSum_counterexample :
    2 ≤ tightnessEx1.card ∧
      1 ≤ (tightnessEx1.card : ℝ) / (2 : ℝ) ∧
      orderedDistanceSum tightnessEx1 = 6 ∧
      rank tightnessEx1 = 3 ∧
      ¬ ((2 * (2 : ℝ) * (orderedDistanceSum tightnessEx1 : ℝ)) /
          (((2 : ℝ) - 1) * (tightnessEx1.card : ℝ) ^ 2) ≤ (rank tightnessEx1 : ℝ)) := by
  have hcard : tightnessEx1.card = 2 := by decide
  have hrank : rank tightnessEx1 = 3 := by
    rw [rank_def, TauCeti.combinatorialRank_eq_card_filter]
    decide
  have hord : orderedDistanceSum tightnessEx1 = 6 := by
    rw [orderedDistanceSum_def, TauCeti.orderedHammingDistSum_def]
    decide
  refine ⟨by omega, ?_, hord, hrank, ?_⟩
  · rw [hcard]
    norm_num
  · rw [hcard, hrank, hord]
    norm_num

/-- Disproof of the small-subset ordered-pair distance sum lower bound:
`tightnessEx2 : Finset (Fin 3 → Fin 3)` satisfies $n = 3 \ge 2$, $q = 3 > 2$, $|A| = 2 \ge 2$,
and $|A|/q = 2/3 < 1$, yet under the ordered-pair distance sum
(`orderedDistanceSum tightnessEx2 = 4`), the expression
$\frac{2 (q - 2) D_A^{\mathrm{ord}}}{(m^2 - 2)(q - 2) - (m - 2)^2}$ evaluates to
$4 \not\le 2 = R(A)$. -/
theorem orderedDistanceSum_counterexample_lt :
    2 ≤ tightnessEx2.card ∧
      (tightnessEx2.card : ℝ) / (3 : ℝ) < 1 ∧
      orderedDistanceSum tightnessEx2 = 4 ∧
      rank tightnessEx2 = 2 ∧
      ¬ ((2 * ((3 : ℝ) - 2) * (orderedDistanceSum tightnessEx2 : ℝ)) /
          (((tightnessEx2.card : ℝ) ^ 2 - 2) * ((3 : ℝ) - 2) -
            ((tightnessEx2.card : ℝ) - 2) ^ 2) ≤ (rank tightnessEx2 : ℝ)) := by
  have hcard : tightnessEx2.card = 2 := by decide
  have hrank : rank tightnessEx2 = 2 := by
    rw [rank_def, TauCeti.combinatorialRank_eq_card_filter]
    decide
  have hord : orderedDistanceSum tightnessEx2 = 4 := by
    rw [orderedDistanceSum_def, TauCeti.orderedHammingDistSum_def]
    decide
  refine ⟨by omega, ?_, hord, hrank, ?_⟩
  · rw [hcard]
    norm_num
  · rw [hcard, hrank, hord]
    norm_num

end Papers.arxiv_2506_13081

end
