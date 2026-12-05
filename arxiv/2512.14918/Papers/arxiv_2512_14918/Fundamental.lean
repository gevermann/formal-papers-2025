module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Manuilov (V. Manuilov), "Inverse semigroup of metrics on a double is fundamental",
arXiv:2512.14918v1 (2025), https://arxiv.org/abs/2512.14918v1. Original paper copyright (c) 2025
Vladimir Manuilov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.Fundamental
public import Papers.arxiv_2512_14918.OrderCriterion

/-!
# Sequence Metrics on Doubles and Fundamentality of $M(X)$

Formalization of sequence-defined metrics on a double (Eq. `\label{a}`), counterexamples on
$X = \mathbb{R}$ showing that the single-metric sandwich relation of Lemma 3 does
not hold as stated in either order (`[a][b][a]* ⪯ [a][c][a]*` or `[a][c][a]* ⪯ [a][b][a]*`), the
repaired two-metric sandwich lemma `[a₁][c][a₂]* ≺ [a₁][b][a₂]*` via diagonal sequence metrics
$a_1, a_2 \in \mathcal{M}(X)$, and Theorem 4 (`arXiv:2512.14918v1`, lines 180--277): for every
metric space $X$, the inverse semigroup $M(X)$ (`DoubleMetricQuotient X`) is fundamental
(`InverseSemigroup.IsFundamental`).

## Main declarations

- `DoubleMetric.seqMetric`: off-diagonal sequence double metric
  $a(x, y') = \inf_{n \in \mathbb{N}} (d_X(x, x_n) + d_X(y_n, y) + C)$ (Eq. `\label{a}`) from a
  metric $b \in \mathcal{M}(X)$, sequences $x, y : \mathbb{N} \to X$, and $C > 0$ satisfying
  $b(x_n, y_n') \le C$.
- `DoubleMetric.diagSeqMetric`: diagonal sequence double metric
  $a(x, y') = \inf_{n \in \mathbb{N}} (d_X(x, z_n) + d_X(z_n, y) + C)$ associated to any sequence
  $z : \mathbb{N} \to X$ and $C > 0$.
- `DoubleMetric.not_naturalLE_seqMetric_real_aca_aba`,
  `DoubleMetric.not_naturalLE_seqMetric_real_aba_aca`: counterexamples on $X = \mathbb{R}$ showing
  that neither `[a][c][a]* ⪯ [a][b][a]*` (the proof's line 231 inequality) nor
  `[a][b][a]* ⪯ [a][c][a]*` (the lemma header's line 186 inequality) holds for the single
  off-diagonal metric $a$ of Eq. `\label{a}`, even when all subsequence separation conditions in
  lines 231 and 251 are satisfied.
- `DoubleMetricQuotient.exists_strictNaturalLE_mul_pair_of_not_naturalLE`: repaired Lemma 3:
  whenever $\neg ([b] \preceq [c])$ in $M(X)$, there exist $a_1, a_2 \in M(X)$
  such that $a_1 [c] a_2^* \prec a_1 [b] a_2^*$ (`InverseSemigroup.StrictNaturalLE`).
- `DoubleMetricQuotient.isFundamental`: **Theorem 4** (`Semigroup_fundamental.tex`, lines 267--277):
  `InverseSemigroup.IsFundamental (DoubleMetricQuotient X)` for every metric space $X$.
- `DoubleMetricQuotient.isFundamental_real_witness`: joint intended-domain witness confirming that
  $M(\mathbb{R})$ is simultaneously nontrivial (`0 ≠ 1`), possesses non-idempotent elements, and is
  fundamental (with injective Munn representation `InverseSemigroup.munnRepHom`).

## Source correspondence

- `Semigroup_fundamental.tex` (`arXiv:2512.14918v1`):
  - Equation (2) (`\label{a}`, lines 180--183): `DoubleMetric.seqMetric`,
    `DoubleMetric.diagSeqMetric`.
  - Lemma 3 (`\label{main}`, lines 185--265):
    `DoubleMetricQuotient.exists_strictNaturalLE_mul_pair_of_not_naturalLE` (repaired two-metric
    version) and `DoubleMetric.not_naturalLE_seqMetric_real_aca_aba` /
    `DoubleMetric.not_naturalLE_seqMetric_real_aba_aca` (counterexamples to both orientations of
    the single-metric statement).
  - Theorem 4 (lines 267--277): `DoubleMetricQuotient.isFundamental` (with step
    $x \prec y \implies x x^* \prec y y^*$ supplied by
    `InverseSemigroup.StrictNaturalLE.mul_star_self`).

## Formalization notes

- Lemma 3 (`\label{main}`, lines 180--265) defines a single off-diagonal metric
  $a(x, y') = \inf_n (d_X(x, x_n) + d_X(y_n, y) + C)$ and states $[a][b][a]^* \prec [a][c][a]^*$
  (while line 231 concludes $[a][c][a]^* \preceq [a][b][a]^*$; in line 207 the proof substitutes
  $u = y_n$ in $d_X(y_n, u)$ simultaneously with $u = x_n$ in $b(u, v')$, conflating $x_n$ and
  $y_n$). Both single-metric orientations fail on $X = \mathbb{R}$ under all hypotheses and
  subsequence conditions of the paper (`DoubleMetric.not_naturalLE_seqMetric_real_aca_aba` and
  `DoubleMetric.not_naturalLE_seqMetric_real_aba_aca`). Replacing the single off-diagonal metric
  $a$ by two diagonal sequence metrics $a_1$ (along a separated subsequence of $x_n$) and $a_2$
  (along the corresponding subsequence of $y_n$) yields $[a_1][c][a_2]^* \prec [a_1][b][a_2]^*$,
  from which Theorem 4 follows unconditionally via $e = [a_2]^* [a_2] \in E(M(X))$. See
  `Papers/arxiv_2512_14918/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2512_14918

open Filter Set Topology

namespace DoubleMetric

section SequenceMetrics

variable {X : Type*} [MetricSpace X]

private lemma seqMetric_bddBelow (x y : ℕ → X) (C : ℝ) (u v : X) :
    BddBelow (Set.range fun n : ℕ ↦ dist u (x n) + dist (y n) v + C) :=
  ⟨C, by
    rintro _ ⟨n, rfl⟩
    linarith [dist_nonneg (x := u) (y := x n), dist_nonneg (x := y n) (y := v)]⟩

/-- Off-diagonal sequence metric
`a(u, v') = ⨅ n, (dist u (x n) + dist (y n) v + C)`, valid whenever `0 < C` and there exists a
double metric `b` with `∀ n, b.cross (x n) (y n) ≤ C`. -/
noncomputable def seqMetric (b : DoubleMetric X) (x y : ℕ → X) {C : ℝ} (hC : 0 < C)
    (hb : ∀ n : ℕ, b.cross (x n) (y n) ≤ C) : DoubleMetric X :=
  ofCross (fun u v ↦ ⨅ n : ℕ, (dist u (x n) + dist (y n) v + C)) hC
    (fun u v ↦ le_ciInf fun n ↦ by
      linarith [dist_nonneg (x := u) (y := x n), dist_nonneg (x := y n) (y := v)])
    (fun u z v ↦ by
      have hsub : (⨅ n : ℕ, (dist u (x n) + dist (y n) v + C)) - dist u z ≤
          ⨅ n : ℕ, (dist z (x n) + dist (y n) v + C) :=
        le_ciInf fun n ↦ by
          have hn := ciInf_le (seqMetric_bddBelow x y C u v) n
          linarith [dist_triangle u z (x n)]
      linarith)
    (fun u v w ↦ by
      have hsub : (⨅ n : ℕ, (dist u (x n) + dist (y n) v + C)) - dist w v ≤
          ⨅ n : ℕ, (dist u (x n) + dist (y n) w + C) :=
        le_ciInf fun n ↦ by
          have hn := ciInf_le (seqMetric_bddBelow x y C u v) n
          linarith [dist_triangle (y n) w v]
      linarith)
    (fun u z v ↦ by
      have hstep : ∀ n : ℕ,
          dist u z - (dist u (x n) + dist (y n) v + C) ≤
            ⨅ m : ℕ, (dist z (x m) + dist (y m) v + C) := fun n ↦ le_ciInf fun m ↦ by
        have h1 : dist u z ≤ dist u (x n) + dist (x n) (x m) + dist (x m) z :=
          dist_triangle4 u (x n) (x m) z
        have h2 : dist (x n) (x m) ≤
            b.cross (x n) (y n) + dist (y n) (y m) + b.cross (x m) (y m) := by
          let _ : MetricSpace (X × Bool) := b.toMetricSpace
          calc dist (x n) (x m) = dist (x n, false) (x m, false) := (b.dist_false_false _ _).symm
            _ ≤ dist (x n, false) (y n, true) + dist (y n, true) (y m, true) +
                  dist (y m, true) (x m, false) := dist_triangle4 _ _ _ _
            _ = b.cross (x n) (y n) + dist (y n) (y m) + b.cross (x m) (y m) := by
                rw [b.dist_true_true, dist_comm (y m, true) (x m, false)]; rfl
        have h3 : dist (y n) (y m) ≤ dist (y n) v + dist v (y m) := dist_triangle (y n) v (y m)
        rw [dist_comm (x m) z] at h1
        rw [dist_comm v (y m)] at h3
        linarith [hb n, hb m]
      have hstep2 : dist u z - (⨅ m : ℕ, (dist z (x m) + dist (y m) v + C)) ≤
          ⨅ n : ℕ, (dist u (x n) + dist (y n) v + C) :=
        le_ciInf fun n ↦ by linarith [hstep n]
      linarith)
    (fun u v w ↦ by
      have hstep : ∀ n : ℕ,
          dist v w - (dist u (x n) + dist (y n) v + C) ≤
            ⨅ m : ℕ, (dist u (x m) + dist (y m) w + C) := fun n ↦ le_ciInf fun m ↦ by
        have h1 : dist v w ≤ dist v (y n) + dist (y n) (y m) + dist (y m) w :=
          dist_triangle4 v (y n) (y m) w
        have h2 : dist (y n) (y m) ≤
            b.cross (x n) (y n) + dist (x n) (x m) + b.cross (x m) (y m) := by
          let _ : MetricSpace (X × Bool) := b.toMetricSpace
          calc dist (y n) (y m) = dist (y n, true) (y m, true) := (b.dist_true_true _ _).symm
            _ ≤ dist (y n, true) (x n, false) + dist (x n, false) (x m, false) +
                  dist (x m, false) (y m, true) := dist_triangle4 _ _ _ _
            _ = b.cross (x n) (y n) + dist (x n) (x m) + b.cross (x m) (y m) := by
                rw [b.dist_false_false, dist_comm (y n, true) (x n, false)]; rfl
        have h3 : dist (x n) (x m) ≤ dist (x n) u + dist u (x m) := dist_triangle (x n) u (x m)
        rw [dist_comm v (y n)] at h1
        rw [dist_comm (x n) u] at h3
        linarith [hb n, hb m]
      have hstep2 : dist v w - (⨅ m : ℕ, (dist u (x m) + dist (y m) w + C)) ≤
          ⨅ n : ℕ, (dist u (x n) + dist (y n) v + C) :=
        le_ciInf fun n ↦ by linarith [hstep n]
      linarith)

@[simp, grind =] theorem cross_seqMetric (b : DoubleMetric X) (x y : ℕ → X) {C : ℝ} (hC : 0 < C)
    (hb : ∀ n : ℕ, b.cross (x n) (y n) ≤ C) (u v : X) :
    (seqMetric b x y hC hb).cross u v = ⨅ n : ℕ, (dist u (x n) + dist (y n) v + C) := rfl

/-- Diagonal sequence metric `a(u, v') = ⨅ n, (dist u (z n) + dist (z n) v + C)` for any sequence
`z : ℕ → X` and `C > 0`. -/
noncomputable def diagSeqMetric (z : ℕ → X) {C : ℝ} (hC : 0 < C) : DoubleMetric X :=
  ofCross (fun u v ↦ ⨅ n : ℕ, (dist u (z n) + dist (z n) v + C)) hC
    (fun u v ↦ le_ciInf fun n ↦ by
      linarith [dist_nonneg (x := u) (y := z n), dist_nonneg (x := z n) (y := v)])
    (fun u w v ↦ by
      have hsub : (⨅ n : ℕ, (dist u (z n) + dist (z n) v + C)) - dist u w ≤
          ⨅ n : ℕ, (dist w (z n) + dist (z n) v + C) :=
        le_ciInf fun n ↦ by
          have hn := ciInf_le (seqMetric_bddBelow z z C u v) n
          linarith [dist_triangle u w (z n)]
      linarith)
    (fun u v w ↦ by
      have hsub : (⨅ n : ℕ, (dist u (z n) + dist (z n) v + C)) - dist w v ≤
          ⨅ n : ℕ, (dist u (z n) + dist (z n) w + C) :=
        le_ciInf fun n ↦ by
          have hn := ciInf_le (seqMetric_bddBelow z z C u v) n
          linarith [dist_triangle (z n) w v]
      linarith)
    (fun u w v ↦ by
      have hstep : ∀ n : ℕ,
          dist u w - (dist u (z n) + dist (z n) v + C) ≤
            ⨅ m : ℕ, (dist w (z m) + dist (z m) v + C) := fun n ↦ le_ciInf fun m ↦ by
        have h1 : dist u w ≤ dist u (z n) + dist (z n) v + dist v (z m) + dist (z m) w :=
          calc dist u w ≤ dist u (z n) + dist (z n) (z m) + dist (z m) w :=
                dist_triangle4 u (z n) (z m) w
            _ ≤ dist u (z n) + (dist (z n) v + dist v (z m)) + dist (z m) w := by
                gcongr; exact dist_triangle (z n) v (z m)
            _ = dist u (z n) + dist (z n) v + dist v (z m) + dist (z m) w := by ring
        rw [dist_comm v (z m), dist_comm (z m) w] at h1
        linarith
      have hstep2 : dist u w - (⨅ m : ℕ, (dist w (z m) + dist (z m) v + C)) ≤
          ⨅ n : ℕ, (dist u (z n) + dist (z n) v + C) :=
        le_ciInf fun n ↦ by linarith [hstep n]
      linarith)
    (fun u v w ↦ by
      have hstep : ∀ n : ℕ,
          dist v w - (dist u (z n) + dist (z n) v + C) ≤
            ⨅ m : ℕ, (dist u (z m) + dist (z m) w + C) := fun n ↦ le_ciInf fun m ↦ by
        have h1 : dist v w ≤ dist v (z n) + dist (z n) u + dist u (z m) + dist (z m) w :=
          calc dist v w ≤ dist v (z n) + dist (z n) (z m) + dist (z m) w :=
                dist_triangle4 v (z n) (z m) w
            _ ≤ dist v (z n) + (dist (z n) u + dist u (z m)) + dist (z m) w := by
                gcongr; exact dist_triangle (z n) u (z m)
            _ = dist v (z n) + dist (z n) u + dist u (z m) + dist (z m) w := by ring
        rw [dist_comm v (z n), dist_comm (z n) u] at h1
        linarith
      have hstep2 : dist v w - (⨅ m : ℕ, (dist u (z m) + dist (z m) w + C)) ≤
          ⨅ n : ℕ, (dist u (z n) + dist (z n) v + C) :=
        le_ciInf fun n ↦ by linarith [hstep n]
      linarith)

@[simp, grind =] theorem cross_diagSeqMetric (z : ℕ → X) {C : ℝ} (hC : 0 < C) (u v : X) :
    (diagSeqMetric z hC).cross u v = ⨅ n : ℕ, (dist u (z n) + dist (z n) v + C) := rfl

end SequenceMetrics

section SingleMetricCounterexamples

/-- Geometric sequence `x_k = 4^(k + 1)` in `ℝ`. -/
def geomFourPos (k : ℕ) : ℝ := (4 : ℝ) ^ (k + 1)

/-- Negated geometric sequence `y_k = -4^(k + 1)` in `ℝ`. -/
def geomFourNeg (k : ℕ) : ℝ := -((4 : ℝ) ^ (k + 1))

private lemma reflectionReal_geomFour (k : ℕ) :
    DoubleMetricQuotient.reflectionReal.cross (geomFourPos k) (geomFourNeg k) = 1 := by
  rw [DoubleMetricQuotient.cross_reflectionReal, geomFourPos, geomFourNeg]
  simp

/-- Bound `reflectionReal.cross (geomFourPos k) (geomFourNeg k) ≤ 2` for `seqMetric`. -/
lemma reflectionReal_geomFour_le_two (k : ℕ) :
    DoubleMetricQuotient.reflectionReal.cross (geomFourPos k) (geomFourNeg k) ≤ 2 := by
  rw [reflectionReal_geomFour]; norm_num

/-- Bound `(DoubleMetric.one ℝ).cross (geomFourPos k) (geomFourPos k) ≤ 2` for `seqMetric`. -/
lemma one_geomFourPos_le_two (k : ℕ) :
    (DoubleMetric.one ℝ).cross (geomFourPos k) (geomFourPos k) ≤ 2 := by
  rw [cross_one, dist_self]; norm_num

private lemma four_pow_succ_tendsto_atTop :
    Tendsto (fun k : ℕ ↦ (4 : ℝ) ^ (k + 1)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_pow : ∀ m : ℕ, (m : ℝ) + 1 ≤ (4 : ℝ) ^ (m + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h4 : (4 : ℝ) ^ (m + 1 + 1) = 4 * (4 : ℝ) ^ (m + 1) := by ring
      rw [h4]
      push_cast
      linarith
  have h1 : B < (N : ℝ) := hN
  have h2 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [hk_pow k]

private lemma geomFour_unbounded_and_sep :
    ¬ Bornology.IsBounded (Set.range geomFourPos) ∧
      ¬ Bornology.IsBounded (Set.range geomFourNeg) ∧
      ∀ k m : ℕ, m < k → (2 : ℝ) ^ k < dist (geomFourPos k) (geomFourPos m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbdd
    rw [Metric.isBounded_iff_subset_closedBall 0] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp four_pow_succ_tendsto_atTop (R + 1)
    have hmem : geomFourPos k ∈ Metric.closedBall (0 : ℝ) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, geomFourPos,
      abs_of_pos (by positivity)] at hmem
    linarith [hk k le_rfl]
  · intro hbdd
    rw [Metric.isBounded_iff_subset_closedBall 0] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp four_pow_succ_tendsto_atTop (R + 1)
    have hmem : geomFourNeg k ∈ Metric.closedBall (0 : ℝ) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, geomFourNeg, abs_neg,
      abs_of_pos (by positivity)] at hmem
    linarith [hk k le_rfl]
  · intro k m hmk
    rw [Real.dist_eq, geomFourPos, geomFourPos]
    have hle : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hmk)
    have hsub : (4 : ℝ) ^ (k + 1) - (4 : ℝ) ^ (m + 1) ≥ 3 * (4 : ℝ) ^ k := by
      have hsplit : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by ring
      linarith
    have hnonneg : 0 ≤ (4 : ℝ) ^ (k + 1) - (4 : ℝ) ^ (m + 1) := by
      have hpos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      linarith
    rw [abs_of_nonneg hnonneg]
    have h2le4 : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hpos4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    linarith

private lemma reflectionReal_one_incomparable :
    ¬ InverseSemigroup.NaturalLE
        (DoubleMetricQuotient.mk DoubleMetricQuotient.reflectionReal)
        (DoubleMetricQuotient.mk (DoubleMetric.one ℝ)) ∧
      ¬ InverseSemigroup.NaturalLE
        (DoubleMetricQuotient.mk (DoubleMetric.one ℝ))
        (DoubleMetricQuotient.mk DoubleMetricQuotient.reflectionReal) := by
  constructor
  · intro hle
    rw [DoubleMetricQuotient.naturalLE_iff] at hle
    obtain ⟨φ, hφ⟩ := hle
    obtain ⟨n, hn⟩ := exists_nat_gt ((φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) / 2)
    have h0 := hφ (n : ℝ) (-(n : ℝ))
    have hb0 : DoubleMetricQuotient.reflectionReal.cross (n : ℝ) (-(n : ℝ)) = 1 := by
      rw [DoubleMetricQuotient.cross_reflectionReal]; simp
    have hc0 : (DoubleMetric.one ℝ).cross (n : ℝ) (-(n : ℝ)) = 2 * (n : ℝ) + 1 := by
      rw [cross_one, Real.dist_eq, sub_neg_eq_add,
        show (n : ℝ) + (n : ℝ) = 2 * (n : ℝ) by ring, abs_of_nonneg (by positivity)]
    have hphi1 : (φ ⟨DoubleMetricQuotient.reflectionReal.cross (n : ℝ) (-(n : ℝ)),
        DoubleMetricQuotient.reflectionReal.cross_mem_ici _ _⟩ : ℝ) =
        (φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) :=
      congrArg (fun t : Set.Ici (0 : ℝ) ↦ (φ t : ℝ)) (Subtype.ext hb0)
    linarith
  · intro hle
    rw [DoubleMetricQuotient.naturalLE_iff] at hle
    obtain ⟨φ, hφ⟩ := hle
    obtain ⟨n, hn⟩ := exists_nat_gt ((φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) / 2)
    have h0 := hφ (n : ℝ) (n : ℝ)
    have hc0 : (DoubleMetric.one ℝ).cross (n : ℝ) (n : ℝ) = 1 := by
      rw [cross_one, dist_self, zero_add]
    have hb0 : DoubleMetricQuotient.reflectionReal.cross (n : ℝ) (n : ℝ) = 2 * (n : ℝ) + 1 := by
      rw [DoubleMetricQuotient.cross_reflectionReal,
        show (n : ℝ) + (n : ℝ) = 2 * (n : ℝ) by ring, abs_of_nonneg (by positivity)]
    have hphi1 : (φ ⟨(DoubleMetric.one ℝ).cross (n : ℝ) (n : ℝ),
        (DoubleMetric.one ℝ).cross_mem_ici _ _⟩ : ℝ) =
        (φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) :=
      congrArg (fun t : Set.Ici (0 : ℝ) ↦ (φ t : ℝ)) (Subtype.ext hc0)
    linarith

/-- On $X = \mathbb{R}$ with $b = \mathrm{reflectionReal}$, $c = \mathrm{one}\;\mathbb{R}$,
$x_k = 4^{k + 1}$, $y_k = -4^{k + 1}$, and $C = 2$, the off-diagonal sequence metric
$a = \mathrm{seqMetric}\; b\; x\; y\; C$ satisfies $\neg ([b] \preceq [c])$,
$\neg ([c] \preceq [b])$, unboundedness of both sequences, $c(x_k, y_k') \to \infty$,
$\sup_k b(x_k, y_k') = 1 < 2$, $\forall n, m,\; 2 < c(x_n, y_m')$, and
$\forall m < k,\; 2^k < d_{\mathbb{R}}(x_k, x_m)$, yet $[a][c][a]^* \preceq [a][b][a]^*$ fails
because $(a c a^*)(x_k, x_k') \le 5$ while $(a b a^*)(x_k, x_k') \ge 2 \cdot 4^{k + 1} + 5$. -/
theorem not_naturalLE_seqMetric_real_aca_aba :
    let b := DoubleMetricQuotient.reflectionReal
    let c := DoubleMetric.one ℝ
    let a := seqMetric b geomFourPos geomFourNeg zero_lt_two reflectionReal_geomFour_le_two
    ¬ InverseSemigroup.NaturalLE (DoubleMetricQuotient.mk b) (DoubleMetricQuotient.mk c) ∧
    ¬ InverseSemigroup.NaturalLE (DoubleMetricQuotient.mk c) (DoubleMetricQuotient.mk b) ∧
    ¬ Bornology.IsBounded (Set.range geomFourPos) ∧
    ¬ Bornology.IsBounded (Set.range geomFourNeg) ∧
    Tendsto (fun k ↦ c.cross (geomFourPos k) (geomFourNeg k)) atTop atTop ∧
    sSup (Set.range fun k : ℕ ↦ b.cross (geomFourPos k) (geomFourNeg k)) < 2 ∧
    (∀ n m : ℕ, 2 < c.cross (geomFourPos n) (geomFourNeg m)) ∧
    (∀ k m : ℕ, m < k → (2 : ℝ) ^ k < dist (geomFourPos k) (geomFourPos m)) ∧
    ¬ InverseSemigroup.NaturalLE
        ((DoubleMetricQuotient.mk a * DoubleMetricQuotient.mk c) *
          (Star.star (DoubleMetricQuotient.mk a) : DoubleMetricQuotient ℝ))
        ((DoubleMetricQuotient.mk a * DoubleMetricQuotient.mk b) *
          (Star.star (DoubleMetricQuotient.mk a) : DoubleMetricQuotient ℝ)) := by
  dsimp only
  set b := DoubleMetricQuotient.reflectionReal
  set c := DoubleMetric.one ℝ
  set a := seqMetric b geomFourPos geomFourNeg zero_lt_two reflectionReal_geomFour_le_two
  have hpow_ge : ∀ k : ℕ, (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := fun k ↦ by
    have h1 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
    simpa using h1
  refine ⟨reflectionReal_one_incomparable.1, reflectionReal_one_incomparable.2,
    geomFour_unbounded_and_sep.1, geomFour_unbounded_and_sep.2.1, ?_, ?_, ?_,
    geomFour_unbounded_and_sep.2.2, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp four_pow_succ_tendsto_atTop B
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hval : c.cross (geomFourPos k) (geomFourNeg k) = 2 * (4 : ℝ) ^ (k + 1) + 1 := by
      rw [cross_one, Real.dist_eq, geomFourPos, geomFourNeg, sub_neg_eq_add,
        show (4 : ℝ) ^ (k + 1) + (4 : ℝ) ^ (k + 1) = 2 * (4 : ℝ) ^ (k + 1) by ring,
        abs_of_pos (by positivity)]
    have hpos : 0 < (4 : ℝ) ^ (k + 1) := by positivity
    linarith [hk₀ k hk]
  · have hrange : (Set.range fun k : ℕ ↦ b.cross (geomFourPos k) (geomFourNeg k)) = {1} := by
      ext r
      constructor
      · rintro ⟨k, rfl⟩; exact reflectionReal_geomFour k
      · intro hr; exact ⟨0, (reflectionReal_geomFour 0).trans hr.symm⟩
    rw [hrange, csSup_singleton]
    norm_num
  · intro n m
    rw [cross_one, Real.dist_eq, geomFourPos, geomFourNeg, sub_neg_eq_add,
      abs_of_pos (by positivity)]
    linarith [hpow_ge n, hpow_ge m]
  · intro hle
    change InverseSemigroup.NaturalLE
      (DoubleMetricQuotient.mk ((a.comp c).comp a.star))
      (DoubleMetricQuotient.mk ((a.comp b).comp a.star)) at hle
    rw [DoubleMetricQuotient.naturalLE_iff] at hle
    obtain ⟨φ, hφ⟩ := hle
    have haca_le : ∀ k : ℕ,
        ((a.comp c).comp a.star).cross (geomFourPos k) (geomFourPos k) ≤ 5 := by
      intro k
      rw [cross_comp]
      have h1 := ciInf_le (comp_bddBelow (a.comp c) a.star (geomFourPos k) (geomFourPos k))
        (geomFourNeg k)
      rw [cross_comp, cross_star] at h1
      have h2 := ciInf_le (comp_bddBelow a c (geomFourPos k) (geomFourNeg k)) (geomFourNeg k)
      have ha_self : a.cross (geomFourPos k) (geomFourNeg k) ≤ 2 := by
        rw [cross_seqMetric]
        have h3 := ciInf_le
          (seqMetric_bddBelow geomFourPos geomFourNeg 2 (geomFourPos k) (geomFourNeg k)) k
        simpa only [dist_self, add_zero, zero_add] using h3
      have hc_self : c.cross (geomFourNeg k) (geomFourNeg k) = 1 := by
        rw [cross_one, dist_self, zero_add]
      linarith
    have haba_ge : ∀ k : ℕ,
        2 * (4 : ℝ) ^ (k + 1) + 5 ≤
          ((a.comp b).comp a.star).cross (geomFourPos k) (geomFourPos k) := by
      intro k
      rw [cross_comp]
      refine le_ciInf fun v ↦ ?_
      rw [cross_comp, cross_star]
      have hsub : 2 * (4 : ℝ) ^ (k + 1) + 5 - a.cross (geomFourPos k) v ≤
          ⨅ u : ℝ, a.cross (geomFourPos k) u + b.cross u v := by
        refine le_ciInf fun u ↦ ?_
        have ha_u : 2 + (4 : ℝ) ^ (k + 1) + u ≤ a.cross (geomFourPos k) u := by
          rw [cross_seqMetric]
          refine le_ciInf fun n ↦ ?_
          rw [Real.dist_eq, Real.dist_eq, geomFourPos, geomFourPos, geomFourNeg]
          have htri1 : (4 : ℝ) ^ (k + 1) - (4 : ℝ) ^ (n + 1) ≤
              |(4 : ℝ) ^ (k + 1) - (4 : ℝ) ^ (n + 1)| := le_abs_self _
          have htri2 : (4 : ℝ) ^ (n + 1) + u ≤ |-((4 : ℝ) ^ (n + 1)) - u| := by
            have heq : |-((4 : ℝ) ^ (n + 1)) - u| = |(4 : ℝ) ^ (n + 1) + u| := by
              rw [show -((4 : ℝ) ^ (n + 1)) - u = -((4 : ℝ) ^ (n + 1) + u) by ring, abs_neg]
            rw [heq]
            exact le_abs_self _
          linarith
        have ha_v : 2 + (4 : ℝ) ^ (k + 1) + v ≤ a.cross (geomFourPos k) v := by
          rw [cross_seqMetric]
          refine le_ciInf fun m ↦ ?_
          rw [Real.dist_eq, Real.dist_eq, geomFourPos, geomFourPos, geomFourNeg]
          have htri1 : (4 : ℝ) ^ (k + 1) - (4 : ℝ) ^ (m + 1) ≤
              |(4 : ℝ) ^ (k + 1) - (4 : ℝ) ^ (m + 1)| := le_abs_self _
          have htri2 : (4 : ℝ) ^ (m + 1) + v ≤ |-((4 : ℝ) ^ (m + 1)) - v| := by
            have heq : |-((4 : ℝ) ^ (m + 1)) - v| = |(4 : ℝ) ^ (m + 1) + v| := by
              rw [show -((4 : ℝ) ^ (m + 1)) - v = -((4 : ℝ) ^ (m + 1) + v) by ring, abs_neg]
            rw [heq]
            exact le_abs_self _
          linarith
        have hb_uv : -(u + v) + 1 ≤ b.cross u v := by
          rw [DoubleMetricQuotient.cross_reflectionReal]
          have hneg : -(u + v) ≤ |u + v| := neg_le_abs (u + v)
          linarith
        linarith
      linarith
    obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp four_pow_succ_tendsto_atTop
      ((φ ⟨5, Set.mem_Ici.mpr (by norm_num)⟩ : ℝ) + 1)
    have h0 := hφ (geomFourPos k) (geomFourPos k)
    have hphi5 :
        (φ ⟨((a.comp c).comp a.star).cross (geomFourPos k) (geomFourPos k),
          ((a.comp c).comp a.star).cross_mem_ici _ _⟩ : ℝ) ≤
          (φ ⟨5, Set.mem_Ici.mpr (by norm_num)⟩ : ℝ) :=
      HalfLineHomeomorph.monotone_coe_of_iciZero φ _ _ (haca_le k)
    have hpos4 : 0 < (4 : ℝ) ^ (k + 1) := by positivity
    linarith [haba_ge k, hk k le_rfl]

/-- On $X = \mathbb{R}$ with $b = \mathrm{one}\;\mathbb{R}$, $c = \mathrm{reflectionReal}$,
$x_k = y_k = 4^{k + 1}$, and $C = 2$, the sequence metric $a = \mathrm{seqMetric}\; b\; x\; x\; C$
satisfies $\neg ([b] \preceq [c])$, $\neg ([c] \preceq [b])$, unboundedness of $x_k$,
$c(x_k, x_k') \to \infty$, $\sup_k b(x_k, x_k') = 1 < 2$, $\forall n, m,\; 2 < c(x_n, x_m')$, and
$\forall m < k,\; 2^k < d_{\mathbb{R}}(x_k, x_m)$, yet $[a][b][a]^* \preceq [a][c][a]^*$ fails
because $(a b a^*)(x_k, x_k') \le 5$ while $(a c a^*)(x_k, x_k') \ge 2 \cdot 4^{k + 1} + 5$. -/
theorem not_naturalLE_seqMetric_real_aba_aca :
    let b := DoubleMetric.one ℝ
    let c := DoubleMetricQuotient.reflectionReal
    let a := seqMetric b geomFourPos geomFourPos zero_lt_two one_geomFourPos_le_two
    ¬ InverseSemigroup.NaturalLE (DoubleMetricQuotient.mk b) (DoubleMetricQuotient.mk c) ∧
    ¬ InverseSemigroup.NaturalLE (DoubleMetricQuotient.mk c) (DoubleMetricQuotient.mk b) ∧
    ¬ Bornology.IsBounded (Set.range geomFourPos) ∧
    Tendsto (fun k ↦ c.cross (geomFourPos k) (geomFourPos k)) atTop atTop ∧
    sSup (Set.range fun k : ℕ ↦ b.cross (geomFourPos k) (geomFourPos k)) < 2 ∧
    (∀ n m : ℕ, 2 < c.cross (geomFourPos n) (geomFourPos m)) ∧
    (∀ k m : ℕ, m < k → (2 : ℝ) ^ k < dist (geomFourPos k) (geomFourPos m)) ∧
    ¬ InverseSemigroup.NaturalLE
        ((DoubleMetricQuotient.mk a * DoubleMetricQuotient.mk b) *
          (Star.star (DoubleMetricQuotient.mk a) : DoubleMetricQuotient ℝ))
        ((DoubleMetricQuotient.mk a * DoubleMetricQuotient.mk c) *
          (Star.star (DoubleMetricQuotient.mk a) : DoubleMetricQuotient ℝ)) := by
  dsimp only
  set b := DoubleMetric.one ℝ
  set c := DoubleMetricQuotient.reflectionReal
  set a := seqMetric b geomFourPos geomFourPos zero_lt_two one_geomFourPos_le_two
  have hpow_ge : ∀ k : ℕ, (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := fun k ↦ by
    have h1 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
    simpa using h1
  refine ⟨reflectionReal_one_incomparable.2, reflectionReal_one_incomparable.1,
    geomFour_unbounded_and_sep.1, ?_, ?_, ?_, geomFour_unbounded_and_sep.2.2, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp four_pow_succ_tendsto_atTop B
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hval : c.cross (geomFourPos k) (geomFourPos k) = 2 * (4 : ℝ) ^ (k + 1) + 1 := by
      rw [DoubleMetricQuotient.cross_reflectionReal, geomFourPos,
        show (4 : ℝ) ^ (k + 1) + (4 : ℝ) ^ (k + 1) = 2 * (4 : ℝ) ^ (k + 1) by ring,
        abs_of_pos (by positivity)]
    have hpos : 0 < (4 : ℝ) ^ (k + 1) := by positivity
    linarith [hk₀ k hk]
  · have hrange : (Set.range fun k : ℕ ↦ b.cross (geomFourPos k) (geomFourPos k)) = {1} := by
      ext r
      have h1 : ∀ k : ℕ, b.cross (geomFourPos k) (geomFourPos k) = 1 := fun k ↦ by
        change (DoubleMetric.one ℝ).cross (geomFourPos k) (geomFourPos k) = 1
        rw [cross_one, dist_self, zero_add]
      constructor
      · rintro ⟨k, rfl⟩; exact h1 k
      · intro hr; exact ⟨0, (h1 0).trans hr.symm⟩
    rw [hrange, csSup_singleton]
    norm_num
  · intro n m
    rw [DoubleMetricQuotient.cross_reflectionReal, geomFourPos, geomFourPos,
      abs_of_pos (by positivity)]
    linarith [hpow_ge n, hpow_ge m]
  · intro hle
    change InverseSemigroup.NaturalLE
      (DoubleMetricQuotient.mk ((a.comp b).comp a.star))
      (DoubleMetricQuotient.mk ((a.comp c).comp a.star)) at hle
    rw [DoubleMetricQuotient.naturalLE_iff] at hle
    obtain ⟨φ, hφ⟩ := hle
    have haba_le : ∀ k : ℕ,
        ((a.comp b).comp a.star).cross (geomFourPos k) (geomFourPos k) ≤ 5 := by
      intro k
      rw [cross_comp]
      have h1 := ciInf_le (comp_bddBelow (a.comp b) a.star (geomFourPos k) (geomFourPos k))
        (geomFourPos k)
      rw [cross_comp, cross_star] at h1
      have h2 := ciInf_le (comp_bddBelow a b (geomFourPos k) (geomFourPos k)) (geomFourPos k)
      have ha_self : a.cross (geomFourPos k) (geomFourPos k) ≤ 2 := by
        rw [cross_seqMetric]
        have h3 := ciInf_le
          (seqMetric_bddBelow geomFourPos geomFourPos 2 (geomFourPos k) (geomFourPos k)) k
        simpa only [dist_self, add_zero, zero_add] using h3
      have hb_self : b.cross (geomFourPos k) (geomFourPos k) = 1 := by
        change (DoubleMetric.one ℝ).cross (geomFourPos k) (geomFourPos k) = 1
        rw [cross_one, dist_self, zero_add]
      linarith
    have haca_ge : ∀ k : ℕ,
        2 * (4 : ℝ) ^ (k + 1) + 5 ≤
          ((a.comp c).comp a.star).cross (geomFourPos k) (geomFourPos k) := by
      intro k
      rw [cross_comp]
      refine le_ciInf fun v ↦ ?_
      rw [cross_comp, cross_star]
      have hsub : 2 * (4 : ℝ) ^ (k + 1) + 5 - a.cross (geomFourPos k) v ≤
          ⨅ u : ℝ, a.cross (geomFourPos k) u + c.cross u v := by
        refine le_ciInf fun u ↦ ?_
        have ha_u : (4 : ℝ) ^ (k + 1) - u + 2 ≤ a.cross (geomFourPos k) u := by
          rw [cross_seqMetric]
          refine le_ciInf fun n ↦ ?_
          have htri : (4 : ℝ) ^ (k + 1) - u ≤
              dist (geomFourPos k) (geomFourPos n) + dist (geomFourPos n) u :=
            calc (4 : ℝ) ^ (k + 1) - u
                ≤ |geomFourPos k - u| := le_abs_self _
              _ = dist (geomFourPos k) u := (Real.dist_eq _ _).symm
              _ ≤ dist (geomFourPos k) (geomFourPos n) + dist (geomFourPos n) u :=
                    dist_triangle _ _ _
          linarith
        have ha_v : (4 : ℝ) ^ (k + 1) - v + 2 ≤ a.cross (geomFourPos k) v := by
          rw [cross_seqMetric]
          refine le_ciInf fun m ↦ ?_
          have htri : (4 : ℝ) ^ (k + 1) - v ≤
              dist (geomFourPos k) (geomFourPos m) + dist (geomFourPos m) v :=
            calc (4 : ℝ) ^ (k + 1) - v
                ≤ |geomFourPos k - v| := le_abs_self _
              _ = dist (geomFourPos k) v := (Real.dist_eq _ _).symm
              _ ≤ dist (geomFourPos k) (geomFourPos m) + dist (geomFourPos m) v :=
                    dist_triangle _ _ _
          linarith
        have hc_uv : u + v + 1 ≤ c.cross u v := by
          rw [DoubleMetricQuotient.cross_reflectionReal]
          linarith [le_abs_self (u + v)]
        linarith
      linarith
    obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp four_pow_succ_tendsto_atTop
      ((φ ⟨5, Set.mem_Ici.mpr (by norm_num)⟩ : ℝ) + 1)
    have h0 := hφ (geomFourPos k) (geomFourPos k)
    have hphi5 :
        (φ ⟨((a.comp b).comp a.star).cross (geomFourPos k) (geomFourPos k),
          ((a.comp b).comp a.star).cross_mem_ici _ _⟩ : ℝ) ≤
          (φ ⟨5, Set.mem_Ici.mpr (by norm_num)⟩ : ℝ) :=
      HalfLineHomeomorph.monotone_coe_of_iciZero φ _ _ (haba_le k)
    have hpos4 : 0 < (4 : ℝ) ^ (k + 1) := by positivity
    linarith [haca_ge k, hk k le_rfl]

end SingleMetricCounterexamples

section SeparatedSubsequence

variable {X : Type*} [MetricSpace X]

private lemma exists_separated_step_of_unbounded {b c : DoubleMetric X} {x y : ℕ → X} {C : ℝ}
    (hx : ¬ Bornology.IsBounded (Set.range x))
    (hctop : Tendsto (fun n ↦ c.cross (x n) (y n)) atTop atTop)
    (hb_lt : ∀ n : ℕ, b.cross (x n) (y n) < C) (R : ℝ) (p : X) :
    ∃ n : ℕ, R < c.cross (x n) (y n) ∧ R < dist (x n) p ∧ R < dist (y n) p := by
  by_contra hnot
  push Not at hnot
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hctop (R + 1)
  let M : ℝ := (Finset.Iic N).sup' Finset.nonempty_Iic fun i ↦ max (dist (x i) p) (dist (y i) p)
  have hx_bdd : ∀ n : ℕ, dist (x n) p ≤ max M (R + b.cross p p + C) := by
    intro n
    by_cases hn : n ≤ N
    · exact ((le_max_left (dist (x n) p) (dist (y n) p)).trans
        (Finset.le_sup' (fun i ↦ max (dist (x i) p) (dist (y i) p))
          (Finset.mem_Iic.mpr hn))).trans (le_max_left _ _)
    · have hcn : R < c.cross (x n) (y n) := by linarith [hN n (Nat.le_of_not_ge hn)]
      by_cases hdx : R < dist (x n) p
      · have hdy : dist (y n) p ≤ R := hnot n hcn hdx
        have h1 : dist (x n) p ≤ b.cross (x n) (y n) + b.cross p (y n) :=
          b.dist_le_cross_add_cross_right (x n) p (y n)
        have h2 : b.cross p (y n) ≤ b.cross p p + dist p (y n) :=
          b.cross_le_cross_add_dist p (y n) p
        rw [dist_comm p (y n)] at h2
        have h3 : dist (x n) p ≤ R + b.cross p p + C := by linarith [hb_lt n]
        exact h3.trans (le_max_right _ _)
      · have h3 : dist (x n) p ≤ R := le_of_not_gt hdx
        have hpos : 0 ≤ b.cross p p + C := by
          have hC : 0 < C := (b.cross_pos (x 0) (y 0)).trans (hb_lt 0)
          linarith [b.cross_nonneg p p]
        exact (by linarith : dist (x n) p ≤ R + b.cross p p + C).trans (le_max_right _ _)
  exact hx ((Metric.isBounded_iff_subset_closedBall p).mpr
    ⟨max M (R + b.cross p p + C), fun _ ⟨n, hn⟩ ↦ hn ▸ Metric.mem_closedBall.mpr (hx_bdd n)⟩)

private noncomputable def buildSeparatedIdx {c : DoubleMetric X} {x y : ℕ → X} {C : ℝ}
    (hstep : ∀ (k : ℕ) (prev : Fin k → ℕ),
      ∃ idx : ℕ,
        2 * C + (2 : ℝ) ^ k < c.cross (x idx) (y idx) ∧
        ∀ m : Fin k,
          2 * c.cross (x (prev m)) (y (prev m)) + 2 * C + (2 : ℝ) ^ k <
            dist (x idx) (x (prev m)) ∧
          2 * c.cross (x (prev m)) (y (prev m)) + 2 * C + (2 : ℝ) ^ k <
            dist (y idx) (y (prev m))) :
    (n : ℕ) → {f : Fin n → ℕ //
      (∀ i : Fin n, 2 * C + (2 : ℝ) ^ (i : ℕ) < c.cross (x (f i)) (y (f i))) ∧
      (∀ i j : Fin n, (j : ℕ) < (i : ℕ) →
        2 * c.cross (x (f j)) (y (f j)) + 2 * C + (2 : ℝ) ^ (i : ℕ) < dist (x (f i)) (x (f j)) ∧
        2 * c.cross (x (f j)) (y (f j)) + 2 * C + (2 : ℝ) ^ (i : ℕ) < dist (y (f i)) (y (f j)))}
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1 =>
    let prev := buildSeparatedIdx hstep n
    let next := Classical.choose (hstep n prev.1)
    let hnext := Classical.choose_spec (hstep n prev.1)
    ⟨Fin.snoc prev.1 next,
      fun i ↦ Fin.lastCases (by simpa only [Fin.snoc_last, Fin.val_last] using hnext.1)
        (fun j ↦ by
          simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using prev.2.1 j) i,
      fun i j hij ↦ by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.2) with hi_eq | hi_lt
        · have hi_last : i = Fin.last n := Fin.ext hi_eq
          have hj_lt : (j : ℕ) < n := hij.trans_eq hi_eq
          let j₀ : Fin n := ⟨j.1, hj_lt⟩
          have hj_eq : j = j₀.castSucc := Fin.ext rfl
          subst hi_last
          rw [hj_eq, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
          exact hnext.2 j₀
        · have hj_lt : (j : ℕ) < n := hij.trans hi_lt
          let i₀ : Fin n := ⟨i.1, hi_lt⟩
          let j₀ : Fin n := ⟨j.1, hj_lt⟩
          have hi_eq : i = i₀.castSucc := Fin.ext rfl
          have hj_eq : j = j₀.castSucc := Fin.ext rfl
          rw [hi_eq, hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.val_castSucc]
          exact prev.2.2 i₀ j₀ hij⟩

private lemma buildSeparatedIdx_apply {c : DoubleMetric X} {x y : ℕ → X} {C : ℝ}
    (hstep : ∀ (k : ℕ) (prev : Fin k → ℕ),
      ∃ idx : ℕ,
        2 * C + (2 : ℝ) ^ k < c.cross (x idx) (y idx) ∧
        ∀ m : Fin k,
          2 * c.cross (x (prev m)) (y (prev m)) + 2 * C + (2 : ℝ) ^ k <
            dist (x idx) (x (prev m)) ∧
          2 * c.cross (x (prev m)) (y (prev m)) + 2 * C + (2 : ℝ) ^ k <
            dist (y idx) (y (prev m)))
    {m n : ℕ} (hm : m ≤ n) :
    (buildSeparatedIdx hstep (n + 1)).1 ⟨m, Nat.lt_succ_of_le hm⟩ =
      (buildSeparatedIdx hstep (m + 1)).1 (Fin.last m) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hm
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      have heq : (⟨m, Nat.lt_succ_of_le (Nat.le_succ_of_le hle)⟩ : Fin (n + 1 + 1)) =
          (⟨m, Nat.lt_succ_of_le hle⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
      rw [heq]
      dsimp only [buildSeparatedIdx]
      rw [Fin.snoc_castSucc]
      exact ih hle

/-- Inductive subsequence extraction: given unbounded `x`, `c.cross (x n) (y n) → ∞`, and
`∀ n, b.cross (x n) (y n) < C`, extracts sequences `x', y' : ℕ → X` satisfying:
1. `b.cross (x' n) (y' n) < C` for all `n`;
2. `2 * C + (2 : ℝ) ^ n < c.cross (x' n) (y' n)` for all `n`;
3. `∀ m < n, 2 * c.cross (x' m) (y' m) + 2 * C + (2 : ℝ) ^ n < dist (x' n) (x' m)`;
4. `∀ m < n, 2 * c.cross (x' m) (y' m) + 2 * C + (2 : ℝ) ^ n < dist (y' n) (y' m)`. -/
lemma exists_separated_subseq_of_unbounded {b c : DoubleMetric X} {x y : ℕ → X} {C : ℝ}
    (hx : ¬ Bornology.IsBounded (Set.range x))
    (hctop : Tendsto (fun n ↦ c.cross (x n) (y n)) atTop atTop)
    (hb_lt : ∀ n : ℕ, b.cross (x n) (y n) < C) :
    ∃ x' y' : ℕ → X,
      (∀ n : ℕ, b.cross (x' n) (y' n) < C) ∧
      (∀ n : ℕ, 2 * C + (2 : ℝ) ^ n < c.cross (x' n) (y' n)) ∧
      (∀ n m : ℕ, m < n →
        2 * c.cross (x' m) (y' m) + 2 * C + (2 : ℝ) ^ n < dist (x' n) (x' m)) ∧
      (∀ n m : ℕ, m < n →
        2 * c.cross (x' m) (y' m) + 2 * C + (2 : ℝ) ^ n < dist (y' n) (y' m)) := by
  have hstep : ∀ (k : ℕ) (prev : Fin k → ℕ),
      ∃ idx : ℕ,
        2 * C + (2 : ℝ) ^ k < c.cross (x idx) (y idx) ∧
        ∀ m : Fin k,
          2 * c.cross (x (prev m)) (y (prev m)) + 2 * C + (2 : ℝ) ^ k <
            dist (x idx) (x (prev m)) ∧
          2 * c.cross (x (prev m)) (y (prev m)) + 2 * C + (2 : ℝ) ^ k <
            dist (y idx) (y (prev m)) := by
    intro k prev
    set p₀ := x 0
    let Mmax : ℝ := if hk : 0 < k then
      (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun m ↦
        max (dist (x (prev m)) p₀) (dist (y (prev m)) p₀) +
          2 * c.cross (x (prev m)) (y (prev m)) + 2 * C
    else 0
    let R : ℝ := max (2 * C) Mmax + (2 : ℝ) ^ k + 1
    obtain ⟨idx, hidx_c, hidx_x, hidx_y⟩ :=
      exists_separated_step_of_unbounded hx hctop hb_lt R p₀
    refine ⟨idx, ?_, fun m ↦ ?_⟩
    · have hle : 2 * C + (2 : ℝ) ^ k ≤ R := by
        dsimp only [R]
        linarith [le_max_left (2 * C) Mmax]
      exact hle.trans_lt hidx_c
    · have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) m.2
      have hM_le : max (dist (x (prev m)) p₀) (dist (y (prev m)) p₀) +
          2 * c.cross (x (prev m)) (y (prev m)) + 2 * C ≤ Mmax := by
        dsimp only [Mmax]
        split_ifs
        exact Finset.le_sup' (fun j : Fin k ↦
          max (dist (x (prev j)) p₀) (dist (y (prev j)) p₀) +
            2 * c.cross (x (prev j)) (y (prev j)) + 2 * C) (Finset.mem_univ m)
      have hM_le_R : max (dist (x (prev m)) p₀) (dist (y (prev m)) p₀) +
          (2 * c.cross (x (prev m)) (y (prev m)) + 2 * C + (2 : ℝ) ^ k) < R := by
        have hm := le_max_right (2 * C) Mmax
        dsimp only [R]
        linarith
      constructor
      · have htri : dist (x idx) p₀ ≤ dist (x idx) (x (prev m)) + dist (x (prev m)) p₀ :=
          dist_triangle _ _ _
        have hdx : dist (x (prev m)) p₀ ≤ max (dist (x (prev m)) p₀) (dist (y (prev m)) p₀) :=
          le_max_left _ _
        linarith
      · have htri : dist (y idx) p₀ ≤ dist (y idx) (y (prev m)) + dist (y (prev m)) p₀ :=
          dist_triangle _ _ _
        have hdy : dist (y (prev m)) p₀ ≤ max (dist (x (prev m)) p₀) (dist (y (prev m)) p₀) :=
          le_max_right _ _
        linarith
  let idx : ℕ → ℕ := fun n ↦ (buildSeparatedIdx hstep (n + 1)).1 (Fin.last n)
  refine ⟨fun n ↦ x (idx n), fun n ↦ y (idx n), fun n ↦ hb_lt (idx n), ?_, ?_, ?_⟩
  · intro n
    simpa only [idx, Fin.val_last] using (buildSeparatedIdx hstep (n + 1)).2.1 (Fin.last n)
  · intro n m hmn
    have hspec :=
      ((buildSeparatedIdx hstep (n + 1)).2.2 (Fin.last n) ⟨m, hmn.trans (Nat.lt_succ_self n)⟩ hmn).1
    rw [buildSeparatedIdx_apply hstep hmn.le] at hspec
    simpa only [idx, Fin.val_last] using hspec
  · intro n m hmn
    have hspec :=
      ((buildSeparatedIdx hstep (n + 1)).2.2 (Fin.last n) ⟨m, hmn.trans (Nat.lt_succ_self n)⟩ hmn).2
    rw [buildSeparatedIdx_apply hstep hmn.le] at hspec
    simpa only [idx, Fin.val_last] using hspec

end SeparatedSubsequence

end DoubleMetric

namespace DoubleMetricQuotient

section DiagonalSandwich

variable {X : Type*} [MetricSpace X]

private lemma cross_comp_diagSeqMetric_le (x y : ℕ → X) {C : ℝ} (hC : 0 < C)
    (d : DoubleMetric X) (u v : X) (n m : ℕ) :
    (((DoubleMetric.diagSeqMetric x hC).comp d).comp
      (DoubleMetric.diagSeqMetric y hC).star).cross u v ≤
      dist u (x n) + dist (y m) v + d.cross (x n) (y m) + 2 * C := by
  let a₁ := DoubleMetric.diagSeqMetric x hC
  let a₂ := DoubleMetric.diagSeqMetric y hC
  have : Nonempty X := ⟨u⟩
  have h1 : ((a₁.comp d).comp a₂.star).cross u v ≤
      (a₁.comp d).cross u (y m) + a₂.star.cross (y m) v := by
    rw [DoubleMetric.cross_comp]
    exact ciInf_le (DoubleMetric.comp_bddBelow (a₁.comp d) a₂.star u v) (y m)
  have h2 : (a₁.comp d).cross u (y m) ≤ a₁.cross u (x n) + d.cross (x n) (y m) := by
    rw [DoubleMetric.cross_comp]
    exact ciInf_le (DoubleMetric.comp_bddBelow a₁ d u (y m)) (x n)
  have ha₁_le : a₁.cross u (x n) ≤ dist u (x n) + C := by
    dsimp only [a₁]
    rw [DoubleMetric.cross_diagSeqMetric]
    have h := ciInf_le (DoubleMetric.seqMetric_bddBelow x x C u (x n)) n
    simpa only [dist_self, add_zero] using h
  have ha₂_le : a₂.star.cross (y m) v ≤ dist (y m) v + C := by
    rw [DoubleMetric.cross_star]
    dsimp only [a₂]
    rw [DoubleMetric.cross_diagSeqMetric]
    have h := ciInf_le (DoubleMetric.seqMetric_bddBelow y y C v (y m)) m
    simpa only [dist_self, add_zero, dist_comm v (y m)] using h
  change ((a₁.comp d).comp a₂.star).cross u v ≤ _
  linarith

private lemma cross_comp_diagSeqMetric_ge (x y : ℕ → X) {C : ℝ} (hC : 0 < C)
    (d : DoubleMetric X) (u v : X) (L : ℝ)
    (hL : ∀ n m : ℕ, L ≤ dist u (x n) + dist (y m) v + d.cross (x n) (y m) + 2 * C) :
    L ≤ (((DoubleMetric.diagSeqMetric x hC).comp d).comp
      (DoubleMetric.diagSeqMetric y hC).star).cross u v := by
  let a₁ := DoubleMetric.diagSeqMetric x hC
  let a₂ := DoubleMetric.diagSeqMetric y hC
  have : Nonempty X := ⟨u⟩
  rw [DoubleMetric.cross_comp]
  refine le_ciInf fun w₂ ↦ ?_
  rw [DoubleMetric.cross_comp, DoubleMetric.cross_star]
  have hsub1 : L - a₂.cross v w₂ ≤ ⨅ w₁ : X, a₁.cross u w₁ + d.cross w₁ w₂ := by
    refine le_ciInf fun w₁ ↦ ?_
    have hsub2 : L - d.cross w₁ w₂ - a₂.cross v w₂ ≤ a₁.cross u w₁ := by
      dsimp only [a₁]
      rw [DoubleMetric.cross_diagSeqMetric]
      refine le_ciInf fun n ↦ ?_
      have hsub3 : L - (dist u (x n) + dist (x n) w₁ + C) - d.cross w₁ w₂ ≤ a₂.cross v w₂ := by
        dsimp only [a₂]
        rw [DoubleMetric.cross_diagSeqMetric]
        refine le_ciInf fun m ↦ ?_
        have htri : d.cross (x n) (y m) ≤ dist (x n) w₁ + d.cross w₁ w₂ + dist w₂ (y m) := by
          have h1 := d.cross_le_dist_add_cross (x n) w₁ (y m)
          have h2 := d.cross_le_cross_add_dist w₁ (y m) w₂
          linarith
        rw [dist_comm w₂ (y m)] at htri
        have hLn := hL n m
        rw [dist_comm (y m) v] at hLn
        linarith
      change L - d.cross w₁ w₂ - a₂.cross v w₂ ≤ dist u (x n) + dist (x n) w₁ + C
      linarith
    change L - a₂.cross v w₂ ≤ a₁.cross u w₁ + d.cross w₁ w₂
    linarith
  change L ≤ (⨅ w₁ : X, a₁.cross u w₁ + d.cross w₁ w₂) + a₂.cross v w₂
  linarith

/-- Two-sided strict natural partial order separation: if $b, c \in \mathcal{M}(X)$ satisfy
$\neg ([b] \preceq [c])$ in $M(X)$, then there exist $a_1, a_2 \in M(X)$ (arising from diagonal
sequence metrics) such that $a_1 [c] a_2^* \prec a_1 [b] a_2^*$
(`InverseSemigroup.StrictNaturalLE`) in $M(X)$. -/
theorem exists_strictNaturalLE_mul_pair_of_not_naturalLE {b c : DoubleMetric X}
    (hnot : ¬ InverseSemigroup.NaturalLE (mk b) (mk c)) :
    ∃ a₁ a₂ : DoubleMetricQuotient X,
      InverseSemigroup.StrictNaturalLE
        (a₁ * mk c * star a₂) (a₁ * mk b * star a₂) := by
  obtain ⟨x₀, y₀, C, hC, hx_unbdd, -, hctop, hbbdd, hbsup⟩ :=
    DoubleMetric.exists_unbounded_sequences_of_not_naturalLE hnot
  have hb₀_lt : ∀ n : ℕ, b.cross (x₀ n) (y₀ n) < C := fun n ↦
    (le_csSup hbbdd ⟨n, rfl⟩).trans_lt hbsup
  obtain ⟨x, y, hb_lt, hc_gt, hsep_x, hsep_y⟩ :=
    DoubleMetric.exists_separated_subseq_of_unbounded hx_unbdd hctop hb₀_lt
  let a₁ := DoubleMetric.diagSeqMetric x hC
  let a₂ := DoubleMetric.diagSeqMetric y hC
  have hpow_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ k := fun k ↦
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hbc_nm : ∀ n m : ℕ, b.cross (x n) (y m) ≤ 2 * c.cross (x n) (y m) := by
    intro n m
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · have hb_max : b.cross (x n) (y m) ≤ b.cross (x n) (y n) + dist (y n) (y m) :=
        b.cross_le_cross_add_dist (x n) (y m) (y n)
      rw [dist_comm (y n) (y m)] at hb_max
      have hc_tri : dist (y m) (y n) ≤ c.cross (x n) (y m) + c.cross (x n) (y n) :=
        c.dist_le_cross_add_cross_left (x n) (y m) (y n)
      linarith [hsep_y m n hnm, hb_lt n, hpow_ge1 m]
    · have hc_pos : 0 < c.cross (x n) (y n) := c.cross_pos _ _
      linarith [hb_lt n, hc_gt n, hpow_ge1 n]
    · have hb_max : b.cross (x n) (y m) ≤ dist (x n) (x m) + b.cross (x m) (y m) :=
        b.cross_le_dist_add_cross (x n) (x m) (y m)
      have hc_tri : dist (x n) (x m) ≤ c.cross (x n) (y m) + c.cross (x m) (y m) :=
        c.dist_le_cross_add_cross_right (x n) (x m) (y m)
      linarith [hsep_x n m hmn, hb_lt m, hpow_ge1 n]
  refine ⟨mk a₁, mk a₂, ?_, ?_⟩
  · change InverseSemigroup.NaturalLE
      (mk ((a₁.comp c).comp a₂.star)) (mk ((a₁.comp b).comp a₂.star))
    rw [naturalLE_iff]
    refine ⟨HalfLineHomeomorph.scaleIciZero (by norm_num : (0 : ℝ) < 2), fun u v ↦ ?_⟩
    rw [HalfLineHomeomorph.coe_scaleIciZero]
    change ((a₁.comp b).comp a₂.star).cross u v ≤ 2 * ((a₁.comp c).comp a₂.star).cross u v
    have hL : ∀ n m : ℕ, ((a₁.comp b).comp a₂.star).cross u v / 2 ≤
        dist u (x n) + dist (y m) v + c.cross (x n) (y m) + 2 * C := by
      intro n m
      have hle := cross_comp_diagSeqMetric_le x y hC b u v n m
      have hbc := hbc_nm n m
      linarith [dist_nonneg (x := u) (y := x n), dist_nonneg (x := y m) (y := v)]
    have hge := cross_comp_diagSeqMetric_ge x y hC c u v
      (((a₁.comp b).comp a₂.star).cross u v / 2) hL
    linarith
  · intro heq
    have hle : InverseSemigroup.NaturalLE (mk a₁ * mk b * star (mk a₂))
        (mk a₁ * mk c * star (mk a₂)) := by
      rw [heq]
    change InverseSemigroup.NaturalLE
      (mk ((a₁.comp b).comp a₂.star)) (mk ((a₁.comp c).comp a₂.star)) at hle
    rw [naturalLE_iff] at hle
    obtain ⟨φ, hφ⟩ := hle
    have hk_pow : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        rw [h2k]
        push_cast
        linarith [hpow_ge1 k]
    obtain ⟨k, hk⟩ := exists_nat_gt (φ ⟨3 * C, Set.mem_Ici.mpr (by positivity)⟩ : ℝ)
    have hupper : ((a₁.comp b).comp a₂.star).cross (x k) (y k) ≤ 3 * C := by
      have hle := cross_comp_diagSeqMetric_le x y hC b (x k) (y k) k k
      simp only [dist_self, add_zero, zero_add] at hle
      linarith [hb_lt k]
    have hlower : (2 : ℝ) ^ k ≤ ((a₁.comp c).comp a₂.star).cross (x k) (y k) := by
      refine cross_comp_diagSeqMetric_ge x y hC c (x k) (y k) ((2 : ℝ) ^ k) fun n m ↦ ?_
      by_cases hnk : n = k
      · by_cases hmk : m = k
        · rw [hnk, hmk]
          simp only [dist_self, add_zero, zero_add]
          linarith [hc_gt k]
        · have hdist : (2 : ℝ) ^ k < dist (y m) (y k) := by
            rcases lt_or_gt_of_ne hmk with hlt | hgt
            · rw [dist_comm]
              have h1 := hsep_y k m hlt
              linarith [c.cross_nonneg (x m) (y m)]
            · have h1 := hsep_y m k hgt
              have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m :=
                pow_le_pow_right₀ (by norm_num) hgt.le
              linarith [c.cross_nonneg (x k) (y k)]
          linarith [dist_nonneg (x := x k) (y := x n), c.cross_nonneg (x n) (y m)]
      · have hdist : (2 : ℝ) ^ k < dist (x k) (x n) := by
          rcases lt_or_gt_of_ne hnk with hlt | hgt
          · have h1 := hsep_x k n hlt
            linarith [c.cross_nonneg (x n) (y n)]
          · rw [dist_comm]
            have h1 := hsep_x n k hgt
            have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n :=
              pow_le_pow_right₀ (by norm_num) hgt.le
            linarith [c.cross_nonneg (x k) (y k)]
        linarith [dist_nonneg (x := y m) (y := y k), c.cross_nonneg (x n) (y m)]
    have h0 := hφ (x k) (y k)
    have hphi3C : (φ ⟨((a₁.comp b).comp a₂.star).cross (x k) (y k),
        ((a₁.comp b).comp a₂.star).cross_mem_ici _ _⟩ : ℝ) ≤
        (φ ⟨3 * C, Set.mem_Ici.mpr (by positivity)⟩ : ℝ) :=
      HalfLineHomeomorph.monotone_coe_of_iciZero φ _ _ hupper
    linarith [hk_pow k]

end DiagonalSandwich

/-- For every metric space $X$, the inverse semigroup $M(X)$ (`DoubleMetricQuotient X`) of coarse
equivalence classes of metrics on the double of $X$ is fundamental
(`InverseSemigroup.IsFundamental`), i.e., conjugation on the semilattice of idempotents $E(M(X))$
separates distinct elements. -/
theorem isFundamental (X : Type*) [MetricSpace X] :
    InverseSemigroup.IsFundamental (DoubleMetricQuotient X) := by
  intro s t hconj
  obtain ⟨ds, rfl⟩ := exists_rep s
  obtain ⟨dt, rfl⟩ := exists_rep t
  by_contra hne
  have hnot : ¬ InverseSemigroup.NaturalLE (mk ds) (mk dt) ∨
      ¬ InverseSemigroup.NaturalLE (mk dt) (mk ds) := by
    by_contra hboth
    push Not at hboth
    exact hne (hboth.1.antisymm hboth.2)
  suffices key : ∀ ⦃b c : DoubleMetric X⦄,
      ¬ InverseSemigroup.NaturalLE (mk b) (mk c) →
      (∀ e ∈ InverseSemigroup.idempotents (DoubleMetricQuotient X),
        mk b * e * star (mk b) = mk c * e * star (mk c)) → False by
    rcases hnot with h1 | h2
    · exact key h1 hconj
    · exact key h2 fun e he ↦ (hconj e he).symm
  intro b c hnot_bc hcb
  obtain ⟨a₁, a₂, hstrict⟩ := exists_strictNaturalLE_mul_pair_of_not_naturalLE hnot_bc
  have hproj := hstrict.mul_star_self
  have h_eq : (a₁ * mk c * star a₂) * star (a₁ * mk c * star a₂) =
      (a₁ * mk b * star a₂) * star (a₁ * mk b * star a₂) := by
    have hidem : star a₂ * a₂ ∈ InverseSemigroup.idempotents (DoubleMetricQuotient X) :=
      InverseSemigroup.star_mul_self_mem_idempotents a₂
    have hce := hcb (star a₂ * a₂) hidem
    calc (a₁ * mk c * star a₂) * star (a₁ * mk c * star a₂)
        = a₁ * (mk c * (star a₂ * a₂) * star (mk c)) * star a₁ := by
            simp only [star_mul, star_star, mul_assoc]
      _ = a₁ * (mk b * (star a₂ * a₂) * star (mk b)) * star a₁ := by rw [hce]
      _ = (a₁ * mk b * star a₂) * star (a₁ * mk b * star a₂) := by
            simp only [star_mul, star_star, mul_assoc]
  exact hproj.ne h_eq

/-- Joint intended-domain witness: $M(\mathbb{R})$ (`DoubleMetricQuotient ℝ`) is simultaneously
nontrivial (`0 ≠ 1`), contains a non-idempotent element (`mk reflectionReal`), is fundamental, and
has an injective Munn representation `InverseSemigroup.munnRepHom`. -/
theorem isFundamental_real_witness :
    (0 : DoubleMetricQuotient ℝ) ≠ 1 ∧
      ¬ IsIdempotentElem (mk reflectionReal) ∧
      InverseSemigroup.IsFundamental (DoubleMetricQuotient ℝ) ∧
      Function.Injective (InverseSemigroup.munnRepHom (DoubleMetricQuotient ℝ)) :=
  ⟨zero_ne_one_real, not_isIdempotentElem_reflectionReal, isFundamental ℝ,
    InverseSemigroup.isFundamental_iff_injective_munnRepHom.mp (isFundamental ℝ)⟩

end DoubleMetricQuotient

end Papers.arxiv_2512_14918
