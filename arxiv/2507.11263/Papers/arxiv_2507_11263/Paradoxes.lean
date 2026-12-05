module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Taylor, Jiesen Wang, "Strategic
   Customer Behavior in an M/M/1 Feedback Queue with General Payoffs", arXiv:2507.11263,
   https://arxiv.org/abs/2507.11263. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2507_11263.Equilibria

/-!
# Stationary Queue-Length Distributions and Strategic Payoff Paradoxes

Stationary queue-length distributions, PASTA stationary expected individual payoffs, and Braess-type
equilibrium welfare paradoxes for Taylor and Wang, *Strategic Customer Behavior in an M/M/1 Feedback
Queue with General Payoffs* (`arXiv:2507.11263`), Sections 2 and 5:

1. **Stationary queue-length distributions and balance equations** (`feedbackQueueJumpRateN`,
   `feedbackQueueJumpRateR`, `feedbackQueueGenN`, `feedbackQueueGenR`, `feedbackStationaryDistN`,
   `feedbackStationaryDistR`, `vecMul_feedbackQueueGenN_eq_zero`,
   `vecMul_feedbackQueueGenR_eq_zero`): defines the birth-death continuous-time Markov generators
   of the aggregate queue length on `Fin (⌊x⌋₊ + 2)` under a symmetric threshold strategy
   $\mathcal{T}(x)$ in both the $N$-case and $R$-case, constructs their exact normalized stationary
   distributions $\bm{\pi}^{(x)}$ and $\widehat{\bm{\pi}}^{(x)}$, and proves `π ᵥ* Q = 0`,
   nonnegativity, and `∑ i, π_i = 1`.
2. **Stationary expected individual payoffs** (`feedbackStationaryPayoffN`,
   `feedbackStationaryPayoffR`): defines the PASTA stationary expected individual payoff
   $V(x) = \sum_{i=0}^{\lfloor x \rfloor} \pi_i^{(x)} u^{(x)}(i + 1) z_{i+1, i+1}^{(x)}(\alpha)$
   and its $R$-case analogue $\widehat{V}(x)$.
3. **Paradox 1 and Theorem 3 / Paradox 2**:
   - `exists_feedbackPayoff_paradox_discount`: decreasing the discount rate $\alpha_2 < \alpha_1$
     can strictly decrease the equilibrium stationary individual payoff $V(x_{e,2}) < V(x_{e,1})$.
   - `exists_feedbackPayoff_paradox_outsideOption`: decreasing the admission cost $v_2 < v_1$ can
     strictly decrease the equilibrium stationary individual payoff $V(x_{e,2}) < V(x_{e,1})$.
   - `feedbackStationaryPayoffR_eq_of_natCast` (Theorem 3, part 1): when $x_e = \widehat{x}_e = m$
     is an integer, $\widehat{V}(m) = V(m)$.
   - `exists_feedbackPayoff_paradox_reneging` (Theorem 3, part 2 / Paradox 2): explicit rational
     parameters with $1 = x_e < \widehat{x}_e = 17/14 < 2$ where permitting reneging strictly
     decreases stationary expected individual payoff ($\widehat{V}(\widehat{x}_e) < V(x_e)$).

## Main declarations

- `Papers.arxiv_2507_11263.feedbackQueueGenN`, `Papers.arxiv_2507_11263.feedbackQueueGenR`,
  `Papers.arxiv_2507_11263.feedbackStationaryDistN`,
  `Papers.arxiv_2507_11263.feedbackStationaryDistR`.
- `Papers.arxiv_2507_11263.vecMul_feedbackQueueGenN_eq_zero`,
  `Papers.arxiv_2507_11263.vecMul_feedbackQueueGenR_eq_zero`.
- - `Papers.arxiv_2507_11263.feedbackStationaryPayoffN`,
  `Papers.arxiv_2507_11263.feedbackStationaryPayoffR`.
- `Papers.arxiv_2507_11263.exists_feedbackPayoff_paradox_discount`,
  `Papers.arxiv_2507_11263.exists_feedbackPayoff_paradox_outsideOption`,
  `Papers.arxiv_2507_11263.feedbackStationaryPayoffR_eq_of_natCast`,
  `Papers.arxiv_2507_11263.exists_feedbackPayoff_paradox_reneging`.

## Source correspondence

- Section 2: equation `\eqref{eq:payoff}` (lines 168–172).
- Section 5: Paradox 1 (`\label{paradox1a}`, lines 542–572), Paradox 2
  (lines 576–578), and Theorem 3 (lines 580–615).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2507_11263

/-! ### 1. Birth-Death Queue-Length Generators and Stationary Distributions -/

section StationaryDistribution

/-- Off-diagonal jump rates of the aggregate queue length $L(t) \in \{0, \dots, \lfloor x \rfloor +
1\}$ in the non-reneging $M/M/1$ feedback queue under symmetric threshold strategy $x$: arrivals
from state $k$ to $k + 1$ occur at rate $\lambda u^{(x)}(k + 1)$, and departures from $k \ge 1$ to
$k - 1$ occur at effective rate $\mu q$. -/
def feedbackQueueJumpRateN (lam mu q x : ℝ) (i j : Fin (feedbackCutoff x + 1)) : ℝ :=
  if j.1 = i.1 + 1 then lam * feedbackJoinProb x ((i.1 : ℤ) + 1)
  else if 1 ≤ i.1 ∧ i.1 = j.1 + 1 then mu * q
  else 0

/-- Off-diagonal jump rates of the aggregate queue length in the reneging $M/M/1$ feedback queue
under symmetric threshold strategy $x$: arrivals from $k$ to $k + 1$ occur at rate
$\lambda u^{(x)}(k + 1)$, while departures from $k \ge 1$ to $k - 1$ occur at rate
$\mu (q + (1 - q)(1 - u^{(x)}(k)))$ since a failed service at queue length $k$ results in reneging
with probability $1 - u^{(x)}(k)$. -/
def feedbackQueueJumpRateR (lam mu q x : ℝ) (i j : Fin (feedbackCutoff x + 1)) : ℝ :=
  if j.1 = i.1 + 1 then lam * feedbackJoinProb x ((i.1 : ℤ) + 1)
  else if 1 ≤ i.1 ∧ i.1 = j.1 + 1 then mu * (q + (1 - q) * (1 - feedbackJoinProb x (i.1 : ℤ)))
  else 0

/-- Conservative CTMC generator of the aggregate queue length in the $N$-case. -/
def feedbackQueueGenN (lam mu q x : ℝ) :
    Matrix (Fin (feedbackCutoff x + 1)) (Fin (feedbackCutoff x + 1)) ℝ :=
  jumpRateMatrix (feedbackQueueJumpRateN lam mu q x)

/-- Conservative CTMC generator of the aggregate queue length in the $R$-case. -/
def feedbackQueueGenR (lam mu q x : ℝ) :
    Matrix (Fin (feedbackCutoff x + 1)) (Fin (feedbackCutoff x + 1)) ℝ :=
  jumpRateMatrix (feedbackQueueJumpRateR lam mu q x)

theorem isMarkovGenerator_feedbackQueueGenN {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hq0 : 0 ≤ q) :
    (feedbackQueueGenN lam mu q x).IsMarkovGenerator := by
  rw [feedbackQueueGenN, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  intro i j _
  dsimp only [feedbackQueueJumpRateN]
  have hp := feedbackJoinProb_nonneg x ((i.1 : ℤ) + 1)
  split_ifs <;> positivity

theorem isMarkovGenerator_feedbackQueueGenR {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (feedbackQueueGenR lam mu q x).IsMarkovGenerator := by
  rw [feedbackQueueGenR, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  intro i j _
  dsimp only [feedbackQueueJumpRateR]
  have hp := feedbackJoinProb_nonneg x ((i.1 : ℤ) + 1)
  have hr : 0 ≤ 1 - feedbackJoinProb x (i.1 : ℤ) := sub_nonneg.mpr (feedbackJoinProb_le_one x _)
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  split_ifs <;> positivity

/-- Unnormalized birth-death stationary weights in the $N$-case:
$w_0 = 1$, $w_k = (\lambda / (\mu q))^k$ for $1 \le k \le \lfloor x \rfloor$, and
$w_{\lfloor x \rfloor + 1} = (\lambda / (\mu q))^{\lfloor x \rfloor + 1} u^{(x)}(\lfloor x \rfloor +
1)$. -/
def feedbackStationaryWeightN (lam mu q x : ℝ) (k : ℕ) : ℝ :=
  ∏ r ∈ Finset.range k, (lam * feedbackJoinProb x ((r : ℤ) + 1) / (mu * q))

/-- Unnormalized birth-death stationary weights in the $R$-case. -/
def feedbackStationaryWeightR (lam mu q x : ℝ) (k : ℕ) : ℝ :=
  ∏ r ∈ Finset.range k,
    (lam * feedbackJoinProb x ((r : ℤ) + 1) /
      (mu * (q + (1 - q) * (1 - feedbackJoinProb x (((r + 1 : ℕ) : ℤ))))))

/-- Stationary queue-length distribution $\pi_i^{(x)}$ on `Fin (feedbackCutoff x + 1)` in the
$N$-case. -/
def feedbackStationaryDistN (lam mu q x : ℝ) (i : Fin (feedbackCutoff x + 1)) : ℝ :=
  feedbackStationaryWeightN lam mu q x i.1 /
    ∑ j : Fin (feedbackCutoff x + 1), feedbackStationaryWeightN lam mu q x j.1

/-- Stationary queue-length distribution $\widehat{\pi}_i^{(x)}$ on `Fin (feedbackCutoff x + 1)` in
the $R$-case. -/
def feedbackStationaryDistR (lam mu q x : ℝ) (i : Fin (feedbackCutoff x + 1)) : ℝ :=
  feedbackStationaryWeightR lam mu q x i.1 /
    ∑ j : Fin (feedbackCutoff x + 1), feedbackStationaryWeightR lam mu q x j.1

lemma feedbackStationaryDistN_def (lam mu q x : ℝ) (i : Fin (feedbackCutoff x + 1)) :
    feedbackStationaryDistN lam mu q x i =
      feedbackStationaryWeightN lam mu q x i.1 /
        ∑ j : Fin (feedbackCutoff x + 1), feedbackStationaryWeightN lam mu q x j.1 := rfl

lemma feedbackStationaryDistR_def (lam mu q x : ℝ) (i : Fin (feedbackCutoff x + 1)) :
    feedbackStationaryDistR lam mu q x i =
      feedbackStationaryWeightR lam mu q x i.1 /
        ∑ j : Fin (feedbackCutoff x + 1), feedbackStationaryWeightR lam mu q x j.1 := rfl

private lemma feedbackStationaryWeightN_zero (lam mu q x : ℝ) :
    feedbackStationaryWeightN lam mu q x 0 = 1 := by
  simp [feedbackStationaryWeightN]

private lemma feedbackStationaryWeightN_succ (lam mu q x : ℝ) (k : ℕ) :
    feedbackStationaryWeightN lam mu q x (k + 1) =
      feedbackStationaryWeightN lam mu q x k *
        (lam * feedbackJoinProb x ((k : ℤ) + 1) / (mu * q)) :=
  Finset.prod_range_succ _ k

private lemma feedbackStationaryWeightR_zero (lam mu q x : ℝ) :
    feedbackStationaryWeightR lam mu q x 0 = 1 := by
  simp [feedbackStationaryWeightR]

private lemma feedbackStationaryWeightR_succ (lam mu q x : ℝ) (k : ℕ) :
    feedbackStationaryWeightR lam mu q x (k + 1) =
      feedbackStationaryWeightR lam mu q x k *
        (lam * feedbackJoinProb x ((k : ℤ) + 1) /
          (mu * (q + (1 - q) * (1 - feedbackJoinProb x (((k + 1 : ℕ) : ℤ)))))) :=
  Finset.prod_range_succ _ k

private lemma feedbackStationaryWeightN_nonneg {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (k : ℕ) :
    0 ≤ feedbackStationaryWeightN lam mu q x k :=
  Finset.prod_nonneg fun _ _ ↦
    div_nonneg (mul_nonneg hlam (feedbackJoinProb_nonneg x _)) (mul_pos hmu hq0).le

private lemma feedbackStationaryWeightR_nonneg {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ feedbackStationaryWeightR lam mu q x k :=
  Finset.prod_nonneg fun _ _ ↦
    div_nonneg (mul_nonneg hlam (feedbackJoinProb_nonneg x _))
      (mul_pos hmu (add_pos_of_pos_of_nonneg hq0
        (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr (feedbackJoinProb_le_one x _))))).le

private lemma sum_feedbackStationaryWeightN_pos {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) :
    0 < ∑ j : Fin (feedbackCutoff x + 1), feedbackStationaryWeightN lam mu q x j.1 := by
  let z0 : Fin (feedbackCutoff x + 1) := ⟨0, Nat.succ_pos _⟩
  have hw0 : feedbackStationaryWeightN lam mu q x z0.1 = 1 := feedbackStationaryWeightN_zero _ _ _ _
  exact lt_of_lt_of_le (by rw [hw0]; exact zero_lt_one)
    (Finset.single_le_sum (fun j _ ↦ feedbackStationaryWeightN_nonneg hlam hmu hq0 j.1)
      (Finset.mem_univ z0))

private lemma sum_feedbackStationaryWeightR_pos {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 < ∑ j : Fin (feedbackCutoff x + 1), feedbackStationaryWeightR lam mu q x j.1 := by
  let z0 : Fin (feedbackCutoff x + 1) := ⟨0, Nat.succ_pos _⟩
  have hw0 : feedbackStationaryWeightR lam mu q x z0.1 = 1 := feedbackStationaryWeightR_zero _ _ _ _
  exact lt_of_lt_of_le (by rw [hw0]; exact zero_lt_one)
    (Finset.single_le_sum (fun j _ ↦ feedbackStationaryWeightR_nonneg hlam hmu hq0 hq1 j.1)
      (Finset.mem_univ z0))

/-- Nonnegativity of `feedbackStationaryDistN`. -/
theorem feedbackStationaryDistN_nonneg {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (i : Fin (feedbackCutoff x + 1)) :
    0 ≤ feedbackStationaryDistN lam mu q x i :=
  div_nonneg (feedbackStationaryWeightN_nonneg hlam hmu hq0 i.1)
    (sum_feedbackStationaryWeightN_pos hlam hmu hq0).le

/-- Total mass `∑ i, π_i^{(x)} = 1` for `feedbackStationaryDistN`. -/
theorem sum_feedbackStationaryDistN {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) :
    ∑ i : Fin (feedbackCutoff x + 1), feedbackStationaryDistN lam mu q x i = 1 := by
  simp only [feedbackStationaryDistN_def, ← Finset.sum_div]
  exact div_self (sum_feedbackStationaryWeightN_pos hlam hmu hq0).ne'

/-- Nonnegativity of `feedbackStationaryDistR`. -/
theorem feedbackStationaryDistR_nonneg {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (i : Fin (feedbackCutoff x + 1)) :
    0 ≤ feedbackStationaryDistR lam mu q x i :=
  div_nonneg (feedbackStationaryWeightR_nonneg hlam hmu hq0 hq1 i.1)
    (sum_feedbackStationaryWeightR_pos hlam hmu hq0 hq1).le

/-- Total mass `∑ i, \widehat{π}_i^{(x)} = 1` for `feedbackStationaryDistR`. -/
theorem sum_feedbackStationaryDistR {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑ i : Fin (feedbackCutoff x + 1), feedbackStationaryDistR lam mu q x i = 1 := by
  simp only [feedbackStationaryDistR_def, ← Finset.sum_div]
  exact div_self (sum_feedbackStationaryWeightR_pos hlam hmu hq0 hq1).ne'

/-- Detailed balance and CTMC stationarity `π ᵥ* Q = 0` for `feedbackStationaryDistN`. -/
theorem vecMul_feedbackQueueGenN_eq_zero {lam mu q x : ℝ}
    (hmu : 0 < mu) (hq0 : 0 < q) :
    feedbackStationaryDistN lam mu q x ᵥ* feedbackQueueGenN lam mu q x = 0 := by
  have hdb : ∀ i j : Fin (feedbackCutoff x + 1), i ≠ j →
      feedbackStationaryDistN lam mu q x i * feedbackQueueJumpRateN lam mu q x i j =
        feedbackStationaryDistN lam mu q x j * feedbackQueueJumpRateN lam mu q x j i := by
    intro i j _
    simp only [feedbackStationaryDistN_def, feedbackQueueJumpRateN]
    by_cases hij : j.1 = i.1 + 1
    · have hnot_ji : ¬ (i.1 = j.1 + 1) := by omega
      have h1j : 1 ≤ j.1 ∧ j.1 = i.1 + 1 := ⟨by omega, hij⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_ji,
        ite_eq_left_iff.mpr fun h ↦ absurd h1j h, hij,
        feedbackStationaryWeightN_succ]
      have hmuq : mu * q ≠ 0 := (mul_pos hmu hq0).ne'
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      congr 1
      field_simp [hmuq]
    · by_cases hji : i.1 = j.1 + 1
      · have h1i : 1 ≤ i.1 ∧ i.1 = j.1 + 1 := ⟨by omega, hji⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_left_iff.mpr fun h ↦ absurd h1i h,
          ite_eq_left_iff.mpr fun h ↦ absurd hji h, hji,
          feedbackStationaryWeightN_succ]
        have hmuq : mu * q ≠ 0 := (mul_pos hmu hq0).ne'
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        congr 1
        field_simp [hmuq]
      · have hnot1 : ¬ (1 ≤ i.1 ∧ i.1 = j.1 + 1) := fun h ↦ hji h.2
        have hnot2 : ¬ (1 ≤ j.1 ∧ j.1 = i.1 + 1) := fun h ↦ hij h.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hji,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
        ring
  ext j
  rw [Matrix.vecMul, dotProduct, Pi.zero_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    feedbackQueueGenN, jumpRateMatrix_diag]
  have hoff : ∀ i ∈ Finset.univ.erase j,
      feedbackStationaryDistN lam mu q x i *
        jumpRateMatrix (feedbackQueueJumpRateN lam mu q x) i j =
      feedbackStationaryDistN lam mu q x j * feedbackQueueJumpRateN lam mu q x j i := by
    intro i hi
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    rw [jumpRateMatrix_of_ne _ hne, hdb i j hne]
  rw [Finset.sum_congr rfl hoff, ← Finset.mul_sum]
  ring

/-- Detailed balance and CTMC stationarity `\widehat{π} ᵥ* Q_R = 0` for `feedbackStationaryDistR`.
-/
theorem vecMul_feedbackQueueGenR_eq_zero {lam mu q x : ℝ}
    (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    feedbackStationaryDistR lam mu q x ᵥ* feedbackQueueGenR lam mu q x = 0 := by
  have hdb : ∀ i j : Fin (feedbackCutoff x + 1), i ≠ j →
      feedbackStationaryDistR lam mu q x i * feedbackQueueJumpRateR lam mu q x i j =
        feedbackStationaryDistR lam mu q x j * feedbackQueueJumpRateR lam mu q x j i := by
    intro i j _
    simp only [feedbackStationaryDistR_def, feedbackQueueJumpRateR]
    by_cases hij : j.1 = i.1 + 1
    · have hnot_ji : ¬ (i.1 = j.1 + 1) := by omega
      have h1j : 1 ≤ j.1 ∧ j.1 = i.1 + 1 := ⟨by omega, hij⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_ji,
        ite_eq_left_iff.mpr fun h ↦ absurd h1j h, hij,
        feedbackStationaryWeightR_succ]
      have hden0 : q + (1 - q) * (1 - feedbackJoinProb x (((i.1 + 1 : ℕ) : ℤ))) ≠ 0 :=
        (add_pos_of_pos_of_nonneg hq0
          (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr (feedbackJoinProb_le_one x _)))).ne'
      have hden : mu * (q + (1 - q) * (1 - feedbackJoinProb x (((i.1 + 1 : ℕ) : ℤ)))) ≠ 0 :=
        mul_ne_zero hmu.ne' hden0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      congr 1
      field_simp [hmu.ne', hden0, hden]
    · by_cases hji : i.1 = j.1 + 1
      · have h1i : 1 ≤ i.1 ∧ i.1 = j.1 + 1 := ⟨by omega, hji⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_left_iff.mpr fun h ↦ absurd h1i h,
          ite_eq_left_iff.mpr fun h ↦ absurd hji h, hji,
          feedbackStationaryWeightR_succ]
        have hden0 : q + (1 - q) * (1 - feedbackJoinProb x (((j.1 + 1 : ℕ) : ℤ))) ≠ 0 :=
          (add_pos_of_pos_of_nonneg hq0
            (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr (feedbackJoinProb_le_one x _)))).ne'
        have hden : mu * (q + (1 - q) * (1 - feedbackJoinProb x (((j.1 + 1 : ℕ) : ℤ)))) ≠ 0 :=
          mul_ne_zero hmu.ne' hden0
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        congr 1
        field_simp [hmu.ne', hden0, hden]
      · have hnot1 : ¬ (1 ≤ i.1 ∧ i.1 = j.1 + 1) := fun h ↦ hji h.2
        have hnot2 : ¬ (1 ≤ j.1 ∧ j.1 = i.1 + 1) := fun h ↦ hij h.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hji,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
        ring
  ext j
  rw [Matrix.vecMul, dotProduct, Pi.zero_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    feedbackQueueGenR, jumpRateMatrix_diag]
  have hoff : ∀ i ∈ Finset.univ.erase j,
      feedbackStationaryDistR lam mu q x i *
        jumpRateMatrix (feedbackQueueJumpRateR lam mu q x) i j =
      feedbackStationaryDistR lam mu q x j * feedbackQueueJumpRateR lam mu q x j i := by
    intro i hi
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    rw [jumpRateMatrix_of_ne _ hne, hdb i j hne]
  rw [Finset.sum_congr rfl hoff, ← Finset.mul_sum]
  ring

end StationaryDistribution

/-! ### 2. PASTA Stationary Expected Individual Payoffs -/

section StationaryPayoff

/-- PASTA stationary expected individual payoff $V(x)$ in the non-reneging $M/M/1$ feedback queue
(Section 2):
$V(x) = \sum_{i=0}^{\lfloor x \rfloor} \pi_i^{(x)} u^{(x)}(i + 1) z_{i+1, i+1}^{(x)}(\alpha)$
(note that at $i = \lfloor x \rfloor + 1$, $u^{(x)}(\lfloor x \rfloor + 2) = 0$). -/
def feedbackStationaryPayoffN (lam mu q alpha v x : ℝ) : ℝ :=
  ∑ i : Fin (feedbackCutoff x),
    feedbackStationaryDistN lam mu q x ⟨i.1, i.2.trans (Nat.lt_succ_self _)⟩ *
      feedbackJoinProb x ((i.1 : ℤ) + 1) *
      feedbackPayoffN lam mu q alpha v x (i.1 + 1) (i.1 + 1)

/-- PASTA stationary expected individual payoff $\widehat{V}(x)$ in the reneging $M/M/1$ feedback
queue:
$\widehat{V}(x) = \sum_{i=0}^{\lfloor x \rfloor} \widehat{\pi}_i^{(x)} u^{(x)}(i + 1)
\widehat{z}_{i+1, i+1}^{(\lfloor x \rfloor + 1, x)}(\alpha)$. -/
def feedbackStationaryPayoffR (lam mu q alpha v x : ℝ) : ℝ :=
  ∑ i : Fin (feedbackCutoff x),
    feedbackStationaryDistR lam mu q x ⟨i.1, i.2.trans (Nat.lt_succ_self _)⟩ *
      feedbackJoinProb x ((i.1 : ℤ) + 1) *
      feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) (i.1 + 1) (i.1 + 1)

lemma feedbackStationaryPayoffN_def (lam mu q alpha v x : ℝ) :
    feedbackStationaryPayoffN lam mu q alpha v x =
      ∑ i : Fin (feedbackCutoff x),
        feedbackStationaryDistN lam mu q x ⟨i.1, i.2.trans (Nat.lt_succ_self _)⟩ *
          feedbackJoinProb x ((i.1 : ℤ) + 1) *
          feedbackPayoffN lam mu q alpha v x (i.1 + 1) (i.1 + 1) := rfl

lemma feedbackStationaryPayoffR_def (lam mu q alpha v x : ℝ) :
    feedbackStationaryPayoffR lam mu q alpha v x =
      ∑ i : Fin (feedbackCutoff x),
        feedbackStationaryDistR lam mu q x ⟨i.1, i.2.trans (Nat.lt_succ_self _)⟩ *
          feedbackJoinProb x ((i.1 : ℤ) + 1) *
          feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) (i.1 + 1) (i.1 + 1) := rfl

lemma feedbackStationaryPayoffN_eq_sum_range (lam mu q alpha v x : ℝ) :
    feedbackStationaryPayoffN lam mu q alpha v x =
      (∑ i ∈ Finset.range (feedbackCutoff x),
        feedbackStationaryWeightN lam mu q x i *
          feedbackJoinProb x ((i : ℤ) + 1) *
          feedbackPayoffN lam mu q alpha v x (i + 1) (i + 1)) /
        ∑ j ∈ Finset.range (feedbackCutoff x + 1), feedbackStationaryWeightN lam mu q x j := by
  rw [feedbackStationaryPayoffN_def]
  simp only [feedbackStationaryDistN_def, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  · exact Fin.sum_univ_eq_sum_range
      (fun i ↦ feedbackStationaryWeightN lam mu q x i *
        feedbackJoinProb x ((i : ℤ) + 1) *
        feedbackPayoffN lam mu q alpha v x (i + 1) (i + 1))
      (feedbackCutoff x)
  · exact Fin.sum_univ_eq_sum_range (feedbackStationaryWeightN lam mu q x) (feedbackCutoff x + 1)

lemma feedbackStationaryPayoffR_eq_sum_range (lam mu q alpha v x : ℝ) :
    feedbackStationaryPayoffR lam mu q alpha v x =
      (∑ i ∈ Finset.range (feedbackCutoff x),
        feedbackStationaryWeightR lam mu q x i *
          feedbackJoinProb x ((i : ℤ) + 1) *
          feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) (i + 1) (i + 1)) /
        ∑ j ∈ Finset.range (feedbackCutoff x + 1), feedbackStationaryWeightR lam mu q x j := by
  rw [feedbackStationaryPayoffR_def]
  simp only [feedbackStationaryDistR_def, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  · exact Fin.sum_univ_eq_sum_range
      (fun i ↦ feedbackStationaryWeightR lam mu q x i *
        feedbackJoinProb x ((i : ℤ) + 1) *
        feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) (i + 1) (i + 1))
      (feedbackCutoff x)
  · exact Fin.sum_univ_eq_sum_range (feedbackStationaryWeightR lam mu q x) (feedbackCutoff x + 1)

/-- **Theorem 3, Part 1** (Section 5, lines 580–584): When $x = m$ is an integer, the stationary
queue-length distributions and stationary expected individual payoffs in the $R$-case and $N$-case
coincide: $\widehat{\bm{\pi}}^{(m)} = \bm{\pi}^{(m)}$ and $\widehat{V}(m) = V(m)$. -/
theorem feedbackStationaryPayoffR_eq_of_natCast {m : ℕ} {lam mu q alpha v : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) :
    feedbackStationaryDistR lam mu q (m : ℝ) = feedbackStationaryDistN lam mu q (m : ℝ) ∧
      feedbackStationaryPayoffR lam mu q alpha v (m : ℝ) =
        feedbackStationaryPayoffN lam mu q alpha v (m : ℝ) := by
  have hw_eq : ∀ k ≤ m + 1,
      feedbackStationaryWeightR lam mu q (m : ℝ) k =
        feedbackStationaryWeightN lam mu q (m : ℝ) k := by
    intro k hk
    induction k with
    | zero => simp [feedbackStationaryWeightR_zero, feedbackStationaryWeightN_zero]
    | succ k ih =>
      rw [feedbackStationaryWeightR_succ, feedbackStationaryWeightN_succ, ih (by omega)]
      by_cases hkm : k < m
      · have hr1 : feedbackJoinProb (m : ℝ) (((k + 1 : ℕ) : ℤ)) = 1 := by
          rw [feedbackJoinProb_natCast_eq]; simp [show (k + 1 : ℤ) ≤ m by omega]
        rw [hr1]; ring
      · have hkeq : k = m := by omega
        subst hkeq
        have hj0 : feedbackJoinProb (k : ℝ) ((k : ℤ) + 1) = 0 := by
          rw [feedbackJoinProb_natCast_eq]; simp
        simp [hj0]
  have hcut : feedbackCutoff (m : ℝ) = m + 1 := feedbackCutoff_natCast m
  have hdist_eq :
      feedbackStationaryDistR lam mu q (m : ℝ) = feedbackStationaryDistN lam mu q (m : ℝ) := by
    ext i
    simp only [feedbackStationaryDistR_def, feedbackStationaryDistN_def]
    rw [hw_eq i.1 (by omega)]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hw_eq j.1 (by omega)
  refine ⟨hdist_eq, ?_⟩
  rw [feedbackStationaryPayoffR_eq_sum_range, feedbackStationaryPayoffN_eq_sum_range, hcut]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him1 : i < m + 1 := Finset.mem_range.mp hi
    rw [hw_eq i (by omega)]
    by_cases him : i < m
    · have hpay := (feedbackPayoffR_eq_feedbackPayoffN_of_natCast (m := m) (lam := lam) (mu := mu)
        (q := q) (alpha := alpha) (v := v) hlam hmu hq0 hq1 hα (by omega : 1 ≤ i + 1)
        (by omega : i + 1 ≤ m)).2
      rw [hpay]
    · have hieq : i = m := by omega
      have hj0 : feedbackJoinProb (m : ℝ) ((i : ℤ) + 1) = 0 := by
        rw [hieq, feedbackJoinProb_natCast_eq]; simp
      rw [hj0, mul_zero, zero_mul, zero_mul]
  · exact Finset.sum_congr rfl fun j hj ↦ hw_eq j (by have := Finset.mem_range.mp hj; omega)

end StationaryPayoff

/-! ### 3. Paradox 1 and Theorem 3 / Paradox 2 Witnesses -/

section ParadoxWitnesses

private lemma stationaryPayoffN_eval_one {lam mu q alpha v : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) :
    feedbackStationaryPayoffN lam mu q alpha v 1 =
      (mu * q / (mu * q + lam)) * feedbackPayoffN lam mu q alpha v 1 1 1 := by
  have hcut1 : feedbackCutoff 1 = 2 := by simpa using feedbackCutoff_natCast 1
  have hj1 : feedbackJoinProb 1 1 = 1 := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  have hj2 : feedbackJoinProb 1 2 = 0 := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  have hw0 : feedbackStationaryWeightN lam mu q 1 0 = 1 := feedbackStationaryWeightN_zero _ _ _ _
  have hw1 : feedbackStationaryWeightN lam mu q 1 1 = lam / (mu * q) := by
    rw [feedbackStationaryWeightN_succ, hw0, one_mul]
    have : feedbackJoinProb 1 (((0 : ℕ) : ℤ) + 1) = 1 := hj1
    rw [this, mul_one]
  have hw2 : feedbackStationaryWeightN lam mu q 1 2 = 0 := by
    rw [feedbackStationaryWeightN_succ]
    have : feedbackJoinProb 1 (((1 : ℕ) : ℤ) + 1) = 0 := hj2
    rw [this]; ring
  rw [feedbackStationaryPayoffN_eq_sum_range, hcut1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw0, hw1, hw2]
  have hj1' : feedbackJoinProb 1 (((0 : ℕ) : ℤ) + 1) = 1 := hj1
  have hj2' : feedbackJoinProb 1 (((1 : ℕ) : ℤ) + 1) = 0 := hj2
  rw [hj1', hj2']
  have hmuq : mu * q ≠ 0 := (mul_pos hmu hq0).ne'
  have hden : mu * q + lam ≠ 0 := by positivity
  field_simp [hmuq, hden]; ring

private lemma stationaryPayoffN_eval_two {lam mu q alpha v : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) :
    feedbackStationaryPayoffN lam mu q alpha v 2 =
      ((mu * q) ^ 2 * feedbackPayoffN lam mu q alpha v 2 1 1 +
        (mu * q) * lam * feedbackPayoffN lam mu q alpha v 2 2 2) /
      ((mu * q) ^ 2 + (mu * q) * lam + lam ^ 2) := by
  have hcut2 : feedbackCutoff 2 = 3 := by simpa using feedbackCutoff_natCast 2
  have hj1 : feedbackJoinProb 2 1 = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  have hj2 : feedbackJoinProb 2 2 = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  have hj3 : feedbackJoinProb 2 3 = 0 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  have hw0 : feedbackStationaryWeightN lam mu q 2 0 = 1 := feedbackStationaryWeightN_zero _ _ _ _
  have hw1 : feedbackStationaryWeightN lam mu q 2 1 = lam / (mu * q) := by
    rw [feedbackStationaryWeightN_succ, hw0, one_mul]
    have : feedbackJoinProb 2 (((0 : ℕ) : ℤ) + 1) = 1 := hj1
    rw [this, mul_one]
  have hw2 : feedbackStationaryWeightN lam mu q 2 2 = (lam / (mu * q)) ^ 2 := by
    rw [feedbackStationaryWeightN_succ, hw1]
    have : feedbackJoinProb 2 (((1 : ℕ) : ℤ) + 1) = 1 := hj2
    rw [this, mul_one, sq]
  have hw3 : feedbackStationaryWeightN lam mu q 2 3 = 0 := by
    rw [feedbackStationaryWeightN_succ]
    have : feedbackJoinProb 2 (((2 : ℕ) : ℤ) + 1) = 0 := hj3
    rw [this]; ring
  rw [feedbackStationaryPayoffN_eq_sum_range, hcut2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw0, hw1, hw2, hw3]
  have hj1' : feedbackJoinProb 2 (((0 : ℕ) : ℤ) + 1) = 1 := hj1
  have hj2' : feedbackJoinProb 2 (((1 : ℕ) : ℤ) + 1) = 1 := hj2
  have hj3' : feedbackJoinProb 2 (((2 : ℕ) : ℤ) + 1) = 0 := hj3
  rw [hj1', hj2', hj3']
  have hmuq : mu * q ≠ 0 := (mul_pos hmu hq0).ne'
  have hden : (mu * q) ^ 2 + (mu * q) * lam + lam ^ 2 ≠ 0 := by
    have : 0 < (mu * q) ^ 2 := sq_pos_of_pos (mul_pos hmu hq0)
    have : 0 ≤ (mu * q) * lam := mul_nonneg (mul_pos hmu hq0).le hlam
    have : 0 ≤ lam ^ 2 := sq_nonneg lam
    linarith
  field_simp [hmuq, hden]; ring

/-- Helper verifying an exact 6-state rational solution of Poisson's equation for `M = 3, x = 2`.
-/
private lemma feedbackGammaNWith_three_two_eval {lam mu q alpha : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (g11 g12 g22 g13 g23 g33 : ℝ)
    (he11 : (lam + mu + alpha) * g11 = lam * g12 + mu * q + mu * (1 - q) * g11)
    (he12 : (lam + mu + alpha) * g12 = lam * g12 + mu * q + mu * (1 - q) * g22)
    (he22 : (lam + mu + alpha) * g22 = lam * g22 + mu * q * g11 + mu * (1 - q) * g12)
    (he13 : (lam + mu + alpha) * g13 = lam * g13 + mu * q + mu * (1 - q) * g33)
    (he23 : (lam + mu + alpha) * g23 = lam * g23 + mu * q * g12 + mu * (1 - q) * g13)
    (he33 : (lam + mu + alpha) * g33 = lam * g33 + mu * q * g22 + mu * (1 - q) * g23) :
    feedbackGammaEntryN lam mu q alpha 2 1 1 = g11 ∧
      feedbackGammaEntryN lam mu q alpha 2 2 2 = g22 ∧
      feedbackGammaEntryN lam mu q alpha 2 3 3 = g33 := by
  have hjoin : feedbackJoinProb 2 (((3 : ℕ) : ℤ) + 1) = 0 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  let cand : FeedbackTransient 3 → ℝ := fun s ↦
    if s.pos = 1 ∧ s.total = 1 then g11
    else if s.pos = 1 ∧ s.total = 2 then g12
    else if s.pos = 2 ∧ s.total = 2 then g22
    else if s.pos = 1 ∧ s.total = 3 then g13
    else if s.pos = 2 ∧ s.total = 3 then g23
    else g33
  have hden : lam + mu + alpha ≠ 0 := by linarith
  have hj1 : feedbackJoinProb 2 (1 : ℤ) = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  have hj2 : feedbackJoinProb 2 (2 : ℤ) = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  have hj3 : feedbackJoinProb 2 (3 : ℤ) = 0 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  have hj4 : feedbackJoinProb 2 (4 : ℤ) = 0 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  have hpoiss :
      ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith 3 lam mu q alpha 2) *ᵥ cand =
        feedbackExitRewardVec lam mu q alpha 3 := by
    ext t
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
      sum_feedbackTransProbNWith_mul lam mu q alpha 2 hjoin cand t,
      feedbackExitRewardVec_apply]
    have hcases : (t.pos = 1 ∧ t.total = 1) ∨ (t.pos = 1 ∧ t.total = 2) ∨
        (t.pos = 2 ∧ t.total = 2) ∨ (t.pos = 1 ∧ t.total = 3) ∨
        (t.pos = 2 ∧ t.total = 3) ∨ (t.pos = 3 ∧ t.total = 3) := by
      have := t.pos_ge; have := t.pos_le; have := t.total_le; omega
    rcases hcases with ⟨hp, ht⟩ | ⟨hp, ht⟩ | ⟨hp, ht⟩ | ⟨hp, ht⟩ | ⟨hp, ht⟩ | ⟨hp, ht⟩
    · have hlt : t.total < 3 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hlt),
        ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have ht' : (t.total : ℤ) + 1 = 2 := by omega
      rw [ht', hj2]; dsimp [cand]; simp only [hp, ht, and_self, ↓reduceIte]
      norm_num
      field_simp [hden]; linear_combination he11
    · have hlt : t.total < 3 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hlt),
        ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have ht' : (t.total : ℤ) + 1 = 3 := by omega
      rw [ht', hj3]; dsimp [cand]; simp only [hp, ht, and_self, ↓reduceIte]
      norm_num
      field_simp [hden]; linear_combination he12
    · have hne1 : t.pos ≠ 1 := by omega
      have hlt : t.total < 3 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hne1), dite_eq_left_of_eq_true (eq_true hlt),
        ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
      have ht' : (t.total : ℤ) + 1 = 3 := by omega
      rw [ht', hj3]; dsimp [cand]; simp only [hp, ht, and_self, ↓reduceIte]
      norm_num
      field_simp [hden]; linear_combination he22
    · have hlt : ¬ t.total < 3 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_right_of_eq_false (eq_false hlt),
        ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have ht' : (t.total : ℤ) + 1 = 4 := by omega
      rw [ht', hj4]; dsimp [cand]; simp only [hp, ht, and_self, ↓reduceIte]
      norm_num
      field_simp [hden]; linear_combination he13
    · have hne1 : t.pos ≠ 1 := by omega
      have hlt : ¬ t.total < 3 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hne1), dite_eq_right_of_eq_false (eq_false hlt),
        ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
      have ht' : (t.total : ℤ) + 1 = 4 := by omega
      rw [ht', hj4]; dsimp [cand]; simp only [hp, ht, and_self, ↓reduceIte]
      norm_num
      field_simp [hden]; linear_combination he23
    · have hne1 : t.pos ≠ 1 := by omega
      have hlt : ¬ t.total < 3 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hne1), dite_eq_right_of_eq_false (eq_false hlt),
        ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
      have ht' : (t.total : ℤ) + 1 = 4 := by omega
      rw [ht', hj4]; dsimp [cand]; simp only [hp, ht, and_self, ↓reduceIte]
      norm_num
      field_simp [hden]; linear_combination he33
  have hcand := eq_feedbackGammaNWith_of_poisson (M := 3) hlam hmu hq0 hq1 hα hjoin hpoiss
  refine ⟨?_, ?_, ?_⟩
  · rw [feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα (by norm_num) hjoin
      le_rfl le_rfl (by omega), ← hcand]
    dsimp [cand]
  · rw [feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα (by norm_num) hjoin
      (by omega) le_rfl (by omega), ← hcand]
    dsimp [cand]
  · rw [feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα (by norm_num) hjoin
      (by omega) le_rfl le_rfl, ← hcand]
    dsimp [cand]

/-- Helper characterizing unique integer Nash equilibrium $x_e = 1$ or $x_e = 2$ in the $N$-case. -/
private lemma unique_isFeedbackNashEqN_of_int {lam mu q alpha v : ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha)
    (hz0 : 0 < feedbackPayoffN lam mu q alpha v 0 1 1)
    (hhi : feedbackPayoffN lam mu q alpha v (m : ℝ) (m + 1) (m + 1) < 0)
    (hlo : 0 < feedbackPayoffN lam mu q alpha v (m : ℝ) m m) :
    ∀ x, IsFeedbackNashEqN lam mu q alpha v x ↔ x = (m : ℝ) := by
  intro x
  constructor
  · intro hx
    rcases (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mp hx with
      ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨k, hk1, rfl, hk_hi, hk_lo⟩ | ⟨k, hk1, hk_hi, hk_lo, _, _⟩
    · linarith
    · linarith
    · rcases lt_trichotomy k m with hlt | rfl | hgt
      · have h1 : feedbackPayoffN lam mu q alpha v (m : ℝ) m m ≤
            feedbackPayoffN lam mu q alpha v (m : ℝ) (k + 1) (k + 1) := by
          rw [feedbackPayoffN_def, feedbackPayoffN_def]
          exact sub_le_sub_right (feedbackGammaEntryN_diag_antitone hlam.le hmu hq0 hq1.le hα.le
            (Nat.cast_nonneg m) (by omega) (by omega)) v
        have h2 : feedbackPayoffN lam mu q alpha v (m : ℝ) (k + 1) (k + 1) ≤
            feedbackPayoffN lam mu q alpha v (k : ℝ) (k + 1) (k + 1) := by
          rw [feedbackPayoffN_def, feedbackPayoffN_def]
          exact sub_le_sub_right (feedbackGammaEntryN_anti_threshold hlam.le hmu hq0 hq1.le hα.le
            (Nat.cast_nonneg k) (by exact_mod_cast hlt.le) (k + 1) (k + 1)) v
        linarith
      · rfl
      · have h1 : feedbackPayoffN lam mu q alpha v (k : ℝ) k k ≤
            feedbackPayoffN lam mu q alpha v (k : ℝ) (m + 1) (m + 1) := by
          rw [feedbackPayoffN_def, feedbackPayoffN_def]
          exact sub_le_sub_right (feedbackGammaEntryN_diag_antitone hlam.le hmu hq0 hq1.le hα.le
            (Nat.cast_nonneg k) (by omega) (by omega)) v
        have h2 : feedbackPayoffN lam mu q alpha v (k : ℝ) (m + 1) (m + 1) ≤
            feedbackPayoffN lam mu q alpha v (m : ℝ) (m + 1) (m + 1) := by
          rw [feedbackPayoffN_def, feedbackPayoffN_def]
          exact sub_le_sub_right (feedbackGammaEntryN_anti_threshold hlam.le hmu hq0 hq1.le hα.le
            (Nat.cast_nonneg m) (by exact_mod_cast hgt.le) (m + 1) (m + 1)) v
        linarith
    · rcases lt_or_ge k m with hlt | hge
      · have h1 : feedbackPayoffN lam mu q alpha v (m : ℝ) m m ≤
            feedbackPayoffN lam mu q alpha v (m : ℝ) (k + 1) (k + 1) := by
          rw [feedbackPayoffN_def, feedbackPayoffN_def]
          exact sub_le_sub_right (feedbackGammaEntryN_diag_antitone hlam.le hmu hq0 hq1.le hα.le
            (Nat.cast_nonneg m) (by omega) (by omega)) v
        have h2 : feedbackPayoffN lam mu q alpha v (m : ℝ) (k + 1) (k + 1) ≤
            feedbackPayoffN lam mu q alpha v ((k + 1 : ℕ) : ℝ) (k + 1) (k + 1) := by
          rw [feedbackPayoffN_def, feedbackPayoffN_def]
          exact sub_le_sub_right (feedbackGammaEntryN_anti_threshold hlam.le hmu hq0 hq1.le hα.le
            (Nat.cast_nonneg (k + 1)) (by exact_mod_cast hlt) (k + 1) (k + 1)) v
        linarith
      · have h1 : feedbackPayoffN lam mu q alpha v (k : ℝ) (k + 1) (k + 1) ≤
            feedbackPayoffN lam mu q alpha v (k : ℝ) (m + 1) (m + 1) := by
          rw [feedbackPayoffN_def, feedbackPayoffN_def]
          exact sub_le_sub_right (feedbackGammaEntryN_diag_antitone hlam.le hmu hq0 hq1.le hα.le
            (Nat.cast_nonneg k) (by omega) (Nat.succ_le_succ hge)) v
        have h2 : feedbackPayoffN lam mu q alpha v (k : ℝ) (m + 1) (m + 1) ≤
            feedbackPayoffN lam mu q alpha v (m : ℝ) (m + 1) (m + 1) := by
          rw [feedbackPayoffN_def, feedbackPayoffN_def]
          exact sub_le_sub_right (feedbackGammaEntryN_anti_threshold hlam.le hmu hq0 hq1.le hα.le
            (Nat.cast_nonneg m) (by exact_mod_cast hge) (m + 1) (m + 1)) v
        linarith
  · rintro rfl
    exact (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mpr
      (Or.inr (Or.inr (Or.inl ⟨m, hm1, rfl, hhi.le, hlo.le⟩)))

/-- **Paradox 1a** (`\label{paradox1a}`, discount rate $\alpha$): There exist queue parameters
$\lambda, \mu > 0$, $0 < q < 1$, $v > 0$, and discount rates $0 < \alpha_2 < \alpha_1$ with unique
Nash equilibria $x_{e,1} < x_{e,2}$ such that decreasing the discount rate strictly decreases the
stationary expected individual payoff: $V(\alpha_2, x_{e,2}) < V(\alpha_1, x_{e,1})$. -/
theorem exists_feedbackPayoff_paradox_discount :
    ∃ (lam mu q v alpha₁ alpha₂ x₁ x₂ : ℝ),
      0 < lam ∧ 0 < mu ∧ 0 < q ∧ q < 1 ∧ 0 < v ∧
      0 < alpha₂ ∧ alpha₂ < alpha₁ ∧
      (∀ x, IsFeedbackNashEqN lam mu q alpha₁ v x ↔ x = x₁) ∧
      (∀ x, IsFeedbackNashEqN lam mu q alpha₂ v x ↔ x = x₂) ∧
      x₁ < x₂ ∧
      feedbackStationaryPayoffN lam mu q alpha₂ v x₂ <
        feedbackStationaryPayoffN lam mu q alpha₁ v x₁ := by
  have hg2 := feedbackGammaNWith_three_two_eval (lam := 5) (mu := 1) (q := 1 / 2) (alpha := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (242 / 403) (238 / 403) (192 / 403) (25894 / 47151) (21496 / 47151) (17584 / 47151)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz1_0 : feedbackPayoffN 5 1 (1 / 2) (1 / 2) (3 / 7) 0 1 1 = 1 / 14 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_one_one_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl zero_le_one]
    norm_num
  have hz1_11 : feedbackPayoffN 5 1 (1 / 2) (1 / 2) (3 / 7) 1 1 1 = 1 / 14 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_one_one_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl]
    norm_num
  have hz1_22 : feedbackPayoffN 5 1 (1 / 2) (1 / 2) (3 / 7) 1 2 2 = -13 / 112 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_two_two_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl]
    norm_num
  have hz2_0 : feedbackPayoffN 5 1 (1 / 2) (1 / 4) (3 / 7) 0 1 1 = 5 / 21 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_one_one_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl zero_le_one]
    norm_num
  have hz2_11 : feedbackPayoffN 5 1 (1 / 2) (1 / 4) (3 / 7) 2 1 1 = 485 / 2821 := by
    rw [feedbackPayoffN_def, hg2.1]; norm_num
  have hz2_22 : feedbackPayoffN 5 1 (1 / 2) (1 / 4) (3 / 7) 2 2 2 = 135 / 2821 := by
    rw [feedbackPayoffN_def, hg2.2.1]; norm_num
  have hz2_33 : feedbackPayoffN 5 1 (1 / 2) (1 / 4) (3 / 7) 2 3 3 = -18365 / 330057 := by
    rw [feedbackPayoffN_def, hg2.2.2]; norm_num
  refine ⟨5, 1, 1 / 2, 3 / 7, 1 / 2, 1 / 4, 1, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, by norm_num, ?_⟩
  · simpa using unique_isFeedbackNashEqN_of_int (lam := 5) (mu := 1) (q := 1 / 2)
      (alpha := 1 / 2) (v := 3 / 7) (m := 1) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by simpa using hz1_22.trans_lt (by norm_num))
      (by simpa using (by norm_num : (0 : ℝ) < 1 / 14).trans_eq hz1_11.symm)
  · have hu := unique_isFeedbackNashEqN_of_int (lam := 5) (mu := 1) (q := 1 / 2)
      (alpha := 1 / 4) (v := 3 / 7) (m := 2) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]; linarith)
      (by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]; linarith)
    simpa [show ((2 : ℕ) : ℝ) = 2 by norm_num] using hu
  · rw [stationaryPayoffN_eval_two (by norm_num) (by norm_num) (by norm_num),
      stationaryPayoffN_eval_one (by norm_num) (by norm_num) (by norm_num),
      hz2_11, hz2_22, hz1_11]
    norm_num

/-- **Paradox 1b** (`\label{paradox1a}`, outside option $v$): There exist queue parameters
$\lambda, \mu > 0$, $0 < q < 1$, $\alpha > 0$, and admission costs $0 < v_2 < v_1$ with unique Nash
equilibria $x_{e,1} < x_{e,2}$ such that decreasing $v$ strictly decreases the stationary expected
individual payoff: $V(v_2, x_{e,2}) < V(v_1, x_{e,1})$. -/
theorem exists_feedbackPayoff_paradox_outsideOption :
    ∃ (lam mu q alpha v₁ v₂ x₁ x₂ : ℝ),
      0 < lam ∧ 0 < mu ∧ 0 < q ∧ q < 1 ∧ 0 < alpha ∧
      0 < v₂ ∧ v₂ < v₁ ∧
      (∀ x, IsFeedbackNashEqN lam mu q alpha v₁ x ↔ x = x₁) ∧
      (∀ x, IsFeedbackNashEqN lam mu q alpha v₂ x ↔ x = x₂) ∧
      x₁ < x₂ ∧
      feedbackStationaryPayoffN lam mu q alpha v₂ x₂ <
        feedbackStationaryPayoffN lam mu q alpha v₁ x₁ := by
  have hg2 := feedbackGammaNWith_three_two_eval (lam := 5) (mu := 1) (q := 1 / 2) (alpha := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (19 / 43) (37 / 86) (25 / 86) (443 / 1118) (154 / 559) (211 / 1118)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz1_0 : feedbackPayoffN 5 1 (1 / 2) (1 / 2) (2 / 5) 0 1 1 = 1 / 10 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_one_one_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl zero_le_one]
    norm_num
  have hz1_11 : feedbackPayoffN 5 1 (1 / 2) (1 / 2) (2 / 5) 1 1 1 = 1 / 10 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_one_one_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl]
    norm_num
  have hz1_22 : feedbackPayoffN 5 1 (1 / 2) (1 / 2) (2 / 5) 1 2 2 = -7 / 80 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_two_two_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl]
    norm_num
  have hz2_0 : feedbackPayoffN 5 1 (1 / 2) (1 / 2) (1 / 4) 0 1 1 = 1 / 4 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_one_one_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl zero_le_one]
    norm_num
  have hz2_11 : feedbackPayoffN 5 1 (1 / 2) (1 / 2) (1 / 4) 2 1 1 = 33 / 172 := by
    rw [feedbackPayoffN_def, hg2.1]; norm_num
  have hz2_22 : feedbackPayoffN 5 1 (1 / 2) (1 / 2) (1 / 4) 2 2 2 = 7 / 172 := by
    rw [feedbackPayoffN_def, hg2.2.1]; norm_num
  have hz2_33 : feedbackPayoffN 5 1 (1 / 2) (1 / 2) (1 / 4) 2 3 3 = -137 / 2236 := by
    rw [feedbackPayoffN_def, hg2.2.2]; norm_num
  refine ⟨5, 1, 1 / 2, 1 / 2, 2 / 5, 1 / 4, 1, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, by norm_num, ?_⟩
  · simpa using unique_isFeedbackNashEqN_of_int (lam := 5) (mu := 1) (q := 1 / 2)
      (alpha := 1 / 2) (v := 2 / 5) (m := 1) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by simpa using hz1_22.trans_lt (by norm_num))
      (by simpa using (by norm_num : (0 : ℝ) < 1 / 10).trans_eq hz1_11.symm)
  · have hu := unique_isFeedbackNashEqN_of_int (lam := 5) (mu := 1) (q := 1 / 2)
      (alpha := 1 / 2) (v := 1 / 4) (m := 2) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]; linarith)
      (by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]; linarith)
    simpa [show ((2 : ℕ) : ℝ) = 2 by norm_num] using hu
  · rw [stationaryPayoffN_eval_two (by norm_num) (by norm_num) (by norm_num),
      stationaryPayoffN_eval_one (by norm_num) (by norm_num) (by norm_num),
      hz2_11, hz2_22, hz1_11]
    norm_num

/-- **Theorem 3, Part 2 / Paradox 2** (Section 5, lines 576–615): There exist parameters
$\lambda, \mu > 0$, $0 < q < 1$, $\alpha > 0$, $v > 0$, and $m \ge 1$ with unique Nash equilibria
$x_e = m < \widehat{x}_e < m + 1$ such that permitting reneging strictly decreases the stationary
expected individual payoff: $\widehat{V}(\widehat{x}_e) < V(x_e)$. -/
theorem exists_feedbackPayoff_paradox_reneging :
    ∃ (lam mu q alpha v : ℝ) (m : ℕ) (xR : ℝ),
      1 ≤ m ∧ 0 < lam ∧ 0 < mu ∧ 0 < q ∧ q < 1 ∧ 0 < alpha ∧ 0 < v ∧
      (∀ x, IsFeedbackNashEqN lam mu q alpha v x ↔ x = (m : ℝ)) ∧
      (∀ x, IsFeedbackNashEqR lam mu q alpha v x ↔ x = xR) ∧
      (m : ℝ) < xR ∧ xR < (m : ℝ) + 1 ∧
      feedbackStationaryPayoffR lam mu q alpha v xR <
        feedbackStationaryPayoffN lam mu q alpha v (m : ℝ) := by
  have hfl_xR : ⌊(17 / 14 : ℝ)⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfl_nat_xR : ⌊(17 / 14 : ℝ)⌋₊ = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hcut_xR : feedbackCutoff (17 / 14) = 2 := by
    rw [feedbackCutoff_def, hfl_nat_xR]
  have hj1_xR : feedbackJoinProb (17 / 14) (1 : ℤ) = 1 :=
    feedbackJoinProb_of_le _ (by rw [hfl_xR])
  have hj2_xR : feedbackJoinProb (17 / 14) (2 : ℤ) = 3 / 14 := by
    have h := feedbackJoinProb_floor_add_one (17 / 14 : ℝ)
    rw [hfl_xR] at h
    simpa using (h.trans (by norm_num))
  have hj3_xR : feedbackJoinProb (17 / 14) (3 : ℤ) = 0 :=
    feedbackJoinProb_of_add_two_le _ (by rw [hfl_xR]; omega)
  have hjoin_xR : feedbackJoinProb (17 / 14) (((2 : ℕ) : ℤ) + 1) = 0 := by simpa using hj3_xR
  let cand : FeedbackTransient 2 → ℝ := fun s ↦
    if s.pos = 1 ∧ s.total = 1 then 47 / 96
    else if s.pos = 1 ∧ s.total = 2 then 127 / 288
    else 31 / 96
  have hpoiss :
      ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith 2 1 1 (1 / 2) (1 / 2) (17 / 14)) *ᵥ cand =
        feedbackExitRewardVec 1 1 (1 / 2) (1 / 2) 2 := by
    ext t
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
      sum_feedbackTransProbRWith_mul 1 1 (1 / 2) (1 / 2) (17 / 14) hjoin_xR cand t,
      feedbackExitRewardVec_apply]
    have ht_cases : (t.pos = 1 ∧ t.total = 1) ∨ (t.pos = 1 ∧ t.total = 2) ∨
        (t.pos = 2 ∧ t.total = 2) := by
      have := t.pos_ge; have := t.pos_le; have := t.total_le; omega
    rcases ht_cases with ⟨hp, ht⟩ | ⟨hp, ht⟩ | ⟨hp, ht⟩
    · have hlt2 : t.total < 2 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hlt2),
        ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have ht' : (t.total : ℤ) + 1 = 2 := by omega
      rw [ht', hj2_xR]; dsimp [cand]; simp only [hp, ht, and_self, ↓reduceIte]; norm_num
    · have hlt2 : ¬ t.total < 2 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_right_of_eq_false (eq_false hlt2),
        ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have ht' : (t.total : ℤ) + 1 = 3 := by omega
      rw [ht', hj3_xR]; dsimp [cand]; simp only [hp, ht, and_self, ↓reduceIte]; norm_num
    · have hne1 : t.pos ≠ 1 := by omega
      have hlt2 : ¬ t.total < 2 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hne1), dite_eq_right_of_eq_false (eq_false hlt2),
        ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
      have ht' : (t.total : ℤ) + 1 = 3 := by omega
      have ht0 : (t.total : ℤ) = 2 := by omega
      rw [ht', ht0, hj2_xR, hj3_xR]
      dsimp [cand]; simp only [hp, ht, and_self, ↓reduceIte]; norm_num
  have hcand := eq_feedbackGammaRWith_of_poisson (M := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hjoin_xR hpoiss
  have hzR_11 : feedbackPayoffR 1 1 (1 / 2) (1 / 2) (31 / 96) (17 / 14) 2 1 1 = 16 / 96 := by
    rw [feedbackPayoffR_def, feedbackGammaEntryR_def,
      dite_eq_left_of_eq_true (eq_true ⟨le_rfl, le_rfl, by omega⟩), ← hcand]
    dsimp [cand]; norm_num
  have hzR_22 : feedbackPayoffR 1 1 (1 / 2) (1 / 2) (31 / 96) (17 / 14) 2 2 2 = 0 := by
    rw [feedbackPayoffR_def, feedbackGammaEntryR_def,
      dite_eq_left_of_eq_true (eq_true ⟨by omega, le_rfl, le_rfl⟩), ← hcand]
    dsimp [cand]; norm_num
  have hzN_0 : feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) 0 1 1 = 17 / 96 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_one_one_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl zero_le_one]
    norm_num
  have hzN_11 : feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) 1 1 1 = 17 / 96 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_one_one_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl]
    norm_num
  have hzN_22 : feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) 1 2 2 = -1 / 96 := by
    rw [feedbackPayoffN_def, feedbackGammaEntryN_two_two_of_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl]
    norm_num
  have hstrictR := strictAntiOn_feedbackGammaEntryR_Icc (m := 1) le_rfl
    (lam := 1) (mu := 1) (q := 1 / 2) (alpha := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hzR_lo : 0 < feedbackPayoffR 1 1 (1 / 2) (1 / 2) (31 / 96) ((1 : ℕ) : ℝ) 2 2 2 := by
    have hlt := hstrictR ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (1 : ℝ) < 17 / 14)
    dsimp only at hlt
    rw [Nat.cast_one, feedbackPayoffR_def]
    rw [feedbackPayoffR_def] at hzR_22
    linarith
  have hzR_hi : feedbackPayoffR 1 1 (1 / 2) (1 / 2) (31 / 96) ((2 : ℕ) : ℝ) 2 2 2 < 0 := by
    have hlt := hstrictR ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (17 / 14 : ℝ) < 2)
    dsimp only at hlt
    have hc2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hc2, feedbackPayoffR_def]
    rw [feedbackPayoffR_def] at hzR_22
    linarith
  refine ⟨1, 1, 1 / 2, 1 / 2, 31 / 96, 1, 17 / 14, le_rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, by norm_num, by norm_num, ?_⟩
  · simpa using unique_isFeedbackNashEqN_of_int (lam := 1) (mu := 1) (q := 1 / 2)
      (alpha := 1 / 2) (v := 31 / 96) (m := 1) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by simpa using hzN_22.trans_lt (by norm_num))
      (by simpa using (by norm_num : (0 : ℝ) < 17 / 96).trans_eq hzN_11.symm)
  · have hexU := existsUnique_feedbackPayoffR_eq_zero (m := 1) le_rfl
      (lam := 1) (mu := 1) (q := 1 / 2) (alpha := 1 / 2) (v := 31 / 96)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hzR_hi hzR_lo
    obtain ⟨_, _, huniq⟩ := hexU
    have hxR_eq : ∀ y ∈ Set.Ioo ((1 : ℕ) : ℝ) ((1 : ℕ) + 1 : ℝ),
        feedbackPayoffR 1 1 (1 / 2) (1 / 2) (31 / 96) y 2 2 2 = 0 → y = 17 / 14 := fun y hy hy0 ↦
      (huniq y ⟨hy, hy0⟩).trans
        (huniq (17 / 14) ⟨⟨by norm_num, by norm_num⟩, hzR_22⟩).symm
    have hzR_0 : feedbackPayoffR 1 1 (1 / 2) (1 / 2) (31 / 96) 0 1 1 1 = 17 / 96 := by
      have hjoin0 : feedbackJoinProb (0 : ℝ) (((1 : ℕ) : ℤ) + 1) = 0 := by
        rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
      have hfs := feedbackGammaRWith_firstStep (M := 1) (lam := 1) (mu := 1) (q := 1 / 2)
        (alpha := 1 / 2) (x := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hjoin0 ⟨1, 1, le_rfl, le_rfl, le_rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at hfs
      have hj0_2 : feedbackJoinProb (0 : ℝ) (((1 : ℕ) : ℤ) + 1) = 0 := hjoin0
      rw [hj0_2] at hfs
      rw [feedbackPayoffR_def, feedbackGammaEntryR_def,
        dite_eq_left_of_eq_true (eq_true ⟨le_rfl, le_rfl, le_rfl⟩)]
      linarith
    intro x
    constructor
    · intro hx
      rcases (isFeedbackNashEqR_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).mp hx with
        ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨k, hk1, rfl, hk_hi, hk_lo⟩ |
        ⟨k, hk1, hk_hi, hk_lo, hk_mem, hk_zero⟩
      · linarith
      · linarith
      · rcases eq_or_lt_of_le hk1 with rfl | hk2
        · linarith
        · have heq_k := (feedbackPayoffR_eq_feedbackPayoffN_of_natCast (m := k) (lam := 1)
            (mu := 1) (q := 1 / 2) (alpha := 1 / 2) (v := 31 / 96)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by omega) le_rfl).1
          have h1 : feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) (k : ℝ) k k ≤
              feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) (k : ℝ) 2 2 := by
            rw [feedbackPayoffN_def, feedbackPayoffN_def]
            exact sub_le_sub_right (feedbackGammaEntryN_diag_antitone
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (Nat.cast_nonneg k) (by omega) hk2) _
          have h2 : feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) (k : ℝ) 2 2 ≤
              feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) 1 2 2 := by
            rw [feedbackPayoffN_def, feedbackPayoffN_def]
            exact sub_le_sub_right (feedbackGammaEntryN_anti_threshold
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              zero_le_one (by exact_mod_cast hk1) 2 2) _
          linarith
      · rcases eq_or_lt_of_le hk1 with rfl | hk2
        · exact hxR_eq x hk_mem hk_zero
        · have hjoin_k1 : feedbackJoinProb (k : ℝ) (((k + 1 : ℕ) : ℤ) + 1) = 0 := by
            rw [feedbackJoinProb_natCast_eq]; simp
          have hdiag :
              feedbackPayoffR 1 1 (1 / 2) (1 / 2) (31 / 96) (k : ℝ) (k + 1) (k + 1) (k + 1) ≤
              feedbackPayoffR 1 1 (1 / 2) (1 / 2) (31 / 96) (k : ℝ) (k + 1) k k := by
            rw [feedbackPayoffR_def, feedbackPayoffR_def]
            exact sub_le_sub_right (feedbackGammaEntryR_diag_antitone
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hjoin_k1
              (by omega) (Nat.le_succ k) le_rfl) _
          have heq_k := (feedbackPayoffR_eq_feedbackPayoffN_of_natCast (m := k) (lam := 1)
            (mu := 1) (q := 1 / 2) (alpha := 1 / 2) (v := 31 / 96)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by omega) le_rfl).2
          have h1 : feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) (k : ℝ) k k ≤
              feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) (k : ℝ) 2 2 := by
            rw [feedbackPayoffN_def, feedbackPayoffN_def]
            exact sub_le_sub_right (feedbackGammaEntryN_diag_antitone
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (Nat.cast_nonneg k) (by omega) hk2) _
          have h2 : feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) (k : ℝ) 2 2 ≤
              feedbackPayoffN 1 1 (1 / 2) (1 / 2) (31 / 96) 1 2 2 := by
            rw [feedbackPayoffN_def, feedbackPayoffN_def]
            exact sub_le_sub_right (feedbackGammaEntryN_anti_threshold
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              zero_le_one (by exact_mod_cast hk1) 2 2) _
          linarith
    · rintro rfl
      refine (isFeedbackNashEqR_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).mpr
        (Or.inr (Or.inr (Or.inr ⟨1, le_rfl, hzR_hi, hzR_lo, ⟨by norm_num, by norm_num⟩, hzR_22⟩)))
  · -- Compare VR(17/14) = 25/522 < 17/288 = VN(1)
    rw [Nat.cast_one, stationaryPayoffN_eval_one (by norm_num) (by norm_num) (by norm_num), hzN_11]
    rw [feedbackStationaryPayoffR_eq_sum_range, hcut_xR]
    have hwR0 : feedbackStationaryWeightR 1 1 (1 / 2) (17 / 14) 0 = 1 :=
      feedbackStationaryWeightR_zero _ _ _ _
    have hwR1 : feedbackStationaryWeightR 1 1 (1 / 2) (17 / 14) 1 = 2 := by
      rw [feedbackStationaryWeightR_succ, hwR0]
      have h1 : feedbackJoinProb (17 / 14) (((0 : ℕ) : ℤ) + 1) = 1 := by simpa using hj1_xR
      have h2 : feedbackJoinProb (17 / 14) (((0 + 1 : ℕ) : ℤ)) = 1 := by simpa using hj1_xR
      rw [h1, h2]; norm_num
    have hwR2 : feedbackStationaryWeightR 1 1 (1 / 2) (17 / 14) 2 = 12 / 25 := by
      rw [feedbackStationaryWeightR_succ, hwR1]
      have h1 : feedbackJoinProb (17 / 14) (((1 : ℕ) : ℤ) + 1) = 3 / 14 := by simpa using hj2_xR
      have h2 : feedbackJoinProb (17 / 14) (((1 + 1 : ℕ) : ℤ)) = 3 / 14 := by simpa using hj2_xR
      rw [h1, h2]; norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hwR0, hwR1, hwR2,
      hzR_11, hzR_22]
    have hj1' : feedbackJoinProb (17 / 14) (((0 : ℕ) : ℤ) + 1) = 1 := by simpa using hj1_xR
    have hj2' : feedbackJoinProb (17 / 14) (((1 : ℕ) : ℤ) + 1) = 3 / 14 := by simpa using hj2_xR
    rw [hj1', hj2']; norm_num

end ParadoxWitnesses

end Papers.arxiv_2507_11263
