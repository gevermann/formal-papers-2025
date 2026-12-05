module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare, "A divisor generating $q$-series and
   cumulants arising from random graphs", arXiv:2501.15869, https://arxiv.org/abs/2501.15869.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15869.BellAndUchimura
public import Papers.arxiv_2501_15869.RandomAcyclicDigraph
public import Papers.arxiv_2501_15869.UchimuraAndDilcher

/-!
# Errata Counterexamples and Discrepancy Analysis for `ABEMW1.tex`

This module records compiling counterexamples, exact algebraic discrepancy identities, and links
to repaired statements for the three statement and proof discrepancies identified in
Agarwal--Bhoria--Eyyunni--Maji--Wakhare (`ABEMW1.tex`,
`arXiv:2501.15869`):

1. **Bernoulli--Eulerian sum and Faulhaber formula at $k = 0$**:
   at $k = 0$, $S_0(t) = 1$ whereas $t A_0(t) = t$, so $S_0(t) \ne t A_0(t)$ whenever $t \ne 1$
   (witnessed explicitly at $t = 2$ by $1 \ne 2$), and the Faulhaber sum $\sum_{m=1}^{n-1} m^k$
   at $k = 0$, $n = 2$ evaluates to $1 \ne 2$ (`QSeries.bernoulliEulerianSum_eq_of_pos` and
   `QSeries.sum_Ico_one_pow_eq_bernoulli` hold for $k \ge 1$).
2. **Andrews--Crippa--Simon Uchimura moment limit at $k = 0$ and Dilcher proof step at $k = 0$**:
   for every $q \in \mathbb{C}$ with $\lVert q \rVert < 1$ (and in particular at $q = 1 / 2$),
   $n^0 - a_{n,0}(q) \to 1$ while $M_0(q) = 1 - (q; q)_\infty \ne 1$ (the repaired statement
   `QSeries.tendsto_pow_sub_acsSeq_uchimura` holds for $k \ge 1$); likewise, the intermediate
   summation step $\sum_{i=1}^1 f_0(i) = \binom{1}{0}$ in Dilcher's limit proof evaluates to
   $0 \ne 1$, although the final limit statement `QSeries.tendsto_choose_sub_acsSeq_dilcher` still
   holds at $k = 0$.
3. **Fifth-order moment and Bell-inversion coefficients (plus `-K_2` vs. `-K_3` typo)**:
   in the proof of the fifth-cumulant limit, the displayed raw-moment and Bell-inversion expressions
   swap the fourth and seventh coefficients `(-60, +30)` to `(-40, +10)`, yielding exact
   discrepancies $-20\, m_2 m_1 \mathrm{Var}(X)$ and $20\, Y_2 Y_1 (Y_1^2 - Y_2)$, refuted on
   two genuine carriers satisfying all standing assumptions (`Digraph.gammaStar 2` at $p = 1/2$ and
   `QSeries.divisorGenSeriesReal · (1 / 2)`), alongside $K_2(1/2) < K_3(1/2)$ for the `-K_2` typo.

## Main declarations

* `QSeries.bernoulliEulerianSum_zero_two_ne`,
  `QSeries.bernoulliEulerianSum_zero_complex_ne`,
  `QSeries.sum_Ico_one_pow_zero_two_ne_bernoulli`.
* `QSeries.acs_uchimura_zero_one_half_counterexample`,
  `QSeries.acs_uchimura_zero_forall_counterexample`,
  `QSeries.dilcher_proof_sum_zero_ne`.
* `QSeries.paperDisplayedFifthMomentCombo`, `QSeries.paperDisplayedFifthMomentCombo_def`,
  `QSeries.paperDisplayedFifthBellInv`, `QSeries.paperDisplayedFifthBellInv_def`,
  `QSeries.paperDisplayedFifthMomentCombo_sub_cumulant`,
  `QSeries.paperDisplayedFifthBellInv_sub`,
  `QSeries.gammaStar_two_one_half_paperDisplayed_ne`,
  `QSeries.uchimura_one_half_paperDisplayedBellInv_ne`,
  `QSeries.divisorGenSeriesReal_two_lt_three_one_half`.

## Source correspondence

* `ABEMW1.tex`:
  - `\eqref{sum of k-th power}` (line 373) and Lemma `\ref{relation between B_n and A_n(t)}`
    (lines 376--381): `QSeries.bernoulliEulerianSum_zero_two_ne`,
    `QSeries.bernoulliEulerianSum_zero_complex_ne`,
    `QSeries.sum_Ico_one_pow_zero_two_ne_bernoulli`.
  - Corollary `\ref{a new term of limit to our generalization}` (lines 288--297) and the proof of
    Corollary `\ref{Limiting exp for Dilcher}` (line 496):
    `QSeries.acs_uchimura_zero_one_half_counterexample`,
    `QSeries.acs_uchimura_zero_forall_counterexample`, `QSeries.dilcher_proof_sum_zero_ne`.
  - Proof of Theorem `\ref{theorem for kappa_3, kappa_4 and kappa_5}` (lines 586, 607--613):
    `QSeries.paperDisplayedFifthMomentCombo`, `QSeries.paperDisplayedFifthBellInv`,
    `QSeries.paperDisplayedFifthMomentCombo_sub_cumulant`,
    `QSeries.paperDisplayedFifthBellInv_sub`,
    `QSeries.gammaStar_two_one_half_paperDisplayed_ne`,
    `QSeries.uchimura_one_half_paperDisplayedBellInv_ne`,
    `QSeries.divisorGenSeriesReal_two_lt_three_one_half`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15869

namespace QSeries

open MeasureTheory _root_.Papers.arxiv_2501_15869.ProbabilityTheory _root_.ProbabilityTheory
open scoped _root_.Papers.arxiv_2501_15869.Digraph

/-! ### 1. Bernoulli--Eulerian sum and Faulhaber power sum at $k = 0$ -/

section DiscrepancyOne

/-- Concrete $k = 0$, $t = 2$ counterexample to the unrestricted claim $S_k(t) = t A_k(t)$:
$S_0(2) = 1 \ne 2 = 2 A_0(2)$. For $k \ge 1$, the identity holds by
`QSeries.bernoulliEulerianSum_eq_of_pos`. -/
theorem bernoulliEulerianSum_zero_two_ne :
    bernoulliEulerianSum 0 (2 : ℂ) ≠ (2 : ℂ) * Equiv.Perm.eulerianPoly (2 : ℂ) 1 0 := by
  rw [bernoulliEulerianSum_zero, Equiv.Perm.eulerianPoly_zero, mul_one]
  norm_num

/-- General $k = 0$ discrepancy on $\mathbb{C}$: for every $t \in \mathbb{C}$ with $t \ne 1$,
$S_0(t) = 1 \ne t = t A_0(t)$. Compare with the repaired identity for $k \ge 1$ in
`QSeries.bernoulliEulerianSum_eq_of_pos`. -/
theorem bernoulliEulerianSum_zero_complex_ne (t : ℂ) (ht : t ≠ 1) :
    bernoulliEulerianSum 0 t ≠ t * Equiv.Perm.eulerianPoly t 1 0 :=
  bernoulliEulerianSum_zero_ne ht

/-- Concrete $k = 0$, $n = 2$ counterexample to the unrestricted Faulhaber sum
$\sum_{m=1}^{n-1} m^k = \frac{1}{k+1} \sum_{j=0}^k \binom{k+1}{j} B_j n^{k+1-j}$: at $k = 0$
and $n = 2$, the left-hand side equals $1$ whereas the right-hand side equals $2$. For $k \ge 1$,
the identity holds by `QSeries.sum_Ico_one_pow_eq_bernoulli`. -/
theorem sum_Ico_one_pow_zero_two_ne_bernoulli :
    ∑ m ∈ Finset.Ico 1 (2 : ℕ), (m : ℚ) ^ 0 ≠
      (1 / ((0 + 1 : ℕ) : ℚ)) *
        ∑ j ∈ Finset.range (0 + 1),
          ((0 + 1).choose j : ℚ) * bernoulli j * (2 : ℚ) ^ (0 + 1 - j) := by
  have hlhs : ∑ m ∈ Finset.Ico 1 (2 : ℕ), (m : ℚ) ^ 0 = 1 := by simp
  have hrhs :
      (1 / ((0 + 1 : ℕ) : ℚ)) *
          ∑ j ∈ Finset.range (0 + 1),
            ((0 + 1).choose j : ℚ) * bernoulli j * (2 : ℚ) ^ (0 + 1 - j) =
        2 := by
    simp [bernoulli_zero]
  rw [hlhs, hrhs]
  norm_num

end DiscrepancyOne

/-! ### 2. Andrews--Crippa--Simon Uchimura limit and Dilcher proof step at $k = 0$ -/

section DiscrepancyTwo

/-- For every $q \in \mathbb{C}$ with $\lVert q \rVert < 1$, the $k = 0$ Andrews--Crippa--Simon
sequence `(n : ℂ) ^ 0 - acsSeq 1 (fun i ↦ (powerDiffPoly 0).eval (i : ℂ)) q n` converges to `1`,
whereas $M_0(q) = 1 - (q; q)_\infty \ne 1$, so the sequence does not converge to $M_0(q)$. The
repaired identity for $k \ge 1$ is `QSeries.tendsto_pow_sub_acsSeq_uchimura`. -/
theorem acs_uchimura_zero_forall_counterexample (q : ℂ) (hq : ‖q‖ < 1) :
    Filter.Tendsto
        (fun n : ℕ ↦ (n : ℂ) ^ 0 - acsSeq 1 (fun i ↦ (powerDiffPoly 0).eval (i : ℂ)) q n)
        Filter.atTop (nhds 1) ∧
      uchimuraMomentSeries 0 q = 1 - TauCeti.qPochhammerInf q q ∧
      uchimuraMomentSeries 0 q ≠ 1 ∧
      ¬ Filter.Tendsto
        (fun n : ℕ ↦ (n : ℂ) ^ 0 - acsSeq 1 (fun i ↦ (powerDiffPoly 0).eval (i : ℂ)) q n)
        Filter.atTop (nhds (uchimuraMomentSeries 0 q)) := by
  obtain ⟨htend, hm0, hne⟩ := tendsto_pow_zero_sub_acsSeq_ne_uchimuraMomentSeries hq
  exact ⟨htend, hm0, hne, fun hbad ↦ hne (tendsto_nhds_unique hbad htend)⟩

/-- Concrete $q = 1 / 2$ witness for the $k = 0$ discrepancy in
`QSeries.acs_uchimura_zero_forall_counterexample`: $q = 1 / 2$ satisfies $0 < q < 1$ on
$\mathbb{R}$ and $\lVert q \rVert < 1$ on $\mathbb{C}$, the Andrews--Crippa--Simon sequence
converges to `1`, whereas $M_0(1 / 2) = 1 - (1/2; 1/2)_\infty \ne 1$. -/
theorem acs_uchimura_zero_one_half_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ ‖(1 / 2 : ℂ)‖ < 1 ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℂ) ^ 0 - acsSeq 1 (fun i ↦ (powerDiffPoly 0).eval (i : ℂ)) (1 / 2) n)
        Filter.atTop (nhds 1) ∧
      uchimuraMomentSeries 0 (1 / 2) = 1 - TauCeti.qPochhammerInf (1 / 2) (1 / 2) ∧
      uchimuraMomentSeries 0 (1 / 2) ≠ 1 ∧
      ¬ Filter.Tendsto
        (fun n : ℕ ↦ (n : ℂ) ^ 0 - acsSeq 1 (fun i ↦ (powerDiffPoly 0).eval (i : ℂ)) (1 / 2) n)
        Filter.atTop (nhds (uchimuraMomentSeries 0 (1 / 2))) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  exact ⟨by norm_num, by norm_num, hq, acs_uchimura_zero_forall_counterexample (1 / 2) hq⟩

/-- At $k = 0$ and $n = 1$, the intermediate summation step $\sum_{i=1}^n \binom{i-1}{k-1} =
\binom{n}{k}$ in the proof of Dilcher's binomial limit gives $0 \ne 1$ under
`QSeries.dilcherRecCoeff`, even though `QSeries.tendsto_choose_sub_acsSeq_dilcher` itself still
holds at $k = 0$ because $\sum_{n=0}^\infty q^n (q^{n+1}; q)_\infty = 1$. -/
theorem dilcher_proof_sum_zero_ne :
    ∑ i ∈ Finset.Icc 1 1, dilcherRecCoeff 0 i ≠ ((1).choose 0 : ℂ) := by
  rw [Finset.Icc_self, Finset.sum_singleton, dilcherRecCoeff_zero]
  norm_num

end DiscrepancyTwo

/-! ### 3. Fifth-order moment / Bell-inversion coefficients and `-K_2` typo -/

section DiscrepancyThree

/-- The fifth-order raw-moment combination with displayed coefficients `(1, -5, 20, -40, 24,
-10, 10)` on `(m_5, m_4 m_1, m_3 m_1^2, m_2 m_1^3, m_1^5, m_3 m_2, m_2^2 m_1)`. -/
noncomputable def paperDisplayedFifthMomentCombo {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  moment X 5 μ - 5 * moment X 4 μ * moment X 1 μ + 20 * moment X 3 μ * moment X 1 μ ^ 2 -
    40 * moment X 2 μ * moment X 1 μ ^ 3 + 24 * moment X 1 μ ^ 5 -
    10 * moment X 3 μ * moment X 2 μ + 10 * moment X 2 μ ^ 2 * moment X 1 μ

/-- Definitional unfolding of `QSeries.paperDisplayedFifthMomentCombo`. -/
theorem paperDisplayedFifthMomentCombo_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : Ω → ℝ) (μ : Measure Ω) :
    paperDisplayedFifthMomentCombo X μ =
      moment X 5 μ - 5 * moment X 4 μ * moment X 1 μ + 20 * moment X 3 μ * moment X 1 μ ^ 2 -
        40 * moment X 2 μ * moment X 1 μ ^ 3 + 24 * moment X 1 μ ^ 5 -
        10 * moment X 3 μ * moment X 2 μ + 10 * moment X 2 μ ^ 2 * moment X 1 μ :=
  rfl

/-- The fifth-order Bell-polynomial inversion expression with displayed coefficients `(1, -5, 20,
-40, 24, -10, 10)` on `(Y_5, Y_4 Y_1, Y_3 Y_1^2, Y_2 Y_1^3, Y_1^5, Y_3 Y_2, Y_2^2 Y_1)`. -/
def paperDisplayedFifthBellInv {R : Type*} [CommRing R] (u : ℕ → R) : R :=
  Combinatorics.completeBellPoly 5 u -
    5 * Combinatorics.completeBellPoly 4 u * Combinatorics.completeBellPoly 1 u +
    20 * Combinatorics.completeBellPoly 3 u * Combinatorics.completeBellPoly 1 u ^ 2 -
    40 * Combinatorics.completeBellPoly 2 u * Combinatorics.completeBellPoly 1 u ^ 3 +
    24 * Combinatorics.completeBellPoly 1 u ^ 5 -
    10 * Combinatorics.completeBellPoly 3 u * Combinatorics.completeBellPoly 2 u +
    10 * Combinatorics.completeBellPoly 2 u ^ 2 * Combinatorics.completeBellPoly 1 u

/-- Definitional unfolding of `QSeries.paperDisplayedFifthBellInv`. -/
theorem paperDisplayedFifthBellInv_def {R : Type*} [CommRing R] (u : ℕ → R) :
    paperDisplayedFifthBellInv u =
      Combinatorics.completeBellPoly 5 u -
        5 * Combinatorics.completeBellPoly 4 u * Combinatorics.completeBellPoly 1 u +
        20 * Combinatorics.completeBellPoly 3 u * Combinatorics.completeBellPoly 1 u ^ 2 -
        40 * Combinatorics.completeBellPoly 2 u * Combinatorics.completeBellPoly 1 u ^ 3 +
        24 * Combinatorics.completeBellPoly 1 u ^ 5 -
        10 * Combinatorics.completeBellPoly 3 u * Combinatorics.completeBellPoly 2 u +
        10 * Combinatorics.completeBellPoly 2 u ^ 2 * Combinatorics.completeBellPoly 1 u :=
  rfl

/-- Exact discrepancy between `QSeries.paperDisplayedFifthMomentCombo` and the fifth cumulant
$\kappa_5(X; \mu)$: whenever $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, the difference equals
$-20\, m_2(X; \mu)\, m_1(X; \mu)\, \mathrm{Var}_\mu(X)$. -/
theorem paperDisplayedFifthMomentCombo_sub_cumulant {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) :
    paperDisplayedFifthMomentCombo X μ - cumulant X 5 μ =
      -20 * moment X 2 μ * moment X 1 μ * variance X μ := by
  rw [paperDisplayedFifthMomentCombo_def, cumulant_five_eq_moment hX, ← cumulant_two_eq_variance hX,
    cumulant_two_eq_moment hX]
  ring

/-- Exact algebraic discrepancy between `QSeries.paperDisplayedFifthBellInv u` and $u_5$: over
any commutative ring $R$, the difference equals $20\, Y_2(u)\, Y_1(u)\, (Y_1(u)^2 - Y_2(u))$. -/
theorem paperDisplayedFifthBellInv_sub {R : Type*} [CommRing R] (u : ℕ → R) :
    paperDisplayedFifthBellInv u - u 5 =
      20 * Combinatorics.completeBellPoly 2 u * Combinatorics.completeBellPoly 1 u *
        (Combinatorics.completeBellPoly 1 u ^ 2 - Combinatorics.completeBellPoly 2 u) := by
  rw [paperDisplayedFifthBellInv_def, Combinatorics.completeBellPoly_inv_five u]
  ring

private lemma moment_gammaStar_two_one_half (k : ℕ) :
    moment (Digraph.gammaStar 2 (by omega)) k
        (Digraph.acyclicBinomialDigraph 2 ⟨1 / 2, by norm_num⟩) =
      (1 + (2 : ℝ) ^ k) / 2 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have h1 : Digraph.sccProb 2 (1 - (p : ℝ)) 1 = 1 / 2 := by
    rw [Digraph.sccProb_def]
    simp [p]
    norm_num
  have h2 : Digraph.sccProb 2 (1 - (p : ℝ)) 2 = 1 / 2 := by
    rw [Digraph.sccProb_def]
    simp [p]
  rw [Digraph.moment_gammaStar_eq_sum 2 (by omega) p k,
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide), h1, h2]
  norm_num
  ring

/-- Genuine-carrier counterexample on `Digraph.gammaStar 2` under
`Digraph.acyclicBinomialDigraph 2 ⟨1 / 2, _⟩`: the raw moments of orders $0$ through $5$ equal
`1, 3/2, 5/2, 9/2, 17/2, 33/2`, the true fifth cumulant vanishes, and
`QSeries.paperDisplayedFifthMomentCombo` evaluates to `-75 / 4 ≠ 0`. -/
theorem gammaStar_two_one_half_paperDisplayed_ne :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let μ := Digraph.acyclicBinomialDigraph 2 p
    let X := Digraph.gammaStar 2 (by omega)
    (0 : ℝ) < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      (0 : ℝ) ∈ interior (integrableExpSet X μ) ∧
      moment X 0 μ = 1 ∧
      moment X 1 μ = 3 / 2 ∧
      moment X 2 μ = 5 / 2 ∧
      moment X 3 μ = 9 / 2 ∧
      moment X 4 μ = 17 / 2 ∧
      moment X 5 μ = 33 / 2 ∧
      cumulant X 5 μ = 0 ∧
      paperDisplayedFifthMomentCombo X μ = -75 / 4 ∧
      paperDisplayedFifthMomentCombo X μ ≠ cumulant X 5 μ := by
  intro p μ X
  have hX : 0 ∈ interior (integrableExpSet X μ) :=
    Digraph.zero_mem_interior_integrableExpSet_gammaStar 2 (by omega) μ
  have hm0 : moment X 0 μ = 1 := by rw [moment_gammaStar_two_one_half 0]; norm_num
  have hm1 : moment X 1 μ = 3 / 2 := by rw [moment_gammaStar_two_one_half 1]; norm_num
  have hm2 : moment X 2 μ = 5 / 2 := by rw [moment_gammaStar_two_one_half 2]; norm_num
  have hm3 : moment X 3 μ = 9 / 2 := by rw [moment_gammaStar_two_one_half 3]; norm_num
  have hm4 : moment X 4 μ = 17 / 2 := by rw [moment_gammaStar_two_one_half 4]; norm_num
  have hm5 : moment X 5 μ = 33 / 2 := by rw [moment_gammaStar_two_one_half 5]; norm_num
  have hk5 : cumulant X 5 μ = 0 := by
    rw [cumulant_five_eq_moment hX, hm1, hm2, hm3, hm4, hm5]
    norm_num
  have hcomb : paperDisplayedFifthMomentCombo X μ = -75 / 4 := by
    rw [paperDisplayedFifthMomentCombo_def, hm1, hm2, hm3, hm4, hm5]
    norm_num
  have hne : paperDisplayedFifthMomentCombo X μ ≠ cumulant X 5 μ := by
    rw [hcomb, hk5]
    norm_num
  exact ⟨by dsimp [p]; norm_num, by dsimp [p]; norm_num, hX, hm0, hm1, hm2, hm3, hm4, hm5,
    hk5, hcomb, hne⟩

private lemma divisorGenSeriesReal_pos (m : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < divisorGenSeriesReal m q := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hs := summable_divisorGenSeriesReal m hnorm
  rw [divisorGenSeriesReal_def, hs.tsum_eq_zero_add]
  have h0 : 0 < (ArithmeticFunction.sigma (m - 1) (0 + 1) : ℝ) * q ^ (0 + 1) := by
    simp only [zero_add, ArithmeticFunction.sigma_apply, Nat.divisors_one, Finset.sum_singleton,
      one_pow, Nat.cast_one, one_mul, pow_one]
    exact hq0
  have htail :
      0 ≤ ∑' n : ℕ, (ArithmeticFunction.sigma (m - 1) (n + 1 + 1) : ℝ) * q ^ (n + 1 + 1) :=
    tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)
  linarith

private lemma uchimuraMomentSeriesReal_pos (m : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < uchimuraMomentSeriesReal m q := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hs := summable_uchimuraMomentSeries (𝕜 := ℝ) m hnorm
  rw [uchimuraMomentSeriesReal_def, hs.tsum_eq_zero_add]
  have h0 :
      0 < ((0 + 1 : ℕ) : ℝ) ^ m * q ^ (0 + 1) * TauCeti.qPochhammerInf (q ^ (0 + 2)) q := by
    simp only [zero_add, Nat.cast_one, one_pow, one_mul, pow_one]
    exact mul_pos hq0 (qPochhammerInf_pow_succ_pos hq0.le hq1 1)
  have htail :
      0 ≤ ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ m * q ^ (n + 1 + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 1 + 2)) q :=
    tsum_nonneg fun n ↦
      mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hq0.le _))
        (qPochhammerInf_pow_succ_pos hq0.le hq1 (n + 2)).le
  linarith

/-- Genuine-carrier counterexample to the displayed fifth-order Bell-inversion coefficients at
$q = 1 / 2$ (`0 < (1 / 2 : ℝ) < 1`): for `u m := divisorGenSeriesReal m (1 / 2)`, one has
$Y_m(u) = M_m(1 / 2)$ for all $m \ge 1$, $K_1(1 / 2) > 0$, $K_2(1 / 2) > 0$, and
$M_2(1 / 2) > 0$, whence
`paperDisplayedFifthBellInv u ≠ divisorGenSeriesReal 5 (1 / 2)`. -/
theorem uchimura_one_half_paperDisplayedBellInv_ne :
    let u : ℕ → ℝ := fun m ↦ divisorGenSeriesReal m (1 / 2)
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (∀ {m : ℕ}, 1 ≤ m → Combinatorics.completeBellPoly m u = uchimuraMomentSeriesReal m (1 / 2)) ∧
      0 < divisorGenSeriesReal 1 (1 / 2) ∧
      0 < divisorGenSeriesReal 2 (1 / 2) ∧
      0 < uchimuraMomentSeriesReal 2 (1 / 2) ∧
      paperDisplayedFifthBellInv u - divisorGenSeriesReal 5 (1 / 2) =
        -20 * uchimuraMomentSeriesReal 2 (1 / 2) * divisorGenSeriesReal 1 (1 / 2) *
          divisorGenSeriesReal 2 (1 / 2) ∧
      paperDisplayedFifthBellInv u ≠ divisorGenSeriesReal 5 (1 / 2) := by
  intro u
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hbell : ∀ {m : ℕ}, 1 ≤ m →
      Combinatorics.completeBellPoly m u = uchimuraMomentSeriesReal m (1 / 2) :=
    fun hm ↦ (uchimuraMomentSeriesReal_eq_completeBellPoly hnorm hm).symm
  have hk1 : 0 < divisorGenSeriesReal 1 (1 / 2) :=
    divisorGenSeriesReal_pos 1 (by norm_num) (by norm_num)
  have hk2 : 0 < divisorGenSeriesReal 2 (1 / 2) :=
    divisorGenSeriesReal_pos 2 (by norm_num) (by norm_num)
  have hm2 : 0 < uchimuraMomentSeriesReal 2 (1 / 2) :=
    uchimuraMomentSeriesReal_pos 2 (by norm_num) (by norm_num)
  have hdiff :
      paperDisplayedFifthBellInv u - divisorGenSeriesReal 5 (1 / 2) =
        -20 * uchimuraMomentSeriesReal 2 (1 / 2) * divisorGenSeriesReal 1 (1 / 2) *
          divisorGenSeriesReal 2 (1 / 2) := by
    have hsub := paperDisplayedFifthBellInv_sub u
    have h1 : Combinatorics.completeBellPoly 1 u = divisorGenSeriesReal 1 (1 / 2) :=
      Combinatorics.completeBellPoly_one u
    have h2 : Combinatorics.completeBellPoly 2 u = uchimuraMomentSeriesReal 2 (1 / 2) :=
      hbell (by decide)
    have hinv2 :
        Combinatorics.completeBellPoly 1 u ^ 2 - Combinatorics.completeBellPoly 2 u =
          -divisorGenSeriesReal 2 (1 / 2) := by
      have hi := Combinatorics.completeBellPoly_inv_two u
      linarith
    rw [hsub, hinv2, h1, h2]
    ring
  have hne : paperDisplayedFifthBellInv u ≠ divisorGenSeriesReal 5 (1 / 2) := by
    intro heq
    rw [heq, sub_self] at hdiff
    have hneg :
        -20 * uchimuraMomentSeriesReal 2 (1 / 2) * divisorGenSeriesReal 1 (1 / 2) *
          divisorGenSeriesReal 2 (1 / 2) < 0 := by
      nlinarith [mul_pos hm2 hk1]
    linarith
  exact ⟨by norm_num, by norm_num, @hbell, hk1, hk2, hm2, hdiff, hne⟩

/-- Strict inequality $K_2(1 / 2) < K_3(1 / 2)$, witnessing that `-K_2(q)` strictly differs
from `-K_3(q)` at $q = 1 / 2$. -/
theorem divisorGenSeriesReal_two_lt_three_one_half :
    divisorGenSeriesReal 2 (1 / 2) < divisorGenSeriesReal 3 (1 / 2) := by
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs2 := summable_divisorGenSeriesReal 2 hnorm
  have hs3 := summable_divisorGenSeriesReal 3 hnorm
  rw [divisorGenSeriesReal_def, divisorGenSeriesReal_def]
  refine hs2.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ hs3
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) _)
    exact_mod_cast show ArithmeticFunction.sigma 1 (n + 1) ≤ ArithmeticFunction.sigma 2 (n + 1) from
      by
        simp only [ArithmeticFunction.sigma_apply]
        exact Finset.sum_le_sum fun d hd ↦ by
          have hd0 : 1 ≤ d := Nat.pos_of_mem_divisors hd
          nlinarith [pow_one d, sq d]
  · have hdiv2 : Nat.divisors 2 = {1, 2} := by decide
    have h12 : (1 : ℕ) ≠ 2 := by decide
    simp only [ArithmeticFunction.sigma_apply, show (1 + 1 : ℕ) = 2 from rfl, hdiv2,
      Finset.sum_pair h12]
    norm_num

end DiscrepancyThree

end QSeries

end Papers.arxiv_2501_15869
