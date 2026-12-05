module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiewei Feng, Ken R. Duffy, Muriel Médard,
   "Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL",
   arXiv:2503.16677 (v2), https://arxiv.org/abs/2503.16677. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16677.PentagonalPartitions

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Theoretical Analysis of SO-GRAND vs. Even SO-GRAND for ORBGRAND (Theorem 1)

This module formalizes the theoretical comparison between the standard SO-GRAND formula
(eq. SO-I) and the even SO-GRAND formula (eq. SO-II) in Section IV (`\label{sec:theory}`,
equations 9–12, Theorem 1 `\label{thm_diff}`) of J. Feng, K. R. Duffy, and M. Médard,
*"Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL"*
(`arXiv:2503.16677v2`, `ITW_2026.tex`).

## Main declarations

- `Papers.«arxiv-2503.16677».unvisitedDenominatorDiff`,
  `Papers.«arxiv-2503.16677».soDifferenceDelta`,
  `Papers.«arxiv-2503.16677».rescaledUnvisitedDiff_eq_two_pow_mul_delta`: difference between the
  unvisited-codeword denominator terms of even SO-GRAND and standard SO-GRAND, and the quantity
  $\Delta = 2\psi - 2 \sum_{j < q_L} \phi(j) I_j - 1 + \sum_{j < q_L} \phi(j)$.
- `Papers.«arxiv-2503.16677».orbgrandDelta`, `Papers.«arxiv-2503.16677».shellParityDiff`,
  `Papers.«arxiv-2503.16677».abs_orbgrandDelta_eq_queried_sum`,
  `Papers.«arxiv-2503.16677».abs_orbgrandDelta_eq_unqueried_sum`: $\Delta$ when ORBGRAND stops
  after querying all noise effects of Logistic Weight $w \le w^*$, together with equation (10)
  (`\label{eq_lefterror1}`) and equation (11) (`\label{eq_lefterror2}`).
- `Papers.«arxiv-2503.16677».abs_sum_Icc_shellParityDiff_le_two_mul_thetaWeight`,
  `Papers.«arxiv-2503.16677».thm_diff_bound`: Theorem 1 (`\label{thm_diff}`, equation 12
  `\label{eq_decomposition}`) proving
  $|\Delta| \le 2\Theta(w^*) + |\sum_{w=n+1}^{n(n+1)/2} \Theta(w)(\rho_0(w, n) - \rho_1(w, n))|$.
- `Papers.«arxiv-2503.16677».abs_sum_range_logisticCount_sub_le_one`,
  `Papers.«arxiv-2503.16677».tendsto_abs_orbgrandDelta_nhds_zero`,
  `Papers.«arxiv-2503.16677».thm_diff_limit_le_two_pow_neg_n`,
  `Papers.«arxiv-2503.16677».thm_diff_limit_eq_two_pow_neg_n`,
  `Papers.«arxiv-2503.16677».thm_diff_limit_counterexample_wStar_one`: low-SNR ($\beta \to 0$)
  limit of $|\Delta|$, universal bound $\le 2^{-n}$, exact characterization of when the limit
  equals $2^{-n}$, and the counterexample at $w^* = 1$ where the limit is $0$.

## Source correspondence

- `ITW_2026.tex`, Section IV (`\label{sec:theory}`):
  - Denominator difference & $\Delta$ definition:
    `unvisitedDenominatorDiff`, `soDifferenceDelta`, `rescaledUnvisitedDiff_eq_two_pow_mul_delta`,
    `abs_soDifferenceDelta_eq_one_sub_two_psi`, `abs_soDifferenceDelta_eq_unqueried_diff`.
  - Equation (10) (`\label{eq_lefterror1}`): `abs_orbgrandDelta_eq_queried_sum`.
  - Equation (11) (`\label{eq_lefterror2}`): `abs_orbgrandDelta_eq_unqueried_sum`.
  - Theorem 1 (`\label{thm_diff}`, eq. 12 `\label{eq_decomposition}`):
    `abs_sum_Icc_shellParityDiff_le_two_mul_thetaWeight`, `thm_diff_bound`,
    `tendsto_abs_orbgrandDelta_nhds_zero`, `thm_diff_limit_le_two_pow_neg_n`,
    `thm_diff_limit_eq_two_pow_neg_n`, `thm_diff_limit_counterexample_wStar_one`.

## Note on Theorem 1 low-SNR limit

- In Theorem 1 (`\label{thm_diff}`), the paper states
  $\lim_{\beta \to 0} |\Delta| = 2^{-n}$ for any stopping Logistic Weight $w^* \le n$. As shown by
  equation (10) (`\label{eq_lefterror1}`) in the paper's proof,
  $\lim_{\beta \to 0} |\Delta| = 2^{-n} |\sum_{w=0}^{w^*} (\rho_0(w, n) - \rho_1(w, n))|$.
  Because generalized pentagonal numbers $k(3k \pm 1)/2$ ($k \ge 1$) come in pairs of identical
  sign $(-1)^k$, the cumulative sum $\sum_{w=0}^{w^*} (\rho_0(w, n) - \rho_1(w, n))$ takes values
  in $\{-1, 0, 1\}$: it has absolute value $1$ (giving $\lim_{\beta \to 0} |\Delta| = 2^{-n}$) when
  $w^*$ lies outside the intra-pair intervals $[k(3k-1)/2, k(3k+1)/2)$, and equals $0$ (giving
  $\lim_{\beta \to 0} |\Delta| = 0$) when $w^* \in [k(3k-1)/2, k(3k+1)/2)$ for $k \ge 1$ (e.g.
  $w^* = 1$, proved in `thm_diff_limit_counterexample_wStar_one`). In all cases,
  $\lim_{\beta \to 0} |\Delta| \le 2^{-n}$ (`thm_diff_limit_le_two_pow_neg_n`), which preserves
  the paper's downstream bound $2^{k-n}|\Delta| \le 2^{k-2n}$. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2503_16677

open Filter Finset Topology

/-! ### Unvisited-Codeword Denominator Difference and $\Delta$ -/

/-- Exact difference between the unvisited-codeword denominator terms of even SO-GRAND (eq. SO-II)
and standard SO-GRAND (eq. SO-I) (Section IV). -/
noncomputable def unvisitedDenominatorDiff (n k qL : ℕ) (φ I : ℕ → ℝ) (ψ : ℝ) : ℝ :=
  (ψ - ∑ j ∈ Finset.range qL, φ j * I j) * (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (n - 1) - 1)) -
    (1 - ∑ j ∈ Finset.range qL, φ j) * (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1))

/-- The normalized difference quantity
$\Delta = 2\psi - 2 \sum_{j=1}^{q_L} \phi(j) I_j - 1 + \sum_{j=1}^{q_L} \phi(j)$
introduced in Section IV (line 220). -/
def soDifferenceDelta (qL : ℕ) (φ I : ℕ → ℝ) (ψ : ℝ) : ℝ :=
  2 * ψ - 2 * (∑ j ∈ Finset.range qL, φ j * I j) - 1 + ∑ j ∈ Finset.range qL, φ j

/-- Definitional unfolding of `soDifferenceDelta`. -/
theorem soDifferenceDelta_def (qL : ℕ) (φ I : ℕ → ℝ) (ψ : ℝ) :
    soDifferenceDelta qL φ I ψ =
      2 * ψ - 2 * (∑ j ∈ Finset.range qL, φ j * I j) - 1 + ∑ j ∈ Finset.range qL, φ j :=
  rfl

/-- Algebraic identity from Section IV (lines 219–220): for $n \ge 1$,
$(\psi - \sum_{j < q_L} \phi(j) I_j) \frac{2^k}{2^{n-1}} -
(1 - \sum_{j < q_L} \phi(j)) \frac{2^k}{2^n} = \frac{2^k}{2^n} \Delta$. -/
theorem rescaledUnvisitedDiff_eq_two_pow_mul_delta {n k qL : ℕ} (hn : 1 ≤ n)
    (φ I : ℕ → ℝ) (ψ : ℝ) :
    (ψ - ∑ j ∈ Finset.range qL, φ j * I j) * ((2 : ℝ) ^ k / (2 : ℝ) ^ (n - 1)) -
      (1 - ∑ j ∈ Finset.range qL, φ j) * ((2 : ℝ) ^ k / (2 : ℝ) ^ n) =
      ((2 : ℝ) ^ k / (2 : ℝ) ^ n) * soDifferenceDelta qL φ I ψ := by
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rcases Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    simp [pow_succ']
  rw [soDifferenceDelta_def, hpow]
  have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  ring

/-- Rearrangement of $|\Delta|$ from the proof of Theorem 1 (`\label{thm_diff}`):
$|\Delta| = |1 - 2\psi + \sum_{j < q_L} \phi(j) I_j - \sum_{j < q_L} \phi(j)(1 - I_j)|$. -/
theorem abs_soDifferenceDelta_eq_one_sub_two_psi (qL : ℕ) (φ I : ℕ → ℝ) (ψ : ℝ) :
    |soDifferenceDelta qL φ I ψ| =
      |1 - 2 * ψ + (∑ j ∈ Finset.range qL, φ j * I j) -
        ∑ j ∈ Finset.range qL, φ j * (1 - I j)| := by
  rw [soDifferenceDelta_def, ← abs_neg]
  congr 1
  have hsplit :
      (∑ j ∈ Finset.range qL, φ j) =
        (∑ j ∈ Finset.range qL, φ j * I j) + ∑ j ∈ Finset.range qL, φ j * (1 - I j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Rearrangement of $|\Delta|$ from the proof of Theorem 1 (`\label{thm_diff}`):
$|\Delta| = |(1 - \psi - \sum_{j < q_L} \phi(j)(1 - I_j)) -
(\psi - \sum_{j < q_L} \phi(j) I_j)|$. -/
theorem abs_soDifferenceDelta_eq_unqueried_diff (qL : ℕ) (φ I : ℕ → ℝ) (ψ : ℝ) :
    |soDifferenceDelta qL φ I ψ| =
      |(1 - ψ - ∑ j ∈ Finset.range qL, φ j * (1 - I j)) -
        (ψ - ∑ j ∈ Finset.range qL, φ j * I j)| := by
  rw [abs_soDifferenceDelta_eq_one_sub_two_psi]
  congr 1
  ring

/-! ### ORBGRAND Weight-Shell Decomposition of $\Delta$ (Equations 12 and 13) -/

/-- The difference $\Delta$ when ORBGRAND stops after generating all noise effects of Logistic
Weight at most $w^*$ (Section IV, lines 248–258):
$\Delta = 2\psi - 2 \sum_{W(z) \le w^*} p(z) I(y, z) - 1 + \sum_{W(z) \le w^*} p(z)$. -/
noncomputable def orbgrandDelta {n : ℕ} (B : Fin n → ℝ) (y : Fin n → ZMod 2) (wStar : ℕ) : ℝ :=
  2 * evenParityProb B y -
    2 * (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z ≤ wStar),
      noiseLikelihood B z * parityIndicator y z) -
    1 +
    ∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z ≤ wStar),
      noiseLikelihood B z

/-- Signed weight-shell parity difference
$g(w, n) = \Theta(w) (\rho_0(w, n) - \rho_1(w, n))$ defined in the proof of Theorem 1
(Section IV). -/
noncomputable def shellParityDiff {n : ℕ} (β : ℝ) (B : Fin n → ℝ) (w : ℕ) : ℝ :=
  thetaWeight β B w * ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ))

/-- Definitional unfolding of `shellParityDiff`. -/
theorem shellParityDiff_def {n : ℕ} (β : ℝ) (B : Fin n → ℝ) (w : ℕ) :
    shellParityDiff β B w =
      thetaWeight β B w * ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ)) :=
  rfl

/-- Sign factor $(-1)^{\Phi(y^n)} \in \{1, -1\} \subset \mathbb{R}$ associated with receiver parity
$\Phi(y^n)$. -/
def paritySign {n : ℕ} (y : Fin n → ZMod 2) : ℝ :=
  if wordParity y = 0 then 1 else -1

@[simp]
theorem abs_paritySign {n : ℕ} (y : Fin n → ZMod 2) : |paritySign y| = 1 := by
  dsimp [paritySign]
  split_ifs <;> norm_num

@[simp]
theorem paritySign_mul_self {n : ℕ} (y : Fin n → ZMod 2) :
    paritySign y * paritySign y = 1 := by
  dsimp [paritySign]
  split_ifs <;> ring

private lemma two_mul_parityIndicator_sub_one_eq {n : ℕ} (y z : Fin n → ZMod 2) :
    2 * parityIndicator y z - 1 = paritySign y * (-1 : ℝ) ^ hammingNorm z := by
  rw [parityIndicator_def]
  dsimp [paritySign]
  rcases zmod2_eq_zero_or_one (wordParity y) with hy0 | hy1 <;>
    rcases zmod2_eq_zero_or_one (wordParity z) with hz0 | hz1
  · have hev : Even (hammingNorm z) := (wordParity_eq_zero_iff_even z).mp hz0
    simp [hy0, hz0, hev.neg_one_pow]
    norm_num
  · have hodd : Odd (hammingNorm z) := (wordParity_eq_one_iff_odd z).mp hz1
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp [hy0, hz1, hne, hodd.neg_one_pow]
  · have hev : Even (hammingNorm z) := (wordParity_eq_zero_iff_even z).mp hz0
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    have hne' : (0 : ZMod 2) ≠ 1 := by decide
    simp [hy1, hz0, hne, hne', hev.neg_one_pow]
  · have hodd : Odd (hammingNorm z) := (wordParity_eq_one_iff_odd z).mp hz1
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp [hy1, hz1, hne, hodd.neg_one_pow]
    norm_num

/-- Under the linear reliability model $\forall z,\, p(z) = \Theta(W(z))$, summing
$p(z)(2 I(y, z) - 1)$ over the Logistic Weight shell $W(z) = w$ equals
$\mathrm{paritySign}(y) \cdot g(w, n)$. -/
theorem sum_shell_two_mul_parityIndicator_sub_one {n : ℕ} (β : ℝ) (B : Fin n → ℝ)
    (hlin : ∀ z : Fin n → ZMod 2, noiseLikelihood B z = thetaWeight β B (logisticWeight z))
    (y : Fin n → ZMod 2) (w : ℕ) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w),
        noiseLikelihood B z * (2 * parityIndicator y z - 1)) =
      paritySign y * shellParityDiff β B w := by
  have h1 :
      (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w),
          noiseLikelihood B z * (2 * parityIndicator y z - 1)) =
        paritySign y * thetaWeight β B w *
          ∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w),
            (-1 : ℝ) ^ hammingNorm z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [hlin z, hz, two_mul_parityIndicator_sub_one_eq y z]
    ring
  rw [h1, shellParityDiff_def]
  have hcast := congrArg (Int.cast : ℤ → ℝ)
    (sum_neg_one_pow_hammingNorm_filter_logisticWeight w n)
  push_cast at hcast
  rw [hcast]
  ring

/-- Summing $p(z)(2 I(y, z) - 1)$ over all noise effects with Logistic Weight $W(z) \le w^*$
equals $\mathrm{paritySign}(y) \sum_{w=0}^{w^*} g(w, n)$. -/
theorem sum_le_two_mul_parityIndicator_sub_one {n : ℕ} (β : ℝ) (B : Fin n → ℝ)
    (hlin : ∀ z : Fin n → ZMod 2, noiseLikelihood B z = thetaWeight β B (logisticWeight z))
    (y : Fin n → ZMod 2) (wStar : ℕ) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z ≤ wStar),
        noiseLikelihood B z * (2 * parityIndicator y z - 1)) =
      paritySign y * ∑ w ∈ Finset.range (wStar + 1), shellParityDiff β B w := by
  rw [Finset.mul_sum]
  simp_rw [← sum_shell_two_mul_parityIndicator_sub_one β B hlin y]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨logisticWeight z, h, rfl⟩, fun ⟨_, hw, heq⟩ ↦ heq ▸ hw⟩
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    exact hne (hz₁.symm.trans hz₂)

/-- Under the linear reliability model, $2\psi - 1$ equals the signed sum of $g(w, n)$ across all
Logistic Weights $0 \le w \le n(n + 1)/2$. -/
theorem two_mul_evenParityProb_sub_one_eq_sum_shellParityDiff {n : ℕ} (β : ℝ) (B : Fin n → ℝ)
    (hlin : ∀ z : Fin n → ZMod 2, noiseLikelihood B z = thetaWeight β B (logisticWeight z))
    (y : Fin n → ZMod 2) :
    2 * evenParityProb B y - 1 =
      paritySign y * ∑ w ∈ Finset.range (n * (n + 1) / 2 + 1), shellParityDiff β B w := by
  rw [two_mul_evenParityProb_sub_one, ← sum_signed_noiseLikelihood]
  have huniv :
      (Finset.univ : Finset (Fin n → ZMod 2)) =
        Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z ≤ n * (n + 1) / 2) := by
    ext z
    simp [logisticWeight_le_triangular z]
  rw [← sum_le_two_mul_parityIndicator_sub_one β B hlin y (n * (n + 1) / 2), ← huniv]
  change paritySign y *
    (∑ z : Fin n → ZMod 2, (-1 : ℝ) ^ hammingNorm z * noiseLikelihood B z) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [two_mul_parityIndicator_sub_one_eq y z]
  ring

/-- **Equation (10) (`\label{eq_lefterror1}`)** of the proof of Theorem 1:
under the linear reliability model,
$|\Delta| = |1 - 2\psi +
(-1)^{\Phi(y^n)} \sum_{w=0}^{w^*} \Theta(w)(\rho_0(w, n) - \rho_1(w, n))|$. -/
theorem abs_orbgrandDelta_eq_queried_sum {n : ℕ} (β : ℝ) (B : Fin n → ℝ)
    (hlin : ∀ z : Fin n → ZMod 2, noiseLikelihood B z = thetaWeight β B (logisticWeight z))
    (y : Fin n → ZMod 2) (wStar : ℕ) :
    |orbgrandDelta B y wStar| =
      |1 - 2 * evenParityProb B y +
        paritySign y * ∑ w ∈ Finset.range (wStar + 1), shellParityDiff β B w| := by
  have hdelta :
      orbgrandDelta B y wStar =
        (2 * evenParityProb B y - 1) -
          ∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z ≤ wStar),
            noiseLikelihood B z * (2 * parityIndicator y z - 1) := by
    dsimp [orbgrandDelta]
    have hsum :
        (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z ≤ wStar),
            noiseLikelihood B z * (2 * parityIndicator y z - 1)) =
          2 * (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z ≤ wStar),
            noiseLikelihood B z * parityIndicator y z) -
          ∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z ≤ wStar),
            noiseLikelihood B z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    linarith
  rw [hdelta, sum_le_two_mul_parityIndicator_sub_one β B hlin y wStar, ← abs_neg]
  congr 1
  ring

private lemma finset_Ico_succ_right (a b : ℕ) :
    Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- **Equation (11) (`\label{eq_lefterror2}`)** of the proof of Theorem 1:
for $w^* \le n$, $|\Delta|$ decomposes into the absolute value of the sum of $g(w, n)$ over
$w \in [w^* + 1, n]$ plus the sum of $g(w, n)$ over $w \in [n + 1, n(n+1)/2]$. -/
theorem abs_orbgrandDelta_eq_unqueried_sum {n : ℕ} (β : ℝ) (B : Fin n → ℝ)
    (hlin : ∀ z : Fin n → ZMod 2, noiseLikelihood B z = thetaWeight β B (logisticWeight z))
    (y : Fin n → ZMod 2) {wStar : ℕ} (hw : wStar ≤ n) :
    |orbgrandDelta B y wStar| =
      |(∑ w ∈ Finset.Icc (wStar + 1) n, shellParityDiff β B w) +
        ∑ w ∈ Finset.Icc (n + 1) (n * (n + 1) / 2), shellParityDiff β B w| := by
  rw [abs_orbgrandDelta_eq_queried_sum β B hlin y wStar]
  have hpsi := two_mul_evenParityProb_sub_one_eq_sum_shellParityDiff β B hlin y
  have h1 : 1 - 2 * evenParityProb B y =
      -(paritySign y * ∑ w ∈ Finset.range (n * (n + 1) / 2 + 1), shellParityDiff β B w) := by
    linarith
  rw [h1]
  have hfactor :
      -(paritySign y * ∑ w ∈ Finset.range (n * (n + 1) / 2 + 1), shellParityDiff β B w) +
          paritySign y * ∑ w ∈ Finset.range (wStar + 1), shellParityDiff β B w =
        -paritySign y *
          ((∑ w ∈ Finset.range (n * (n + 1) / 2 + 1), shellParityDiff β B w) -
            ∑ w ∈ Finset.range (wStar + 1), shellParityDiff β B w) := by
    ring
  rw [hfactor, abs_mul, abs_neg, abs_paritySign, one_mul]
  congr 1
  have htri : n ≤ n * (n + 1) / 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : 2 * n ≤ n * (n + 1) := by nlinarith
      omega
  have hsplit1 :
      (∑ w ∈ Finset.range (n * (n + 1) / 2 + 1), shellParityDiff β B w) =
        (∑ w ∈ Finset.range (n + 1), shellParityDiff β B w) +
          ∑ w ∈ Finset.Ico (n + 1) (n * (n + 1) / 2 + 1), shellParityDiff β B w := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega)]
  have hsplit2 :
      (∑ w ∈ Finset.range (n + 1), shellParityDiff β B w) =
        (∑ w ∈ Finset.range (wStar + 1), shellParityDiff β B w) +
          ∑ w ∈ Finset.Ico (wStar + 1) (n + 1), shellParityDiff β B w := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega)]
  rw [hsplit1, hsplit2, finset_Ico_succ_right, finset_Ico_succ_right]
  ring

/-! ### Alternating Pentagonal Series Bound and Proof of Theorem 1 -/

/-- Leibniz alternating sum bound: for any non-negative antitone sequence
$u : \mathbb{N} \to \mathbb{R}$,
$0 \le \sum_{i < d} (-1)^i u(a + i) \le u(a)$. -/
theorem alternating_sum_range_bounds {u : ℕ → ℝ} (hu_nonneg : ∀ m, 0 ≤ u m)
    (hu_anti : Antitone u) (d a : ℕ) :
    0 ≤ (∑ i ∈ Finset.range d, (-1 : ℝ) ^ i * u (a + i)) ∧
      (∑ i ∈ Finset.range d, (-1 : ℝ) ^ i * u (a + i)) ≤ u a := by
  induction d using Nat.strong_induction_on generalizing a with
  | ind d ih =>
    rcases d with _ | _ | m
    · simp [hu_nonneg a]
    · simp [hu_nonneg a]
    · have hdecomp :
          (∑ i ∈ Finset.range (m + 2), (-1 : ℝ) ^ i * u (a + i)) =
            (u a - u (a + 1)) + ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * u (a + 2 + i) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hterm1 : (-1 : ℝ) ^ (0 + 1) * u (a + (0 + 1)) = -u (a + 1) := by simp
        have hterm0 : (-1 : ℝ) ^ 0 * u (a + 0) = u a := by simp
        have hsum :
            (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1 + 1) * u (a + (k + 1 + 1))) =
              ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * u (a + 2 + i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hidx : a + (i + 1 + 1) = a + 2 + i := by omega
          rw [hidx, pow_add, pow_add]
          ring
        linarith
      rw [hdecomp]
      obtain ⟨h0, hle⟩ := ih m (by omega) (a + 2)
      have h1 : u (a + 1) ≤ u a := hu_anti (by omega)
      have h2 : u (a + 2) ≤ u (a + 1) := hu_anti (by omega)
      constructor <;> linarith

/-- Absolute value bound for an alternating sum over any contiguous interval $\mathrm{Ico}\ a\ b$:
$|\sum_{m \in \mathrm{Ico}\ a\ b} (-1)^m u(m)| \le u(a)$. -/
theorem abs_alternating_sum_Ico_le {u : ℕ → ℝ} (hu_nonneg : ∀ m, 0 ≤ u m)
    (hu_anti : Antitone u) (a b : ℕ) :
    |∑ m ∈ Finset.Ico a b, (-1 : ℝ) ^ m * u m| ≤ u a := by
  by_cases hab : a ≤ b
  · rw [Finset.sum_Ico_eq_sum_range]
    have hfactor :
        (∑ i ∈ Finset.range (b - a), (-1 : ℝ) ^ (a + i) * u (a + i)) =
          (-1 : ℝ) ^ a * ∑ i ∈ Finset.range (b - a), (-1 : ℝ) ^ i * u (a + i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add, mul_assoc]
    rw [hfactor, abs_mul, abs_neg_one_pow, one_mul]
    obtain ⟨h0, hle⟩ := alternating_sum_range_bounds hu_nonneg hu_anti (b - a) a
    rw [abs_of_nonneg h0]
    exact hle
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, abs_zero]
    exact hu_nonneg a

/-- For any upward-closed predicate $Q : \mathbb{N} \to \mathrm{Prop}$, any non-negative
antitone sequence $u : \mathbb{N} \to \mathbb{R}$, and any upper bound $M \ge 0$ such that
$Q(m) \implies u(m) \le M$, the filtered alternating sum over $\mathrm{Ico}\ a\ b$ has absolute
value at most $M$. -/
theorem abs_alternating_sum_filter_Ico_le {u : ℕ → ℝ} (hu_nonneg : ∀ m, 0 ≤ u m)
    (hu_anti : Antitone u) {Q : ℕ → Prop} [DecidablePred Q]
    (hQ : ∀ {m₁ m₂}, m₁ ≤ m₂ → Q m₁ → Q m₂)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ m, Q m → u m ≤ M) (a b : ℕ) :
    |∑ m ∈ (Finset.Ico a b).filter Q, (-1 : ℝ) ^ m * u m| ≤ M := by
  revert a
  induction b with
  | zero =>
    intro a
    simp [hM0]
  | succ b _ =>
    intro a
    generalize hd : b + 1 - a = d
    induction d generalizing a with
    | zero =>
      have hab : b + 1 ≤ a := by omega
      rw [Finset.Ico_eq_empty (by omega)]
      simp [hM0]
    | succ d ih =>
      by_cases hQa : Q a
      · have hfilt : (Finset.Ico a (b + 1)).filter Q = Finset.Ico a (b + 1) := by
          rw [Finset.filter_eq_self]
          intro m hm
          rw [Finset.mem_Ico] at hm
          exact hQ hm.1 hQa
        rw [hfilt]
        exact (abs_alternating_sum_Ico_le hu_nonneg hu_anti a (b + 1)).trans (hM a hQa)
      · have hlt : a < b + 1 := by omega
        have hstep :
            (Finset.Ico a (b + 1)).filter Q = (Finset.Ico (a + 1) (b + 1)).filter Q := by
          rw [← Finset.insert_Ico_succ_left_eq_Ico hlt, Finset.filter_insert]
          simp [hQa]
        rw [hstep]
        exact ih (a + 1) (by omega)

private lemma pentagonal_nat_mono : Monotone (fun m : ℕ ↦ pentagonal (m : ℤ)) := by
  intro m₁ m₂ hm
  exact pentagonal_strictMonoOn.monotoneOn (by simp) (by simp) (Int.ofNat_le.mpr hm)

private lemma pentagonal_neg_nat_mono : Monotone (fun m : ℕ ↦ pentagonal (-(m : ℤ))) := by
  intro m₁ m₂ hm
  exact pentagonal_strictAntiOn.antitoneOn (by simp) (by simp)
    (neg_le_neg (Int.ofNat_le.mpr hm))

/-- Decomposition of the sum of $g(w, n)$ over any interval $\mathrm{Icc}\ a\ b$ with $1 \le a$ and
$b \le n$ into the positive-index pentagonal branch $k = m \ge 1$ and the negative-index pentagonal
branch $k = -m \le -1$. -/
theorem sum_Icc_shellParityDiff_eq_add_branches {n : ℕ} (β : ℝ) (B : Fin n → ℝ)
    {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ n) :
    (∑ w ∈ Finset.Icc a b, shellParityDiff β B w) =
      (∑ m ∈ (Finset.Ico 1 (n + 1)).filter
          (fun (m : ℕ) ↦ a ≤ pentagonal (m : ℤ) ∧ pentagonal (m : ℤ) ≤ b),
        (-1 : ℝ) ^ m * thetaWeight β B (pentagonal (m : ℤ))) +
      (∑ m ∈ (Finset.Ico 1 (n + 1)).filter
          (fun (m : ℕ) ↦ a ≤ pentagonal (-(m : ℤ)) ∧ pentagonal (-(m : ℤ)) ≤ b),
        (-1 : ℝ) ^ m * thetaWeight β B (pentagonal (-(m : ℤ)))) := by
  have h1 :
      (∑ w ∈ Finset.Icc a b, shellParityDiff β B w) =
        ∑ w ∈ Finset.Icc a b,
          thetaWeight β B w * ((PowerSeries.pentagonalSeries ℤ).coeff w : ℝ) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_Icc] at hw
    rw [shellParityDiff_def]
    congr 1
    have hcoeff := congrArg (Int.cast : ℤ → ℝ)
      (logisticCount_sub_eq_coeff_pentagonalSeries (hw.2.trans hb))
    simpa using hcoeff
  rw [h1]
  let Splus : Finset ℕ :=
    (Finset.Ico 1 (n + 1)).filter (fun (m : ℕ) ↦ a ≤ pentagonal (m : ℤ) ∧ pentagonal (m : ℤ) ≤ b)
  let Sminus : Finset ℕ :=
    (Finset.Ico 1 (n + 1)).filter
      (fun (m : ℕ) ↦ a ≤ pentagonal (-(m : ℤ)) ∧ pentagonal (-(m : ℤ)) ≤ b)
  have hdisj : Disjoint (Splus.image (fun m : ℕ ↦ pentagonal (m : ℤ)))
      (Sminus.image (fun m : ℕ ↦ pentagonal (-(m : ℤ)))) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_image] at hw1 hw2
    obtain ⟨m₁, hm₁, rfl⟩ := hw1
    obtain ⟨m₂, hm₂, heq⟩ := hw2
    have hinj := pentagonal_injective heq
    simp only [Splus, Sminus, Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
    omega
  have hsub :
      Splus.image (fun m : ℕ ↦ pentagonal (m : ℤ)) ∪
        Sminus.image (fun m : ℕ ↦ pentagonal (-(m : ℤ))) ⊆ Finset.Icc a b := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_image, Splus, Sminus, Finset.mem_filter,
      Finset.mem_Ico, Finset.mem_Icc] at hw ⊢
    rcases hw with ⟨m, ⟨_, hm⟩, rfl⟩ | ⟨m, ⟨_, hm⟩, rfl⟩ <;> exact hm
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_negOnePow_natCast]
        push_cast
        ring
      · intro m₁ _ m₂ _ h
        exact Int.ofNat.inj (pentagonal_injective h)
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg,
          Int.cast_negOnePow_natCast]
        push_cast
        ring
      · intro m₁ _ m₂ _ h
        exact Int.ofNat.inj (neg_injective (pentagonal_injective h))
  · intro w hw hnot
    rw [Finset.mem_Icc] at hw
    have hnot_range : w ∉ Set.range pentagonal := by
      rintro ⟨k, rfl⟩
      have habs : k.natAbs ≤ n := natAbs_le_of_pentagonal_le (hw.2.trans hb)
      have hk0 : k ≠ 0 := by
        rintro rfl
        have h0 : pentagonal 0 = 0 := by simp [pentagonal_def]
        omega
      simp only [Finset.mem_union, Finset.mem_image, Splus, Sminus, Finset.mem_filter,
        Finset.mem_Ico] at hnot
      push Not at hnot
      rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · let m := (-k).toNat
        have hm_eq : -(m : ℤ) = k := by omega
        have hm1 : 1 ≤ m := by omega
        have hmn : m < n + 1 := by omega
        exact hnot.2 m ⟨⟨hm1, hmn⟩, hm_eq.symm ▸ hw.1, hm_eq.symm ▸ hw.2⟩
          (congrArg pentagonal hm_eq)
      · let m := k.toNat
        have hm_eq : (m : ℤ) = k := by omega
        have hm1 : 1 ≤ m := by omega
        have hmn : m < n + 1 := by omega
        exact hnot.1 m ⟨⟨hm1, hmn⟩, hm_eq.symm ▸ hw.1, hm_eq.symm ▸ hw.2⟩
          (congrArg pentagonal hm_eq)
    rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnot_range, Int.cast_zero, mul_zero]

/-- **Alternating pentagonal series bound** (proof of Theorem 1, `\label{thm_diff}`):
for $\beta \ge 0$, $B_i \le 1$, and any $w^*$,
$|\sum_{w=w^*+1}^n \Theta(w)(\rho_0(w, n) - \rho_1(w, n))| \le 2 \Theta(w^*)$. -/
theorem abs_sum_Icc_shellParityDiff_le_two_mul_thetaWeight {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {B : Fin n → ℝ} (hB1 : ∀ i, B i ≤ 1) (wStar : ℕ) :
    |∑ w ∈ Finset.Icc (wStar + 1) n, shellParityDiff β B w| ≤ 2 * thetaWeight β B wStar := by
  rw [sum_Icc_shellParityDiff_eq_add_branches β B (by omega) le_rfl]
  let uPlus : ℕ → ℝ := fun m ↦
    if pentagonal (m : ℤ) ≤ n then thetaWeight β B (pentagonal (m : ℤ)) else 0
  let uMinus : ℕ → ℝ := fun m ↦
    if pentagonal (-(m : ℤ)) ≤ n then thetaWeight β B (pentagonal (-(m : ℤ))) else 0
  have huPlus_nonneg : ∀ m, 0 ≤ uPlus m := by
    intro m; dsimp [uPlus]; split_ifs <;> [exact thetaWeight_nonneg β hB1 _; exact le_rfl]
  have huMinus_nonneg : ∀ m, 0 ≤ uMinus m := by
    intro m; dsimp [uMinus]; split_ifs <;> [exact thetaWeight_nonneg β hB1 _; exact le_rfl]
  have huPlus_anti : Antitone uPlus := by
    intro m₁ m₂ hm
    dsimp [uPlus]
    have hpm : pentagonal (m₁ : ℤ) ≤ pentagonal (m₂ : ℤ) := pentagonal_nat_mono hm
    split_ifs with h2 h1
    · exact thetaWeight_antitone hβ hB1 hpm
    · exact False.elim (h1 (hpm.trans h2))
    · exact thetaWeight_nonneg β hB1 _
    · exact le_rfl
  have huMinus_anti : Antitone uMinus := by
    intro m₁ m₂ hm
    dsimp [uMinus]
    have hpm : pentagonal (-(m₁ : ℤ)) ≤ pentagonal (-(m₂ : ℤ)) := pentagonal_neg_nat_mono hm
    split_ifs with h2 h1
    · exact thetaWeight_antitone hβ hB1 hpm
    · exact False.elim (h1 (hpm.trans h2))
    · exact thetaWeight_nonneg β hB1 _
    · exact le_rfl
  let Qplus : ℕ → Prop := fun m ↦ wStar + 1 ≤ pentagonal (m : ℤ)
  let Qminus : ℕ → Prop := fun m ↦ wStar + 1 ≤ pentagonal (-(m : ℤ))
  have hrewPlus :
      (∑ m ∈ (Finset.Ico 1 (n + 1)).filter
          (fun (m : ℕ) ↦ wStar + 1 ≤ pentagonal (m : ℤ) ∧ pentagonal (m : ℤ) ≤ n),
        (-1 : ℝ) ^ m * thetaWeight β B (pentagonal (m : ℤ))) =
      ∑ m ∈ (Finset.Ico 1 (n + 1)).filter Qplus, (-1 : ℝ) ^ m * uPlus m := by
    dsimp [Qplus]
    rw [← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [uPlus]
    split_ifs <;> ring
  have hrewMinus :
      (∑ m ∈ (Finset.Ico 1 (n + 1)).filter
          (fun (m : ℕ) ↦ wStar + 1 ≤ pentagonal (-(m : ℤ)) ∧ pentagonal (-(m : ℤ)) ≤ n),
        (-1 : ℝ) ^ m * thetaWeight β B (pentagonal (-(m : ℤ)))) =
      ∑ m ∈ (Finset.Ico 1 (n + 1)).filter Qminus, (-1 : ℝ) ^ m * uMinus m := by
    dsimp [Qminus]
    rw [← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [uMinus]
    split_ifs <;> ring
  rw [hrewPlus, hrewMinus]
  have hbPlus :
      |∑ m ∈ (Finset.Ico 1 (n + 1)).filter Qplus,
        (-1 : ℝ) ^ m * uPlus m| ≤ thetaWeight β B wStar := by
    refine abs_alternating_sum_filter_Ico_le huPlus_nonneg huPlus_anti
      (fun hm (hq : Qplus _) ↦ le_trans hq (pentagonal_nat_mono hm))
      (thetaWeight_nonneg β hB1 wStar) ?_ 1 (n + 1)
    intro m (hm : wStar + 1 ≤ pentagonal (m : ℤ))
    dsimp [uPlus]
    split_ifs
    · exact thetaWeight_antitone hβ hB1 (by omega)
    · exact thetaWeight_nonneg β hB1 wStar
  have hbMinus :
      |∑ m ∈ (Finset.Ico 1 (n + 1)).filter Qminus,
        (-1 : ℝ) ^ m * uMinus m| ≤ thetaWeight β B wStar := by
    refine abs_alternating_sum_filter_Ico_le huMinus_nonneg huMinus_anti
      (fun hm (hq : Qminus _) ↦ le_trans hq (pentagonal_neg_nat_mono hm))
      (thetaWeight_nonneg β hB1 wStar) ?_ 1 (n + 1)
    intro m (hm : wStar + 1 ≤ pentagonal (-(m : ℤ)))
    dsimp [uMinus]
    split_ifs
    · exact thetaWeight_antitone hβ hB1 (by omega)
    · exact thetaWeight_nonneg β hB1 wStar
  calc
    |(∑ m ∈ (Finset.Ico 1 (n + 1)).filter Qplus, (-1 : ℝ) ^ m * uPlus m) +
      (∑ m ∈ (Finset.Ico 1 (n + 1)).filter Qminus, (-1 : ℝ) ^ m * uMinus m)|
      ≤ |∑ m ∈ (Finset.Ico 1 (n + 1)).filter Qplus, (-1 : ℝ) ^ m * uPlus m| +
        |∑ m ∈ (Finset.Ico 1 (n + 1)).filter Qminus, (-1 : ℝ) ^ m * uMinus m| := abs_add_le _ _
    _ ≤ thetaWeight β B wStar + thetaWeight β B wStar := add_le_add hbPlus hbMinus
    _ = 2 * thetaWeight β B wStar := by ring

/-- **Theorem 1 (Upper Bound Decomposition, `\label{thm_diff}`,
eq. 12 `\label{eq_decomposition}`)**:
Under the ORBGRAND linear reliability model $\forall z,\, p(z) = \Theta(W(z))$ with $\beta \ge 0$,
$B_i \le 1$, and stopping Logistic Weight $w^* \le n$,
$|\Delta| \le 2\Theta(w^*) + |\sum_{w=n+1}^{n(n+1)/2} \Theta(w)(\rho_0(w, n) - \rho_1(w, n))|$. -/
theorem thm_diff_bound {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) {B : Fin n → ℝ} (hB1 : ∀ i, B i ≤ 1)
    (hlin : ∀ z : Fin n → ZMod 2, noiseLikelihood B z = thetaWeight β B (logisticWeight z))
    (y : Fin n → ZMod 2) {wStar : ℕ} (hw : wStar ≤ n) :
    |orbgrandDelta B y wStar| ≤
      2 * thetaWeight β B wStar +
        |∑ w ∈ Finset.Icc (n + 1) (n * (n + 1) / 2),
          thetaWeight β B w * ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ))| := by
  rw [abs_orbgrandDelta_eq_unqueried_sum β B hlin y hw]
  simp_rw [← shellParityDiff_def]
  have h1 := abs_add_le (∑ w ∈ Finset.Icc (wStar + 1) n, shellParityDiff β B w)
    (∑ w ∈ Finset.Icc (n + 1) (n * (n + 1) / 2), shellParityDiff β B w)
  have h2 := abs_sum_Icc_shellParityDiff_le_two_mul_thetaWeight (B := B) hβ hB1 wStar
  linarith

/-! ### Low-SNR Limit ($\beta \to 0$) of Theorem 1 and Counterexample at $w^* = 1$ -/

private lemma logisticCount_sub_zero (n : ℕ) :
    (evenLogisticCount 0 n : ℝ) - (oddLogisticCount 0 n : ℝ) = 1 := by
  have h0 := congrArg (Int.cast : ℤ → ℝ)
    (logisticCount_sub_eq_coeff_pentagonalSeries (Nat.zero_le n))
  have hp0 : (PowerSeries.pentagonalSeries ℤ).coeff (pentagonal 0) = 1 :=
    PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℤ) 0
  have hp0_eq : pentagonal 0 = 0 := by simp [pentagonal_def]
  rw [hp0_eq] at hp0
  rw [hp0] at h0
  push_cast at h0
  exact h0

private lemma logisticCount_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (evenLogisticCount 1 n : ℝ) - (oddLogisticCount 1 n : ℝ) = -1 := by
  have h1 := congrArg (Int.cast : ℤ → ℝ)
    (logisticCount_sub_eq_coeff_pentagonalSeries hn)
  have hp1 : (PowerSeries.pentagonalSeries ℤ).coeff (pentagonal 1) = -1 :=
    PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℤ) 1
  have hp1_eq : pentagonal 1 = 1 := by simp [pentagonal_def]
  rw [hp1_eq] at hp1
  rw [hp1] at h1
  push_cast at h1
  exact h1

/-- For every $w^* \le n$, the cumulative signed partition difference
$\sum_{w=0}^{w^*} (\rho_0(w, n) - \rho_1(w, n))$ has absolute value at most $1$
(taking values in $\{-1, 0, 1\}$). -/
theorem abs_sum_range_logisticCount_sub_le_one {n wStar : ℕ} (hw : wStar ≤ n) :
    |∑ w ∈ Finset.range (wStar + 1),
      ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ))| ≤ 1 := by
  let B0 : Fin n → ℝ := fun _ ↦ 0
  have htheta0 : ∀ w, thetaWeight 0 B0 w = 1 := by
    intro w
    simp [thetaWeight_def, B0]
  have hsum_eq :
      (∑ w ∈ Finset.range (wStar + 1),
        ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ))) =
      1 + ∑ w ∈ Finset.Icc 1 wStar, shellParityDiff 0 B0 w := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega), finset_Ico_succ_right]
    congr 1
    · exact logisticCount_sub_zero n
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [shellParityDiff_def, htheta0 w, one_mul]
  rw [hsum_eq, sum_Icc_shellParityDiff_eq_add_branches 0 B0 le_rfl hw]
  simp_rw [htheta0, mul_one]
  let uPlus : ℕ → ℝ := fun m ↦ if pentagonal (m : ℤ) ≤ wStar then 1 else 0
  let uMinus : ℕ → ℝ := fun m ↦ if pentagonal (-(m : ℤ)) ≤ wStar then 1 else 0
  have huPlus_nonneg : ∀ m, 0 ≤ uPlus m := by
    intro m; dsimp [uPlus]; split_ifs <;> norm_num
  have huMinus_nonneg : ∀ m, 0 ≤ uMinus m := by
    intro m; dsimp [uMinus]; split_ifs <;> norm_num
  have huPlus_anti : Antitone uPlus := by
    intro m₁ m₂ hm
    dsimp [uPlus]
    have hpm := pentagonal_nat_mono hm
    split_ifs with h2 h1
    · exact le_rfl
    · exact False.elim (h1 (hpm.trans h2))
    · exact zero_le_one
    · exact le_rfl
  have huMinus_anti : Antitone uMinus := by
    intro m₁ m₂ hm
    dsimp [uMinus]
    have hpm := pentagonal_neg_nat_mono hm
    split_ifs with h2 h1
    · exact le_rfl
    · exact False.elim (h1 (hpm.trans h2))
    · exact zero_le_one
    · exact le_rfl
  have h1 :
      (∑ m ∈ (Finset.Ico 1 (n + 1)).filter
          (fun (m : ℕ) ↦ 1 ≤ pentagonal (m : ℤ) ∧ pentagonal (m : ℤ) ≤ wStar), (-1 : ℝ) ^ m) =
      -(∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * uPlus (1 + i)) := by
    have hfilt :
        (Finset.Ico 1 (n + 1)).filter
          (fun (m : ℕ) ↦ 1 ≤ pentagonal (m : ℤ) ∧ pentagonal (m : ℤ) ≤ wStar) =
        (Finset.Ico 1 (n + 1)).filter (fun (m : ℕ) ↦ pentagonal (m : ℤ) ≤ wStar) := by
      refine Finset.filter_congr fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hp1 : 1 ≤ pentagonal (m : ℤ) := by
        have h1eq : pentagonal (1 : ℤ) = 1 := by simp [pentagonal_def]
        rw [← h1eq]
        exact pentagonal_nat_mono hm.1
      exact ⟨And.right, fun h ↦ ⟨hp1, h⟩⟩
    rw [hfilt, Finset.sum_filter]
    simp_rw [show ∀ m : ℕ, (if pentagonal (m : ℤ) ≤ wStar then (-1 : ℝ) ^ m else 0) =
      (-1 : ℝ) ^ m * uPlus m by intro m; dsimp [uPlus]; split_ifs <;> ring]
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add, pow_one]
    ring
  have h2 :
      (∑ m ∈ (Finset.Ico 1 (n + 1)).filter
          (fun (m : ℕ) ↦ 1 ≤ pentagonal (-(m : ℤ)) ∧ pentagonal (-(m : ℤ)) ≤ wStar),
        (-1 : ℝ) ^ m) =
      -(∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * uMinus (1 + i)) := by
    have hfilt :
        (Finset.Ico 1 (n + 1)).filter
          (fun (m : ℕ) ↦ 1 ≤ pentagonal (-(m : ℤ)) ∧ pentagonal (-(m : ℤ)) ≤ wStar) =
        (Finset.Ico 1 (n + 1)).filter (fun (m : ℕ) ↦ pentagonal (-(m : ℤ)) ≤ wStar) := by
      refine Finset.filter_congr fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hp1 : 1 ≤ pentagonal (-(m : ℤ)) := by
        have h2eq : pentagonal (-(1 : ℤ)) = 2 := by simp [pentagonal_def]
        have hle2 : 2 ≤ pentagonal (-(m : ℤ)) := by
          rw [← h2eq]
          exact pentagonal_neg_nat_mono hm.1
        omega
      exact ⟨And.right, fun h ↦ ⟨hp1, h⟩⟩
    rw [hfilt, Finset.sum_filter]
    simp_rw [show ∀ m : ℕ, (if pentagonal (-(m : ℤ)) ≤ wStar then (-1 : ℝ) ^ m else 0) =
      (-1 : ℝ) ^ m * uMinus m by intro m; dsimp [uMinus]; split_ifs <;> ring]
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add, pow_one]
    ring
  rw [h1, h2]
  obtain ⟨hb1_0, hb1_1⟩ := alternating_sum_range_bounds huPlus_nonneg huPlus_anti n 1
  obtain ⟨hb2_0, hb2_1⟩ := alternating_sum_range_bounds huMinus_nonneg huMinus_anti n 1
  have hu1 : uPlus 1 ≤ 1 := by dsimp [uPlus]; split_ifs <;> norm_num
  have hu2 : uMinus 1 ≤ 1 := by dsimp [uMinus]; split_ifs <;> norm_num
  rw [abs_le]
  constructor <;> linarith

/-- Under the linear reliability model $\Gamma_i(\beta) = \beta (i + 1)$, the bit error
probabilities are $B_i(\beta) = \mathrm{bitErrorProb}(\beta (i + 1))$. -/
noncomputable def linearBitErrorProb {n : ℕ} (β : ℝ) (i : Fin n) : ℝ :=
  bitErrorProb (β * ((i.val + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `linearBitErrorProb`. -/
theorem linearBitErrorProb_def {n : ℕ} (β : ℝ) (i : Fin n) :
    linearBitErrorProb β i = bitErrorProb (β * ((i.val + 1 : ℕ) : ℝ)) :=
  rfl

private lemma continuous_bitErrorProb : Continuous bitErrorProb := by
  have hfun : bitErrorProb = fun γ : ℝ ↦ Real.exp (-γ) / (1 + Real.exp (-γ)) :=
    funext bitErrorProb_def
  rw [hfun]
  refine Continuous.div (Real.continuous_exp.comp continuous_neg) ?_ (fun x ↦ by positivity)
  exact continuous_const.add (Real.continuous_exp.comp continuous_neg)

private lemma continuous_linearBitErrorProb {n : ℕ} (i : Fin n) :
    Continuous (fun β : ℝ ↦ linearBitErrorProb β i) :=
  continuous_bitErrorProb.comp (continuous_id.mul continuous_const)

private lemma continuous_thetaWeight_linear {n : ℕ} (w : ℕ) :
    Continuous (fun β : ℝ ↦ thetaWeight β (linearBitErrorProb (n := n) β) w) := by
  simp_rw [thetaWeight_def]
  refine (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).mul ?_
  have : ∀ s : Finset (Fin n),
      Continuous (fun β : ℝ ↦ ∏ i ∈ s, (1 - linearBitErrorProb β i)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty]
      exact continuous_const
    | cons a s has ih =>
      simp_rw [Finset.prod_cons]
      exact (continuous_const.sub (continuous_linearBitErrorProb a)).mul ih
  exact this Finset.univ

private lemma thetaWeight_linear_zero (n w : ℕ) :
    thetaWeight 0 (linearBitErrorProb (n := n) 0) w = (2 : ℝ)⁻¹ ^ n := by
  simp only [thetaWeight_def, linearBitErrorProb, zero_mul, neg_zero, Real.exp_zero, one_mul,
    bitErrorProb_zero, Finset.prod_const, Finset.card_fin]
  congr 1
  norm_num

/-- As $\beta \to 0$, $\Theta(\beta, w) \to 2^{-n}$ for every $w \in \mathbb{N}$
(Section IV, line 269). -/
theorem tendsto_thetaWeight_nhds_zero (n w : ℕ) :
    Tendsto (fun β : ℝ ↦ thetaWeight β (linearBitErrorProb (n := n) β) w)
      (𝓝 0) (𝓝 ((2 : ℝ)⁻¹ ^ n)) := by
  rw [← thetaWeight_linear_zero n w]
  exact (continuous_thetaWeight_linear w).tendsto 0

private lemma continuous_evenParityProb_linear {n : ℕ} (y : Fin n → ZMod 2) :
    Continuous (fun β : ℝ ↦ evenParityProb (linearBitErrorProb β) y) := by
  have hprod :
      Continuous (fun β : ℝ ↦ ∏ i : Fin n, (1 - 2 * linearBitErrorProb β i)) := by
    have : ∀ s : Finset (Fin n),
        Continuous (fun β : ℝ ↦ ∏ i ∈ s, (1 - 2 * linearBitErrorProb β i)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.prod_empty]
        exact continuous_const
      | cons a s has ih =>
        simp_rw [Finset.prod_cons]
        exact (continuous_const.sub (continuous_const.mul (continuous_linearBitErrorProb a))).mul ih
    exact this Finset.univ
  simp_rw [evenParityProb_def]
  by_cases hy : wordParity y = 0
  · simp only [hy, ↓reduceIte]
    exact (continuous_const.add hprod).div_const 2
  · simp only [hy, ↓reduceIte]
    exact (continuous_const.sub hprod).div_const 2

/-- Exact low-SNR limit ($\beta \to 0$) of $|\Delta(\beta)|$ for $n \ge 1$ and any $w^*$:
$\lim_{\beta \to 0} |\Delta(\beta)| = 2^{-n} |\sum_{w=0}^{w^*} (\rho_0(w, n) - \rho_1(w, n))|$. -/
theorem tendsto_abs_orbgrandDelta_nhds_zero {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → ZMod 2) (wStar : ℕ) :
    Tendsto (fun β : ℝ ↦ |orbgrandDelta (linearBitErrorProb β) y wStar|)
      (𝓝 0)
      (𝓝 ((2 : ℝ)⁻¹ ^ n *
        |∑ w ∈ Finset.range (wStar + 1),
          ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ))|)) := by
  have hfun :
      (fun β : ℝ ↦ |orbgrandDelta (linearBitErrorProb β) y wStar|) =
        fun β : ℝ ↦
          |1 - 2 * evenParityProb (linearBitErrorProb β) y +
            paritySign y *
              ∑ w ∈ Finset.range (wStar + 1),
                shellParityDiff β (linearBitErrorProb (n := n) β) w| := by
    ext β
    exact abs_orbgrandDelta_eq_queried_sum β (linearBitErrorProb β)
      (fun z ↦ noiseLikelihood_eq_thetaWeight β z) y wStar
  rw [hfun]
  have hsum_cont :
      Continuous (fun β : ℝ ↦
        ∑ w ∈ Finset.range (wStar + 1),
          shellParityDiff β (linearBitErrorProb (n := n) β) w) := by
    have : ∀ s : Finset ℕ,
        Continuous (fun β : ℝ ↦
          ∑ w ∈ s, shellParityDiff β (linearBitErrorProb (n := n) β) w) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | cons a s has ih =>
        simp_rw [Finset.sum_cons, shellParityDiff_def]
        exact ((continuous_thetaWeight_linear a).mul continuous_const).add ih
    exact this (Finset.range (wStar + 1))
  have hcont :
      Continuous (fun β : ℝ ↦
        |1 - 2 * evenParityProb (linearBitErrorProb β) y +
          paritySign y *
            ∑ w ∈ Finset.range (wStar + 1),
              shellParityDiff β (linearBitErrorProb (n := n) β) w|) :=
    Continuous.abs
      ((continuous_const.sub (continuous_const.mul (continuous_evenParityProb_linear y))).add
        (continuous_const.mul hsum_cont))
  have hval0 :
      |1 - 2 * evenParityProb (linearBitErrorProb 0) y +
        paritySign y *
          ∑ w ∈ Finset.range (wStar + 1),
            shellParityDiff 0 (linearBitErrorProb (n := n) 0) w| =
      (2 : ℝ)⁻¹ ^ n *
        |∑ w ∈ Finset.range (wStar + 1),
          ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ))| := by
    have hprod0 : (∏ i : Fin n, (1 - 2 * linearBitErrorProb 0 i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) ?_
      simp [linearBitErrorProb]
    have hpsi0 : 1 - 2 * evenParityProb (linearBitErrorProb 0) y = 0 := by
      rw [two_mul_evenParityProb]
      split_ifs <;> simp [hprod0]
    rw [hpsi0, zero_add]
    simp_rw [shellParityDiff_def, thetaWeight_linear_zero n, ← Finset.mul_sum, ← mul_assoc, abs_mul,
      abs_paritySign, one_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)]
  rw [← hval0]
  exact hcont.tendsto 0

/-- **Universal low-SNR limit bound of Theorem 1**: for $n \ge 1$ and every $w^* \le n$,
$\lim_{\beta \to 0} |\Delta(\beta)| \le 2^{-n}$ (establishing the paper's bound
$2^{k-n} |\Delta| \le 2^{k-2n}$ at line 283). -/
theorem thm_diff_limit_le_two_pow_neg_n {n wStar : ℕ} (hn : 1 ≤ n) (hw : wStar ≤ n)
    (y : Fin n → ZMod 2) :
    ∃ L ≤ (2 : ℝ)⁻¹ ^ n,
      Tendsto (fun β : ℝ ↦ |orbgrandDelta (linearBitErrorProb β) y wStar|) (𝓝 0) (𝓝 L) := by
  refine ⟨(2 : ℝ)⁻¹ ^ n *
    |∑ w ∈ Finset.range (wStar + 1),
      ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ))|, ?_,
    tendsto_abs_orbgrandDelta_nhds_zero hn y wStar⟩
  calc
    (2 : ℝ)⁻¹ ^ n *
      |∑ w ∈ Finset.range (wStar + 1),
        ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ))|
      ≤ (2 : ℝ)⁻¹ ^ n * 1 :=
        mul_le_mul_of_nonneg_left (abs_sum_range_logisticCount_sub_le_one hw) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ n := mul_one _

/-- **Repaired low-SNR limit equality of Theorem 1 (`\label{thm_diff}`)**:
for $n \ge 1$ and $w^* \le n$, whenever the cumulative pentagonal sum
$\sum_{w=0}^{w^*} (\rho_0(w, n) - \rho_1(w, n))$ is nonzero (so its absolute value is $1$),
$\lim_{\beta \to 0} |\Delta(\beta)| = 2^{-n}$. -/
theorem thm_diff_limit_eq_two_pow_neg_n {n wStar : ℕ} (hn : 1 ≤ n)
    (y : Fin n → ZMod 2)
    (hsum : |∑ w ∈ Finset.range (wStar + 1),
      ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ))| = 1) :
    Tendsto (fun β : ℝ ↦ |orbgrandDelta (linearBitErrorProb β) y wStar|)
      (𝓝 0) (𝓝 ((2 : ℝ)⁻¹ ^ n)) := by
  have h := tendsto_abs_orbgrandDelta_nhds_zero hn y wStar
  rwa [hsum, mul_one] at h

/-- At $w^* = 0$ (for $n \ge 1$), $\lim_{\beta \to 0} |\Delta(\beta)| = 2^{-n}$. -/
theorem thm_diff_limit_eq_two_pow_neg_n_at_zero {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → ZMod 2) :
    Tendsto (fun β : ℝ ↦ |orbgrandDelta (linearBitErrorProb β) y 0|)
      (𝓝 0) (𝓝 ((2 : ℝ)⁻¹ ^ n)) := by
  apply thm_diff_limit_eq_two_pow_neg_n hn y
  rw [Finset.sum_range_one, logisticCount_sub_zero n, abs_one]

/-- **Counterexample to the unqualified $\lim_{\beta \to 0} |\Delta| = 2^{-n}$ claim in Theorem 1**
(documented in `README.md#formalization-notes`): for any code length $n \ge 1$ and stopping Logistic
Weight
$w^* = 1 \le n$, the $w = 0$ even-parity noise effect ($0^n$) and the $w = 1$ odd-parity noise
effect (flipping the least reliable bit) cancel at $\beta = 0$, so
$\lim_{\beta \to 0} |\Delta(\beta)| = 0 \ne 2^{-n}$. -/
theorem thm_diff_limit_counterexample_wStar_one {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → ZMod 2) :
    Tendsto (fun β : ℝ ↦ |orbgrandDelta (linearBitErrorProb β) y 1|) (𝓝 0) (𝓝 0) ∧
      (0 : ℝ) ≠ (2 : ℝ)⁻¹ ^ n := by
  refine ⟨?_, (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n).ne⟩
  have h := tendsto_abs_orbgrandDelta_nhds_zero hn y 1
  have hsum :
      ∑ w ∈ Finset.range (1 + 1),
        ((evenLogisticCount w n : ℝ) - (oddLogisticCount w n : ℝ)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, logisticCount_sub_zero n,
      logisticCount_sub_one hn, add_neg_cancel]
  simpa [hsum] using h

end Papers.arxiv_2503_16677
