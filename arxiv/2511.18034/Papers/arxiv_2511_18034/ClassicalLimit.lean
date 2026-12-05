module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Tauraso, "A q-analogue of the Koecher-Leshchiner generating function of odd zeta values",
arXiv:2511.18034 (2025-11-22), https://arxiv.org/abs/2511.18034. Original paper copyright (c) 2025
Roberto Tauraso, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2511_18034.InfiniteIdentity
public import PaperLib.NumberTheory.Harmonic.OddHarmonic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Classical Limits: Markov--Apéry $\zeta(3)$ and Koecher--Leshchiner Odd-Zeta Formulas

Formalization of the classical identities discussed in Section 1 of Roberto Tauraso's preprint
*A $q$-analogue of the Koecher-Leshchiner generating function of odd zeta values*
(`qKLgf.tex`, `arXiv:2511.18034`):

1. **Markov (1890) shifted $\zeta(3)$ acceleration & Apéry's series (`\eqref{MarkovApery}`)**:
   $$\sum_{k=a+1}^\infty \frac{1}{k^3} =
     \sum_{k=1}^\infty \frac{(-1)^{k-1}(\frac{5}{2} k^2 + 3 a k + a^2)}
       {k^5 \binom{2k}{k} \binom{a + k}{a}^4}$$
   for all $a \in \mathbb{N}$ via an explicit 1-step WZ telescoping pair, specializing at $a = 0$
   to `\eqref{MarkovApery}`:
   $\zeta(3) = \frac{5}{2} \sum_{k=1}^\infty \frac{(-1)^{k-1}}{k^3 \binom{2k}{k}}$.
2. **Classical Koecher--Leshchiner generating function (`\eqref{KL}`)**:
   for every $x \in \mathbb{C}$ avoiding integer poles ($m^2 - x^2 \ne 0$ for all $m \ge 1$),
   passing $q \uparrow 1^-$ in `Papers.arxiv_2511_18034.tsum_qKoecherLeshchiner` via Tannery's
   dominated convergence theorem gives
   $$\sum_{k=1}^\infty \frac{1}{k(k^2 - x^2)} =
     \frac{1}{2} \sum_{k=1}^\infty \frac{(-1)^{k-1}}{k^3 \binom{2k}{k}}
       \cdot \frac{5k^2 - x^2}{k^2 - x^2} \prod_{m=1}^{k-1} \left(1 - \frac{x^2}{m^2}\right),$$
   and for $\lVert x \rVert < 1$, expansion in $x^{2r}$ identifies this with
   $\sum_{r=0}^\infty \zeta(2r + 3) x^{2r}$.
3. **Odd-zeta series (`qKLgf.tex` lines 75–78)**: for all $r \in \mathbb{N}$, taking
   $q \uparrow 1^-$ in `Papers.arxiv_2511_18034.tsum_qMarkovApery` yields
   $$\zeta(2r + 3) = \sum_{k=1}^\infty \frac{(-1)^{k-1-r}}{k^3 \binom{2k}{k}}
     \left(\frac{5}{2} H_{k-1}(\{2\}^r) + 2 \sum_{j=1}^r \frac{(-1)^j}{k^{2j}}
       H_{k-1}(\{2\}^{r-j})\right),$$
   linking directly to `MultipleZeta.multipleHarmonic` via
   `Papers.arxiv_2511_18034.qHarmonicTwo_one_eq_multipleHarmonic`.
4. **Non-vacuity witnesses**: verified evaluations at $a = 1$, $r = 1$, and $x = 1 / 3$.

## Main declarations

- `Papers.arxiv_2511_18034.markovShiftedRHS`: summand of Markov's (1890) shifted series.
- `Papers.arxiv_2511_18034.summable_markovShiftedRHS`,
  `Papers.arxiv_2511_18034.tsum_markovShifted`: summability and exact identity for Markov's
  shifted series (`qKLgf.tex` lines 60–63).
- `Papers.arxiv_2511_18034.riemannZeta_three_eq_markovApery`,
  `Papers.arxiv_2511_18034.riemannZeta_three_complex_eq_markovApery`: Apéry's formula
  `\eqref{MarkovApery}` for $\zeta(3)$ (`qKLgf.tex` lines 56–58).
- `Papers.arxiv_2511_18034.koecherLeshchinerLHS`,
  `Papers.arxiv_2511_18034.koecherLeshchinerRHS`: classical Koecher--Leshchiner summands.
- `Papers.arxiv_2511_18034.summable_koecherLeshchinerLHS`,
  `Papers.arxiv_2511_18034.summable_koecherLeshchinerRHS`,
  `Papers.arxiv_2511_18034.tsum_koecherLeshchiner`: summability and classical identity
  `\eqref{KL}` (`qKLgf.tex` lines 67–73) for all non-integer $x \in \mathbb{C}$.
- `Papers.arxiv_2511_18034.hasSum_riemannZeta_odd_pow`,
  `Papers.arxiv_2511_18034.tsum_riemannZeta_odd_pow_eq_kl`: identification with
  $\sum_{r=0}^\infty \zeta(2r + 3) x^{2r}$ for `‖x‖ < 1`.
- `Papers.arxiv_2511_18034.oddZetaKLTerm`,
  `Papers.arxiv_2511_18034.tsum_oddZeta_eq_koecherLeshchiner`,
  `Papers.arxiv_2511_18034.riemannZeta_odd_eq_koecherLeshchiner`: individual odd-zeta formulas
  (`qKLgf.tex` lines 75–78) for all $r \in \mathbb{N}$.
- `Papers.arxiv_2511_18034.markovShifted_one_witness`,
  `Papers.arxiv_2511_18034.koecherLeshchiner_third_witness`,
  `Papers.arxiv_2511_18034.oddZeta_one_witness`: concrete non-vacuity checks.

## Source correspondence

- `qKLgf.tex`:
  - lines 56–58 (`\eqref{MarkovApery}`):
    `Papers.arxiv_2511_18034.riemannZeta_three_eq_markovApery`,
    `Papers.arxiv_2511_18034.riemannZeta_three_complex_eq_markovApery`;
  - lines 60–63 (Markov 1890 shifted identity): `Papers.arxiv_2511_18034.tsum_markovShifted`;
  - lines 67–73 (`\eqref{KL}`): `Papers.arxiv_2511_18034.tsum_koecherLeshchiner`,
    `Papers.arxiv_2511_18034.hasSum_riemannZeta_odd_pow`,
    `Papers.arxiv_2511_18034.tsum_riemannZeta_odd_pow_eq_kl`;
  - lines 74–80 ($\zeta(2r+3)$ odd-zeta family):
    `Papers.arxiv_2511_18034.tsum_oddZeta_eq_koecherLeshchiner`,
    `Papers.arxiv_2511_18034.riemannZeta_odd_eq_koecherLeshchiner`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_18034

open Filter Finset QAnalogue
open scoped Topology

section MarkovShifted

/-- Summand of Markov's (1890) shifted accelerated series (`qKLgf.tex` lines 60–63), returning `0`
at `k = 0`. -/
noncomputable def markovShiftedRHS (a k : ℕ) : ℝ :=
  if k = 0 then 0
  else (-1 : ℝ) ^ (k - 1) * (5 / 2 * (k : ℝ) ^ 2 + 3 * (a : ℝ) * (k : ℝ) + (a : ℝ) ^ 2) /
    ((k : ℝ) ^ 5 * ((2 * k).choose k : ℝ) * (((a + k).choose a : ℝ) ^ 4))

/-- Unfolding lemma for `Papers.arxiv_2511_18034.markovShiftedRHS`. -/
theorem markovShiftedRHS_def (a k : ℕ) :
    markovShiftedRHS a k =
      if k = 0 then 0
      else (-1 : ℝ) ^ (k - 1) * (5 / 2 * (k : ℝ) ^ 2 + 3 * (a : ℝ) * (k : ℝ) + (a : ℝ) ^ 2) /
        ((k : ℝ) ^ 5 * ((2 * k).choose k : ℝ) * (((a + k).choose a : ℝ) ^ 4)) := rfl

@[simp, grind =]
theorem markovShiftedRHS_zero (a : ℕ) : markovShiftedRHS a 0 = 0 := ite_eq_left rfl

@[simp, grind =]
theorem markovShiftedRHS_succ (a k : ℕ) :
    markovShiftedRHS a (k + 1) =
      (-1 : ℝ) ^ k * (5 / 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + 3 * (a : ℝ) * ((k + 1 : ℕ) : ℝ) +
          (a : ℝ) ^ 2) /
        (((k + 1 : ℕ) : ℝ) ^ 5 * ((2 * (k + 1)).choose (k + 1) : ℝ) *
          (((a + (k + 1)).choose a : ℝ) ^ 4)) := by
  simp [markovShiftedRHS_def]

private lemma choose_succ_mul_eq (n k : ℕ) (hk : k ≤ n) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hk)
  have h2 := Nat.choose_mul_factorial_mul_factorial hk
  rw [Nat.succ_sub_succ, Nat.factorial_succ k, Nat.factorial_succ n, ← h2] at h1
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < k.factorial * (n - k).factorial)
  calc (n + 1).choose (k + 1) * (k + 1) * (k.factorial * (n - k).factorial)
      = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by ring
    _ = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := h1
    _ = (n + 1) * n.choose k * (k.factorial * (n - k).factorial) := by ring

private lemma choose_two_mul_succ_mul (m : ℕ) :
    (2 * (m + 1)).choose (m + 1) * (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    simpa [show 2 * m + 1 - m = m + 1 by omega] using
      Nat.choose_symm (by omega : m ≤ 2 * m + 1)
  calc (2 * (m + 1)).choose (m + 1) * (m + 1)
      = ((2 * m + 1).choose m + (2 * m + 1).choose (m + 1)) * (m + 1) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
    _ = 2 * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [hsymm]; ring
    _ = 2 * (2 * m + 1) * (2 * m).choose m := by
          rw [choose_succ_mul_eq (2 * m) m (by omega)]; ring

private lemma choose_add_succ_mul (a m : ℕ) :
    (a + (m + 1)).choose a * (m + 1) = (a + m + 1) * (a + m).choose a := by
  have hsymm1 : (a + (m + 1)).choose a = (a + m + 1).choose (m + 1) := by
    simpa [show a + m + 1 - a = m + 1 by omega, show a + (m + 1) = a + m + 1 by omega] using
      (Nat.choose_symm (by omega : a ≤ a + m + 1)).symm
  have hsymm2 : (a + m).choose m = (a + m).choose a := by
    simpa [show a + m - a = m by omega] using Nat.choose_symm (by omega : a ≤ a + m)
  rw [hsymm1, choose_succ_mul_eq (a + m) m (by omega), hsymm2]

private lemma choose_succ_add_succ_mul (a m : ℕ) :
    (a + 1 + (m + 1)).choose (a + 1) * (a + 1) = (a + m + 2) * (a + (m + 1)).choose a := by
  simpa [show a + 1 + (m + 1) = (a + (m + 1)) + 1 by omega,
    show a + (m + 1) + 1 = a + m + 2 by omega] using
    choose_succ_mul_eq (a + (m + 1)) a (by omega)

private lemma norm_markovShiftedRHS_succ (a k : ℕ) :
    ‖markovShiftedRHS a (k + 1)‖ =
      (5 / 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + 3 * (a : ℝ) * ((k + 1 : ℕ) : ℝ) + (a : ℝ) ^ 2) /
        (((k + 1 : ℕ) : ℝ) ^ 5 * ((2 * (k + 1)).choose (k + 1) : ℝ) *
          (((a + (k + 1)).choose a : ℝ) ^ 4)) := by
  rw [markovShiftedRHS_succ, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  have hc1 : 0 < (2 * (k + 1)).choose (k + 1) := Nat.choose_pos (by omega)
  have hc2 : 0 < (a + (k + 1)).choose a := Nat.choose_pos (by omega)
  rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]

/-- Summability of Markov's (1890) shifted series `Papers.arxiv_2511_18034.markovShiftedRHS a`
for every `a : ℕ`. -/
theorem summable_markovShiftedRHS (a : ℕ) : Summable (markovShiftedRHS a) := by
  let C : ℝ := 5 / 2 + 3 * (a : ℝ) + (a : ℝ) ^ 2
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C)
    fun k ↦ ?_
  cases k with
  | zero => simp only [markovShiftedRHS_zero, norm_zero, pow_zero, mul_one]; exact hC_nn
  | succ k =>
    rw [norm_markovShiftedRHS_succ]
    have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hnum_ub : 5 / 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + 3 * (a : ℝ) * ((k + 1 : ℕ) : ℝ) + (a : ℝ) ^ 2 ≤
        C * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      dsimp only [C]
      have hk1_sq : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hk1_ge1
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := le_self_pow₀ hk1_ge1 (by decide)
      nlinarith [Nat.cast_nonneg (α := ℝ) a, sq_nonneg (a : ℝ)]
    have hpow2 : (2 : ℝ) ^ (k + 1) ≤ ((2 * (k + 1)).choose (k + 1) : ℝ) := by
      exact_mod_cast two_pow_le_two_mul_choose (k + 1)
    have hca : (1 : ℝ) ≤ ((a + (k + 1)).choose a : ℝ) ^ 4 :=
      one_le_pow₀ (by exact_mod_cast Nat.choose_pos (by omega : a ≤ a + (k + 1)))
    have hden_lb : ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (k + 1) ≤
        ((k + 1 : ℕ) : ℝ) ^ 5 * ((2 * (k + 1)).choose (k + 1) : ℝ) *
          (((a + (k + 1)).choose a : ℝ) ^ 4) :=
      (mul_le_mul (pow_le_pow_right₀ hk1_ge1 (by decide)) hpow2 (by positivity)
        (by positivity)).trans (le_mul_of_one_le_right (by positivity) hca)
    calc _ ≤ (C * ((k + 1 : ℕ) : ℝ) ^ 2) / (((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (k + 1)) :=
          div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb
      _ = C * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [one_div, inv_pow, div_eq_mul_inv]
          field_simp [(by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]

private noncomputable def markovWZ (a N : ℕ) : ℝ :=
  (-1 : ℝ) ^ N * (2 * (a : ℝ) + (N : ℝ) + 2) /
    (2 * ((a + N + 1 : ℕ) : ℝ) ^ 4 * ((2 * N).choose N : ℝ) *
      (((a + N).choose a : ℝ) ^ 4))

private lemma markovWZ_step (a k : ℕ) (hk : 1 ≤ k) :
    markovShiftedRHS a k - markovShiftedRHS (a + 1) k =
      markovWZ a (k - 1) - markovWZ a k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have ham1_pos : (0 : ℝ) < ((a + (m + 1) : ℕ) : ℝ) := by positivity
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have hc2m1 : ((2 * (m + 1)).choose (m + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hcam1 : ((a + (m + 1)).choose a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hch_2m : ((2 * (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    exact_mod_cast choose_two_mul_succ_mul m
  have hch_am : ((a + (m + 1)).choose a : ℝ) * ((m + 1 : ℕ) : ℝ) =
      ((a + (m + 1) : ℕ) : ℝ) * ((a + m).choose a : ℝ) := by
    rw [show a + (m + 1) = a + m + 1 by omega]
    exact_mod_cast choose_add_succ_mul a m
  have hch_a1m1 : ((a + 1 + (m + 1)).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) =
      ((a + m + 2 : ℕ) : ℝ) * ((a + (m + 1)).choose a : ℝ) := by
    exact_mod_cast choose_succ_add_succ_mul a m
  rw [markovShiftedRHS_succ, markovShiftedRHS_succ, markovWZ, markovWZ]
  set C2 : ℝ := ((2 * (m + 1)).choose (m + 1) : ℝ)
  set CA : ℝ := ((a + (m + 1)).choose a : ℝ)
  have h1 : ((2 * m).choose m : ℝ) = C2 * ((m + 1 : ℕ) : ℝ) / (2 * (2 * (m : ℝ) + 1)) := by
    rw [eq_div_iff (by positivity : 2 * (2 * (m : ℝ) + 1) ≠ 0)]; linarith [hch_2m]
  have h2 : ((a + m).choose a : ℝ) = CA * ((m + 1 : ℕ) : ℝ) / ((a + (m + 1) : ℕ) : ℝ) := by
    rw [eq_div_iff ham1_pos.ne']; linarith [hch_am]
  have h3 : ((a + 1 + (m + 1)).choose (a + 1) : ℝ) =
      ((a + m + 2 : ℕ) : ℝ) * CA / ((a + 1 : ℕ) : ℝ) :=
    (eq_div_iff ha1_pos.ne').mpr hch_a1m1
  rw [h1, h2, h3]
  set S : ℝ := (-1 : ℝ) ^ m
  rw [show (-1 : ℝ) ^ (m + 1) = -S by rw [pow_succ]; ring]
  rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
    show ((a + (m + 1) : ℕ) : ℝ) = (a : ℝ) + (m : ℝ) + 1 by push_cast; ring,
    show ((a + m + 1 : ℕ) : ℝ) = (a : ℝ) + (m : ℝ) + 1 by push_cast; ring,
    show ((a + m + 2 : ℕ) : ℝ) = (a : ℝ) + (m : ℝ) + 2 by push_cast; ring,
    show ((a + (m + 1) + 1 : ℕ) : ℝ) = (a : ℝ) + (m : ℝ) + 2 by push_cast; ring,
    show ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 by push_cast; ring]
  field_simp [(by positivity : (m : ℝ) + 1 ≠ 0),
    (by positivity : (a : ℝ) + (m : ℝ) + 1 ≠ 0),
    (by positivity : (a : ℝ) + (m : ℝ) + 2 ≠ 0),
    (by positivity : (a : ℝ) + 1 ≠ 0),
    (by positivity : 2 * (2 * (m : ℝ) + 1) ≠ 0), hc2m1, hcam1]
  ring

private lemma tendsto_markovWZ_zero (a : ℕ) :
    Tendsto (fun N : ℕ ↦ markovWZ a N) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hgeom : Tendsto (fun N : ℕ ↦ ((a : ℝ) + 1) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
        |>.const_mul ((a : ℝ) + 1))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hgeom
  rw [markovWZ, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hnum_nn : 0 ≤ 2 * (a : ℝ) + (N : ℝ) + 2 := by positivity
  have hca : (1 : ℝ) ≤ ((a + N).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : a ≤ a + N)
  have hpow2 : (2 : ℝ) ^ N ≤ ((2 * N).choose N : ℝ) := by
    exact_mod_cast two_pow_le_two_mul_choose N
  have hc2N_pos : 0 < (2 * N).choose N := Nat.choose_pos (by omega)
  have hcaN_pos : 0 < (a + N).choose a := Nat.choose_pos (by omega)
  have hden_pos : 0 < 2 * ((a + N + 1 : ℕ) : ℝ) ^ 4 * ((2 * N).choose N : ℝ) *
      (((a + N).choose a : ℝ) ^ 4) := by positivity
  rw [abs_of_nonneg hnum_nn, abs_of_pos hden_pos]
  have hnum_le : 2 * (a : ℝ) + (N : ℝ) + 2 ≤ 2 * ((a : ℝ) + 1) * ((a + N + 1 : ℕ) : ℝ) := by
    rw [show ((a + N + 1 : ℕ) : ℝ) = (a : ℝ) + (N : ℝ) + 1 by push_cast; ring]
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) N]
  have hden_lb : 2 * ((a + N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N ≤
      2 * ((a + N + 1 : ℕ) : ℝ) ^ 4 * ((2 * N).choose N : ℝ) * (((a + N).choose a : ℝ) ^ 4) := by
    have hge1 : (1 : ℝ) ≤ ((a + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (a + N)
    have hpow1 : ((a + N + 1 : ℕ) : ℝ) ≤ ((a + N + 1 : ℕ) : ℝ) ^ 4 :=
      le_self_pow₀ hge1 (by decide)
    have hca4 : (1 : ℝ) ≤ ((a + N).choose a : ℝ) ^ 4 := one_le_pow₀ hca
    nlinarith [mul_le_mul hpow1 hpow2 (by positivity) (by positivity),
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
  calc _ ≤ (2 * ((a : ℝ) + 1) * ((a + N + 1 : ℕ) : ℝ)) /
          (2 * ((a + N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb
    _ = ((a : ℝ) + 1) * (1 / 2 : ℝ) ^ N := by
        rw [one_div, inv_pow, div_eq_mul_inv]
        field_simp [(by positivity : ((a + N + 1 : ℕ) : ℝ) ≠ 0)]

/-- Markov's (1890) shifted accelerated identity (`qKLgf.tex` lines 60–63) for every `a : ℕ`:
$\sum_{k=0}^\infty \frac{1}{(k + a + 1)^3} =
\sum_{k=1}^\infty \frac{(-1)^{k-1}(\frac{5}{2} k^2 + 3ak + a^2)}
{k^5 \binom{2k}{k}\binom{a+k}{a}^4}$. -/
theorem tsum_markovShifted (a : ℕ) :
    (∑' k : ℕ, 1 / ((k : ℝ) + (a : ℝ) + 1) ^ 3) = ∑' k : ℕ, markovShiftedRHS a k := by
  let S : ℕ → ℝ := fun m ↦ ∑' k : ℕ, markovShiftedRHS m k
  have hS_step : ∀ m : ℕ, S m - S (m + 1) = 1 / ((m : ℝ) + 1) ^ 3 := fun m ↦ by
    have hsm := summable_markovShiftedRHS m
    have hsm1 := summable_markovShiftedRHS (m + 1)
    have hdiff := (hsm.sub hsm1).hasSum.tendsto_sum_nat
    have hsum_eq : (fun N : ℕ ↦ ∑ k ∈ range (N + 1),
          (markovShiftedRHS m k - markovShiftedRHS (m + 1) k)) =
        fun N : ℕ ↦ markovWZ m 0 - markovWZ m N := by
      ext N
      rw [sum_range_succ']
      simp only [markovShiftedRHS_zero, sub_self, add_zero]
      have htel : ∑ k ∈ range N, (markovWZ m k - markovWZ m (k + 1)) =
          markovWZ m 0 - markovWZ m N := by
        induction N with
        | zero => simp
        | succ n ih => rw [sum_range_succ, ih]; ring
      rw [← htel]
      exact sum_congr rfl fun k _ ↦ markovWZ_step m (k + 1) (Nat.succ_pos k)
    have hlim1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N + 1),
          (markovShiftedRHS m k - markovShiftedRHS (m + 1) k))
        atTop (𝓝 (S m - S (m + 1))) := by
      have hcomp := hdiff.comp (tendsto_add_atTop_nat 1)
      rw [hsm.tsum_sub hsm1] at hcomp
      exact hcomp
    have hlim2 : Tendsto (fun N : ℕ ↦ markovWZ m 0 - markovWZ m N) atTop (𝓝 (markovWZ m 0 - 0)) :=
      tendsto_const_nhds.sub (tendsto_markovWZ_zero m)
    rw [hsum_eq] at hlim1
    have hval := tendsto_nhds_unique hlim1 hlim2
    rw [sub_zero, markovWZ] at hval
    have hmz : ((m + 0 + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h2m : 2 * (m : ℝ) + ((0 : ℕ) : ℝ) + 2 = 2 * ((m : ℝ) + 1) := by simp; ring
    rw [hval, pow_zero, one_mul, Nat.mul_zero, Nat.choose_zero_right,
      show m + 0 = m by omega, Nat.choose_self, Nat.cast_one, one_pow, mul_one, mul_one,
      hmz, h2m]
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  have hS_tend : Tendsto S atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmaj_tend : Tendsto (fun m : ℕ ↦ 13 / (m : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (13 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_tend
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hterm : ∀ k : ℕ, ‖markovShiftedRHS m k‖ ≤ (13 / (2 * (m : ℝ))) * (1 / 2 : ℝ) ^ k :=
        fun k ↦ by
      cases k with
      | zero =>
        simp only [markovShiftedRHS_zero, norm_zero, pow_zero, mul_one]
        positivity
      | succ k =>
        rw [norm_markovShiftedRHS_succ]
        have hcm_ge : (m : ℝ) ≤ ((m + (k + 1)).choose m : ℝ) := by
          have hstep := Nat.choose_le_choose m (by omega : m + 1 ≤ m + (k + 1))
          rw [Nat.choose_succ_self_right] at hstep
          exact_mod_cast (by omega : m ≤ (m + (k + 1)).choose m)
        have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hnum_le : 5 / 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + 3 * (m : ℝ) * ((k + 1 : ℕ) : ℝ) +
            (m : ℝ) ^ 2 ≤ (13 / 2) * ((k + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
          have hk1_sq : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hk1_ge1
          have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm_ge1
          have ht1 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 2 :=
            le_mul_of_one_le_right (by positivity) hm_sq
          have ht2 : (m : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 2 :=
            le_mul_of_one_le_left (by positivity) hk1_sq
          have ht3 : (m : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
            have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 :=
              le_self_pow₀ hk1_ge1 (by decide)
            have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 := le_self_pow₀ hm_ge1 (by decide)
            exact (mul_le_mul hm_le hk_le (by positivity) (by positivity)).trans_eq (mul_comm _ _)
          linarith
        have hpow2 : (2 : ℝ) ^ (k + 1) ≤ ((2 * (k + 1)).choose (k + 1) : ℝ) := by
          exact_mod_cast two_pow_le_two_mul_choose (k + 1)
        have hcm4 : (m : ℝ) ^ 3 ≤ ((m + (k + 1)).choose m : ℝ) ^ 4 :=
          (pow_le_pow_right₀ hm_ge1 (by decide)).trans (pow_le_pow_left₀ (by positivity) hcm_ge 4)
        have hden_lb : ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ 3 ≤
            ((k + 1 : ℕ) : ℝ) ^ 5 * ((2 * (k + 1)).choose (k + 1) : ℝ) *
              (((m + (k + 1)).choose m : ℝ) ^ 4) := by
          have h1 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 5 :=
            pow_le_pow_right₀ hk1_ge1 (by decide)
          exact mul_le_mul (mul_le_mul h1 hpow2 (by positivity) (by positivity)) hcm4
            (by positivity) (by positivity)
        calc _ ≤ ((13 / 2) * ((k + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 2) /
                (((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ 3) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb
          _ = (13 / (2 * (m : ℝ))) * (1 / 2 : ℝ) ^ (k + 1) := by
              rw [one_div, inv_pow, div_eq_mul_inv]
              field_simp [(by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0), hm_pos.ne']
    have hgeom : Summable fun k : ℕ ↦ (13 / (2 * (m : ℝ))) * (1 / 2 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hnorm_sum : Summable fun k : ℕ ↦ ‖markovShiftedRHS m k‖ :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    calc ‖S m‖ ≤ ∑' k : ℕ, ‖markovShiftedRHS m k‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (13 / (2 * (m : ℝ))) * (1 / 2 : ℝ) ^ k := hnorm_sum.tsum_le_tsum hterm hgeom
      _ = 13 / (m : ℝ) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num; ring
  have hhas : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + (a : ℝ) + 1) ^ 3) (S a) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
    have hpart : ∀ N : ℕ, (∑ k ∈ range N, 1 / ((k : ℝ) + (a : ℝ) + 1) ^ 3) =
        S a - S (N + a) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih]
        have hstep := hS_step (N + a)
        rw [show ((N + a : ℕ) : ℝ) + 1 = (N : ℝ) + (a : ℝ) + 1 by push_cast; ring] at hstep
        rw [show N + 1 + a = N + a + 1 by omega]
        linarith
    simp_rw [hpart]
    have hcomp : Tendsto (fun N : ℕ ↦ S (N + a)) atTop (𝓝 0) :=
      hS_tend.comp (tendsto_add_atTop_nat a)
    simpa only [sub_zero] using tendsto_const_nhds.sub hcomp
  exact hhas.tsum_eq

/-- Markov--Apéry accelerated series `\eqref{MarkovApery}` (`qKLgf.tex` lines 56–58) over `ℝ`:
$\mathrm{Re}\,\zeta(3) = \frac{5}{2} \sum_{k=1}^\infty \frac{(-1)^{k-1}}{k^3 \binom{2k}{k}}$. -/
theorem riemannZeta_three_eq_markovApery :
    (riemannZeta 3).re =
      (5 / 2 : ℝ) * ∑' k : ℕ,
        if k = 0 then (0 : ℝ) else (-1 : ℝ) ^ (k - 1) / ((k : ℝ) ^ 3 * ((2 * k).choose k : ℝ)) := by
  have hzeta := Harmonic.tsum_one_div_nat_add_one_pow (by decide : 2 ≤ 3)
  rw [show (((3 : ℕ) : ℂ)) = 3 by norm_num] at hzeta
  rw [← hzeta]
  have h0 := tsum_markovShifted 0
  simp only [Nat.cast_zero, add_zero] at h0
  rw [h0, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, markovShiftedRHS_succ,
      Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, Nat.zero_add,
      Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hc_ne : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    field_simp [hk1_ne, hc_ne]

/-- Complex Markov--Apéry accelerated series `\eqref{MarkovApery}` (`qKLgf.tex` lines 56–58):
$\zeta(3) = \frac{5}{2} \sum_{k=1}^\infty \frac{(-1)^{k-1}}{k^3 \binom{2k}{k}}$. -/
theorem riemannZeta_three_complex_eq_markovApery :
    riemannZeta 3 =
      (5 / 2 : ℂ) * ∑' k : ℕ,
        if k = 0 then (0 : ℂ) else (-1 : ℂ) ^ (k - 1) / ((k : ℂ) ^ 3 * ((2 * k).choose k : ℂ)) := by
  have hcoe := Harmonic.coe_re_riemannZeta_nat (by decide : 2 ≤ 3)
  rw [show (((3 : ℕ) : ℂ)) = 3 by norm_num] at hcoe
  rw [← hcoe, riemannZeta_three_eq_markovApery, Complex.ofReal_mul, Complex.ofReal_tsum,
    show (((5 / 2 : ℝ) : ℂ)) = (5 / 2 : ℂ) by push_cast; rfl]
  congr 1
  refine tsum_congr fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k => simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; rfl

end MarkovShifted

section ClassicalKoecherLeshchiner

/-- Summand of the left-hand side of the classical Koecher--Leshchiner identity `\eqref{KL}`
(`qKLgf.tex` line 69), returning `0` at `k = 0`. -/
noncomputable def koecherLeshchinerLHS (x : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else 1 / ((k : ℂ) * ((k : ℂ) ^ 2 - x ^ 2))

/-- Unfolding lemma for `Papers.arxiv_2511_18034.koecherLeshchinerLHS`. -/
theorem koecherLeshchinerLHS_def (x : ℂ) (k : ℕ) :
    koecherLeshchinerLHS x k =
      if k = 0 then 0 else 1 / ((k : ℂ) * ((k : ℂ) ^ 2 - x ^ 2)) := rfl

@[simp, grind =]
theorem koecherLeshchinerLHS_zero (x : ℂ) : koecherLeshchinerLHS x 0 = 0 := ite_eq_left rfl

@[simp, grind =]
theorem koecherLeshchinerLHS_succ (x : ℂ) (k : ℕ) :
    koecherLeshchinerLHS x (k + 1) =
      1 / (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) :=
  ite_eq_right (Nat.succ_ne_zero k)

/-- Summand of the right-hand side of the classical Koecher--Leshchiner identity `\eqref{KL}`
(`qKLgf.tex` lines 70–72), returning `0` at `k = 0`. -/
noncomputable def koecherLeshchinerRHS (x : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0
  else
    (1 / 2 : ℂ) * ((-1 : ℂ) ^ (k - 1) / ((k : ℂ) ^ 3 * ((2 * k).choose k : ℂ))) *
      ((5 * (k : ℂ) ^ 2 - x ^ 2) / ((k : ℂ) ^ 2 - x ^ 2)) *
      ∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 / (m : ℂ) ^ 2)

/-- Unfolding lemma for `Papers.arxiv_2511_18034.koecherLeshchinerRHS`. -/
theorem koecherLeshchinerRHS_def (x : ℂ) (k : ℕ) :
    koecherLeshchinerRHS x k =
      if k = 0 then 0
      else
        (1 / 2 : ℂ) * ((-1 : ℂ) ^ (k - 1) / ((k : ℂ) ^ 3 * ((2 * k).choose k : ℂ))) *
          ((5 * (k : ℂ) ^ 2 - x ^ 2) / ((k : ℂ) ^ 2 - x ^ 2)) *
          ∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 / (m : ℂ) ^ 2) := rfl

@[simp, grind =]
theorem koecherLeshchinerRHS_zero (x : ℂ) : koecherLeshchinerRHS x 0 = 0 := ite_eq_left rfl

@[simp, grind =]
theorem koecherLeshchinerRHS_succ (x : ℂ) (k : ℕ) :
    koecherLeshchinerRHS x (k + 1) =
      (1 / 2 : ℂ) *
        ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 3 * ((2 * (k + 1)).choose (k + 1) : ℂ))) *
        ((5 * ((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) *
        ∏ m ∈ Icc 1 k, (1 - x ^ 2 / (m : ℂ) ^ 2) := by
  simp [koecherLeshchinerRHS_def]

private lemma tendsto_ofReal_nhdsLT_one' :
    Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
  (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds

private lemma norm_qInt_ofReal {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    ‖qInt (q : ℂ) m‖ = qInt q m := by
  have hcast : qInt (q : ℂ) m = ((qInt q m : ℝ) : ℂ) := (map_qInt Complex.ofRealHom q m).symm
  rw [hcast, Complex.norm_of_nonneg (qInt_nonneg hq m)]

private lemma norm_qBinom_ofReal {q : ℝ} (hq : 0 ≤ q) (n k : ℕ) :
    ‖qBinom (q : ℂ) n k‖ = qBinom q n k := by
  have hcast : qBinom (q : ℂ) n k = ((qBinom q n k : ℝ) : ℂ) :=
    (map_qBinom Complex.ofRealHom q n k).symm
  rw [hcast, Complex.norm_of_nonneg (qBinom_nonneg hq n k)]

private lemma norm_qHarmonicTwo_ofReal {q : ℝ} (hq : 0 ≤ q) (k s : ℕ) :
    ‖qHarmonicTwo (q : ℂ) k s‖ = qHarmonicTwo q k s := by
  have hcast : qHarmonicTwo (q : ℂ) k s = ((qHarmonicTwo q k s : ℝ) : ℂ) :=
    (map_qHarmonicTwo Complex.ofRealHom q k s).symm
  rw [hcast, Complex.norm_of_nonneg (qHarmonicTwo_nonneg hq k s)]

private lemma norm_one_add_three_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    ‖1 + 3 * (q : ℂ) ^ k + (q : ℂ) ^ (2 * k)‖ ≤ 5 := by
  have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1
  have hq2k : q ^ (2 * k) ≤ 1 := pow_le_one₀ hq0 hq1
  calc ‖1 + 3 * (q : ℂ) ^ k + (q : ℂ) ^ (2 * k)‖
      ≤ ‖1 + 3 * (q : ℂ) ^ k‖ + ‖(q : ℂ) ^ (2 * k)‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖3 * (q : ℂ) ^ k‖) + ‖(q : ℂ) ^ (2 * k)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = 1 + 3 * q ^ k + q ^ (2 * k) := by
        rw [norm_one, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg hq0,
          show ‖(3 : ℂ)‖ = 3 by norm_num]
    _ ≤ 5 := by linarith

private lemma norm_one_add_pow_sq_le_four {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    ‖(1 + (q : ℂ) ^ k) ^ 2‖ ≤ 4 := by
  have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1
  have h1 : ‖1 + (q : ℂ) ^ k‖ ≤ 2 := by
    calc ‖1 + (q : ℂ) ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖(q : ℂ) ^ k‖ := norm_add_le _ _
      _ = 1 + q ^ k := by rw [norm_one, norm_pow, Complex.norm_of_nonneg hq0]
      _ ≤ 2 := by linarith
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)

private lemma norm_qMarkovApery_prefix_le_half_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (e k : ℕ) :
    ‖((-1 : ℂ) ^ e * (q : ℂ) ^ (k + 2).choose 2) /
      (qInt (q : ℂ) (k + 1) ^ 3 * qBinom (q : ℂ) (2 * (k + 1)) (k + 1))‖ ≤
      (1 / 2 : ℝ) ^ (k + 1) := by
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Complex.norm_of_nonneg hq0, norm_mul, norm_pow, norm_qInt_ofReal hq0, norm_qBinom_ofReal hq0]
  have hqint3 : (1 : ℝ) ≤ qInt q (k + 1) ^ 3 := one_le_pow₀ (one_le_qInt_succ hq0 k)
  have hqbin_pos : 0 < qBinom q (2 * (k + 1)) (k + 1) := qBinom_pos_of_le hq0 (by omega)
  have h2pow : (2 : ℝ) ^ (k + 1) ≤ ((2 * (k + 1)).choose (k + 1) : ℝ) := by
    exact_mod_cast two_pow_le_two_mul_choose (k + 1)
  calc q ^ (k + 2).choose 2 / (qInt q (k + 1) ^ 3 * qBinom q (2 * (k + 1)) (k + 1))
      ≤ q ^ (k + 2).choose 2 / (1 * qBinom q (2 * (k + 1)) (k + 1)) :=
        div_le_div_of_nonneg_left (pow_nonneg hq0 _) (by positivity)
          (mul_le_mul_of_nonneg_right hqint3 hqbin_pos.le)
    _ = q ^ (k + 2).choose 2 / qBinom q (2 * (k + 1)) (k + 1) := by rw [one_mul]
    _ ≤ 1 / ((2 * (k + 1)).choose (k + 1) : ℝ) := pow_choose_div_qBinom_le hq0 hq1 (k + 1)
    _ ≤ 1 / (2 : ℝ) ^ (k + 1) := one_div_le_one_div_of_le (by positivity) h2pow
    _ = (1 / 2 : ℝ) ^ (k + 1) := (one_div_pow (2 : ℝ) (k + 1)).symm

private lemma tendsto_one_add_three_pow_nhdsLT_one (k : ℕ) :
    Tendsto (fun q : ℝ ↦ 1 + 3 * (q : ℂ) ^ (k + 1) + (q : ℂ) ^ (2 * (k + 1)))
      (𝓝[<] 1) (𝓝 (5 : ℂ)) := by
  have hadd := ((tendsto_const_nhds (x := (1 : ℂ))).add
    ((tendsto_const_nhds (x := (3 : ℂ))).mul (tendsto_ofReal_nhdsLT_one'.pow (k + 1)))).add
    (tendsto_ofReal_nhdsLT_one'.pow (2 * (k + 1)))
  rwa [show (1 : ℂ) + (3 : ℂ) * (1 : ℂ) ^ (k + 1) + (1 : ℂ) ^ (2 * (k + 1)) = 5 by norm_num]
    at hadd

private lemma tendsto_qMarkovApery_prefix_nhdsLT_one (e k : ℕ) :
    Tendsto
      (fun q : ℝ ↦ ((-1 : ℂ) ^ e * (q : ℂ) ^ (k + 2).choose 2) /
        (qInt (q : ℂ) (k + 1) ^ 3 * qBinom (q : ℂ) (2 * (k + 1)) (k + 1)))
      (𝓝[<] 1)
      (𝓝 ((-1 : ℂ) ^ e / (((k + 1 : ℕ) : ℂ) ^ 3 * ((2 * (k + 1)).choose (k + 1) : ℂ)))) := by
  have hnum : Tendsto (fun q : ℝ ↦ (-1 : ℂ) ^ e * (q : ℂ) ^ (k + 2).choose 2)
      (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ e)) := by
    simpa only [one_pow, mul_one] using
      tendsto_const_nhds.mul (tendsto_ofReal_nhdsLT_one'.pow ((k + 2).choose 2))
  have hden := ((QCalculus.tendsto_qInt_nhdsLT_one (k + 1)).pow 3).mul
    (QCalculus.tendsto_qBinom_nhdsLT_one (2 * (k + 1)) (k + 1))
  exact hnum.div hden (mul_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))

private lemma exists_uniform_den_lb_kl (x : ℂ)
    (hx : ∀ m : ℕ, 1 ≤ m → (m : ℂ) ^ 2 - x ^ 2 ≠ 0) :
    ∃ c > (0 : ℝ), ∀ᶠ q : ℝ in 𝓝[<] 1,
      0 < q ∧ q < 1 ∧
      ∀ m : ℕ, 1 ≤ m → c ≤ ‖1 - x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2‖ := by
  let M : ℕ := Nat.ceil (6 * ‖x‖) + 1
  have hM_pos : 1 ≤ M := by omega
  have hfin_ne : ∀ m ∈ Icc 1 M, (1 : ℂ) - x ^ 2 / (m : ℂ) ^ 2 ≠ 0 := fun m hm ↦ by
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm_ne : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    intro h0
    have hmul := congrArg (fun z : ℂ ↦ z * (m : ℂ) ^ 2) h0
    simp only [sub_mul, one_mul, div_mul_cancel₀ _ hm_ne, zero_mul] at hmul
    exact hx m hm1 hmul
  let S : Finset ℝ := (Icc 1 M).image fun m : ℕ ↦ ‖(1 : ℂ) - x ^ 2 / (m : ℂ) ^ 2‖ / 2
  have hS_ne : S.Nonempty := ⟨_, mem_image_of_mem _ (mem_Icc.mpr ⟨le_rfl, hM_pos⟩)⟩
  let c : ℝ := min (1 / 2) (S.min' hS_ne)
  have hc_pos : 0 < c := by
    refine lt_min (by norm_num) ?_
    obtain ⟨m₀, hm₀, heq⟩ := mem_image.mp (S.min'_mem hS_ne)
    rw [← heq]
    exact half_pos (norm_pos_iff.mpr (hfin_ne m₀ hm₀))
  have hfin_ev : ∀ᶠ q : ℝ in 𝓝[<] 1, ∀ m ∈ Icc 1 M,
      ‖(1 : ℂ) - x ^ 2 / (m : ℂ) ^ 2‖ / 2 ≤
        ‖1 - x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2‖ := by
    rw [eventually_all_finset]
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm_ne : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    have htend : Tendsto (fun q : ℝ ↦ 1 - x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2)
        (𝓝[<] 1) (𝓝 (1 - x ^ 2 / (m : ℂ) ^ 2)) := by
      have hnum : Tendsto (fun q : ℝ ↦ x ^ 2 * (q : ℂ) ^ m) (𝓝[<] 1) (𝓝 (x ^ 2)) := by
        simpa only [one_pow, mul_one] using
          tendsto_const_nhds.mul (tendsto_ofReal_nhdsLT_one'.pow m)
      exact tendsto_const_nhds.sub (hnum.div ((QCalculus.tendsto_qInt_nhdsLT_one m).pow 2) hm_ne)
    have hpos : 0 < ‖(1 : ℂ) - x ^ 2 / (m : ℂ) ^ 2‖ := norm_pos_iff.mpr (hfin_ne m hm)
    filter_upwards [htend.norm.eventually (lt_mem_nhds (half_lt_self hpos))] with q hq using hq.le
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hfin_ev] with q hq hfin
  refine ⟨hq.1, hq.2, fun m hm ↦ ?_⟩
  by_cases hmM : m ≤ M
  · exact (min_le_right _ _).trans
      ((S.min'_le _ (mem_image_of_mem _ (mem_Icc.mpr ⟨hm, hmM⟩))).trans
        (hfin m (mem_Icc.mpr ⟨hm, hmM⟩)))
  · have hm_gt : M < m := Nat.lt_of_not_ge hmM
    have h6x : 6 * ‖x‖ ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (6 * ‖x‖) ≤ m))
    have h36 : 36 * ‖x‖ ^ 2 ≤ (m : ℝ) ^ 2 := by
      calc 36 * ‖x‖ ^ 2 = (6 * ‖x‖) ^ 2 := by ring
        _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h6x 2
    have hq_bound : q ^ m / qInt q m ^ 2 ≤ 16 / (m : ℝ) ^ 2 :=
      (pow_div_qInt_pow_le hq.1.le hq.2.le hm (by decide : 1 ≤ 2)).trans_eq (by norm_num)
    have hnorm_sub : ‖x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2‖ ≤ 1 / 2 := by
      rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_of_nonneg hq.1.le,
        norm_qInt_ofReal hq.1.le, mul_div_assoc]
      calc ‖x‖ ^ 2 * (q ^ m / qInt q m ^ 2)
          ≤ ‖x‖ ^ 2 * (16 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hq_bound (sq_nonneg _)
        _ = (16 * ‖x‖ ^ 2) / (m : ℝ) ^ 2 := by ring
        _ ≤ (18 * ‖x‖ ^ 2) / (m : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖x‖]) (by positivity)
        _ ≤ 1 / 2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)).mpr (by linarith)
    have hrev := norm_sub_norm_le (1 : ℂ) (x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2)
    rw [norm_one] at hrev
    exact (min_le_left _ _).trans (by linarith)

private lemma norm_prod_kl_le_exp {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : ℂ) (k : ℕ) :
    ‖∏ m ∈ Icc 1 k, (1 - x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2)‖ ≤
      Real.exp (32 * ‖x‖ ^ 2) := by
  let b : ℕ → ℝ := fun m ↦ (16 * ‖x‖ ^ 2) * ((1 : ℝ) / (m : ℝ) ^ 2)
  have hb_nn : ∀ m : ℕ, 0 ≤ b m := fun m ↦ by positivity
  calc ‖∏ m ∈ Icc 1 k, (1 - x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2)‖
      = ∏ m ∈ Icc 1 k, ‖1 - x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2‖ := norm_prod _ _
    _ ≤ ∏ m ∈ Icc 1 k, (1 + b m) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
        have htri : ‖1 - x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2‖ ≤
            1 + ‖x‖ ^ 2 * (q ^ m / qInt q m ^ 2) := by
          calc ‖1 - x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2‖
              ≤ ‖(1 : ℂ)‖ + ‖x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2‖ := norm_sub_le _ _
            _ = 1 + ‖x‖ ^ 2 * (q ^ m / qInt q m ^ 2) := by
                rw [norm_one, norm_div, norm_mul, norm_pow, norm_pow, norm_pow,
                  Complex.norm_of_nonneg hq0, norm_qInt_ofReal hq0, mul_div_assoc]
        have hqm : q ^ m / qInt q m ^ 2 ≤ 16 / (m : ℝ) ^ 2 :=
          (pow_div_qInt_pow_le hq0 hq1 hm1 (by decide : 1 ≤ 2)).trans_eq (by norm_num)
        refine htri.trans ?_
        dsimp only [b]
        have hmul := mul_le_mul_of_nonneg_left hqm (sq_nonneg ‖x‖)
        linarith [show ‖x‖ ^ 2 * (16 / (m : ℝ) ^ 2) = (16 * ‖x‖ ^ 2) * (1 / (m : ℝ) ^ 2) by ring]
    _ ≤ Real.exp (∑ m ∈ Icc 1 k, b m) := Real.prod_one_add_le_exp_sum (Icc 1 k) hb_nn
    _ = Real.exp ((16 * ‖x‖ ^ 2) * ∑ m ∈ Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 2) := by
        simp only [b, ← mul_sum]
    _ ≤ Real.exp (32 * ‖x‖ ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [sum_one_div_sq_le_two k, sq_nonneg ‖x‖]

private lemma norm_prod_classical_kl_le_exp (x : ℂ) (k : ℕ) :
    ‖∏ m ∈ Icc 1 k, (1 - x ^ 2 / (m : ℂ) ^ 2)‖ ≤ Real.exp (2 * ‖x‖ ^ 2) := by
  let b : ℕ → ℝ := fun m ↦ ‖x‖ ^ 2 * ((1 : ℝ) / (m : ℝ) ^ 2)
  have hb_nn : ∀ m : ℕ, 0 ≤ b m := fun m ↦ by positivity
  calc ‖∏ m ∈ Icc 1 k, (1 - x ^ 2 / (m : ℂ) ^ 2)‖
      = ∏ m ∈ Icc 1 k, ‖1 - x ^ 2 / (m : ℂ) ^ 2‖ := norm_prod _ _
    _ ≤ ∏ m ∈ Icc 1 k, (1 + b m) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ ?_
        have h1 := (norm_sub_le (1 : ℂ) (x ^ 2 / (m : ℂ) ^ 2)).trans_eq (by rw [norm_one])
        rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast] at h1
        exact h1.trans_eq (by dsimp only [b]; ring)
    _ ≤ Real.exp (∑ m ∈ Icc 1 k, b m) := Real.prod_one_add_le_exp_sum (Icc 1 k) hb_nn
    _ = Real.exp (‖x‖ ^ 2 * ∑ m ∈ Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 2) := by
        simp only [b, ← mul_sum]
    _ ≤ Real.exp (2 * ‖x‖ ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [sum_one_div_sq_le_two k, sq_nonneg ‖x‖]

private lemma tendsto_tsum_qKoecherLeshchinerLHS (x : ℂ)
    (hx : ∀ m : ℕ, 1 ≤ m → (m : ℂ) ^ 2 - x ^ 2 ≠ 0) :
    Tendsto (fun q : ℝ ↦ ∑' k : ℕ, qKoecherLeshchinerLHS (q : ℂ) x k)
      (𝓝[<] 1) (𝓝 (2 * ∑' k : ℕ, koecherLeshchinerLHS x k)) := by
  obtain ⟨c, hc_pos, hev⟩ := exists_uniform_den_lb_kl x hx
  have hdom : Summable fun k : ℕ ↦ (432 / c) * (1 / (k : ℝ) ^ 3) :=
    ((Real.summable_one_div_nat_pow (p := 3)).mpr (by decide)).mul_left (432 / c)
  have hterm_tend : ∀ k : ℕ,
      Tendsto (fun q : ℝ ↦ qKoecherLeshchinerLHS (q : ℂ) x k)
        (𝓝[<] 1) (𝓝 (2 * koecherLeshchinerLHS x k)) := fun k ↦ by
    cases k with
    | zero => simp
    | succ k =>
      simp only [qKoecherLeshchinerLHS_succ, koecherLeshchinerLHS_succ]
      have hnum : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ (k + 1) + (q : ℂ) ^ (2 * (k + 1)))
          (𝓝[<] 1) (𝓝 (2 : ℂ)) := by
        simpa only [one_pow, one_add_one_eq_two] using
          (tendsto_ofReal_nhdsLT_one'.pow (k + 1)).add
            (tendsto_ofReal_nhdsLT_one'.pow (2 * (k + 1)))
      have hden : Tendsto
          (fun q : ℝ ↦ qInt (q : ℂ) (k + 1) *
            (qInt (q : ℂ) (k + 1) ^ 2 - x ^ 2 * (q : ℂ) ^ (k + 1)))
          (𝓝[<] 1)
          (𝓝 (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2))) := by
        have hqint := QCalculus.tendsto_qInt_nhdsLT_one (k + 1)
        have hpow : Tendsto (fun q : ℝ ↦ x ^ 2 * (q : ℂ) ^ (k + 1)) (𝓝[<] 1) (𝓝 (x ^ 2)) := by
          simpa only [one_pow, mul_one] using
            tendsto_const_nhds.mul (tendsto_ofReal_nhdsLT_one'.pow (k + 1))
        exact hqint.mul ((hqint.pow 2).sub hpow)
      have hden_ne : ((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) (hx (k + 1) (Nat.succ_pos k))
      rw [mul_one_div]
      exact hnum.div hden hden_ne
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence hdom hterm_tend ?_
  filter_upwards [hev] with q ⟨hq0, hq1, hlb⟩ k
  cases k with
  | zero => simp
  | succ k =>
    rw [qKoecherLeshchinerLHS_succ]
    have hqint_ne : qInt (q : ℂ) (k + 1) ≠ 0 := norm_pos_iff.mp
      (by rw [norm_qInt_ofReal hq0.le]; exact QCalculus.qInt_pos hq0.le (Nat.succ_pos k))
    have hrewrite :
        ((q : ℂ) ^ (k + 1) + (q : ℂ) ^ (2 * (k + 1))) /
          (qInt (q : ℂ) (k + 1) * (qInt (q : ℂ) (k + 1) ^ 2 - x ^ 2 * (q : ℂ) ^ (k + 1))) =
        ((1 + (q : ℂ) ^ (k + 1)) * ((q : ℂ) ^ (k + 1) / qInt (q : ℂ) (k + 1) ^ 3)) /
          (1 - x ^ 2 * (q : ℂ) ^ (k + 1) / qInt (q : ℂ) (k + 1) ^ 2) := by
      have hsub_ne : 1 - x ^ 2 * (q : ℂ) ^ (k + 1) / qInt (q : ℂ) (k + 1) ^ 2 ≠ 0 :=
        norm_pos_iff.mp (hc_pos.trans_le (hlb (k + 1) (Nat.succ_pos k)))
      rw [show (q : ℂ) ^ (2 * (k + 1)) = (q : ℂ) ^ (k + 1) * (q : ℂ) ^ (k + 1) by
        rw [← pow_add, two_mul]]
      field_simp [hqint_ne, hsub_ne]
    rw [hrewrite, norm_div, norm_mul]
    have h1q : ‖1 + (q : ℂ) ^ (k + 1)‖ ≤ 2 := by
      calc ‖1 + (q : ℂ) ^ (k + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖(q : ℂ) ^ (k + 1)‖ := norm_add_le _ _
        _ = 1 + q ^ (k + 1) := by rw [norm_one, norm_pow, Complex.norm_of_nonneg hq0.le]
        _ ≤ 1 + 1 := add_le_add_right (pow_le_one₀ hq0.le hq1.le) 1
        _ = 2 := by norm_num
    have hqk3 : ‖(q : ℂ) ^ (k + 1) / qInt (q : ℂ) (k + 1) ^ 3‖ ≤
        216 / ((k + 1 : ℕ) : ℝ) ^ 3 := by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg hq0.le, norm_qInt_ofReal hq0.le]
      exact (pow_div_qInt_pow_le hq0.le hq1.le (Nat.succ_pos k) (by decide : 1 ≤ 3)).trans_eq
        (by norm_num)
    have hnum_le : ‖1 + (q : ℂ) ^ (k + 1)‖ *
        ‖(q : ℂ) ^ (k + 1) / qInt (q : ℂ) (k + 1) ^ 3‖ ≤
        432 / ((k + 1 : ℕ) : ℝ) ^ 3 :=
      (mul_le_mul h1q hqk3 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    calc _ ≤ (432 / ((k + 1 : ℕ) : ℝ) ^ 3) / c :=
          div_le_div₀ (by positivity) hnum_le hc_pos (hlb (k + 1) (Nat.succ_pos k))
      _ = (432 / c) * (1 / ((k + 1 : ℕ) : ℝ) ^ 3) := by ring

private lemma tendsto_tsum_qKoecherLeshchinerRHS (x : ℂ)
    (hx : ∀ m : ℕ, 1 ≤ m → (m : ℂ) ^ 2 - x ^ 2 ≠ 0) :
    Tendsto (fun q : ℝ ↦ ∑' k : ℕ, qKoecherLeshchinerRHS (q : ℂ) x k)
      (𝓝[<] 1) (𝓝 (2 * ∑' k : ℕ, koecherLeshchinerRHS x k)) := by
  obtain ⟨c, hc_pos, hev⟩ := exists_uniform_den_lb_kl x hx
  let B : ℝ := ((5 + ‖x‖ ^ 2) / c) * Real.exp (32 * ‖x‖ ^ 2)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hdom : Summable fun k : ℕ ↦ B * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
  have hterm_tend : ∀ k : ℕ,
      Tendsto (fun q : ℝ ↦ qKoecherLeshchinerRHS (q : ℂ) x k)
        (𝓝[<] 1) (𝓝 (2 * koecherLeshchinerRHS x k)) := fun k ↦ by
    cases k with
    | zero => simp
    | succ k =>
      simp only [qKoecherLeshchinerRHS_succ, koecherLeshchinerRHS_succ]
      have hqint := QCalculus.tendsto_qInt_nhdsLT_one (k + 1)
      have hpref := tendsto_qMarkovApery_prefix_nhdsLT_one k k
      have hmid_num : Tendsto
          (fun q : ℝ ↦ (1 + 3 * (q : ℂ) ^ (k + 1) + (q : ℂ) ^ (2 * (k + 1))) *
              qInt (q : ℂ) (k + 1) ^ 2 - x ^ 2 * (q : ℂ) ^ (2 * (k + 1)))
          (𝓝[<] 1) (𝓝 (5 * ((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
        have hx2 : Tendsto (fun q : ℝ ↦ x ^ 2 * (q : ℂ) ^ (2 * (k + 1)))
            (𝓝[<] 1) (𝓝 (x ^ 2)) := by
          simpa only [one_pow, mul_one] using
            tendsto_const_nhds.mul (tendsto_ofReal_nhdsLT_one'.pow (2 * (k + 1)))
        exact ((tendsto_one_add_three_pow_nhdsLT_one k).mul (hqint.pow 2)).sub hx2
      have hmid_den : Tendsto
          (fun q : ℝ ↦ qInt (q : ℂ) (k + 1) ^ 2 - x ^ 2 * (q : ℂ) ^ (k + 1))
          (𝓝[<] 1) (𝓝 (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
        have hx1 : Tendsto (fun q : ℝ ↦ x ^ 2 * (q : ℂ) ^ (k + 1)) (𝓝[<] 1) (𝓝 (x ^ 2)) := by
          simpa only [one_pow, mul_one] using
            tendsto_const_nhds.mul (tendsto_ofReal_nhdsLT_one'.pow (k + 1))
        exact (hqint.pow 2).sub hx1
      have hmid := hmid_num.div hmid_den (hx (k + 1) (Nat.succ_pos k))
      have hprod : Tendsto
          (fun q : ℝ ↦ ∏ m ∈ Icc 1 k, (1 - x ^ 2 * (q : ℂ) ^ m / qInt (q : ℂ) m ^ 2))
          (𝓝[<] 1) (𝓝 (∏ m ∈ Icc 1 k, (1 - x ^ 2 / (m : ℂ) ^ 2))) := by
        refine tendsto_finsetProd (Icc 1 k) fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
        have hm_ne : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
        have hx_m : Tendsto (fun q : ℝ ↦ x ^ 2 * (q : ℂ) ^ m) (𝓝[<] 1) (𝓝 (x ^ 2)) := by
          simpa only [one_pow, mul_one] using
            tendsto_const_nhds.mul (tendsto_ofReal_nhdsLT_one'.pow m)
        exact tendsto_const_nhds.sub (hx_m.div ((QCalculus.tendsto_qInt_nhdsLT_one m).pow 2) hm_ne)
      have hall := (hpref.mul hmid).mul hprod
      have htarget :
          ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 3 * ((2 * (k + 1)).choose (k + 1) : ℂ))) *
              ((5 * ((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) *
              (∏ m ∈ Icc 1 k, (1 - x ^ 2 / (m : ℂ) ^ 2)) =
            2 * ((1 / 2 : ℂ) *
              ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 3 * ((2 * (k + 1)).choose (k + 1) : ℂ))) *
              ((5 * ((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) *
              (∏ m ∈ Icc 1 k, (1 - x ^ 2 / (m : ℂ) ^ 2))) := by ring
      rwa [htarget] at hall
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence hdom hterm_tend ?_
  filter_upwards [hev] with q ⟨hq0, hq1, hlb⟩ k
  cases k with
  | zero =>
    simp only [qKoecherLeshchinerRHS_zero, norm_zero, pow_zero, mul_one]
    exact hB_nn
  | succ k =>
    rw [qKoecherLeshchinerRHS_succ, norm_mul, norm_mul]
    have hqint_ge1 : (1 : ℝ) ≤ qInt q (k + 1) := one_le_qInt_succ hq0.le k
    have hqint_ne : qInt (q : ℂ) (k + 1) ≠ 0 := norm_pos_iff.mp
      (by rw [norm_qInt_ofReal hq0.le]; exact QCalculus.qInt_pos hq0.le (Nat.succ_pos k))
    have hpref_bound := norm_qMarkovApery_prefix_le_half_pow hq0.le hq1.le k k
    have hmid_eq :
        (((1 + 3 * (q : ℂ) ^ (k + 1) + (q : ℂ) ^ (2 * (k + 1))) *
            qInt (q : ℂ) (k + 1) ^ 2 - x ^ 2 * (q : ℂ) ^ (2 * (k + 1))) /
          (qInt (q : ℂ) (k + 1) ^ 2 - x ^ 2 * (q : ℂ) ^ (k + 1))) =
        ((1 + 3 * (q : ℂ) ^ (k + 1) + (q : ℂ) ^ (2 * (k + 1))) -
            x ^ 2 * (q : ℂ) ^ (2 * (k + 1)) / qInt (q : ℂ) (k + 1) ^ 2) /
          (1 - x ^ 2 * (q : ℂ) ^ (k + 1) / qInt (q : ℂ) (k + 1) ^ 2) := by
      have hsub_ne : 1 - x ^ 2 * (q : ℂ) ^ (k + 1) / qInt (q : ℂ) (k + 1) ^ 2 ≠ 0 :=
        norm_pos_iff.mp (hc_pos.trans_le (hlb (k + 1) (Nat.succ_pos k)))
      field_simp [hqint_ne, hsub_ne]
    have hmid_bound :
        ‖(((1 + 3 * (q : ℂ) ^ (k + 1) + (q : ℂ) ^ (2 * (k + 1))) *
            qInt (q : ℂ) (k + 1) ^ 2 - x ^ 2 * (q : ℂ) ^ (2 * (k + 1))) /
          (qInt (q : ℂ) (k + 1) ^ 2 - x ^ 2 * (q : ℂ) ^ (k + 1)))‖ ≤
          (5 + ‖x‖ ^ 2) / c := by
      rw [hmid_eq, norm_div]
      have h13 := norm_one_add_three_pow_le hq0.le hq1.le (k + 1)
      have hx_part : ‖x ^ 2 * (q : ℂ) ^ (2 * (k + 1)) / qInt (q : ℂ) (k + 1) ^ 2‖ ≤ ‖x‖ ^ 2 := by
        rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_of_nonneg hq0.le,
          norm_qInt_ofReal hq0.le]
        exact (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) (sq_nonneg _)) zero_lt_one
          (one_le_pow₀ hqint_ge1)).trans_eq (by ring)
      exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add h13 hx_part)) hc_pos
        (hlb (k + 1) (Nat.succ_pos k))
    exact (mul_le_mul (mul_le_mul hpref_bound hmid_bound (norm_nonneg _) (by positivity))
      (norm_prod_kl_le_exp hq0.le hq1.le x k) (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [B]; ring)

private lemma norm_nat_sq_sub_ge {x : ℂ} {m : ℕ} (h2x : 2 * ‖x‖ ≤ ((m + 1 : ℕ) : ℝ)) :
    ((m + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ ‖((m + 1 : ℕ) : ℂ) ^ 2 - x ^ 2‖ ∧
      4 * ‖x‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
  have h4 : 4 * ‖x‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
    calc 4 * ‖x‖ ^ 2 = (2 * ‖x‖) ^ 2 := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2x 2
  have hrev := norm_sub_norm_le (((m + 1 : ℕ) : ℂ) ^ 2) (x ^ 2)
  rw [norm_pow, Complex.norm_natCast, norm_pow] at hrev
  exact ⟨by linarith [sq_nonneg ‖x‖], h4⟩

/-- Summability of `Papers.arxiv_2511_18034.koecherLeshchinerLHS x` for every `x : ℂ`. -/
theorem summable_koecherLeshchinerLHS (x : ℂ) :
    Summable (koecherLeshchinerLHS x) := by
  let K : ℕ := Nat.ceil (2 * ‖x‖) + 1
  have hdom : Summable fun k : ℕ ↦ (2 : ℝ) * (1 / (k : ℝ) ^ 3) :=
    ((Real.summable_one_div_nat_pow (p := 3)).mpr (by decide)).mul_left 2
  rw [← summable_nat_add_iff K] at hdom ⊢
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n + K)
  rw [hm, koecherLeshchinerLHS_succ, norm_div, norm_one, norm_mul, Complex.norm_natCast]
  have h2x : 2 * ‖x‖ ≤ ((m + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * ‖x‖) ≤ m + 1))
  have hsub_lb := (norm_nat_sq_sub_ge h2x).1
  have hden_lb : ((m + 1 : ℕ) : ℝ) ^ 3 / 2 ≤
      ((m + 1 : ℕ) : ℝ) * ‖((m + 1 : ℕ) : ℂ) ^ 2 - x ^ 2‖ :=
    (by ring : ((m + 1 : ℕ) : ℝ) ^ 3 / 2 =
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 / 2)).trans_le
      (mul_le_mul_of_nonneg_left hsub_lb (by positivity))
  exact (one_div_le_one_div_of_le (by positivity) hden_lb).trans_eq (by ring)

/-- Summability of `Papers.arxiv_2511_18034.koecherLeshchinerRHS x` for every `x : ℂ`. -/
theorem summable_koecherLeshchinerRHS (x : ℂ) :
    Summable (koecherLeshchinerRHS x) := by
  let K : ℕ := Nat.ceil (2 * ‖x‖) + 1
  let B : ℝ := 11 * Real.exp (2 * ‖x‖ ^ 2)
  have hdom : Summable fun k : ℕ ↦ B * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
  rw [← summable_nat_add_iff K] at hdom ⊢
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n + K)
  rw [hm, koecherLeshchinerRHS_succ, norm_mul, norm_mul, norm_mul]
  have h2x : 2 * ‖x‖ ≤ ((m + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * ‖x‖) ≤ m + 1))
  obtain ⟨hsub_lb, h4x2⟩ := norm_nat_sq_sub_ge h2x
  have hpref : ‖(-1 : ℂ) ^ m / (((m + 1 : ℕ) : ℂ) ^ 3 * ((2 * (m + 1)).choose (m + 1) : ℂ))‖ ≤
      (1 / 2 : ℝ) ^ (m + 1) := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast]
    have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_pos m)
    have h2pow : (2 : ℝ) ^ (m + 1) ≤ ((2 * (m + 1)).choose (m + 1) : ℝ) := by
      exact_mod_cast two_pow_le_two_mul_choose (m + 1)
    have hden_ge : (2 : ℝ) ^ (m + 1) ≤
        ((m + 1 : ℕ) : ℝ) ^ 3 * ((2 * (m + 1)).choose (m + 1) : ℝ) := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m + 1)]
    exact (one_div_le_one_div_of_le (by positivity) hden_ge).trans_eq
      (one_div_pow (2 : ℝ) (m + 1)).symm
  have hmid : ‖(5 * ((m + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) / (((m + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)‖ ≤ 11 := by
    rw [norm_div]
    have htri := norm_sub_le (5 * ((m + 1 : ℕ) : ℂ) ^ 2) (x ^ 2)
    rw [norm_mul, norm_pow, Complex.norm_natCast, norm_pow, show ‖(5 : ℂ)‖ = 5 by norm_num] at htri
    have hnum_ub : ‖5 * ((m + 1 : ℕ) : ℂ) ^ 2 - x ^ 2‖ ≤ 11 * (((m + 1 : ℕ) : ℝ) ^ 2 / 2) := by
      nlinarith [sq_nonneg ‖x‖]
    exact (div_le_div₀ (by positivity) hnum_ub (by positivity) hsub_lb).trans_eq
      (by field_simp [(by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2).ne'])
  exact (mul_le_mul
    (mul_le_mul (mul_le_mul (by norm_num : ‖(1 / 2 : ℂ)‖ ≤ 1) hpref (norm_nonneg _) zero_le_one)
      hmid (norm_nonneg _) (by positivity))
    (norm_prod_classical_kl_le_exp x m) (norm_nonneg _) (by positivity)).trans_eq
    (by dsimp only [B]; ring)

/-- Classical Koecher--Leshchiner generating function identity `\eqref{KL}` (`qKLgf.tex`
lines 69–73) for every `x : ℂ` avoiding positive integer poles `(m : ℂ) ^ 2 - x ^ 2 = 0`
(`m ≥ 1`):
$\sum_{k=1}^\infty \frac{1}{k(k^2 - x^2)} =
\frac{1}{2} \sum_{k=1}^\infty \frac{(-1)^{k-1}}{k^3 \binom{2k}{k}} \cdot
\frac{5k^2 - x^2}{k^2 - x^2} \prod_{m=1}^{k-1} (1 - \frac{x^2}{m^2})$. -/
theorem tsum_koecherLeshchiner (x : ℂ)
    (hx : ∀ m : ℕ, 1 ≤ m → (m : ℂ) ^ 2 - x ^ 2 ≠ 0) :
    ∑' k : ℕ, koecherLeshchinerLHS x k = ∑' k : ℕ, koecherLeshchinerRHS x k := by
  obtain ⟨c, hc_pos, hev⟩ := exists_uniform_den_lb_kl x hx
  have hL := tendsto_tsum_qKoecherLeshchinerLHS x hx
  have hR := tendsto_tsum_qKoecherLeshchinerRHS x hx
  have heq_ev : (fun q : ℝ ↦ ∑' k : ℕ, qKoecherLeshchinerLHS (q : ℂ) x k) =ᶠ[𝓝[<] 1]
      fun q : ℝ ↦ ∑' k : ℕ, qKoecherLeshchinerRHS (q : ℂ) x k := by
    filter_upwards [hev] with q ⟨hq0, hq1, hlb⟩
    have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
    refine tsum_qKoecherLeshchiner hq_norm fun k hk ↦ ?_
    have hqint_ne : qInt (q : ℂ) k ≠ 0 :=
      norm_pos_iff.mp (by rw [norm_qInt_ofReal hq0.le]; exact QCalculus.qInt_pos hq0.le hk)
    have hsub_ne : 1 - x ^ 2 * (q : ℂ) ^ k / qInt (q : ℂ) k ^ 2 ≠ 0 :=
      norm_pos_iff.mp (hc_pos.trans_le (hlb k hk))
    intro h0
    apply hsub_ne
    have hdiv := congrArg (fun z : ℂ ↦ z / qInt (q : ℂ) k ^ 2) h0
    simp only [sub_div, div_self (pow_ne_zero 2 hqint_ne), zero_div] at hdiv
    exact hdiv
  exact mul_left_cancel₀ two_ne_zero (tendsto_nhds_unique (hL.congr' heq_ev) hR)

/-- Power-series expansion in $x^{2r}$ (`qKLgf.tex` lines 68–69): for `‖x‖ < 1`,
$\sum_{r=0}^\infty \zeta(2r + 3) x^{2r} = \sum_{k=1}^\infty \frac{1}{k(k^2 - x^2)}$. -/
theorem hasSum_riemannZeta_odd_pow {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun r : ℕ ↦ riemannZeta (2 * (r : ℂ) + 3) * x ^ (2 * r))
      (∑' k : ℕ, koecherLeshchinerLHS x k) := by
  let F : ℕ → ℕ → ℂ := fun k r ↦
    if k = 0 then 0 else (1 / (k : ℂ) ^ (2 * r + 3)) * x ^ (2 * r)
  have hF_col : ∀ k : ℕ, HasSum (F k) (koecherLeshchinerLHS x k) := fun k ↦ by
    cases k with
    | zero =>
      simp only [F, ↓reduceIte, koecherLeshchinerLHS_zero]
      exact hasSum_zero
    | succ k =>
      have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hden : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hk1_ge1
      have hnum : ‖x‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
      have hratio : ‖x ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2‖ < 1 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
        exact (div_lt_one (by positivity)).mpr (hnum.trans_le hden)
      have hgeom := (hasSum_geometric_of_norm_lt_one hratio).mul_left
        (1 / ((k + 1 : ℕ) : ℂ) ^ 3)
      have hsub_ne : ((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2 ≠ 0 := fun h0 ↦ by
        have hlt : ‖x ^ 2‖ < ‖((k + 1 : ℕ) : ℂ) ^ 2‖ := by
          rw [norm_pow, norm_pow, Complex.norm_natCast]
          exact hnum.trans_le hden
        rw [sub_eq_zero.mp h0] at hlt
        exact lt_irrefl _ hlt
      have hval : (1 / ((k + 1 : ℕ) : ℂ) ^ 3) *
            (1 - x ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)⁻¹ =
          koecherLeshchinerLHS x (k + 1) := by
        rw [koecherLeshchinerLHS_succ]
        have hinv : (1 - x ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)⁻¹ =
            ((k + 1 : ℕ) : ℂ) ^ 2 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) := by
          rw [inv_eq_iff_eq_inv, inv_div]; field_simp [hk1_ne]
        rw [hinv]; field_simp [hk1_ne, hsub_ne]
      rw [hval] at hgeom
      refine hgeom.congr_fun fun r ↦ ?_
      dsimp only [F]
      rw [ite_eq_right (Nat.succ_ne_zero k), div_pow, ← pow_mul, ← pow_mul, mul_comm 2 r]
      have hden_pow : ((k + 1 : ℕ) : ℂ) ^ (r * 2 + 3) =
          ((k + 1 : ℕ) : ℂ) ^ 3 * ((k + 1 : ℕ) : ℂ) ^ (r * 2) := by
        rw [← pow_add, add_comm 3 (r * 2)]
      rw [hden_pow]
      field_simp [hk1_ne]
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖Function.uncurry F p‖ := by
    have h1_sum : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 3 :=
      (Real.summable_one_div_nat_pow (p := 3)).mpr (by decide)
    have h2_sum : Summable fun r : ℕ ↦ (‖x‖ ^ 2) ^ r :=
      summable_geometric_of_lt_one (sq_nonneg _) (pow_lt_one₀ (norm_nonneg x) hx two_ne_zero)
    have hprod := h1_sum.mul_of_nonneg h2_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨k, r⟩ ↦ ?_
    dsimp only [Function.uncurry, F]
    cases k with
    | zero => simp
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), norm_mul, norm_div, norm_one, norm_pow,
        Complex.norm_natCast, norm_pow, pow_mul ‖x‖ 2 r]
      have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk1_ge1 (by omega)))
        (by positivity)
  have hF_sum : Summable (Function.uncurry F) := hF_norm.of_norm
  have hF_row : ∀ r : ℕ, Summable (fun k : ℕ ↦ F k r) := fun r ↦ by
    have hp : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ (2 * r + 3) :=
      (Real.summable_one_div_nat_pow (p := 2 * r + 3)).mpr (by omega)
    have hcol0 : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else 1 / (k : ℂ) ^ (2 * r + 3)) := by
      refine hp.of_norm_bounded fun k ↦ ?_
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, norm_div, norm_one, norm_pow, Complex.norm_natCast,
          le_refl]
    exact (hcol0.mul_right (x ^ (2 * r))).congr fun k ↦ by cases k <;> simp [F]
  have hF_row_eq : ∀ r : ℕ, (∑' k : ℕ, F k r) =
      riemannZeta (2 * (r : ℂ) + 3) * x ^ (2 * r) := fun r ↦ by
    have hs_re : 1 < (2 * (r : ℂ) + 3).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hs_re
    have hshift : (∑' k : ℕ, F k r) = (∑' k : ℕ, F (k + 1) r) := by
      have h := (hF_row r).sum_add_tsum_nat_add 1
      simp only [sum_range_one, F, ↓reduceIte, zero_add] at h
      exact h.symm
    rw [hshift]
    have hcongr : (fun k : ℕ ↦ F (k + 1) r) =
        fun k : ℕ ↦ (1 / ((k : ℂ) + 1) ^ (2 * (r : ℂ) + 3)) * x ^ (2 * r) := by
      ext k
      dsimp only [F]
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      congr 2
      rw [show (2 * (r : ℂ) + 3) = ((2 * r + 3 : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_natCast, show ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 by push_cast; rfl]
    rw [hcongr, tsum_mul_right, ← hzeta]
  have hcomm := hF_sum.tsum_comm' (fun k ↦ (hF_col k).summable) hF_row
  have hsum_zeta : Summable (fun r : ℕ ↦ riemannZeta (2 * (r : ℂ) + 3) * x ^ (2 * r)) :=
    hF_sum.prod_symm.prod.congr hF_row_eq
  have htsum_eq : (∑' r : ℕ, riemannZeta (2 * (r : ℂ) + 3) * x ^ (2 * r)) =
      ∑' k : ℕ, koecherLeshchinerLHS x k := by
    calc (∑' r : ℕ, riemannZeta (2 * (r : ℂ) + 3) * x ^ (2 * r))
        = ∑' r : ℕ, ∑' k : ℕ, F k r := tsum_congr fun r ↦ (hF_row_eq r).symm
      _ = ∑' k : ℕ, ∑' r : ℕ, F k r := hcomm
      _ = ∑' k : ℕ, koecherLeshchinerLHS x k := tsum_congr fun k ↦ (hF_col k).tsum_eq
  exact htsum_eq ▸ hsum_zeta.hasSum

/-- Full Koecher--Leshchiner generating function identity `\eqref{KL}` (`qKLgf.tex` lines 68–73)
on the open unit disk `‖x‖ < 1`:
$\sum_{r=0}^\infty \zeta(2r + 3) x^{2r} = \sum_{k=1}^\infty \text{RHS}(x, k)$. -/
theorem tsum_riemannZeta_odd_pow_eq_kl {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' r : ℕ, riemannZeta (2 * (r : ℂ) + 3) * x ^ (2 * r)) =
      ∑' k : ℕ, koecherLeshchinerRHS x k := by
  have hx_ne : ∀ m : ℕ, 1 ≤ m → (m : ℂ) ^ 2 - x ^ 2 ≠ 0 := fun m hm h0 ↦ by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlt : ‖x ^ 2‖ < ‖(m : ℂ) ^ 2‖ := by
      rw [norm_pow, norm_pow, Complex.norm_natCast]
      exact (pow_lt_one₀ (norm_nonneg x) hx two_ne_zero).trans_le (one_le_pow₀ hm_ge1)
    rw [sub_eq_zero.mp h0] at hlt
    exact lt_irrefl _ hlt
  rw [(hasSum_riemannZeta_odd_pow hx).tsum_eq, tsum_koecherLeshchiner x hx_ne]

end ClassicalKoecherLeshchiner

section OddZetaSeries

private lemma tendsto_tsum_qMarkovAperyLHS (r : ℕ) :
    Tendsto (fun q : ℝ ↦ ∑' k : ℕ, qMarkovAperyLHS (q : ℂ) r k)
      (𝓝[<] 1) (𝓝 (2 * riemannZeta (2 * (r : ℂ) + 3))) := by
  have hdom : Summable fun k : ℕ ↦ (32 : ℝ) * (1 / (k : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left 32
  let cLim : ℕ → ℂ := fun k ↦ if k = 0 then 0 else 2 / (k : ℂ) ^ (2 * r + 3)
  have hterm_tend : ∀ k : ℕ,
      Tendsto (fun q : ℝ ↦ qMarkovAperyLHS (q : ℂ) r k) (𝓝[<] 1) (𝓝 (cLim k)) := fun k ↦ by
    cases k with
    | zero => simp [cLim]
    | succ k =>
      simp only [qMarkovAperyLHS_succ, cLim, Nat.succ_ne_zero, ↓reduceIte]
      have hnum : Tendsto
          (fun q : ℝ ↦ (q : ℂ) ^ ((r + 1) * (k + 1)) + (q : ℂ) ^ ((r + 2) * (k + 1)))
          (𝓝[<] 1) (𝓝 (2 : ℂ)) := by
        simpa only [one_pow, one_add_one_eq_two] using
          (tendsto_ofReal_nhdsLT_one'.pow ((r + 1) * (k + 1))).add
            (tendsto_ofReal_nhdsLT_one'.pow ((r + 2) * (k + 1)))
      have hden := (QCalculus.tendsto_qInt_nhdsLT_one (k + 1)).pow (2 * r + 3)
      exact hnum.div hden (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
  have htannery : Tendsto (fun q : ℝ ↦ ∑' k : ℕ, qMarkovAperyLHS (q : ℂ) r k)
      (𝓝[<] 1) (𝓝 (∑' k : ℕ, cLim k)) := by
    refine tendsto_tsum_of_dominated_convergence hdom hterm_tend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq k
    cases k with
    | zero => simp
    | succ k =>
      rw [qMarkovAperyLHS_succ, norm_div, norm_pow, norm_qInt_ofReal hq.1.le]
      have hnum_le : ‖(q : ℂ) ^ ((r + 1) * (k + 1)) + (q : ℂ) ^ ((r + 2) * (k + 1))‖ ≤
          2 * q ^ (k + 1) := by
        calc ‖(q : ℂ) ^ ((r + 1) * (k + 1)) + (q : ℂ) ^ ((r + 2) * (k + 1))‖
            ≤ ‖(q : ℂ) ^ ((r + 1) * (k + 1))‖ + ‖(q : ℂ) ^ ((r + 2) * (k + 1))‖ := norm_add_le _ _
          _ = q ^ ((r + 1) * (k + 1)) + q ^ ((r + 2) * (k + 1)) := by
              rw [norm_pow, norm_pow, Complex.norm_of_nonneg hq.1.le]
          _ ≤ q ^ (k + 1) + q ^ (k + 1) := add_le_add
              (pow_le_pow_of_le_one hq.1.le hq.2.le (by nlinarith))
              (pow_le_pow_of_le_one hq.1.le hq.2.le (by nlinarith))
          _ = 2 * q ^ (k + 1) := by ring
      have hqint_ge1 : (1 : ℝ) ≤ qInt q (k + 1) := one_le_qInt_succ hq.1.le k
      have hq2 : q ^ (k + 1) / qInt q (k + 1) ^ 2 ≤ 16 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
        (pow_div_qInt_pow_le hq.1.le hq.2.le (Nat.succ_pos k) (by decide : 1 ≤ 2)).trans_eq
          (by norm_num)
      have hq0_nn : 0 ≤ q := hq.1.le
      calc _ ≤ (2 * q ^ (k + 1)) / qInt q (k + 1) ^ 2 :=
            div_le_div₀ (by positivity) hnum_le (pow_pos (zero_lt_one.trans_le hqint_ge1) 2)
              (pow_le_pow_right₀ hqint_ge1 (by omega))
        _ = 2 * (q ^ (k + 1) / qInt q (k + 1) ^ 2) := by ring
        _ ≤ 2 * (16 / ((k + 1 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hq2 zero_le_two
        _ = 32 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
  have htsum_eq : (∑' k : ℕ, cLim k) = 2 * riemannZeta (2 * (r : ℂ) + 3) := by
    have hs_re : 1 < (2 * (r : ℂ) + 3).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hc_sum : Summable cLim :=
      (((Real.summable_one_div_nat_pow (p := 2 * r + 3)).mpr (by omega)).mul_left 2).of_norm_bounded
        fun k ↦ by
          cases k with
          | zero => simp [cLim]
          | succ k =>
            simp only [cLim, Nat.succ_ne_zero, ↓reduceIte, norm_div, Complex.norm_ofNat, norm_pow,
              Complex.norm_natCast]
            ring_nf; exact le_rfl
    have hshift := hc_sum.sum_add_tsum_nat_add 1
    simp only [sum_range_one, cLim, ↓reduceIte, zero_add] at hshift
    rw [← hshift, zeta_eq_tsum_one_div_nat_add_one_cpow hs_re, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [show (2 * (r : ℂ) + 3) = ((2 * r + 3 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast, show ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 by push_cast; rfl, mul_one_div]
  rwa [htsum_eq] at htannery

/-- Summand of the classical odd-zeta Koecher--Leshchiner series (`qKLgf.tex` lines 75–78) over
`ℂ`, returning `0` at `k = 0`. -/
noncomputable def oddZetaKLTerm (r k : ℕ) : ℂ :=
  if k = 0 then 0
  else
    ((-1 : ℂ) ^ (k - 1 + r) / ((k : ℂ) ^ 3 * ((2 * k).choose k : ℂ))) *
      ((5 / 2 : ℂ) * qHarmonicTwo (1 : ℂ) (k - 1) r +
        2 * ∑ j ∈ Icc 1 r,
          ((-1 : ℂ) ^ j / (k : ℂ) ^ (2 * j)) * qHarmonicTwo (1 : ℂ) (k - 1) (r - j))

/-- Unfolding lemma for `Papers.arxiv_2511_18034.oddZetaKLTerm`. -/
theorem oddZetaKLTerm_def (r k : ℕ) :
    oddZetaKLTerm r k =
      if k = 0 then 0
      else
        ((-1 : ℂ) ^ (k - 1 + r) / ((k : ℂ) ^ 3 * ((2 * k).choose k : ℂ))) *
          ((5 / 2 : ℂ) * qHarmonicTwo (1 : ℂ) (k - 1) r +
            2 * ∑ j ∈ Icc 1 r,
              ((-1 : ℂ) ^ j / (k : ℂ) ^ (2 * j)) * qHarmonicTwo (1 : ℂ) (k - 1) (r - j)) := rfl

@[simp, grind =]
theorem oddZetaKLTerm_zero (r : ℕ) : oddZetaKLTerm r 0 = 0 := ite_eq_left rfl

@[simp, grind =]
theorem oddZetaKLTerm_succ (r k : ℕ) :
    oddZetaKLTerm r (k + 1) =
      ((-1 : ℂ) ^ (k + r) / (((k + 1 : ℕ) : ℂ) ^ 3 * ((2 * (k + 1)).choose (k + 1) : ℂ))) *
        ((5 / 2 : ℂ) * qHarmonicTwo (1 : ℂ) k r +
          2 * ∑ j ∈ Icc 1 r,
            ((-1 : ℂ) ^ j / ((k + 1 : ℕ) : ℂ) ^ (2 * j)) * qHarmonicTwo (1 : ℂ) k (r - j)) := by
  simp [oddZetaKLTerm_def]

private lemma tendsto_tsum_qMarkovAperyRHS (r : ℕ) :
    Tendsto (fun q : ℝ ↦ ∑' k : ℕ, qMarkovAperyRHS (q : ℂ) r k)
      (𝓝[<] 1) (𝓝 (2 * ∑' k : ℕ, oddZetaKLTerm r k)) := by
  let B : ℝ := (5 + 4 * (r : ℝ)) * Real.exp 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hdom : Summable fun k : ℕ ↦ B * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
  have hterm_tend : ∀ k : ℕ,
      Tendsto (fun q : ℝ ↦ qMarkovAperyRHS (q : ℂ) r k)
        (𝓝[<] 1) (𝓝 (2 * oddZetaKLTerm r k)) := fun k ↦ by
    cases k with
    | zero => simp
    | succ k =>
      simp only [qMarkovAperyRHS_succ, oddZetaKLTerm_succ]
      have hqint := QCalculus.tendsto_qInt_nhdsLT_one (k + 1)
      have hpref := tendsto_qMarkovApery_prefix_nhdsLT_one (k + r) k
      have h13 := tendsto_one_add_three_pow_nhdsLT_one k
      have h1q2 : Tendsto (fun q : ℝ ↦ (1 + (q : ℂ) ^ (k + 1)) ^ 2)
          (𝓝[<] 1) (𝓝 (4 : ℂ)) := by
        have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).add
          (tendsto_ofReal_nhdsLT_one'.pow (k + 1))).pow 2
        rwa [show ((1 : ℂ) + (1 : ℂ) ^ (k + 1)) ^ 2 = 4 by norm_num] at h1
      have hsum_j : Tendsto
          (fun q : ℝ ↦ ∑ j ∈ Icc 1 r,
            (-1 : ℂ) ^ j * (q : ℂ) ^ ((k + 1) * j) / qInt (q : ℂ) (k + 1) ^ (2 * j) *
              qHarmonicTwo (q : ℂ) k (r - j))
          (𝓝[<] 1)
          (𝓝 (∑ j ∈ Icc 1 r,
            ((-1 : ℂ) ^ j / ((k + 1 : ℕ) : ℂ) ^ (2 * j)) *
              qHarmonicTwo (1 : ℂ) k (r - j))) := by
        refine tendsto_finsetSum (Icc 1 r) fun j _ ↦ ?_
        have hnum_j : Tendsto (fun q : ℝ ↦ (-1 : ℂ) ^ j * (q : ℂ) ^ ((k + 1) * j))
            (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ j)) := by
          simpa only [one_pow, mul_one] using
            tendsto_const_nhds.mul (tendsto_ofReal_nhdsLT_one'.pow ((k + 1) * j))
        have hden_j_ne : ((k + 1 : ℕ) : ℂ) ^ (2 * j) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
        exact (hnum_j.div (hqint.pow (2 * j)) hden_j_ne).mul
          (tendsto_qHarmonicTwo_nhdsLT_one k (r - j))
      have hall := hpref.mul ((h13.mul (tendsto_qHarmonicTwo_nhdsLT_one k r)).add (h1q2.mul hsum_j))
      have htarget :
          ((-1 : ℂ) ^ (k + r) / (((k + 1 : ℕ) : ℂ) ^ 3 * ((2 * (k + 1)).choose (k + 1) : ℂ))) *
            (5 * qHarmonicTwo (1 : ℂ) k r +
              4 * ∑ j ∈ Icc 1 r,
                ((-1 : ℂ) ^ j / ((k + 1 : ℕ) : ℂ) ^ (2 * j)) *
                  qHarmonicTwo (1 : ℂ) k (r - j)) =
          2 * (((-1 : ℂ) ^ (k + r) /
              (((k + 1 : ℕ) : ℂ) ^ 3 * ((2 * (k + 1)).choose (k + 1) : ℂ))) *
            ((5 / 2 : ℂ) * qHarmonicTwo (1 : ℂ) k r +
              2 * ∑ j ∈ Icc 1 r,
                ((-1 : ℂ) ^ j / ((k + 1 : ℕ) : ℂ) ^ (2 * j)) *
                  qHarmonicTwo (1 : ℂ) k (r - j))) := by ring
      rwa [htarget] at hall
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence hdom hterm_tend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq k
  cases k with
  | zero =>
    simp only [qMarkovAperyRHS_zero, norm_zero, pow_zero, mul_one]
    exact hB_nn
  | succ k =>
    rw [qMarkovAperyRHS_succ, norm_mul]
    have hqint_ge1 : (1 : ℝ) ≤ qInt q (k + 1) := one_le_qInt_succ hq.1.le k
    have hpref_bound := norm_qMarkovApery_prefix_le_half_pow hq.1.le hq.2.le (k + r) k
    have h13 := norm_one_add_three_pow_le hq.1.le hq.2.le (k + 1)
    have h1q2 := norm_one_add_pow_sq_le_four hq.1.le hq.2.le (k + 1)
    have hterm1 : ‖(1 + 3 * (q : ℂ) ^ (k + 1) + (q : ℂ) ^ (2 * (k + 1))) *
        qHarmonicTwo (q : ℂ) k r‖ ≤ 5 * Real.exp 2 := by
      rw [norm_mul, norm_qHarmonicTwo_ofReal hq.1.le]
      exact mul_le_mul h13 (qHarmonicTwo_le_exp_two hq.1.le hq.2.le k r)
        (qHarmonicTwo_nonneg hq.1.le k r) (by positivity)
    have hsum_j : ‖∑ j ∈ Icc 1 r,
        (-1 : ℂ) ^ j * (q : ℂ) ^ ((k + 1) * j) / qInt (q : ℂ) (k + 1) ^ (2 * j) *
          qHarmonicTwo (q : ℂ) k (r - j)‖ ≤ (r : ℝ) * Real.exp 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_j : ∀ j ∈ Icc 1 r,
          ‖(-1 : ℂ) ^ j * (q : ℂ) ^ ((k + 1) * j) / qInt (q : ℂ) (k + 1) ^ (2 * j) *
            qHarmonicTwo (q : ℂ) k (r - j)‖ ≤ Real.exp 2 := fun j _ ↦ by
        rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_pow, Complex.norm_of_nonneg hq.1.le, norm_pow, norm_qInt_ofReal hq.1.le,
          norm_qHarmonicTwo_ofReal hq.1.le]
        have hfrac : q ^ ((k + 1) * j) / qInt q (k + 1) ^ (2 * j) ≤ 1 :=
          (div_le_one (pow_pos (zero_lt_one.trans_le hqint_ge1) _)).mpr
            ((pow_le_one₀ hq.1.le hq.2.le).trans (one_le_pow₀ hqint_ge1))
        exact (mul_le_mul hfrac (qHarmonicTwo_le_exp_two hq.1.le hq.2.le k (r - j))
          (qHarmonicTwo_nonneg hq.1.le k (r - j)) zero_le_one).trans_eq (one_mul _)
      calc _ ≤ ∑ _j ∈ Icc 1 r, Real.exp 2 := sum_le_sum hterm_j
        _ = (r : ℝ) * Real.exp 2 := by
            rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hterm2 : ‖(1 + (q : ℂ) ^ (k + 1)) ^ 2 * ∑ j ∈ Icc 1 r,
        (-1 : ℂ) ^ j * (q : ℂ) ^ ((k + 1) * j) / qInt (q : ℂ) (k + 1) ^ (2 * j) *
          qHarmonicTwo (q : ℂ) k (r - j)‖ ≤ 4 * (r : ℝ) * Real.exp 2 := by
      rw [norm_mul]
      exact (mul_le_mul h1q2 hsum_j (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hinn : ‖(1 + 3 * (q : ℂ) ^ (k + 1) + (q : ℂ) ^ (2 * (k + 1))) *
          qHarmonicTwo (q : ℂ) k r +
        (1 + (q : ℂ) ^ (k + 1)) ^ 2 * ∑ j ∈ Icc 1 r,
          (-1 : ℂ) ^ j * (q : ℂ) ^ ((k + 1) * j) / qInt (q : ℂ) (k + 1) ^ (2 * j) *
            qHarmonicTwo (q : ℂ) k (r - j)‖ ≤ B :=
      ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by dsimp only [B]; ring)
    exact (mul_le_mul hpref_bound hinn (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)

/-- Complex odd-zeta Koecher--Leshchiner series (`qKLgf.tex` lines 75–78) for every `r : ℕ`:
$\zeta(2r + 3) = \sum_{k=1}^\infty \text{oddZetaKLTerm}(r, k)$. -/
theorem tsum_oddZeta_eq_koecherLeshchiner (r : ℕ) :
    riemannZeta (2 * (r : ℂ) + 3) = ∑' k : ℕ, oddZetaKLTerm r k := by
  have hL := tendsto_tsum_qMarkovAperyLHS r
  have hR := tendsto_tsum_qMarkovAperyRHS r
  have heq_ev : (fun q : ℝ ↦ ∑' k : ℕ, qMarkovAperyLHS (q : ℂ) r k) =ᶠ[𝓝[<] 1]
      fun q : ℝ ↦ ∑' k : ℕ, qMarkovAperyRHS (q : ℂ) r k := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq.1.le]; exact hq.2
    exact tsum_qMarkovApery hq_norm r
  exact mul_left_cancel₀ two_ne_zero (tendsto_nhds_unique (hL.congr' heq_ev) hR)

private lemma neg_one_zpow_sub_eq_pow_add (k r : ℕ) (hk : 1 ≤ k) :
    (-1 : ℝ) ^ ((k : ℤ) - 1 - (r : ℤ)) = (-1 : ℝ) ^ (k - 1 + r) := by
  have hexp : (k : ℤ) - 1 - (r : ℤ) = ((k - 1 + r : ℕ) : ℤ) - 2 * (r : ℤ) := by omega
  rw [hexp, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_mul,
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, div_one]

/-- Real odd-zeta Koecher--Leshchiner series (`qKLgf.tex` lines 75–80) for every `r : ℕ`, expressed
directly in terms of `MultipleZeta.multipleHarmonic`:
$$\mathrm{Re}\,\zeta(2r + 3) = \sum_{k=1}^\infty \frac{(-1)^{k-1-r}}{k^3 \binom{2k}{k}}
  \left(\frac{5}{2} H_{k-1}(\{2\}^r) + 2 \sum_{j=1}^r \frac{(-1)^j}{k^{2j}}
    H_{k-1}(\{2\}^{r-j})\right).$$ -/
theorem riemannZeta_odd_eq_koecherLeshchiner (r : ℕ) :
    (riemannZeta (2 * (r : ℂ) + 3)).re =
      ∑' k : ℕ, if k = 0 then (0 : ℝ)
      else
        ((-1 : ℝ) ^ ((k : ℤ) - 1 - (r : ℤ)) / ((k : ℝ) ^ 3 * ((2 * k).choose k : ℝ))) *
          ((5 / 2 : ℝ) * MultipleZeta.multipleHarmonic (k - 1)
              (List.replicate r (MultipleZeta.SignedIndex.ofPos (by decide : 1 ≤ 2))) +
            2 * ∑ j ∈ Icc 1 r,
              ((-1 : ℝ) ^ j / (k : ℝ) ^ (2 * j)) *
                MultipleZeta.multipleHarmonic (k - 1)
                  (List.replicate (r - j)
                    (MultipleZeta.SignedIndex.ofPos (by decide : 1 ≤ 2)))) := by
  let f : ℕ → ℝ := fun k ↦
    if k = 0 then (0 : ℝ)
    else
      ((-1 : ℝ) ^ ((k : ℤ) - 1 - (r : ℤ)) / ((k : ℝ) ^ 3 * ((2 * k).choose k : ℝ))) *
        ((5 / 2 : ℝ) * MultipleZeta.multipleHarmonic (k - 1)
            (List.replicate r (MultipleZeta.SignedIndex.ofPos (by decide : 1 ≤ 2))) +
          2 * ∑ j ∈ Icc 1 r,
            ((-1 : ℝ) ^ j / (k : ℝ) ^ (2 * j)) *
              MultipleZeta.multipleHarmonic (k - 1)
                (List.replicate (r - j)
                  (MultipleZeta.SignedIndex.ofPos (by decide : 1 ≤ 2))))
  have hcast_term : ∀ k : ℕ, ((f k : ℝ) : ℂ) = oddZetaKLTerm r k := fun k ↦ by
    cases k with
    | zero => simp [f]
    | succ k =>
      dsimp only [f]
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, oddZetaKLTerm_succ,
        neg_one_zpow_sub_eq_pow_add (k + 1) r (Nat.succ_pos k), Nat.add_sub_cancel,
        ← qHarmonicTwo_one_eq_multipleHarmonic k r]
      have hsum_eq : (∑ j ∈ Icc 1 r,
            ((-1 : ℝ) ^ j / ((k + 1 : ℕ) : ℝ) ^ (2 * j)) *
              MultipleZeta.multipleHarmonic k
                (List.replicate (r - j)
                  (MultipleZeta.SignedIndex.ofPos (by decide : 1 ≤ 2)))) =
          ∑ j ∈ Icc 1 r,
            ((-1 : ℝ) ^ j / ((k + 1 : ℕ) : ℝ) ^ (2 * j)) *
              qHarmonicTwo (1 : ℝ) k (r - j) :=
        sum_congr rfl fun j _ ↦ by rw [qHarmonicTwo_one_eq_multipleHarmonic]
      rw [hsum_eq]
      have hmh : ∀ s : ℕ, ((qHarmonicTwo (1 : ℝ) k s : ℝ) : ℂ) = qHarmonicTwo (1 : ℂ) k s :=
        fun s ↦ by simpa using map_qHarmonicTwo Complex.ofRealHom (1 : ℝ) k s
      push_cast
      rw [hmh r]
      congr 2; congr 1
      exact sum_congr rfl fun j _ ↦ by rw [hmh (r - j)]
  have hcomplex := congrArg Complex.re (tsum_oddZeta_eq_koecherLeshchiner r)
  rwa [← tsum_congr hcast_term, ← Complex.ofReal_tsum, Complex.ofReal_re] at hcomplex

end OddZetaSeries

section Witnesses

/-- Non-vacuity witness for `Papers.arxiv_2511_18034.tsum_markovShifted` at $a = 1$:
$\sum_{k=0}^\infty \frac{1}{(k + 2)^3} = \sum_{k=1}^\infty \text{markovShiftedRHS}(1, k)$ and
the common value strictly exceeds $1 / 8$. -/
theorem markovShifted_one_witness :
    (∑' k : ℕ, 1 / ((k : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ 3) = ∑' k : ℕ, markovShiftedRHS 1 k ∧
      1 / 8 < ∑' k : ℕ, markovShiftedRHS 1 k := by
  have hs : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ 3 :=
    (Harmonic.hasSum_one_div_nat_add_pow (by decide : 2 ≤ 3) 1).summable
  have h01 : ∑ k ∈ range 2, 1 / ((k : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ 3 ≤
      ∑' k : ℕ, 1 / ((k : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ 3 :=
    hs.sum_le_tsum (range 2) fun k _ ↦ by positivity
  have hgt : 1 / 8 < ∑ k ∈ range 2, 1 / ((k : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ 3 := by
    rw [sum_range_succ, sum_range_one]; norm_num
  have hid := tsum_markovShifted 1
  exact ⟨hid, hid ▸ hgt.trans_le h01⟩

/-- Non-vacuity witness for `Papers.arxiv_2511_18034.tsum_koecherLeshchiner` and
`Papers.arxiv_2511_18034.tsum_riemannZeta_odd_pow_eq_kl` at $x = 1 / 3$: all non-pole and
unit-disk hypotheses hold simultaneously and the series evaluates to a nonzero value. -/
theorem koecherLeshchiner_third_witness :
    (∑' k : ℕ, koecherLeshchinerLHS (1 / 3 : ℂ) k =
        ∑' k : ℕ, koecherLeshchinerRHS (1 / 3 : ℂ) k) ∧
      (∑' r : ℕ, riemannZeta (2 * (r : ℂ) + 3) * (1 / 3 : ℂ) ^ (2 * r) =
        ∑' k : ℕ, koecherLeshchinerRHS (1 / 3 : ℂ) k) ∧
      1 < (∑' k : ℕ, koecherLeshchinerLHS (1 / 3 : ℂ) k).re := by
  have hx_norm : ‖(1 / 3 : ℂ)‖ < 1 := by norm_num
  have hx_ne : ∀ m : ℕ, 1 ≤ m → (m : ℂ) ^ 2 - (1 / 3 : ℂ) ^ 2 ≠ 0 := fun m hm h0 ↦ by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlt : ‖(1 / 3 : ℂ) ^ 2‖ < ‖(m : ℂ) ^ 2‖ := by
      rw [norm_pow, norm_pow, Complex.norm_natCast]
      exact (pow_lt_one₀ (by positivity) hx_norm two_ne_zero).trans_le (one_le_pow₀ hm_ge1)
    rw [sub_eq_zero.mp h0] at hlt
    exact lt_irrefl _ hlt
  let fReal : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else 1 / ((k : ℝ) * ((k : ℝ) ^ 2 - (1 / 3 : ℝ) ^ 2))
  have hf_cast : ∀ k : ℕ, ((fReal k : ℝ) : ℂ) = koecherLeshchinerLHS (1 / 3 : ℂ) k := fun k ↦ by
    cases k with
    | zero => simp [fReal]
    | succ k =>
      simp only [fReal, Nat.succ_ne_zero, ↓reduceIte, koecherLeshchinerLHS_succ]; push_cast; rfl
  have hf_sum : Summable fReal :=
    Complex.summable_ofReal.mp
      ((summable_koecherLeshchinerLHS (1 / 3 : ℂ)).congr fun k ↦ (hf_cast k).symm)
  have hf_nn : ∀ k : ℕ, 0 ≤ fReal k := fun k ↦ by
    cases k with
    | zero => simp [fReal]
    | succ k =>
      simp only [fReal, Nat.succ_ne_zero, ↓reduceIte]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hden : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 - (1 / 3 : ℝ) ^ 2 := by nlinarith
      positivity
  have hle : fReal 1 ≤ ∑' k : ℕ, fReal k := hf_sum.le_tsum 1 fun k _ ↦ hf_nn k
  have hf1 : (1 : ℝ) < fReal 1 := by simp only [fReal]; norm_num
  have hre : (∑' k : ℕ, koecherLeshchinerLHS (1 / 3 : ℂ) k).re = ∑' k : ℕ, fReal k := by
    rw [← tsum_congr hf_cast, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact ⟨tsum_koecherLeshchiner (1 / 3 : ℂ) hx_ne, tsum_riemannZeta_odd_pow_eq_kl hx_norm,
    hre ▸ hf1.trans_le hle⟩

/-- Non-vacuity witness for `Papers.arxiv_2511_18034.tsum_oddZeta_eq_koecherLeshchiner` and
`Papers.arxiv_2511_18034.riemannZeta_odd_eq_koecherLeshchiner` at $r = 1$ ($\zeta(5)$): the
identity holds and $\mathrm{Re}\,\zeta(5) > 1$. -/
theorem oddZeta_one_witness :
    riemannZeta 5 = ∑' k : ℕ, oddZetaKLTerm 1 k ∧
      1 < (riemannZeta 5).re := by
  have h1 := tsum_oddZeta_eq_koecherLeshchiner 1
  rw [show (2 * ((1 : ℕ) : ℂ) + 3) = 5 by norm_num] at h1
  have hzeta := Harmonic.tsum_one_div_nat_add_one_pow (by decide : 2 ≤ 5)
  rw [show (((5 : ℕ) : ℂ)) = 5 by norm_num] at hzeta
  have hs := Harmonic.summable_one_div_nat_add_one_pow (by decide : 2 ≤ 5)
  have h01 : ∑ k ∈ range 2, 1 / ((k : ℝ) + 1) ^ 5 ≤ ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 5 :=
    hs.sum_le_tsum (range 2) fun k _ ↦ by positivity
  have hgt : 1 < ∑ k ∈ range 2, 1 / ((k : ℝ) + 1) ^ 5 := by
    rw [sum_range_succ, sum_range_one]; norm_num
  exact ⟨h1, hzeta ▸ hgt.trans_le h01⟩

end Witnesses

end Papers.arxiv_2511_18034
