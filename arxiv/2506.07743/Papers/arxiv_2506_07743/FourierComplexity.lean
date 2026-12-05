module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Intoccia, U. Chirico, G. Pepe, S. Cuomo,
   "Quantum-Enhanced Spectral Solution of the Poisson Equation", arXiv:2506.07743 (v1),
   https://arxiv.org/abs/2506.07743. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2506_07743.QFTCircuit

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical-versus-Quantum 2D Fourier Complexity Hierarchy

This module builds on `Papers.«arxiv-2506.07743».QFTCircuit` to formalize the 2D QFT elementary
gate count, the classical direct 2D DFT and row-column 2D FFT operation counts, the asymptotic
complexity hierarchy, and formalization notes on the complexity formulas from G. Intoccia,
U. Chirico, G. Pepe, and S. Cuomo, *"Quantum-Enhanced Spectral Solution of the Poisson Equation"*
(`arXiv:2506.07743v1`), proved unconditionally under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2506.07743v1`)

- **Section 4.1 & Table 1 (`lines 398–436`), Fourier coefficient complexity & asymptotic notes**:
  `qft2DGateCount`, `qft2DGateCount_eq`, `qft2DGateCount_eq_length_add_length`,
  `half_sq_le_qft2DGateCount`, `qft2DGateCount_le_sq_add_sq`, `qft2DGateCount_isTheta_sq`,
  `qft2DGateCount_diag_isTheta_sq`, `directDFT2DSingleCost`, `directDFT2DFullCost`,
  `fft2DRowColCost`, `fft2DRowColCost_eq_rows_add_cols`, `fft2DRowColCost_eq_grid_mul_log2`,
  `paperFFTFormula`, `paperFFTFormula_diag_eq`, `erratum_paperFFTFormula_sublinear_in_gridSize`,
  `erratum_directDFT2DSingleCost_not_isBigO_paperFFTFormula`,
  `erratum_fft2DRowColCost_not_isBigO_paperFFTFormula`,
  `erratum_directDFT2DFullCost_not_isBigO_singleCost`,
  `qft2DGateCount_isLittleO_fft2DRowColCost`, `fft2DRowColCost_isLittleO_directDFT2DFullCost`,
  `qft2DGateCount_diag_isLittleO_fft2DRowColCost`,
  `fft2DRowColCost_diag_isLittleO_directDFT2DFullCost`.

## Formalization notes

- Section 4.1 (`lines 400–410`) and Table 1 (`lines 429–430`) of `arXiv:2506.07743v1` state the
  2D classical FFT complexity on a $2^n \times 2^m$ grid as $O(2^n \log(2^n) + 2^m \log(2^m))$
  rather than $\Theta((n + m) 2^{n+m}) = \Theta(2^{n+m} \log(2^{n+m}))$, and write $O(2^{n+m})$
  for evaluating double sums across all coefficient pairs rather than $2^{2(n+m)}$. See
  `Papers/arxiv-2506.07743/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2506_07743

open scoped Asymptotics

/-! ### Quantum gate complexity, classical DFT/FFT operation counts, and asymptotic hierarchy -/

/-- Elementary gate count of the separable 2D Quantum Fourier Transform circuit on $n + m$
qubits. -/
def qft2DGateCount (n m : ℕ) : ℕ := qft1DGateCount n + qft1DGateCount m

/-- Definitional expansion of `qft2DGateCount`. -/
theorem qft2DGateCount_def (n m : ℕ) : qft2DGateCount n m = qft1DGateCount n + qft1DGateCount m :=
  by rfl

/-- Closed-form formula $n(n+1)/2 + m(m+1)/2$ for `qft2DGateCount`. -/
theorem qft2DGateCount_eq (n m : ℕ) :
    qft2DGateCount n m = n * (n + 1) / 2 + m * (m + 1) / 2 := by
  rw [qft2DGateCount_def, qft1DGateCount_eq, qft1DGateCount_eq]

/-- `qft2DGateCount n m` equals the sum of elementary gate counts of the two concrete 1D QFT
circuits `qftCircuitGates n` and `qftCircuitGates m`. -/
theorem qft2DGateCount_eq_length_add_length (n m : ℕ) :
    qft2DGateCount n m = (qftCircuitGates n).length + (qftCircuitGates m).length := by
  rw [qft2DGateCount_def, qftCircuitGates_length, qftCircuitGates_length]

private lemma qft1DGateCount_cast_eq (n : ℕ) :
    (qft1DGateCount n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h : (2 : ℝ) * (qft1DGateCount n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast two_mul_qft1DGateCount n
  linarith

/-- Quadratic lower bound $\frac{1}{2}(n^2 + m^2) \le \mathrm{qft2DGateCount}(n, m)$ for all
$n, m \in \mathbb{N}$. -/
theorem half_sq_le_qft2DGateCount (n m : ℕ) :
    (1 / 2 : ℝ) * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) ≤ (qft2DGateCount n m : ℝ) := by
  rw [qft2DGateCount_def, Nat.cast_add, qft1DGateCount_cast_eq, qft1DGateCount_cast_eq]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- Quadratic upper bound $\mathrm{qft2DGateCount}(n, m) \le n^2 + m^2$ for all
$n, m \in \mathbb{N}$. -/
theorem qft2DGateCount_le_sq_add_sq (n m : ℕ) :
    (qft2DGateCount n m : ℝ) ≤ (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
  have h1d : ∀ k : ℕ, (qft1DGateCount k : ℝ) ≤ (k : ℝ) ^ 2 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [qft1DGateCount_def]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      rw [qft1DGateCount_cast_eq]; nlinarith
  rw [qft2DGateCount_def, Nat.cast_add]; exact add_le_add (h1d n) (h1d m)

/-- Tight quadratic scaling $\mathrm{qft2DGateCount}(n, m) = \Theta(n^2 + m^2)$ on
$\mathbb{N} \times \mathbb{N}$ along `Filter.atTop`. -/
theorem qft2DGateCount_isTheta_sq :
    (fun p : ℕ × ℕ ↦ (qft2DGateCount p.1 p.2 : ℝ)) =Θ[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound 2 ?_⟩
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    have hnonneg : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg, one_mul]
    exact qft2DGateCount_le_sq_add_sq p.1 p.2
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    have hnonneg : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [half_sq_le_qft2DGateCount p.1 p.2]

/-- Tight quadratic scaling $\mathrm{qft2DGateCount}(n, n) = \Theta(n^2)$ along square grids. -/
theorem qft2DGateCount_diag_isTheta_sq :
    (fun n : ℕ ↦ (qft2DGateCount n n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound 2 ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    linarith [qft2DGateCount_le_sq_add_sq n n]
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    linarith [half_sq_le_qft2DGateCount n n]

/-- Number of summands $2^n \cdot 2^m = 2^{n+m}$ in a single 2D discrete Fourier double sum. -/
def directDFT2DSingleCost (n m : ℕ) : ℕ := 2 ^ n * 2 ^ m

/-- Definitional expansion of `directDFT2DSingleCost`. -/
theorem directDFT2DSingleCost_def (n m : ℕ) : directDFT2DSingleCost n m = 2 ^ n * 2 ^ m := by rfl

/-- `directDFT2DSingleCost n m` equals the total grid cardinality $2^{n+m}$. -/
@[simp, grind =]
theorem directDFT2DSingleCost_eq_two_pow (n m : ℕ) : directDFT2DSingleCost n m = 2 ^ (n + m) :=
  (Nat.pow_add 2 n m).symm

/-- Total summand evaluations $2^{n+m} \cdot 2^{n+m} = 2^{2(n+m)}$ required to compute all
$2^{n+m}$ 2D discrete Fourier coefficients by direct double summation. -/
def directDFT2DFullCost (n m : ℕ) : ℕ := 2 ^ (n + m) * 2 ^ (n + m)

/-- Definitional expansion of `directDFT2DFullCost`. -/
theorem directDFT2DFullCost_def (n m : ℕ) :
    directDFT2DFullCost n m = 2 ^ (n + m) * 2 ^ (n + m) := by rfl

/-- `directDFT2DFullCost n m` equals $2^{2(n+m)}$. -/
theorem directDFT2DFullCost_eq_two_pow (n m : ℕ) :
    directDFT2DFullCost n m = 2 ^ (2 * (n + m)) := by
  rw [directDFT2DFullCost_def, ← Nat.pow_add, two_mul]

/-- Operation count $(n + m) 2^{n+m}$ of the classical row-column 2D Fast Fourier Transform on a
$2^n \times 2^m$ grid. -/
def fft2DRowColCost (n m : ℕ) : ℕ := (n + m) * 2 ^ (n + m)

/-- Definitional expansion of `fft2DRowColCost`. -/
theorem fft2DRowColCost_def (n m : ℕ) : fft2DRowColCost n m = (n + m) * 2 ^ (n + m) := by rfl

/-- Row-column decomposition: $2^n$ row FFTs of cost $m 2^m$ plus $2^m$ column FFTs of cost
$n 2^n$ total $(n + m) 2^{n+m}$. -/
theorem fft2DRowColCost_eq_rows_add_cols (n m : ℕ) :
    fft2DRowColCost n m = 2 ^ n * (m * 2 ^ m) + 2 ^ m * (n * 2 ^ n) := by
  rw [fft2DRowColCost_def, Nat.pow_add]; ring

/-- Natural-logarithm form $(n + m) 2^{n+m} \log 2 = 2^{n+m} \log(2^{n+m})$ of the row-column
2D FFT complexity. -/
theorem fft2DRowColCost_eq_grid_mul_log2 (n m : ℕ) :
    (fft2DRowColCost n m : ℝ) * Real.log 2 = (2 ^ (n + m) : ℝ) * Real.log (2 ^ (n + m) : ℝ) := by
  rw [fft2DRowColCost_def, Real.log_pow]; push_cast; ring

/-- Summed 1D expression $2^n \log(2^n) + 2^m \log(2^m)$ written for classical 2D FFT complexity in
the source text. -/
noncomputable def paperFFTFormula (n m : ℕ) : ℝ :=
  (2 ^ n : ℝ) * Real.log (2 ^ n : ℝ) + (2 ^ m : ℝ) * Real.log (2 ^ m : ℝ)

/-- Definitional expansion of `paperFFTFormula`. -/
theorem paperFFTFormula_def (n m : ℕ) :
    paperFFTFormula n m =
      (2 ^ n : ℝ) * Real.log (2 ^ n : ℝ) + (2 ^ m : ℝ) * Real.log (2 ^ m : ℝ) := by rfl

/-- On square $2^n \times 2^n$ grids, `paperFFTFormula n n` equals $2 \log 2 \cdot n \cdot 2^n$. -/
theorem paperFFTFormula_diag_eq (n : ℕ) :
    paperFFTFormula n n = (2 * Real.log 2) * (n : ℝ) * (2 : ℝ) ^ n := by
  rw [paperFFTFormula_def, Real.log_pow]; ring

private lemma nat_cube_le_two_pow : ∀ {n : ℕ}, 10 ≤ n → n ^ 3 ≤ 2 ^ n := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : 3 * k + 1 ≤ 4 * k ^ 2 := by nlinarith
    have hk3 : 7 * k ^ 2 ≤ k ^ 3 := by
      calc 7 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) (by omega)
        _ = k ^ 3 := by ring
    calc (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + (3 * k + 1) := by ring
      _ ≤ k ^ 3 + 3 * k ^ 2 + 4 * k ^ 2 := Nat.add_le_add_left hk2 _
      _ = k ^ 3 + 7 * k ^ 2 := by ring
      _ ≤ k ^ 3 + k ^ 3 := Nat.add_le_add_left hk3 _
      _ = 2 * k ^ 3 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private lemma isLittleO_of_eventually_le_div_nat {f g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hbound : ∀ᶠ n in Filter.atTop, f n ≤ (C / (n : ℝ)) * g n) : f =o[Filter.atTop] g := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (C / c)
  filter_upwards [hbound, Filter.eventually_ge_atTop (max N 1)] with n hn hmax
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hmax
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hmax)
  have hCc : C < c * (n : ℝ) := by have h1 : C < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN; nlinarith
  have hcn : C / (n : ℝ) < c := (div_lt_iff₀ hn_pos).mpr hCc
  rw [Real.norm_of_nonneg (hf n), Real.norm_of_nonneg (hg n)]
  exact hn.trans (mul_le_mul_of_nonneg_right (le_of_lt hcn) (hg n))

private lemma not_isBigO_of_isLittleO_eventually_pos {f g : ℕ → ℝ}
    (hfg : f =o[Filter.atTop] g) (hg : ∀ᶠ n in Filter.atTop,
      0 < g n) : ¬ (g =O[Filter.atTop] f) := by
  intro hgf; have hgg : g =o[Filter.atTop] g := hgf.trans_isLittleO hfg
  have hev := (Asymptotics.isLittleO_iff.mp hgg) (show (0 : ℝ) < 1 / 2 by norm_num)
  rcases (hev.and hg).exists with ⟨n, hle, hpos⟩
  rw [Real.norm_of_nonneg (le_of_lt hpos)] at hle; linarith

/-- On square grids $(n, n)$, the summed 1D formula $2^n \log(2^n) + 2^n \log(2^n)$ grows strictly
slower than the grid size $2^{2n}$ itself: `paperFFTFormula n n = o(directDFT2DSingleCost n n)`. -/
theorem erratum_paperFFTFormula_sublinear_in_gridSize :
    (fun n : ℕ ↦ paperFFTFormula n n) =o[Filter.atTop]
      (fun n : ℕ ↦ (directDFT2DSingleCost n n : ℝ)) := by
  have hlog : 0 ≤ 2 * Real.log 2 := by
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith
  refine isLittleO_of_eventually_le_div_nat (C := 2 * Real.log 2)
    (fun n ↦ by
      rw [paperFFTFormula_diag_eq]; exact mul_nonneg (mul_nonneg hlog (Nat.cast_nonneg n))
        (by positivity))
    (fun n ↦ Nat.cast_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 10] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
    have hnat : n ^ 2 ≤ 2 ^ n :=
      le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)) (nat_cube_le_two_pow hn)
    exact_mod_cast hnat
  rw [paperFFTFormula_diag_eq, directDFT2DSingleCost_def, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  calc (2 * Real.log 2 * (n : ℝ) * (2 : ℝ) ^ n) * (n : ℝ)
      = (2 * Real.log 2 * (2 : ℝ) ^ n) * (n : ℝ) ^ 2 := by ring
    _ ≤ (2 * Real.log 2 * (2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hn2 (mul_nonneg hlog (by positivity))
    _ = 2 * Real.log 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by ring

/-- Even a single pass over all $2^{2n}$ grid points is not $O(2^n \log(2^n) + 2^n \log(2^n))$ as
$n \to \infty$. -/
theorem erratum_directDFT2DSingleCost_not_isBigO_paperFFTFormula :
    ¬ ((fun n : ℕ ↦ (directDFT2DSingleCost n n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ paperFFTFormula n n)) := by
  refine not_isBigO_of_isLittleO_eventually_pos erratum_paperFFTFormula_sublinear_in_gridSize ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  rw [directDFT2DSingleCost_eq_two_pow]; exact Nat.cast_pos.mpr (Nat.two_pow_pos (n + n))

/-- The genuine row-column 2D FFT operation count $(2n) 2^{2n}$ is not
$O(2^n \log(2^n) + 2^n \log(2^n))$ as $n \to \infty$. -/
theorem erratum_fft2DRowColCost_not_isBigO_paperFFTFormula :
    ¬ ((fun n : ℕ ↦ (fft2DRowColCost n n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ paperFFTFormula n n)) := by
  intro hbig
  have hle : (fun n : ℕ ↦ (directDFT2DSingleCost n n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (fft2DRowColCost n n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast (by
      rw [directDFT2DSingleCost_eq_two_pow, fft2DRowColCost_def]
      exact Nat.le_mul_of_pos_left _ (by omega) :
      directDFT2DSingleCost n n ≤ fft2DRowColCost n n)
  exact erratum_directDFT2DSingleCost_not_isBigO_paperFFTFormula (hle.trans hbig)

/-- Evaluating all $2^{2n}$ double sums (`directDFT2DFullCost n n = 2^{4n}`) is not
$O(\mathrm{directDFT2DSingleCost}\,n\,n) = O(2^{2n})$ as $n \to \infty$. -/
theorem erratum_directDFT2DFullCost_not_isBigO_singleCost :
    ¬ ((fun n : ℕ ↦ (directDFT2DFullCost n n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (directDFT2DSingleCost n n : ℝ))) := by
  have hlittle : (fun n : ℕ ↦ (directDFT2DSingleCost n n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (directDFT2DFullCost n n : ℝ)) := by
    refine isLittleO_of_eventually_le_div_nat (C := 1)
      (fun n ↦ Nat.cast_nonneg _) (fun n ↦ Nat.cast_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 10] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_le_pow : n ≤ 2 ^ (n + n) := by
      have h1 : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
      have h2 : 2 ^ n ≤ 2 ^ (n + n) := Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans h1 (le_trans (nat_cube_le_two_pow hn) h2)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hn_pos]
    exact_mod_cast (by
      rw [directDFT2DSingleCost_eq_two_pow, directDFT2DFullCost_def, mul_comm]
      exact Nat.mul_le_mul_right (2 ^ (n + n)) hn_le_pow :
      directDFT2DSingleCost n n * n ≤ directDFT2DFullCost n n)
  refine not_isBigO_of_isLittleO_eventually_pos hlittle ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  rw [directDFT2DFullCost_eq_two_pow]; exact Nat.cast_pos.mpr (Nat.two_pow_pos _)

/-- Repaired exponential quantum-to-classical gate separation along all
$(n, m) \in \mathbb{N} \times \mathbb{N}$:
$\mathrm{qft2DGateCount}(n, m) = o(\mathrm{fft2DRowColCost}(n, m))$ along `Filter.atTop`. -/
theorem qft2DGateCount_isLittleO_fft2DRowColCost :
    (fun p : ℕ × ℕ ↦ (qft2DGateCount p.1 p.2 : ℝ)) =o[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (fft2DRowColCost p.1 p.2 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  let M : ℕ := max N 10
  filter_upwards [Filter.eventually_ge_atTop (M, M)] with p hp
  have hp1 : M ≤ p.1 := hp.1
  have hp2 : M ≤ p.2 := hp.2
  have hs10 : 10 ≤ p.1 + p.2 := by omega
  have hsN : N < p.1 + p.2 := by omega
  have hs1 : (1 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.1 + p.2)
  have h1c : 1 ≤ c * ((p.1 + p.2 : ℕ) : ℝ) := by
    have h1 : 1 / c < ((p.1 + p.2 : ℕ) : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr (le_of_lt hsN))
    have h2 : 1 < ((p.1 + p.2 : ℕ) : ℝ) * c := (div_lt_iff₀ hc).mp h1
    linarith
  have hgate : (qft2DGateCount p.1 p.2 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) ^ 2 := by
    have hsq : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ ((p.1 : ℝ) + (p.2 : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    push_cast; exact (qft2DGateCount_le_sq_add_sq p.1 p.2).trans hsq
  have hcube : ((p.1 + p.2 : ℕ) : ℝ) ^ 3 ≤ (2 : ℝ) ^ (p.1 + p.2) := by
    exact_mod_cast nat_cube_le_two_pow hs10
  have hpow_le : (2 : ℝ) ^ (p.1 + p.2) ≤ ((p.1 + p.2 : ℕ) : ℝ) * (2 : ℝ) ^ (p.1 + p.2) :=
    le_mul_of_one_le_left (by positivity) hs1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    fft2DRowColCost_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (qft2DGateCount p.1 p.2 : ℝ)
      ≤ ((p.1 + p.2 : ℕ) : ℝ) ^ 2 := hgate
    _ = 1 * ((p.1 + p.2 : ℕ) : ℝ) ^ 2 := (one_mul _).symm
    _ ≤ (c * ((p.1 + p.2 : ℕ) : ℝ)) * ((p.1 + p.2 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h1c (sq_nonneg _)
    _ = c * ((p.1 + p.2 : ℕ) : ℝ) ^ 3 := by ring
    _ ≤ c * (2 : ℝ) ^ (p.1 + p.2) := mul_le_mul_of_nonneg_left hcube (le_of_lt hc)
    _ ≤ c * (((p.1 + p.2 : ℕ) : ℝ) * (2 : ℝ) ^ (p.1 + p.2)) :=
        mul_le_mul_of_nonneg_left hpow_le (le_of_lt hc)

/-- Repaired classical FFT-to-direct-DFT separation along all
$(n, m) \in \mathbb{N} \times \mathbb{N}$:
$\mathrm{fft2DRowColCost}(n, m) = o(\mathrm{directDFT2DFullCost}(n, m))$ along `Filter.atTop`. -/
theorem fft2DRowColCost_isLittleO_directDFT2DFullCost :
    (fun p : ℕ × ℕ ↦ (fft2DRowColCost p.1 p.2 : ℝ)) =o[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (directDFT2DFullCost p.1 p.2 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  let M : ℕ := max N 10
  filter_upwards [Filter.eventually_ge_atTop (M, M)] with p hp
  have hp1 : M ≤ p.1 := hp.1
  have hp2 : M ≤ p.2 := hp.2
  have hs10 : 10 ≤ p.1 + p.2 := by omega
  have hsN : N < p.1 + p.2 := by omega
  have h1c : 1 ≤ c * ((p.1 + p.2 : ℕ) : ℝ) := by
    have h1 : 1 / c < ((p.1 + p.2 : ℕ) : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr (le_of_lt hsN))
    have h2 : 1 < ((p.1 + p.2 : ℕ) : ℝ) * c := (div_lt_iff₀ hc).mp h1
    linarith
  have hsq_pow : ((p.1 + p.2 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (p.1 + p.2) := by
    have hnat : (p.1 + p.2) ^ 2 ≤ 2 ^ (p.1 + p.2) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)) (nat_cube_le_two_pow hs10)
    exact_mod_cast hnat
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    fft2DRowColCost_def, directDFT2DFullCost_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  calc ((p.1 + p.2 : ℕ) : ℝ) * (2 : ℝ) ^ (p.1 + p.2)
      = 1 * (((p.1 + p.2 : ℕ) : ℝ) * (2 : ℝ) ^ (p.1 + p.2)) := (one_mul _).symm
    _ ≤ (c * ((p.1 + p.2 : ℕ) : ℝ)) * (((p.1 + p.2 : ℕ) : ℝ) * (2 : ℝ) ^ (p.1 + p.2)) :=
        mul_le_mul_of_nonneg_right h1c (by positivity)
    _ = c * (((p.1 + p.2 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (p.1 + p.2)) := by ring
    _ ≤ c * ((2 : ℝ) ^ (p.1 + p.2) * (2 : ℝ) ^ (p.1 + p.2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_pow (by positivity)) (le_of_lt hc)

/-- Repaired exponential quantum-to-classical gate separation along square grids:
$\mathrm{qft2DGateCount}(n, n) = o(\mathrm{fft2DRowColCost}(n, n))$ as $n \to \infty$. -/
theorem qft2DGateCount_diag_isLittleO_fft2DRowColCost :
    (fun n : ℕ ↦ (qft2DGateCount n n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (fft2DRowColCost n n : ℝ)) := by
  refine isLittleO_of_eventually_le_div_nat (C := 1)
    (fun n ↦ Nat.cast_nonneg _) (fun n ↦ Nat.cast_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 10] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hgate : (qft2DGateCount n n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    linarith [qft2DGateCount_le_sq_add_sq n n]
  have hcube : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (n + n) := by
    have hnat : n ^ 3 ≤ 2 ^ (n + n) :=
      le_trans (nat_cube_le_two_pow hn) (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast hnat
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hn_pos]
  calc (qft2DGateCount n n : ℝ) * (n : ℝ)
      ≤ (2 * (n : ℝ) ^ 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hgate (Nat.cast_nonneg n)
    _ = 2 * (n : ℝ) ^ 3 := by ring
    _ ≤ ((n + n : ℕ) : ℝ) * (2 : ℝ) ^ (n + n) := by
        have h2n : (2 : ℝ) ≤ ((n + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + n)
        exact mul_le_mul h2n hcube (by positivity) (by positivity)
    _ = (fft2DRowColCost n n : ℝ) := by rw [fft2DRowColCost_def]; push_cast; ring

/-- Repaired classical FFT-to-direct-DFT separation along square grids:
$\mathrm{fft2DRowColCost}(n, n) = o(\mathrm{directDFT2DFullCost}(n, n))$ as $n \to \infty$. -/
theorem fft2DRowColCost_diag_isLittleO_directDFT2DFullCost :
    (fun n : ℕ ↦ (fft2DRowColCost n n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (directDFT2DFullCost n n : ℝ)) := by
  refine isLittleO_of_eventually_le_div_nat (C := 1)
    (fun n ↦ Nat.cast_nonneg _) (fun n ↦ Nat.cast_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 10] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_pow : (n + n) * n ≤ 2 ^ (n + n) := by
    have h1 : (n + n) * n ≤ n ^ 3 := by
      calc (n + n) * n = 2 * (n * n) := by ring
        _ ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) (by omega)
        _ = n ^ 3 := by ring
    have h2 : 2 ^ n ≤ 2 ^ (n + n) := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans h1 (le_trans (nat_cube_le_two_pow hn) h2)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hn_pos]
  exact_mod_cast (by
    rw [fft2DRowColCost_def, directDFT2DFullCost_def]
    calc (n + n) * 2 ^ (n + n) * n = ((n + n) * n) * 2 ^ (n + n) := by ring
      _ ≤ 2 ^ (n + n) * 2 ^ (n + n) := Nat.mul_le_mul_right _ h2n_pow :
    fft2DRowColCost n n * n ≤ directDFT2DFullCost n n)

end Papers.arxiv_2506_07743
