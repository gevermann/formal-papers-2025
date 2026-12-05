module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Poggioni, Didier Clamond, Yves
   D'Angelo, "A new class of finite difference methods: The zigzag schemes", arXiv:2505.17969
   (v1), https://arxiv.org/abs/2505.17969v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Basic.Complex.Basic
public import PaperLib.NumericalAnalysis.FiniteDifference.CentralDifference

import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Classical Centred, Staggered Centred, and Forward/Backward Finite Difference Schemes

Formalization of the classical centred, staggered centred, and forward/backward finite difference
operators, stencil weights, Lanczos $\sigma$-factors, high-order `log1p` weight identities, and
large-order asymptotic behavior from Sections 2 and 3 of Poggioni, Clamond, and D'Angelo
(`arXiv:2505.17969v1`).

## Main declarations

* `Papers.arxiv_2505_17969.centredCoeff`, `Papers.arxiv_2505_17969.centredCoeffInf`,
  `Papers.arxiv_2505_17969.tendsto_centredCoeff`: $2N$-th order collocated centred finite
  difference weights $C_N^j$ and their infinite-order limit $C_\infty^j = 2 (-1)^{j+1}$.
* `Papers.arxiv_2505_17969.centredDiff1`, `Papers.arxiv_2505_17969.centredDiff2`: collocated
  centred finite difference approximations of $f'$ and $f''$ on a uniform grid of step $\Delta x$,
  linked at $N = 1$ to `CentralDifference.centralDiff1` and `CentralDifference.centralDiff2`.
* `Papers.arxiv_2505_17969.staggeredCentredCoeff`,
  `Papers.arxiv_2505_17969.staggeredCentredCoeffInf`,
  `Papers.arxiv_2505_17969.tendsto_staggeredCentredCoeff`,
  `Papers.arxiv_2505_17969.tendsto_staggeredCentredCoeffInf`,
  `Papers.arxiv_2505_17969.staggeredCentredDiff1`: staggered centred weights $\breve{C}_N^j$,
  their Wallis-product limit $\breve{C}_\infty^j = 4(-1)^{j+1}/((2j-1)\pi)$, large-$j$ decay
  $\breve{C}_\infty^j \to 0$, and staggered first derivative operator.
* `Papers.arxiv_2505_17969.nyquistWavenumber`, `Papers.arxiv_2505_17969.centredSigma`,
  `Papers.arxiv_2505_17969.centredDiff1_exp_I`, `Papers.arxiv_2505_17969.centredDiff2_exp_I`,
  `Papers.arxiv_2505_17969.centredSigma_neg`, `Papers.arxiv_2505_17969.centredSigma_zero`,
  `Papers.arxiv_2505_17969.centredSigma_nyquist`, `Papers.arxiv_2505_17969.centredDiffEven`,
  `Papers.arxiv_2505_17969.centredDiffOdd`, `Papers.arxiv_2505_17969.centredDiffEven_one_eq`,
  `Papers.arxiv_2505_17969.centredDiffOdd_zero_eq`,
  `Papers.arxiv_2505_17969.centredDiffEven_exp_I`,
  `Papers.arxiv_2505_17969.centredDiffOdd_exp_I`: Lanczos centred $\sigma$-factor
  $\sigma_c(k,N)$, Fourier mode action, evenness, consistency $\sigma_c(0,N) = 1$, Nyquist
  vanishing $\sigma_c(k_{\max},N) = 0$, and higher-order even/odd collocated centred derivative
  operators and pure-frequency formulas.
* `Papers.arxiv_2505_17969.centredFactorialRatio_eq_prod`,
  `Papers.arxiv_2505_17969.centredFactorialRatio_eq_exp_sum_log1p`,
  `Papers.arxiv_2505_17969.centredFactorialRatio_eq_exp_gamma`: product, `log1p`, and $\Gamma$
  representations of $(N!)^2 / ((N+j)!(N-j)!)$ for overflow-free high-order weight computation.
* `Papers.arxiv_2505_17969.forwardCoeff`, `Papers.arxiv_2505_17969.forwardDiff1`,
  `Papers.arxiv_2505_17969.backwardDiff1`, `Papers.arxiv_2505_17969.forwardDiff2`,
  `Papers.arxiv_2505_17969.backwardDiff2`, `Papers.arxiv_2505_17969.forwardBackwardSigma`,
  `Papers.arxiv_2505_17969.forwardDiff1_exp_I`, `Papers.arxiv_2505_17969.backwardDiff1_exp_I`,
  `Papers.arxiv_2505_17969.tendsto_abs_forwardCoeff_div`: $N$-th order forward/backward
  finite difference weights $D_N^j$, $\sigma$-factors $\sigma_{\mathrm{F/B}}(k,N)$, Fourier mode
  action, symmetry and consistency properties, and factorial growth $|D_N^j| \sim N^j / j!$ as
  $N \to \infty$.

## Source correspondence

`zigzag.tex` (`arXiv:2505.17969v1`):
* Section 2.1: `centredCoeff`, `centredCoeffInf`, `tendsto_centredCoeff`, `centredDiff1`,
  `centredDiff2`.
* Section 2.2: `staggeredCentredCoeff`, `staggeredCentredCoeffInf`,
  `tendsto_staggeredCentredCoeff`, `tendsto_staggeredCentredCoeffInf`, `staggeredCentredDiff1`.
* Section 2.3: `nyquistWavenumber`, `centredSigma`, `centredDiff1_exp_I`,
  `centredDiff2_exp_I`, `centredSigma_neg`, `centredSigma_zero`, `centredSigma_nyquist`,
  `centredDiffEven`, `centredDiffOdd`, `centredDiffEven_one_eq`, `centredDiffOdd_zero_eq`,
  `centredDiffEven_exp_I`, `centredDiffOdd_exp_I`.
* Section 2.4: `centredFactorialRatio_eq_prod`,
  `centredFactorialRatio_eq_exp_sum_log1p`, `centredFactorialRatio_eq_exp_gamma`.
* Section 3: `forwardCoeff`, `forwardDiff1`,
  `backwardDiff1`, `forwardDiff2`, `backwardDiff2`, `forwardBackwardSigma`, `forwardDiff1_exp_I`,
  `backwardDiff1_exp_I`, `forwardBackwardSigma_neg`, `forwardBackwardSigma_zero`,
  `forwardBackwardSigma_two_nyquist`, `re_forwardBackwardSigma_nyquist`,
  `tendsto_abs_forwardCoeff_div`.

## Formalization Notes

None in Sections 2–3.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2505_17969

private lemma tendsto_finset_prod_one {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun N ↦ ∏ i ∈ s, f i N) atTop (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hmul := (hf a (mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
    rw [one_mul] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [prod_insert ha]

/-! ### Section 2.1: Classical Centred Finite Differences -/

/-- The $2N$-th order collocated centred finite difference coefficient
`C_N^j = 2 (-1)^(j + 1) (N!)^2 / ((N + j)! (N - j)!)` for `j ≤ N` (and `0` for `N < j`). -/
noncomputable def centredCoeff (N j : ℕ) : ℝ :=
  if j ≤ N then
    2 * (-1 : ℝ) ^ (j + 1) * ((Nat.factorial N : ℝ) ^ 2) /
      ((Nat.factorial (N + j) : ℝ) * (Nat.factorial (N - j) : ℝ))
  else 0

/-- Definitional unfolding of `centredCoeff`. -/
lemma centredCoeff_def (N j : ℕ) :
    centredCoeff N j =
      if j ≤ N then
        2 * (-1 : ℝ) ^ (j + 1) * ((Nat.factorial N : ℝ) ^ 2) /
          ((Nat.factorial (N + j) : ℝ) * (Nat.factorial (N - j) : ℝ))
      else 0 := rfl

/-- Evaluation of `centredCoeff N j` when `j ≤ N`. -/
lemma centredCoeff_of_le {N j : ℕ} (hj : j ≤ N) :
    centredCoeff N j =
      2 * (-1 : ℝ) ^ (j + 1) * ((Nat.factorial N : ℝ) ^ 2) /
        ((Nat.factorial (N + j) : ℝ) * (Nat.factorial (N - j) : ℝ)) := by
  simp [centredCoeff, hj]

/-- The infinite-order centred finite difference coefficient `C_∞^j = 2 (-1)^(j + 1)`. -/
def centredCoeffInf (j : ℕ) : ℝ :=
  2 * (-1 : ℝ) ^ (j + 1)

/-- Definitional unfolding of `centredCoeffInf`. -/
lemma centredCoeffInf_def (j : ℕ) : centredCoeffInf j = 2 * (-1 : ℝ) ^ (j + 1) := rfl

private lemma tendsto_nat_add_div_add (a b : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N + a : ℕ) : ℝ) / ((N + b : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (a : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (a : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have h2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (b : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (b : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hdiv := h1.div h2 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Pi.div_apply]
  push_cast
  field_simp [hN0]

private lemma tendsto_nat_sub_add_div_add (j l : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N - j + l : ℕ) : ℝ) / ((N + l : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + ((l : ℝ) - (j : ℝ)) / (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ ((l : ℝ) - (j : ℝ)) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have h2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (l : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (l : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hdiv := h1.div h2 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]
  rw [Nat.cast_add, Nat.cast_sub (by omega : j ≤ N)]
  push_cast
  field_simp [hN0]
  ring

private lemma prod_Icc_add_eq_factorial_div (N j : ℕ) :
    (∏ l ∈ Icc 1 j, ((N + l : ℕ) : ℝ)) =
      (Nat.factorial (N + j) : ℝ) / (Nat.factorial N : ℝ) := by
  induction j with
  | zero =>
    simp only [Icc_eq_empty_of_lt zero_lt_one, prod_empty, Nat.add_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, prod_insert (by simp), ih]
    have hadd : N + (k + 1) = (N + k) + 1 := by omega
    rw [hadd, Nat.factorial_succ]
    have hp : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hp]

private lemma prod_Icc_sub_eq_factorial_div (M j : ℕ) (hj : j ≤ M) :
    (∏ l ∈ Icc 1 j, ((M - j + l : ℕ) : ℝ)) =
      (Nat.factorial M : ℝ) / (Nat.factorial (M - j) : ℝ) := by
  induction j generalizing M with
  | zero =>
    simp only [Nat.sub_zero, Icc_eq_empty_of_lt zero_lt_one, prod_empty]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : k + 1 ∉ Icc 1 k := by simp only [mem_Icc]; omega
    rw [hIcc, prod_insert hnotmem]
    have hcongr :
        (∏ l ∈ Icc 1 k, ((M - (k + 1) + l : ℕ) : ℝ)) =
          ∏ l ∈ Icc 1 k, (((M - 1) - k + l : ℕ) : ℝ) := by
      refine prod_congr rfl fun l hl ↦ ?_
      obtain ⟨hl1, hlk⟩ := mem_Icc.mp hl
      congr 1
      have hlt : k + 1 ≤ M := hj
      omega
    rw [hcongr, ih (M - 1) (by omega)]
    have htop : M - (k + 1) + (k + 1) = M := by omega
    have hsub1 : M - 1 - k = M - (k + 1) := by omega
    have hsubM : M = (M - 1) + 1 := by omega
    have hfac : (Nat.factorial M : ℝ) = (((M - 1 : ℕ) : ℝ) + 1) * (Nat.factorial (M - 1) : ℝ) := by
      conv_lhs => rw [hsubM, Nat.factorial_succ]
      push_cast; ring
    have hcastM : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hsubM
    rw [htop, hsub1, hfac, hcastM]
    have hp2 : (Nat.factorial (M - (k + 1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hp2]

private lemma factorial_sq_div_eq_prod {N j : ℕ} (hj : j ≤ N) :
    ((Nat.factorial N : ℝ) ^ 2) /
      ((Nat.factorial (N + j) : ℝ) * (Nat.factorial (N - j) : ℝ)) =
      ∏ l ∈ Icc 1 j, (((N - j + l : ℕ) : ℝ) / ((N + l : ℕ) : ℝ)) := by
  rw [prod_div_distrib, prod_Icc_sub_eq_factorial_div N j hj, prod_Icc_add_eq_factorial_div N j]
  have hp1 : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp2 : (Nat.factorial (N + j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp3 : (Nat.factorial (N - j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hp1, hp2, hp3]

/-- As the order parameter `N → ∞`, each centred finite difference coefficient `C_N^j` converges
to `C_∞^j = 2 (-1)^(j + 1)`. -/
theorem tendsto_centredCoeff (j : ℕ) :
    Tendsto (fun N ↦ centredCoeff N j) atTop (𝓝 (centredCoeffInf j)) := by
  have hprod :
      Tendsto (fun N ↦ ∏ l ∈ Icc 1 j, (((N - j + l : ℕ) : ℝ) / ((N + l : ℕ) : ℝ)))
        atTop (𝓝 1) :=
    tendsto_finset_prod_one (Icc 1 j) _ fun l _ ↦ tendsto_nat_sub_add_div_add j l
  have hmul :
      Tendsto (fun N ↦ centredCoeffInf j *
        ∏ l ∈ Icc 1 j, (((N - j + l : ℕ) : ℝ) / ((N + l : ℕ) : ℝ)))
        atTop (𝓝 (centredCoeffInf j)) := by
    simpa only [mul_one] using tendsto_const_nhds.mul hprod
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop j] with N hN
  rw [centredCoeff_of_le hN, centredCoeffInf_def, ← factorial_sq_div_eq_prod hN]
  ring

/-- The $2N$-th order collocated centred finite difference approximation of `f'` at node `x` with
grid spacing `dx`: `∑_{j=1}^N C_N^j (f(x + j dx) - f(x - j dx)) / (2 j dx)`. -/
noncomputable def centredDiff1 (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (centredCoeff N j : ℂ) * (f (x + (j : ℝ) * dx) - f (x - (j : ℝ) * dx)) /
      (2 * (j : ℂ) * (dx : ℂ))

/-- Definitional unfolding of `centredDiff1`. -/
lemma centredDiff1_def (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    centredDiff1 N dx f x =
      ∑ j ∈ Icc 1 N,
        (centredCoeff N j : ℂ) * (f (x + (j : ℝ) * dx) - f (x - (j : ℝ) * dx)) /
          (2 * (j : ℂ) * (dx : ℂ)) := rfl

/-- The $2N$-th order collocated centred finite difference approximation of `f''` at node `x` with
grid spacing `dx`: `∑_{j=1}^N C_N^j (f(x + j dx) - 2 f(x) + f(x - j dx)) / (j dx)^2`. -/
noncomputable def centredDiff2 (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (centredCoeff N j : ℂ) * (f (x + (j : ℝ) * dx) - 2 * f x + f (x - (j : ℝ) * dx)) /
      (((j : ℂ) * (dx : ℂ)) ^ 2)

/-- Definitional unfolding of `centredDiff2`. -/
lemma centredDiff2_def (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    centredDiff2 N dx f x =
      ∑ j ∈ Icc 1 N,
        (centredCoeff N j : ℂ) * (f (x + (j : ℝ) * dx) - 2 * f x + f (x - (j : ℝ) * dx)) /
          (((j : ℂ) * (dx : ℂ)) ^ 2) := rfl

/-- At `N = 1`, `centredDiff1 1 dx f x` agrees with `CentralDifference.centralDiff1 f x dx`. -/
theorem centredDiff1_one_eq_centralDiff1 (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    centredDiff1 1 dx f x = CentralDifference.centralDiff1 f x dx := by
  have hc1 : centredCoeff 1 1 = 1 := by
    rw [centredCoeff_of_le le_rfl]
    norm_num [Nat.factorial]
  simp only [centredDiff1_def, Icc_self, sum_singleton, hc1, Complex.ofReal_one, one_mul,
    Nat.cast_one, CentralDifference.centralDiff1_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- At `N = 1`, `centredDiff2 1 dx f x` agrees with `CentralDifference.centralDiff2 f x dx`. -/
theorem centredDiff2_one_eq_centralDiff2 (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    centredDiff2 1 dx f x = CentralDifference.centralDiff2 f x dx := by
  have hc1 : centredCoeff 1 1 = 1 := by
    rw [centredCoeff_of_le le_rfl]
    norm_num [Nat.factorial]
  simp only [centredDiff2_def, Icc_self, sum_singleton, hc1, Complex.ofReal_one, one_mul,
    Nat.cast_one, CentralDifference.centralDiff2_apply, Complex.ofReal_pow]

/-! ### Section 2.2: Staggered Centred Finite Differences -/

/-- The $2N$-th order staggered centred finite difference coefficient
`\breve{C}_N^j = (-1)^(j + 1) 4^(1 - 2N) (2N)!^2 / ((2j - 1) N!^2 (N + j - 1)! (N - j)!)`
for `1 ≤ j ≤ N` (and `0` otherwise). -/
noncomputable def staggeredCentredCoeff (N j : ℕ) : ℝ :=
  if 1 ≤ j ∧ j ≤ N then
    (-1 : ℝ) ^ (j + 1) * (4 : ℝ) ^ ((1 : ℤ) - 2 * (N : ℤ)) *
      ((Nat.factorial (2 * N) : ℝ) ^ 2) /
      (((2 * j - 1 : ℕ) : ℝ) * ((Nat.factorial N : ℝ) ^ 2) *
        (Nat.factorial (N + j - 1) : ℝ) * (Nat.factorial (N - j) : ℝ))
  else 0

/-- Definitional unfolding of `staggeredCentredCoeff`. -/
lemma staggeredCentredCoeff_def (N j : ℕ) :
    staggeredCentredCoeff N j =
      if 1 ≤ j ∧ j ≤ N then
        (-1 : ℝ) ^ (j + 1) * (4 : ℝ) ^ ((1 : ℤ) - 2 * (N : ℤ)) *
          ((Nat.factorial (2 * N) : ℝ) ^ 2) /
          (((2 * j - 1 : ℕ) : ℝ) * ((Nat.factorial N : ℝ) ^ 2) *
            (Nat.factorial (N + j - 1) : ℝ) * (Nat.factorial (N - j) : ℝ))
      else 0 := rfl

/-- The infinite-order staggered centred coefficient `\breve{C}_∞^j = 4 (-1)^(j + 1) / ((2j - 1) π)`
for `1 ≤ j` (and `0` at `j = 0`). -/
noncomputable def staggeredCentredCoeffInf (j : ℕ) : ℝ :=
  if 1 ≤ j then 4 * (-1 : ℝ) ^ (j + 1) / (((2 * j - 1 : ℕ) : ℝ) * Real.pi) else 0

/-- Definitional unfolding of `staggeredCentredCoeffInf`. -/
lemma staggeredCentredCoeffInf_def (j : ℕ) :
    staggeredCentredCoeffInf j =
      if 1 ≤ j then 4 * (-1 : ℝ) ^ (j + 1) / (((2 * j - 1 : ℕ) : ℝ) * Real.pi) else 0 := rfl

/-- The $2N$-th order staggered centred finite difference approximation of `f'` at `x`:
`∑_{j=1}^N \breve{C}_N^j (f(x + (j - 1/2) dx) - f(x - (j - 1/2) dx)) / ((2j - 1) dx)`. -/
noncomputable def staggeredCentredDiff1 (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (staggeredCentredCoeff N j : ℂ) *
      (f (x + ((j : ℝ) - 1 / 2) * dx) - f (x - ((j : ℝ) - 1 / 2) * dx)) /
      (((2 * j - 1 : ℕ) : ℂ) * (dx : ℂ))

/-- Definitional unfolding of `staggeredCentredDiff1`. -/
lemma staggeredCentredDiff1_def (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    staggeredCentredDiff1 N dx f x =
      ∑ j ∈ Icc 1 N,
        (staggeredCentredCoeff N j : ℂ) *
          (f (x + ((j : ℝ) - 1 / 2) * dx) - f (x - ((j : ℝ) - 1 / 2) * dx)) /
          (((2 * j - 1 : ℕ) : ℂ) * (dx : ℂ)) := rfl

private lemma tendsto_wallis_inv :
    Tendsto (fun N : ℕ ↦
      ((Nat.factorial (2 * N) : ℝ) ^ 2 * ((2 * N + 1 : ℕ) : ℝ)) /
        ((4 : ℝ) ^ (2 * N) * ((Nat.factorial N : ℝ) ^ 4)))
      atTop (𝓝 (2 / Real.pi)) := by
  have hW := Real.Wallis.tendsto_W_nhds_pi_div_two
  have hpi : Real.pi / 2 ≠ 0 := div_ne_zero Real.pi_ne_zero two_ne_zero
  have hinv := hW.inv₀ hpi
  rw [inv_div] at hinv
  refine hinv.congr fun N ↦ ?_
  rw [Real.Wallis.W_eq_factorial_ratio N]
  have h4 : (2 : ℝ) ^ (4 * N) = (4 : ℝ) ^ (2 * N) := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, ← pow_mul]
    ring_nf
  push_cast
  rw [h4, inv_div]

/-- As `N → ∞`, each staggered centred finite difference coefficient `\breve{C}_N^j` converges
to `\breve{C}_∞^j = 4 (-1)^(j + 1) / ((2j - 1) π)`. -/
theorem tendsto_staggeredCentredCoeff (j : ℕ) :
    Tendsto (fun N ↦ staggeredCentredCoeff N j) atTop (𝓝 (staggeredCentredCoeffInf j)) := by
  by_cases hj0 : j = 0
  · subst hj0
    simp [staggeredCentredCoeff, staggeredCentredCoeffInf]
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    have hprod_j :
        Tendsto (fun N : ℕ ↦
          (((Nat.factorial N : ℝ) ^ 2) /
            ((Nat.factorial (N + j - 1) : ℝ) * (Nat.factorial (N - j) : ℝ))) /
            ((2 * N + 1 : ℕ) : ℝ))
          atTop (𝓝 (1 / 2)) := by
      have hfac_lim :
          Tendsto (fun N ↦ ∏ l ∈ Icc 1 j, (((N - j + l : ℕ) : ℝ) / ((N + l : ℕ) : ℝ)))
            atTop (𝓝 1) :=
        tendsto_finset_prod_one (Icc 1 j) _ fun l _ ↦ tendsto_nat_sub_add_div_add j l
      have hhalf :
          Tendsto (fun N : ℕ ↦ ((N + j : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ))
            atTop (𝓝 (1 / 2)) := by
        have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (j : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun N : ℕ ↦ (j : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
          simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
        have h2 : Tendsto (fun N : ℕ ↦ (2 : ℝ) + (1 : ℝ) / (N : ℝ)) atTop (𝓝 2) := by
          have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
          simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add h0
        have hd := h1.div h2 two_ne_zero
        refine hd.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        simp only [Pi.div_apply]
        push_cast
        field_simp [hN0]
      have hcomb := hfac_lim.mul hhalf
      rw [one_mul] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop j] with N hN
      rw [← factorial_sq_div_eq_prod hN]
      have hidx : N + j = (N + j - 1) + 1 := by omega
      have hfac_nj : (Nat.factorial (N + j) : ℝ) =
          (((N + j - 1 : ℕ) : ℝ) + 1) * (Nat.factorial (N + j - 1) : ℝ) := by
        conv_lhs => rw [hidx, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac_nj]
      have hp1 : (Nat.factorial (N + j - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2 : (Nat.factorial (N - j) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp3 : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp4 : (((N + j - 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hcast_nj : ((N + j : ℕ) : ℝ) = ((N + j - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hidx
      rw [hcast_nj]
      field_simp [hp1, hp2, hp3, hp4]
    have hmain := (tendsto_const_nhds (x := 4 * (-1 : ℝ) ^ (j + 1) / ((2 * j - 1 : ℕ) : ℝ))).mul
      (tendsto_wallis_inv.mul hprod_j)
    have hlim_eq :
        4 * (-1 : ℝ) ^ (j + 1) / ((2 * j - 1 : ℕ) : ℝ) * ((2 / Real.pi) * (1 / 2)) =
          staggeredCentredCoeffInf j := by
      simp only [staggeredCentredCoeffInf_def, hj1, ↓reduceIte]
      field_simp [Real.pi_ne_zero]
    rw [hlim_eq] at hmain
    refine hmain.congr' ?_
    filter_upwards [eventually_ge_atTop j] with N hN
    simp only [staggeredCentredCoeff_def, hj1, hN, and_self, ↓reduceIte]
    have h4pow : (4 : ℝ) ^ ((1 : ℤ) - 2 * (N : ℤ)) = 4 / (4 : ℝ) ^ (2 * N) := by
      rw [zpow_sub₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one, ← zpow_natCast]
      norm_cast
    rw [h4pow]
    have hp1 : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp2 : (Nat.factorial (N + j - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp3 : (Nat.factorial (N - j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp4 : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp5 : ((2 * j - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < 2 * j - 1 := by omega
      exact Nat.cast_ne_zero.mpr this.ne'
    have hp6 : (4 : ℝ) ^ (2 * N) ≠ 0 := by positivity
    field_simp [hp1, hp2, hp3, hp4, hp5, hp6]

/-- As the stencil index `j → ∞`, the infinite-order staggered centred finite difference
coefficients decay to zero: `\breve{C}_∞^j → 0`. -/
theorem tendsto_staggeredCentredCoeffInf :
    Tendsto staggeredCentredCoeffInf atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 4 / Real.pi)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop 1] with j hj
  simp only [staggeredCentredCoeffInf_def, hj, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    Nat.abs_cast, abs_of_pos Real.pi_pos]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_ge : (j : ℝ) * Real.pi ≤ ((2 * j - 1 : ℕ) : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * j - 1)) Real.pi_pos.le
  rw [div_div, mul_comm Real.pi]
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hj_pos Real.pi_pos) hden_ge

/-! ### Section 2.3: Relation to Lanczos' $\sigma$-Factors -/

/-- The Nyquist wavenumber `k_max = π / Δx` associated with uniform grid spacing `Δx`. -/
noncomputable def nyquistWavenumber (dx : ℝ) : ℝ := Real.pi / dx

/-- Definitional unfolding of `nyquistWavenumber`. -/
lemma nyquistWavenumber_def (dx : ℝ) : nyquistWavenumber dx = Real.pi / dx := rfl

/-- The Lanczos centred $\sigma$-factor of order $2N$:
`\sigma_c(k, N) = ∑_{j=1}^N C_N^j \mathrm{sinc}(j \pi k / k_{\max})`. -/
noncomputable def centredSigma (kmax k : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 N, centredCoeff N j * Real.sinc ((j : ℝ) * Real.pi * k / kmax)

/-- Definitional unfolding of `centredSigma`. -/
lemma centredSigma_def (kmax k : ℝ) (N : ℕ) :
    centredSigma kmax k N =
      ∑ j ∈ Icc 1 N, centredCoeff N j * Real.sinc ((j : ℝ) * Real.pi * k / kmax) := rfl

/-- Symmetry of the centred $\sigma$-factor: `\sigma_c(-k, N) = \sigma_c(k, N)`. -/
theorem centredSigma_neg (kmax k : ℝ) (N : ℕ) :
    centredSigma kmax (-k) N = centredSigma kmax k N := by
  simp only [centredSigma_def, mul_neg, neg_div, Real.sinc_neg]

/-- Nyquist vanishing of the centred $\sigma$-factor: `\sigma_c(k_{\max}, N) = 0`
for `k_{\max} ≠ 0`. -/
theorem centredSigma_nyquist {kmax : ℝ} (hkmax : kmax ≠ 0) (N : ℕ) :
    centredSigma kmax kmax N = 0 := by
  simp only [centredSigma_def]
  refine sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have harg : (j : ℝ) * Real.pi * kmax / kmax = (j : ℝ) * Real.pi :=
    mul_div_cancel_right₀ _ hkmax
  rw [harg, Real.sinc_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero),
    Real.sin_nat_mul_pi, zero_div, mul_zero]

private lemma sum_centredCoeff_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Icc 1 N, centredCoeff N j = 1 := by
  have hfact : ∀ j ∈ Icc 1 N,
      centredCoeff N j * ((Nat.factorial (2 * N) : ℝ) / ((Nat.factorial N : ℝ) ^ 2)) =
        2 * (-1 : ℝ) ^ (j + 1) * (Nat.choose (2 * N) (N + j) : ℝ) := by
    intro j hj
    have hjN : j ≤ N := (mem_Icc.mp hj).2
    rw [centredCoeff_of_le hjN, Nat.choose_eq_factorial_div_factorial (by omega)]
    have hdiv :
        ((Nat.factorial (2 * N) /
          (Nat.factorial (N + j) * Nat.factorial (2 * N - (N + j))) : ℕ) : ℝ) =
        (Nat.factorial (2 * N) : ℝ) /
          ((Nat.factorial (N + j) : ℝ) * (Nat.factorial (N - j) : ℝ)) := by
      rw [Nat.cast_div
        (Nat.factorial_mul_factorial_dvd_factorial (by omega : N + j ≤ 2 * N))
        (Nat.cast_ne_zero.mpr
          (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))),
        Nat.cast_mul, show 2 * N - (N + j) = N - j by omega]
    rw [hdiv]
    have hp1 : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp2 : (Nat.factorial (N + j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp3 : (Nat.factorial (N - j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hp1, hp2, hp3]
  have hbin : ((-1 : ℝ) ^ N) * (∑ m ∈ range (2 * N + 1),
      (-1 : ℝ) ^ m * (Nat.choose (2 * N) m : ℝ)) = 0 := by
    have h0 := Int.alternating_sum_range_choose_of_ne (by omega : 2 * N ≠ 0)
    have h0r : (∑ m ∈ range (2 * N + 1), (-1 : ℝ) ^ m * (Nat.choose (2 * N) m : ℝ)) = 0 := by
      exact_mod_cast h0
    rw [h0r, mul_zero]
  have hrange_split :
      (∑ m ∈ range (2 * N + 1), (-1 : ℝ) ^ m * (Nat.choose (2 * N) m : ℝ)) =
        (∑ j ∈ Icc 1 N, (-1 : ℝ) ^ (N - j) * (Nat.choose (2 * N) (N - j) : ℝ)) +
          ((-1 : ℝ) ^ N * (Nat.choose (2 * N) N : ℝ) +
            ∑ j ∈ Icc 1 N, (-1 : ℝ) ^ (N + j) * (Nat.choose (2 * N) (N + j) : ℝ)) := by
    have h1 : range (2 * N + 1) = range N ∪ Icc N (2 * N) := by
      ext m
      simp only [mem_range, mem_union, mem_Icc]
      omega
    have hd1 : Disjoint (range N) (Icc N (2 * N)) := by
      rw [disjoint_left]
      intro m hm1 hm2
      simp only [mem_range, mem_Icc] at hm1 hm2
      omega
    have h2 : Icc N (2 * N) = insert N (Icc (N + 1) (2 * N)) := by
      ext m
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : N ∉ Icc (N + 1) (2 * N) := by simp
    rw [h1, sum_union hd1, h2, sum_insert hnot]
    congr 1
    · refine sum_bij (fun m _ ↦ N - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_range] at hm; simp only [mem_Icc]; omega
      · intro a ha b hb hEq; simp only [mem_range] at ha hb; omega
      · intro j hj; simp only [mem_Icc] at hj
        exact ⟨N - j, mem_range.mpr (by omega), by omega⟩
      · intro m hm; simp only [mem_range] at hm
        have : N - (N - m) = m := by omega
        rw [this]
    · congr 1
      refine sum_bij (fun m _ ↦ m - N) ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_Icc] at hm ⊢; omega
      · intro a ha b hb hEq; simp only [mem_Icc] at ha hb; omega
      · intro j hj; simp only [mem_Icc] at hj
        exact ⟨N + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; simp only [mem_Icc] at hm
        have : N + (m - N) = m := by omega
        rw [this]
  have hsplit :
      ((-1 : ℝ) ^ N) * (∑ m ∈ range (2 * N + 1),
        (-1 : ℝ) ^ m * (Nat.choose (2 * N) m : ℝ)) =
        (Nat.choose (2 * N) N : ℝ) -
          ∑ j ∈ Icc 1 N, 2 * (-1 : ℝ) ^ (j + 1) * (Nat.choose (2 * N) (N + j) : ℝ) := by
    rw [hrange_split, mul_add, mul_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul, mul_sum, mul_sum]
    have hpair :
        (∑ j ∈ Icc 1 N, (-1 : ℝ) ^ N * ((-1 : ℝ) ^ (N - j) * (Nat.choose (2 * N) (N - j) : ℝ))) +
          (∑ j ∈ Icc 1 N, (-1 : ℝ) ^ N * ((-1 : ℝ) ^ (N + j) * (Nat.choose (2 * N) (N + j) : ℝ))) =
          -∑ j ∈ Icc 1 N, 2 * (-1 : ℝ) ^ (j + 1) * (Nat.choose (2 * N) (N + j) : ℝ) := by
      rw [← sum_add_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := (mem_Icc.mp hj).2
      have hsymm : Nat.choose (2 * N) (N - j) = Nat.choose (2 * N) (N + j) := by
        have h1 : 2 * N - (N + j) = N - j := by omega
        rw [← h1]
        exact Nat.choose_symm (by omega : N + j ≤ 2 * N)
      rw [hsymm]
      have hpow1 : (-1 : ℝ) ^ N * ((-1 : ℝ) ^ (N - j) * (Nat.choose (2 * N) (N + j) : ℝ)) =
          (-1 : ℝ) ^ (2 * N - j) * (Nat.choose (2 * N) (N + j) : ℝ) := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      have hpow2 : (-1 : ℝ) ^ N * ((-1 : ℝ) ^ (N + j) * (Nat.choose (2 * N) (N + j) : ℝ)) =
          (-1 : ℝ) ^ (2 * N + j) * (Nat.choose (2 * N) (N + j) : ℝ) := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      have hsign1 : (-1 : ℝ) ^ (2 * N - j) = -((-1 : ℝ) ^ (j + 1)) := by
        have hparity : (2 * N - j) + (j + 1) = 2 * N + 1 := by omega
        have hmul : (-1 : ℝ) ^ (2 * N - j) * (-1 : ℝ) ^ (j + 1) = -1 := by
          rw [← pow_add, hparity, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        calc
          (-1 : ℝ) ^ (2 * N - j) = (-1 : ℝ) ^ (2 * N - j) * (-1 : ℝ) ^ (j + 1) *
              (-1 : ℝ) ^ (j + 1) := by
            rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
          _ = -((-1 : ℝ) ^ (j + 1)) := by rw [hmul]; ring
      have hsign2 : (-1 : ℝ) ^ (2 * N + j) = -((-1 : ℝ) ^ (j + 1)) := by
        have hparity : (2 * N + j) + (j + 1) = 2 * (N + j) + 1 := by omega
        have hmul : (-1 : ℝ) ^ (2 * N + j) * (-1 : ℝ) ^ (j + 1) = -1 := by
          rw [← pow_add, hparity, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        calc
          (-1 : ℝ) ^ (2 * N + j) = (-1 : ℝ) ^ (2 * N + j) * (-1 : ℝ) ^ (j + 1) *
              (-1 : ℝ) ^ (j + 1) := by
            rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
          _ = -((-1 : ℝ) ^ (j + 1)) := by rw [hmul]; ring
      rw [hpow1, hpow2, hsign1, hsign2]
      ring
    linarith [hpair]
  have hchoose_eq :
      (Nat.choose (2 * N) N : ℝ) =
        (Nat.factorial (2 * N) : ℝ) / ((Nat.factorial N : ℝ) ^ 2) := by
    rw [Nat.choose_eq_factorial_div_factorial (by omega)]
    have hdiv : ((Nat.factorial (2 * N) / (Nat.factorial N * Nat.factorial (2 * N - N)) : ℕ) : ℝ) =
        (Nat.factorial (2 * N) : ℝ) / ((Nat.factorial N : ℝ) * (Nat.factorial N : ℝ)) := by
      rw [Nat.cast_div
        (Nat.factorial_mul_factorial_dvd_factorial (by omega : N ≤ 2 * N))
        (Nat.cast_ne_zero.mpr
          (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))),
        Nat.cast_mul, show 2 * N - N = N by omega]
    rw [hdiv, sq]
  have hsum_eq :
      (∑ j ∈ Icc 1 N, centredCoeff N j) *
        ((Nat.factorial (2 * N) : ℝ) / ((Nat.factorial N : ℝ) ^ 2)) =
        (Nat.factorial (2 * N) : ℝ) / ((Nat.factorial N : ℝ) ^ 2) := by
    rw [sum_mul, sum_congr rfl hfact, ← hchoose_eq]
    linarith [hbin, hsplit]
  have hfac_ne : (Nat.factorial (2 * N) : ℝ) / ((Nat.factorial N : ℝ) ^ 2) ≠ 0 := by
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  exact mul_right_cancel₀ hfac_ne (by simpa using hsum_eq)

/-- Consistency of the centred $\sigma$-factor at zero wavenumber: `\sigma_c(0, N) = 1` for
all `N ≥ 1`. -/
theorem centredSigma_zero (kmax : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    centredSigma kmax 0 N = 1 := by
  simp only [centredSigma_def, mul_zero, zero_div, Real.sinc_zero, mul_one]
  exact sum_centredCoeff_eq_one hN

/-- Pure-frequency action of `centredDiff1` on `f(x) = exp(i k x)` for `dx ≠ 0`:
`centredDiff1 N dx (fun y ↦ exp(i k y)) x = \sigma_c(\pi / dx, k, N) * (i k) * exp(i k x)`. -/
theorem centredDiff1_exp_I {dx : ℝ} (hdx : dx ≠ 0) (k x : ℝ) (N : ℕ) :
    centredDiff1 N dx (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      (centredSigma (nyquistWavenumber dx) k N : ℂ) * (Complex.I * (k : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  simp only [centredDiff1_def, centredSigma_def, nyquistWavenumber_def, Complex.ofReal_sum,
    Complex.ofReal_mul, sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (j : ℝ) * Real.pi * k / (Real.pi / dx) = k * ((j : ℝ) * dx) := by
    field_simp [Real.pi_ne_zero, hdx]
  rw [harg]
  have hexp_plus :
      Complex.exp (Complex.I * (k : ℂ) * ((x + (j : ℝ) * dx : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (((k * ((j : ℝ) * dx) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp_minus :
      Complex.exp (Complex.I * (k : ℂ) * ((x - (j : ℝ) * dx : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (-(((k * ((j : ℝ) * dx) : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_plus, hexp_minus]
  have hsin :
      Complex.exp (((k * ((j : ℝ) * dx) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((k * ((j : ℝ) * dx) : ℝ) : ℂ) * Complex.I)) =
        2 * Complex.I * Complex.sin ((k : ℂ) * ((j : ℂ) * (dx : ℂ))) := by
    rw [Complex.sin]
    have harg_c : ((k * ((j : ℝ) * dx) : ℝ) : ℂ) = (k : ℂ) * ((j : ℂ) * (dx : ℂ)) := by
      push_cast; rfl
    rw [harg_c]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [Complex.I_ne_zero]
    ring_nf
    rw [hI2]
    ring
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · have hkx_ne : k * ((j : ℝ) * dx) ≠ 0 := mul_ne_zero hk0 (mul_ne_zero hj_ne hdx)
    rw [Real.sinc_of_ne_zero hkx_ne, Complex.ofReal_div, Complex.ofReal_sin]
    have hdiff_eq :
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (((k * ((j : ℝ) * dx) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (-(((k * ((j : ℝ) * dx) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            (2 * Complex.I * Complex.sin ((k : ℂ) * ((j : ℂ) * (dx : ℂ)))) := by
      rw [← mul_sub, hsin]
    rw [hdiff_eq]
    have hjdxc : (2 * (j : ℂ) * (dx : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hj_ne))
        (Complex.ofReal_ne_zero.mpr hdx)
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
    have hkxc : ((k * ((j : ℝ) * dx) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkx_ne
    have harg_c : ((k * ((j : ℝ) * dx) : ℝ) : ℂ) = (k : ℂ) * ((j : ℂ) * (dx : ℂ)) := by
      push_cast; rfl
    rw [harg_c] at hkxc ⊢
    field_simp [hjdxc, hkc, hkxc]

/-- The $2N$-th order collocated centred finite difference approximation of the even derivative
`f^{(2n)}` at node `x` with grid spacing `dx`. -/
noncomputable def centredDiffEven (n N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (centredCoeff N j : ℂ) *
      ((∑ m ∈ range (2 * n + 1),
        (-1 : ℂ) ^ m * (Nat.choose (2 * n) m : ℂ) *
          f (x + ((n : ℝ) - (m : ℝ)) * ((j : ℝ) * dx))) /
        (((j : ℂ) * (dx : ℂ)) ^ (2 * n)))

/-- Definitional unfolding of `centredDiffEven`. -/
lemma centredDiffEven_def (n N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    centredDiffEven n N dx f x =
      ∑ j ∈ Icc 1 N,
        (centredCoeff N j : ℂ) *
          ((∑ m ∈ range (2 * n + 1),
            (-1 : ℂ) ^ m * (Nat.choose (2 * n) m : ℂ) *
              f (x + ((n : ℝ) - (m : ℝ)) * ((j : ℝ) * dx))) /
            (((j : ℂ) * (dx : ℂ)) ^ (2 * n))) := rfl

/-- The $2N$-th order collocated centred finite difference approximation of the odd derivative
`f^{(2n+1)}` at node `x` with grid spacing `dx`. -/
noncomputable def centredDiffOdd (n N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (centredCoeff N j : ℂ) *
      ((∑ m ∈ range (2 * n + 1),
          (-1 : ℂ) ^ m * (Nat.choose (2 * n) m : ℂ) *
            f (x + (j : ℝ) * dx + ((n : ℝ) - (m : ℝ)) * ((j : ℝ) * dx))) /
          (((j : ℂ) * (dx : ℂ)) ^ (2 * n)) -
        (∑ m ∈ range (2 * n + 1),
          (-1 : ℂ) ^ m * (Nat.choose (2 * n) m : ℂ) *
            f (x - (j : ℝ) * dx + ((n : ℝ) - (m : ℝ)) * ((j : ℝ) * dx))) /
          (((j : ℂ) * (dx : ℂ)) ^ (2 * n))) /
      (2 * (j : ℂ) * (dx : ℂ))

/-- Definitional unfolding of `centredDiffOdd`. -/
lemma centredDiffOdd_def (n N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    centredDiffOdd n N dx f x =
      ∑ j ∈ Icc 1 N,
        (centredCoeff N j : ℂ) *
          ((∑ m ∈ range (2 * n + 1),
              (-1 : ℂ) ^ m * (Nat.choose (2 * n) m : ℂ) *
                f (x + (j : ℝ) * dx + ((n : ℝ) - (m : ℝ)) * ((j : ℝ) * dx))) /
              (((j : ℂ) * (dx : ℂ)) ^ (2 * n)) -
            (∑ m ∈ range (2 * n + 1),
              (-1 : ℂ) ^ m * (Nat.choose (2 * n) m : ℂ) *
                f (x - (j : ℝ) * dx + ((n : ℝ) - (m : ℝ)) * ((j : ℝ) * dx))) /
              (((j : ℂ) * (dx : ℂ)) ^ (2 * n))) /
          (2 * (j : ℂ) * (dx : ℂ)) := rfl

/-- At `n = 1`, `centredDiffEven 1 N dx f x` coincides with `centredDiff2 N dx f x`. -/
theorem centredDiffEven_one_eq (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    centredDiffEven 1 N dx f x = centredDiff2 N dx f x := by
  simp only [centredDiffEven_def, centredDiff2_def]
  refine sum_congr rfl fun j _ ↦ ?_
  have hr : 2 * 1 + 1 = 3 := rfl
  rw [hr, sum_range_succ, sum_range_succ, sum_range_one]
  have ha0 : x + (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * ((j : ℝ) * dx) = x + (j : ℝ) * dx := by
    norm_num
  have ha1 : x + (((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * ((j : ℝ) * dx) = x := by norm_num
  have ha2 : x + (((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) * ((j : ℝ) * dx) = x - (j : ℝ) * dx := by
    push_cast; ring
  rw [ha0, ha1, ha2]
  norm_num [Nat.choose]
  ring

/-- At `n = 0`, `centredDiffOdd 0 N dx f x` coincides with `centredDiff1 N dx f x`. -/
theorem centredDiffOdd_zero_eq (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    centredDiffOdd 0 N dx f x = centredDiff1 N dx f x := by
  simp only [centredDiffOdd_def, centredDiff1_def]
  refine sum_congr rfl fun j _ ↦ ?_
  simp

private lemma two_I_sin_half_div {h : ℝ} (hh : h ≠ 0) (k : ℝ) :
    2 * Complex.I * (Real.sin (k * h / 2) : ℂ) / (h : ℂ) =
      Complex.I * (k : ℂ) * (Real.sinc (k * h / 2) : ℂ) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hkh : k * h / 2 ≠ 0 := div_ne_zero (mul_ne_zero hk hh) two_ne_zero
    rw [Real.sinc_of_ne_zero hkh, Complex.ofReal_div]
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    push_cast
    field_simp [hhc, hkc]

private lemma exp_central_even_step {h : ℝ} (hh : h ≠ 0) (n : ℕ) (k x : ℝ) :
    (∑ m ∈ range (2 * n + 1),
        (-1 : ℂ) ^ m * (Nat.choose (2 * n) m : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * ((x + ((n : ℝ) - (m : ℝ)) * h : ℝ) : ℂ))) /
        ((h : ℂ) ^ (2 * n)) =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (Complex.I * (k : ℂ)) ^ (2 * n) * (Real.sinc (k * h / 2) : ℂ) ^ (2 * n) := by
  let z : ℂ := ((k * h / 2 : ℝ) : ℂ) * Complex.I
  have hsum :
      (∑ m ∈ range (2 * n + 1),
        (-1 : ℂ) ^ m * (Nat.choose (2 * n) m : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * ((x + ((n : ℝ) - (m : ℝ)) * h : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          (-Complex.exp (-z) + Complex.exp z) ^ (2 * n) := by
    rw [add_pow, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hneg : (-Complex.exp (-z)) ^ m = (-1 : ℂ) ^ m * Complex.exp (-z) ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hexp_eq :
        Complex.exp (Complex.I * (k : ℂ) * ((x + ((n : ℝ) - (m : ℝ)) * h : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            (Complex.exp ((m : ℂ) * -z) * Complex.exp (((2 * n - m : ℕ) : ℂ) * z)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, Nat.cast_sub hm_le]
      congr 1
      simp only [z]
      push_cast
      ring
    rw [hexp_eq]
    ring
  have hdiff : -Complex.exp (-z) + Complex.exp z = 2 * Complex.I * (Real.sin (k * h / 2) : ℂ) := by
    have hz_neg : -z = ((-(k * h / 2) : ℝ) : ℂ) * Complex.I := by
      simp only [z, Complex.ofReal_neg]; ring
    rw [hz_neg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hsum, hdiff, mul_div_assoc, ← div_pow, two_I_sin_half_div hh k, mul_pow]
  ring

/-- Pure-frequency action of `centredDiffEven` on `f(x) = exp(i k x)` for `dx ≠ 0`:
`centredDiffEven n N dx (fun y ↦ exp(i k y)) x =
  (i k)^(2n) * exp(i k x) * ∑_{j=1}^N C_N^j \mathrm{sinc}(j \pi k / (2 k_{\max}))^(2n)`. -/
theorem centredDiffEven_exp_I {dx : ℝ} (hdx : dx ≠ 0) (n : ℕ) (k x : ℝ) (N : ℕ) :
    centredDiffEven n N dx (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      (Complex.I * (k : ℂ)) ^ (2 * n) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        ∑ j ∈ Icc 1 N, (centredCoeff N j : ℂ) *
          (Real.sinc ((j : ℝ) * Real.pi * k / (2 * nyquistWavenumber dx)) : ℂ) ^ (2 * n) := by
  simp only [centredDiffEven_def, nyquistWavenumber_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hj).1)
  have hh : (j : ℝ) * dx ≠ 0 := mul_ne_zero hj_ne hdx
  have hcast : (j : ℂ) * (dx : ℂ) = (((j : ℝ) * dx : ℝ) : ℂ) := by push_cast; rfl
  have harg : (j : ℝ) * Real.pi * k / (2 * (Real.pi / dx)) = k * ((j : ℝ) * dx) / 2 := by
    field_simp [Real.pi_ne_zero, hdx]
  rw [hcast, exp_central_even_step hh n k x, harg]
  ring

/-- Pure-frequency action of `centredDiff2` on `f(x) = exp(i k x)` for `dx ≠ 0`:
`centredDiff2 N dx (fun y ↦ exp(i k y)) x =
  (i k)^2 * exp(i k x) * ∑_{j=1}^N C_N^j \mathrm{sinc}(j \pi k / (2 k_{\max}))^2`. -/
theorem centredDiff2_exp_I {dx : ℝ} (hdx : dx ≠ 0) (k x : ℝ) (N : ℕ) :
    centredDiff2 N dx (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      (Complex.I * (k : ℂ)) ^ 2 * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        ∑ j ∈ Icc 1 N, (centredCoeff N j : ℂ) *
          (Real.sinc ((j : ℝ) * Real.pi * k / (2 * nyquistWavenumber dx)) : ℂ) ^ 2 := by
  rw [← centredDiffEven_one_eq, centredDiffEven_exp_I hdx 1 k x N]

/-- Pure-frequency action of `centredDiffOdd` on `f(x) = exp(i k x)` for `dx ≠ 0`:
`centredDiffOdd n N dx (fun y ↦ exp(i k y)) x =
  (i k)^(2n+1) * exp(i k x) *
    ∑_{j=1}^N C_N^j \cos(j \pi k / (2 k_{\max})) \mathrm{sinc}(j \pi k / (2 k_{\max}))^(2n+1)`. -/
theorem centredDiffOdd_exp_I {dx : ℝ} (hdx : dx ≠ 0) (n : ℕ) (k x : ℝ) (N : ℕ) :
    centredDiffOdd n N dx (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      (Complex.I * (k : ℂ)) ^ (2 * n + 1) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        ∑ j ∈ Icc 1 N, (centredCoeff N j : ℂ) *
          (Real.cos ((j : ℝ) * Real.pi * k / (2 * nyquistWavenumber dx)) : ℂ) *
          (Real.sinc ((j : ℝ) * Real.pi * k / (2 * nyquistWavenumber dx)) : ℂ) ^ (2 * n + 1) := by
  simp only [centredDiffOdd_def, nyquistWavenumber_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hj).1)
  let h : ℝ := (j : ℝ) * dx
  have hh : h ≠ 0 := mul_ne_zero hj_ne hdx
  have hcast : (j : ℂ) * (dx : ℂ) = (h : ℂ) := by simp only [h]; push_cast; rfl
  have hden2 : 2 * (j : ℂ) * (dx : ℂ) = 2 * (h : ℂ) := by rw [mul_assoc, hcast]
  have harg : (j : ℝ) * Real.pi * k / (2 * (Real.pi / dx)) = k * h / 2 := by
    simp only [h]; field_simp [Real.pi_ne_zero, hdx]
  rw [hden2, hcast, exp_central_even_step hh n k (x + h), exp_central_even_step hh n k (x - h),
    harg]
  have hexp_diff :
      Complex.exp (Complex.I * (k : ℂ) * ((x + h : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * ((x - h : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          (2 * Complex.I * (Real.sin (k * h) : ℂ)) := by
    have hp :
        Complex.exp (Complex.I * (k : ℂ) * ((x + h : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (((k * h : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hm :
        Complex.exp (Complex.I * (k : ℂ) * ((x - h : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (((-(k * h) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hp, hm, ← mul_sub, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    ring
  have hsin_double : (Real.sin (k * h) : ℂ) =
      2 * (Real.sin (k * h / 2) : ℂ) * (Real.cos (k * h / 2) : ℂ) := by
    have hk2 : k * h = 2 * (k * h / 2) := by ring
    conv_lhs => rw [hk2, Real.sin_two_mul]
    push_cast; rfl
  have hquot :
      (Complex.exp (Complex.I * (k : ℂ) * ((x + h : ℝ) : ℂ)) * (Complex.I * (k : ℂ)) ^ (2 * n) *
          (Real.sinc (k * h / 2) : ℂ) ^ (2 * n) -
        Complex.exp (Complex.I * (k : ℂ) * ((x - h : ℝ) : ℂ)) * (Complex.I * (k : ℂ)) ^ (2 * n) *
          (Real.sinc (k * h / 2) : ℂ) ^ (2 * n)) / (2 * (h : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          (2 * Complex.I * (Real.sin (k * h / 2) : ℂ) / (h : ℂ)) *
          (Real.cos (k * h / 2) : ℂ) * (Complex.I * (k : ℂ)) ^ (2 * n) *
          (Real.sinc (k * h / 2) : ℂ) ^ (2 * n) := by
    have hsub_factor :
        Complex.exp (Complex.I * (k : ℂ) * ((x + h : ℝ) : ℂ)) * (Complex.I * (k : ℂ)) ^ (2 * n) *
            (Real.sinc (k * h / 2) : ℂ) ^ (2 * n) -
          Complex.exp (Complex.I * (k : ℂ) * ((x - h : ℝ) : ℂ)) * (Complex.I * (k : ℂ)) ^ (2 * n) *
            (Real.sinc (k * h / 2) : ℂ) ^ (2 * n) =
          (Complex.exp (Complex.I * (k : ℂ) * ((x + h : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (k : ℂ) * ((x - h : ℝ) : ℂ))) *
            ((Complex.I * (k : ℂ)) ^ (2 * n) * (Real.sinc (k * h / 2) : ℂ) ^ (2 * n)) := by ring
    rw [hsub_factor, hexp_diff, hsin_double]
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    field_simp [hhc]
  rw [mul_div_assoc, hquot, two_I_sin_half_div hh k]
  ring

/-! ### Section 2.4: Practical Computation of High Orders via `log1p` and `Γ` -/

/-- Exact multiplicative product formula for the factorial ratio in `C_N^j` (`j ≤ N`):
`(N!)^2 / ((N + j)! (N - j)!) = ∏_{l=1}^j (1 - j / (N + l))`. -/
theorem centredFactorialRatio_eq_prod {N j : ℕ} (hj : j ≤ N) :
    ((Nat.factorial N : ℝ) ^ 2) /
      ((Nat.factorial (N + j) : ℝ) * (Nat.factorial (N - j) : ℝ)) =
      ∏ l ∈ Icc 1 j, (1 - (j : ℝ) / ((N + l : ℕ) : ℝ)) := by
  rw [factorial_sq_div_eq_prod hj]
  refine prod_congr rfl fun l hl ↦ ?_
  obtain ⟨hl1, _⟩ := mem_Icc.mp hl
  have hNl : ((N + l : ℕ) : ℝ) ≠ 0 := by positivity
  have hsub : ((N - j + l : ℕ) : ℝ) = (N : ℝ) + (l : ℝ) - (j : ℝ) := by
    have : j ≤ N + l := by omega
    rw [show N - j + l = N + l - j by omega, Nat.cast_sub this]
    push_cast
    ring
  rw [hsub]
  push_cast at hNl ⊢
  field_simp [hNl]

/-- Overflow-free `log1p` representation of the centred factorial ratio for `j ≤ N`:
`(N!)^2 / ((N + j)! (N - j)!) = \exp(\sum_{l=1}^j \log(1 + (-j / (N + l))))`. -/
theorem centredFactorialRatio_eq_exp_sum_log1p {N j : ℕ} (hj : j ≤ N) :
    ((Nat.factorial N : ℝ) ^ 2) /
      ((Nat.factorial (N + j) : ℝ) * (Nat.factorial (N - j) : ℝ)) =
      Real.exp (∑ l ∈ Icc 1 j, Real.log (1 + (-(j : ℝ)) / ((N + l : ℕ) : ℝ))) := by
  rw [centredFactorialRatio_eq_prod hj, Real.exp_sum]
  refine prod_congr rfl fun l hl ↦ ?_
  obtain ⟨hl1, _⟩ := mem_Icc.mp hl
  have hpos : 0 < 1 + (-(j : ℝ)) / ((N + l : ℕ) : ℝ) := by
    have hden : 0 < ((N + l : ℕ) : ℝ) := by positivity
    rw [one_add_div hden.ne']
    refine div_pos ?_ hden
    have : (j : ℝ) < ((N + l : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j < N + l)
    linarith
  rw [Real.exp_log hpos]
  ring

/-- Gamma-function representation of the centred factorial ratio for `j ≤ N`:
`(N!)^2 / ((N + j)! (N - j)!) =
  \exp(2 \log(\Gamma(N + 1)) - \log(\Gamma(N + j + 1)) - \log(\Gamma(N - j + 1)))`. -/
theorem centredFactorialRatio_eq_exp_gamma {N j : ℕ} (hj : j ≤ N) :
    ((Nat.factorial N : ℝ) ^ 2) /
      ((Nat.factorial (N + j) : ℝ) * (Nat.factorial (N - j) : ℝ)) =
      Real.exp (2 * Real.log (Real.Gamma ((N : ℝ) + 1)) -
        Real.log (Real.Gamma ((N : ℝ) + (j : ℝ) + 1)) -
        Real.log (Real.Gamma ((N : ℝ) - (j : ℝ) + 1))) := by
  rw [← Nat.cast_add, ← Nat.cast_sub hj, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  have h1 : 0 < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : 0 < (Nat.factorial (N + j) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : 0 < (Nat.factorial (N - j) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Real.exp_sub, Real.exp_sub, mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log h1,
    Real.exp_log h2, Real.exp_log h3, Real.rpow_two, div_div]

/-! ### Section 3: Classical Forward and Backward Finite Differences -/

/-- The $N$-th order one-sided forward/backward finite difference coefficient
`D_N^j = (-1)^(j + 1) N! / (j! (N - j)!)` for `j ≤ N` (and `0` for `N < j`). -/
noncomputable def forwardCoeff (N j : ℕ) : ℝ :=
  if j ≤ N then
    (-1 : ℝ) ^ (j + 1) * (Nat.factorial N : ℝ) /
      ((Nat.factorial j : ℝ) * (Nat.factorial (N - j) : ℝ))
  else 0

/-- Definitional unfolding of `forwardCoeff`. -/
lemma forwardCoeff_def (N j : ℕ) :
    forwardCoeff N j =
      if j ≤ N then
        (-1 : ℝ) ^ (j + 1) * (Nat.factorial N : ℝ) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (N - j) : ℝ))
      else 0 := rfl

/-- Evaluation of `forwardCoeff N j` when `j ≤ N`. -/
lemma forwardCoeff_of_le {N j : ℕ} (hj : j ≤ N) :
    forwardCoeff N j =
      (-1 : ℝ) ^ (j + 1) * (Nat.factorial N : ℝ) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (N - j) : ℝ)) := by
  simp [forwardCoeff, hj]

/-- The $N$-th order forward finite difference approximation of `f'` at `x`:
`∑_{j=1}^N D_N^j (f(x + j dx) - f(x)) / (j dx)`. -/
noncomputable def forwardDiff1 (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (forwardCoeff N j : ℂ) * (f (x + (j : ℝ) * dx) - f x) / ((j : ℂ) * (dx : ℂ))

/-- Definitional unfolding of `forwardDiff1`. -/
lemma forwardDiff1_def (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    forwardDiff1 N dx f x =
      ∑ j ∈ Icc 1 N,
        (forwardCoeff N j : ℂ) * (f (x + (j : ℝ) * dx) - f x) / ((j : ℂ) * (dx : ℂ)) := rfl

/-- The $N$-th order backward finite difference approximation of `f'` at `x`:
`∑_{j=1}^N D_N^j (f(x - j dx) - f(x)) / (-j dx)`. -/
noncomputable def backwardDiff1 (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (forwardCoeff N j : ℂ) * (f (x - (j : ℝ) * dx) - f x) / (-((j : ℂ) * (dx : ℂ)))

/-- Definitional unfolding of `backwardDiff1`. -/
lemma backwardDiff1_def (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    backwardDiff1 N dx f x =
      ∑ j ∈ Icc 1 N,
        (forwardCoeff N j : ℂ) * (f (x - (j : ℝ) * dx) - f x) / (-((j : ℂ) * (dx : ℂ))) := rfl

/-- The $N$-th order forward finite difference approximation of `f''` at `x`:
`∑_{j=1}^N D_N^j (f(x + 2 j dx) - 2 f(x + j dx) + f(x)) / (j dx)^2`. -/
noncomputable def forwardDiff2 (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (forwardCoeff N j : ℂ) * (f (x + 2 * (j : ℝ) * dx) - 2 * f (x + (j : ℝ) * dx) + f x) /
      (((j : ℂ) * (dx : ℂ)) ^ 2)

/-- Definitional unfolding of `forwardDiff2`. -/
lemma forwardDiff2_def (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    forwardDiff2 N dx f x =
      ∑ j ∈ Icc 1 N,
        (forwardCoeff N j : ℂ) *
          (f (x + 2 * (j : ℝ) * dx) - 2 * f (x + (j : ℝ) * dx) + f x) /
          (((j : ℂ) * (dx : ℂ)) ^ 2) := rfl

/-- The $N$-th order backward finite difference approximation of `f''` at `x`:
`∑_{j=1}^N D_N^j (f(x - 2 j dx) - 2 f(x - j dx) + f x) / (j dx)^2`. -/
noncomputable def backwardDiff2 (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (forwardCoeff N j : ℂ) * (f (x - 2 * (j : ℝ) * dx) - 2 * f (x - (j : ℝ) * dx) + f x) /
      (((j : ℂ) * (dx : ℂ)) ^ 2)

/-- Definitional unfolding of `backwardDiff2`. -/
lemma backwardDiff2_def (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    backwardDiff2 N dx f x =
      ∑ j ∈ Icc 1 N,
        (forwardCoeff N j : ℂ) *
          (f (x - 2 * (j : ℝ) * dx) - 2 * f (x - (j : ℝ) * dx) + f x) /
          (((j : ℂ) * (dx : ℂ)) ^ 2) := rfl

/-- The forward/backward $\sigma$-factor of order $N$ with orientation sign `s : ℝ` (`s = 1` for
forward, `s = -1` for backward):
`\sigma_{\mathrm{F/B}}(k, N) =
  \sum_{j=1}^N D_N^j [\mathrm{sinc}(j \pi k / k_{\max}) +
    s i (1 - \cos(j \pi k / k_{\max})) / (j \pi k / k_{\max})]`. -/
noncomputable def forwardBackwardSigma (s kmax k : ℝ) (N : ℕ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (forwardCoeff N j : ℂ) *
      ((Real.sinc ((j : ℝ) * Real.pi * k / kmax) : ℂ) +
        (s : ℂ) * Complex.I *
          (((1 - Real.cos ((j : ℝ) * Real.pi * k / kmax)) /
            ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ))

/-- Definitional unfolding of `forwardBackwardSigma`. -/
lemma forwardBackwardSigma_def (s kmax k : ℝ) (N : ℕ) :
    forwardBackwardSigma s kmax k N =
      ∑ j ∈ Icc 1 N,
        (forwardCoeff N j : ℂ) *
          ((Real.sinc ((j : ℝ) * Real.pi * k / kmax) : ℂ) +
            (s : ℂ) * Complex.I *
              (((1 - Real.cos ((j : ℝ) * Real.pi * k / kmax)) /
                ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ)) := rfl

/-- Pure-frequency action of `forwardDiff1` on `f(x) = exp(i k x)` for `dx ≠ 0`:
`forwardDiff1 N dx (fun y ↦ exp(i k y)) x =
  (i k) * exp(i k x) * \sigma_{\mathrm{F}}(nyquistWavenumber dx, k, N)`. -/
theorem forwardDiff1_exp_I {dx : ℝ} (hdx : dx ≠ 0) (k x : ℝ) (N : ℕ) :
    forwardDiff1 N dx (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        forwardBackwardSigma 1 (nyquistWavenumber dx) k N := by
  simp only [forwardDiff1_def, forwardBackwardSigma_def, nyquistWavenumber_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hj).1)
    have hθ_ne : k * ((j : ℝ) * dx) ≠ 0 := mul_ne_zero hk (mul_ne_zero hj_ne hdx)
    have harg : (j : ℝ) * Real.pi * k / (Real.pi / dx) = k * ((j : ℝ) * dx) := by
      field_simp [Real.pi_ne_zero, hdx]
    rw [harg, Real.sinc_of_ne_zero hθ_ne]
    have hexp :
        Complex.exp (Complex.I * (k : ℂ) * ((x + (j : ℝ) * dx : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (((k * ((j : ℝ) * dx) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hjdxc : (j : ℂ) * (dx : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hj_ne) (Complex.ofReal_ne_zero.mpr hdx)
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp [hjdxc, hkc]
    ring_nf
    rw [hI2]
    ring

/-- Pure-frequency action of `backwardDiff1` on `f(x) = exp(i k x)` for `dx ≠ 0`:
`backwardDiff1 N dx (fun y ↦ exp(i k y)) x =
  (i k) * exp(i k x) * \sigma_{\mathrm{B}}(nyquistWavenumber dx, k, N)`. -/
theorem backwardDiff1_exp_I {dx : ℝ} (hdx : dx ≠ 0) (k x : ℝ) (N : ℕ) :
    backwardDiff1 N dx (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        forwardBackwardSigma (-1) (nyquistWavenumber dx) k N := by
  simp only [backwardDiff1_def, forwardBackwardSigma_def, nyquistWavenumber_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hj).1)
    have hθ_ne : k * ((j : ℝ) * dx) ≠ 0 := mul_ne_zero hk (mul_ne_zero hj_ne hdx)
    have harg : (j : ℝ) * Real.pi * k / (Real.pi / dx) = k * ((j : ℝ) * dx) := by
      field_simp [Real.pi_ne_zero, hdx]
    rw [harg, Real.sinc_of_ne_zero hθ_ne]
    have hexp :
        Complex.exp (Complex.I * (k : ℂ) * ((x - (j : ℝ) * dx : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (((-(k * ((j : ℝ) * dx)) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    have hjdxc : (j : ℂ) * (dx : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hj_ne) (Complex.ofReal_ne_zero.mpr hdx)
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp [hjdxc, hkc]
    ring_nf
    rw [hI2]
    ring

/-- Conjugate symmetry of the forward/backward $\sigma$-factor:
`\sigma_{\mathrm{F/B}}(-k, N) = \overline{\sigma_{\mathrm{F/B}}(k, N)}`. -/
theorem forwardBackwardSigma_neg (s kmax k : ℝ) (N : ℕ) :
    forwardBackwardSigma s kmax (-k) N = starRingEnd ℂ (forwardBackwardSigma s kmax k N) := by
  simp only [forwardBackwardSigma_def, map_sum, map_mul, map_add, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, neg_div, Real.sinc_neg, Real.cos_neg, div_neg, Complex.ofReal_neg]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- Consistency of the forward/backward $\sigma$-factor at `k = 0`:
`\sigma_{\mathrm{F/B}}(0, N) = 1` for all `N ≥ 1`. -/
theorem forwardBackwardSigma_zero (s kmax : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    forwardBackwardSigma s kmax 0 N = 1 := by
  have hsum : ∑ j ∈ Icc 1 N, forwardCoeff N j = 1 := by
    have h0 := Int.alternating_sum_range_choose_of_ne (by omega : N ≠ 0)
    have h0r : (∑ j ∈ range (N + 1), (-1 : ℝ) ^ j * (Nat.choose N j : ℝ)) = 0 := by
      exact_mod_cast h0
    have hrange : range (N + 1) = insert 0 (Icc 1 N) := by
      ext m
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hrange, sum_insert (by simp), pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
      at h0r
    have hcoeff : ∀ j ∈ Icc 1 N,
        forwardCoeff N j = -((-1 : ℝ) ^ j * (Nat.choose N j : ℝ)) := by
      intro j hj
      have hjN : j ≤ N := (mem_Icc.mp hj).2
      rw [forwardCoeff_of_le hjN, Nat.choose_eq_factorial_div_factorial hjN,
        Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hjN)
          (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))),
        Nat.cast_mul]
      have hp1 : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2 : (Nat.factorial (N - j) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [pow_succ]
      field_simp [hp1, hp2]
    rw [sum_congr rfl hcoeff, sum_neg_distrib]
    linarith
  simp only [forwardBackwardSigma_def, mul_zero, zero_div, Real.sinc_zero, Complex.ofReal_one,
    Real.cos_zero, sub_self, Complex.ofReal_zero, add_zero, mul_one,
    ← Complex.ofReal_sum, hsum]

/-- Vanishing of the forward/backward $\sigma$-factor at `k = 2 k_{\max}` for `k_{\max} ≠ 0`:
`\sigma_{\mathrm{F/B}}(2 k_{\max}, N) = 0`. -/
theorem forwardBackwardSigma_two_nyquist (s : ℝ) {kmax : ℝ} (hkmax : kmax ≠ 0) (N : ℕ) :
    forwardBackwardSigma s kmax (2 * kmax) N = 0 := by
  simp only [forwardBackwardSigma_def]
  refine sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have harg : (j : ℝ) * Real.pi * (2 * kmax) / kmax = ((2 * j : ℕ) : ℝ) * Real.pi := by
    push_cast
    field_simp [hkmax]
  have hne : ((2 * j : ℕ) : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  rw [harg, Real.sinc_of_ne_zero hne, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  have heven : (-1 : ℝ) ^ (2 * j) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  simp [heven]

/-- Vanishing of the real part of `\sigma_{\mathrm{F/B}}(k_{\max}, N)` at the Nyquist wavenumber
for `k_{\max} ≠ 0`: `\mathrm{Re}(\sigma_{\mathrm{F/B}}(k_{\max}, N)) = 0`. -/
theorem re_forwardBackwardSigma_nyquist (s : ℝ) {kmax : ℝ} (hkmax : kmax ≠ 0) (N : ℕ) :
    (forwardBackwardSigma s kmax kmax N).re = 0 := by
  simp only [forwardBackwardSigma_def, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.I_re, mul_zero, Complex.I_im,
    mul_one]
  refine sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have harg : (j : ℝ) * Real.pi * kmax / kmax = (j : ℝ) * Real.pi :=
    mul_div_cancel_right₀ _ hkmax
  have hne : (j : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  simp [harg, Real.sinc_of_ne_zero hne, Real.sin_nat_mul_pi]

/-- Asymptotic factorial growth of the forward/backward coefficients as `N → ∞`:
`|D_N^j| / (N^j / j!) → 1` for every fixed `j : ℕ`. -/
theorem tendsto_abs_forwardCoeff_div (j : ℕ) :
    Tendsto (fun N : ℕ ↦ |forwardCoeff N j| / ((N : ℝ) ^ j / (Nat.factorial j : ℝ)))
      atTop (𝓝 1) := by
  have hprod :
      Tendsto (fun N : ℕ ↦ ∏ l ∈ range j, (((N - l : ℕ) : ℝ) / (N : ℝ)))
        atTop (𝓝 1) := by
    refine tendsto_finset_prod_one (range j) _ fun l _ ↦ ?_
    have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (l : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ ↦ (l : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (l + 1)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : l ≤ N)]
    field_simp [hN0]
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with N hN
  have hjN : j ≤ N := by omega
  rw [forwardCoeff_of_le hjN, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
    abs_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
  have hfac_j : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_sub : (Nat.factorial (N - j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfalling :
      (Nat.factorial N : ℝ) / (Nat.factorial (N - j) : ℝ) =
        ∏ l ∈ range j, ((N - l : ℕ) : ℝ) := by
    clear hprod
    induction j with
    | zero =>
      simp only [Nat.sub_zero, range_zero, prod_empty]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    | succ k ih =>
      have hsub : N - k = (N - (k + 1)) + 1 := by omega
      have hcast1 : ((N - k : ℕ) : ℝ) = ((N - (k + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hsub
      have hfac_k : (Nat.factorial (N - k) : ℝ) =
          (((N - (k + 1) : ℕ) : ℝ) + 1) * (Nat.factorial (N - (k + 1)) : ℝ) := by
        conv_lhs => rw [hsub, Nat.factorial_succ]
        push_cast; ring
      rw [prod_range_succ,
        ← ih (by omega) (by omega) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
        hfac_k, hcast1]
      have hp1 : (Nat.factorial (N - (k + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2 : (((N - (k + 1) : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hp1, hp2]
  have hpow_prod : (N : ℝ) ^ j = ∏ _l ∈ range j, (N : ℝ) := by simp
  rw [hpow_prod, prod_div_distrib, ← hfalling]
  field_simp [hfac_j, hfac_sub]

end Papers.arxiv_2505_17969
