module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts,
   "Nonequispaced fast Fourier transforms for bandlimited functions", arXiv:2502.07155,
   https://arxiv.org/abs/2502.07155. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Spatial Window Functions and Regularized Sinc Fourier Positivity

This module formalizes the multivariate $\mathrm{sinc}$ kernel, the spatial window function class
$\Phi_{m,L}$, the concrete $\sinh$-type and continuous Kaiser--Bessel window functions, the
multivariate regularized $\mathrm{sinc}$ function $\psi(\boldsymbol{x}) =
\mathrm{sinc}(L\pi\boldsymbol{x})\,\varphi(\boldsymbol{x})$, its tensor-product Fourier transform
factorization, and the strict positivity (hence nonvanishing) of $\hat{\psi}$ on the frequency box
$[-L/2, L/2]^d$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_07155.mvSinc`, `Papers.arxiv_2502_07155.mvSinc_pi_mul_sub_int`:
  multivariate $\mathrm{sinc}$ function on `EuclideanSpace ℝ (Fin d)` and its Kronecker
  interpolation property on integer lattices.
* `Papers.arxiv_2502_07155.IsWindowFunction`: the spatial window function class $\Phi_{m,L}$ of
  even, continuous, compactly supported functions $\varphi : \mathbb{R} \to [0, 1]$ on
  $[-m/L, m/L]$ belonging to $L_1(\mathbb{R}) \cap C_0(\mathbb{R})$ that are non-increasing on
  $[0, \infty)$ with $\varphi(0) = 1$, together with compact-support, cutoff-vanishing, positivity
  of $m$, and $L_2(\mathbb{R})$ membership properties.
* `Papers.arxiv_2502_07155.sinhWindow`, `Papers.arxiv_2502_07155.isWindowFunction_sinhWindow`:
  the $\sinh$-type window function $\varphi_{\sinh}$ and proof that $\varphi_{\sinh} \in \Phi_{m,L}$
  for $m, L > 0$ and $\beta > 0$.
* `Papers.arxiv_2502_07155.cKBWindow`, `Papers.arxiv_2502_07155.isWindowFunction_cKBWindow`:
  the continuous Kaiser--Bessel window function $\varphi_{\mathrm{cKB}}$ built from the modified
  Bessel function $I_0$ (`Real.besselI 0`) and proof that $\varphi_{\mathrm{cKB}} \in \Phi_{m,L}$
  for $m, L > 0$ and $\beta > 0$.
* `Papers.arxiv_2502_07155.mvWindow`, `Papers.arxiv_2502_07155.regSinc`,
  `Papers.arxiv_2502_07155.regSincComplex`, `Papers.arxiv_2502_07155.regSincFourier`,
  `Papers.arxiv_2502_07155.regSincFourier1D`, `Papers.arxiv_2502_07155.regSincFourier_eq_prod`:
  multivariate window, regularized $\mathrm{sinc}$ kernel $\psi$, its Fourier transform
  $\hat{\psi}$, and coordinatewise Fubini product factorization.
* `Papers.arxiv_2502_07155.regSincFourier1D_im_eq_zero`,
  `Papers.arxiv_2502_07155.regSincFourier1D_re_pos`,
  `Papers.arxiv_2502_07155.regSincFourier_im_eq_zero`,
  `Papers.arxiv_2502_07155.regSincFourier_re_pos`,
  `Papers.arxiv_2502_07155.regSincFourier_ne_zero`: real-valuedness and unconditional strict
  positivity (hence nonvanishing) of $\hat{\psi}(\boldsymbol{v})$ on $[-L/2, L/2]^d$ for every
  window $\varphi \in \Phi_{m,L}$ and $L > 0$.

## Source correspondence

* Section 3 (`\label{sec:shannon}`, `doc.tex` lines 475--571):
  - Line 475: `mvSinc` ($\mathrm{sinc}(\boldsymbol{x}) = \prod_{t=1}^d \mathrm{sinc}(x_t)$).
  - Line 568: `sinc_pi_mul_int`, `sinc_pi_mul_sub_int`, `mvSinc_pi_mul_sub_int`
    ($\mathrm{sinc}(\pi(k - \ell)) = \delta_{k,\ell}$).
  - Lines 493--499: `IsWindowFunction` (the spatial window class $\Phi_{m,L}$).
  - Remark 3.1 (`\label{Rem:window_functions_Shannon}`, lines 513--550, `\eqref{eq:varphisinh}`):
    `sinhWindow`, `isWindowFunction_sinhWindow`, `cKBWindow`, `isWindowFunction_cKBWindow`.
* Section 4 (`\label{sec:fast_algorithm_FT}`, `doc.tex` lines 603--612, 703):
  - Equation `(4.2)` (`\eqref{eq:sinc_reg}`, line 607): `mvWindow`, `regSinc`, `regSincComplex`,
    `regSincFourier`, `regSincFourier1D`, `regSincFourier_eq_prod`.
  - Line 703 ($\hat{\psi}(\boldsymbol{v}) \neq 0$ for all $\boldsymbol{v} \in [-L/2, L/2]^d$):
    `regSincFourier1D_im_eq_zero`, `regSincFourier1D_re_pos`, `regSincFourier_im_eq_zero`,
    `regSincFourier_re_pos`, `regSincFourier_ne_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace Topology

namespace Papers.arxiv_2502_07155

/-! ### Multivariate `sinc` and integer-lattice interpolation -/

/-- The univariate Kronecker property $\mathrm{sinc}(\pi n) = \delta_{n, 0}$ for integers $n$. -/
@[simp, grind =]
theorem sinc_pi_mul_int (n : ℤ) :
    Real.sinc (Real.pi * (n : ℝ)) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · simp [hn]
  · have hne : Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
    rw [Real.sinc_of_ne_zero hne, mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi, zero_div]

/-- Univariate Kronecker interpolation $\mathrm{sinc}(\pi (k - \ell)) = \delta_{k,\ell}$ for
$k, \ell \in \mathbb{Z}$. -/
@[simp, grind =]
theorem sinc_pi_mul_sub_int (k ℓ : ℤ) :
    Real.sinc (Real.pi * ((k : ℝ) - (ℓ : ℝ))) = if k = ℓ then 1 else 0 := by
  rw [← Int.cast_sub, sinc_pi_mul_int]
  simp [sub_eq_zero]

/-- The multivariate unnormalized sinc function
$\mathrm{sinc}(\boldsymbol{x}) = \prod_{i=1}^d \mathrm{sinc}(x_i)$ on $\mathbb{R}^d$. -/
noncomputable def mvSinc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, Real.sinc (x i)

/-- Unfolds `mvSinc` as the product of univariate `Real.sinc` evaluations. -/
theorem mvSinc_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    mvSinc x = ∏ i : Fin d, Real.sinc (x i) := by rfl

/-- At the origin, `mvSinc 0 = 1`. -/
@[simp, grind =]
theorem mvSinc_zero {d : ℕ} : mvSinc (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [mvSinc_def]

/-- `mvSinc` is symmetric under negation. -/
@[simp, grind =]
theorem mvSinc_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : mvSinc (-x) = mvSinc x := by
  simp [mvSinc_def]

/-- `mvSinc` is bounded in absolute value by $1$ everywhere on $\mathbb{R}^d$. -/
theorem abs_mvSinc_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : |mvSinc x| ≤ 1 := by
  rw [mvSinc_def, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ Real.abs_sinc_le_one (x i))

/-- `mvSinc` is continuous on $\mathbb{R}^d$. -/
@[fun_prop]
theorem continuous_mvSinc {d : ℕ} : Continuous (@mvSinc d) := by
  unfold mvSinc
  fun_prop

/-- Kronecker interpolation property $\mathrm{sinc}(\pi(\boldsymbol{k} - \boldsymbol{\ell})) =
\delta_{\boldsymbol{k}, \boldsymbol{\ell}}$ on $\mathbb{Z}^d$. -/
@[simp]
theorem mvSinc_pi_mul_sub_int {d : ℕ} (k ℓ : Fin d → ℤ) :
    mvSinc (WithLp.toLp 2 (fun i : Fin d ↦ Real.pi * ((k i : ℝ) - (ℓ i : ℝ)))) =
      if k = ℓ then 1 else 0 := by
  rw [mvSinc_def]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sinc_pi_mul_sub_int, hi])

/-! ### Spatial window function class $\Phi_{m,L}$ -/

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ belongs to the spatial window function class
$\Phi_{m,L}$ if $\varphi(\mathbb{R}) \subseteq [0, 1]$, $\mathrm{supp}(\varphi) \subseteq
[-m/L, m/L]$, $\varphi \in L_1(\mathbb{R}) \cap C_0(\mathbb{R})$, $\varphi$ is even, $\varphi$ is
monotonously non-increasing on $[0, \infty)$, and $\varphi(0) = 1$. -/
structure IsWindowFunction (m L : ℕ) (φ : ℝ → ℝ) : Prop where
  mem_Icc : ∀ x : ℝ, φ x ∈ Set.Icc (0 : ℝ) 1
  support_subset : Function.support φ ⊆ Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ))
  integrable : MeasureTheory.Integrable φ MeasureTheory.volume
  continuous : Continuous φ
  tendsto_cocompact : Filter.Tendsto φ (Filter.cocompact ℝ) (nhds 0)
  even : Function.Even φ
  antitoneOn : AntitoneOn φ (Set.Ici 0)
  apply_zero : φ 0 = 1

namespace IsWindowFunction

/-- Every window function in $\Phi_{m,L}$ is nonnegative everywhere. -/
theorem nonneg {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (x : ℝ) : 0 ≤ φ x :=
  (hφ.mem_Icc x).1

/-- Every window function in $\Phi_{m,L}$ is bounded above by $1$. -/
theorem le_one {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (x : ℝ) : φ x ≤ 1 :=
  (hφ.mem_Icc x).2

/-- Since $\varphi \ge 0$, $|\varphi(x)| = \varphi(x)$. -/
theorem abs_eq_self {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (x : ℝ) :
    |φ x| = φ x := abs_of_nonneg (hφ.nonneg x)

/-- Every window function in $\Phi_{m,L}$ satisfies $|\varphi(x)| \le 1$. -/
theorem abs_le_one {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (x : ℝ) :
    |φ x| ≤ 1 := (hφ.abs_eq_self x).trans_le (hφ.le_one x)

/-- Symmetry $\varphi(-x) = \varphi(x)$ of a window function. -/
theorem apply_neg {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (x : ℝ) :
    φ (-x) = φ x := hφ.even x

/-- The topological support of $\varphi \in \Phi_{m,L}$ is contained in $[-m/L, m/L]$. -/
theorem tsupport_subset {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    tsupport φ ⊆ Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ)) :=
  closure_minimal hφ.support_subset isClosed_Icc

/-- Every window function in $\Phi_{m,L}$ has compact topological support. -/
theorem hasCompactSupport {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    HasCompactSupport φ :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ) hφ.tsupport_subset

/-- A window function $\varphi \in \Phi_{m,L}$ vanishes strictly outside $[-m/L, m/L]$. -/
theorem eq_zero_of_lt_abs {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) {x : ℝ}
    (hx : (m : ℝ) / (L : ℝ) < |x|) : φ x = 0 := by
  by_contra hne
  have hmem := hφ.support_subset hne
  rw [Set.mem_Icc, neg_div] at hmem
  exact hx.not_ge (abs_le.mpr hmem)

/-- By continuity and support in $[-m/L, m/L]$, $\varphi(m/L) = 0$ whenever $L > 0$. -/
theorem apply_cutoff_eq_zero {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (hL : 0 < L) : φ ((m : ℝ) / (L : ℝ)) = 0 := by
  let c : ℝ := (m : ℝ) / (L : ℝ)
  have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg m) (Nat.cast_pos.mpr hL).le
  have hzero : φ =ᶠ[𝓝[>] c] 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : c < x)
    rw [← abs_of_pos (hc.trans_lt hx)] at hx
    exact hφ.eq_zero_of_lt_abs hx
  exact tendsto_nhds_unique (hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hzero.symm)

/-- By evenness and continuity, $\varphi(-m/L) = 0$ whenever $L > 0$. -/
theorem apply_neg_cutoff_eq_zero {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (hL : 0 < L) : φ (-(m : ℝ) / (L : ℝ)) = 0 := by
  rw [neg_div, hφ.even, hφ.apply_cutoff_eq_zero hL]

/-- For $L > 0$, $\varphi(x) = 0$ whenever $|x| \ge m/L$ (including at the cutoff endpoints). -/
theorem eq_zero_of_le_abs {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (hL : 0 < L)
    {x : ℝ} (hx : (m : ℝ) / (L : ℝ) ≤ |x|) : φ x = 0 := by
  rcases hx.lt_or_eq with hlt | heq
  · exact hφ.eq_zero_of_lt_abs hlt
  · rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at heq; exact heq ▸ hφ.apply_cutoff_eq_zero hL
    · rw [abs_of_nonpos hx0] at heq
      have hxeq : x = -(m : ℝ) / (L : ℝ) := by rw [neg_div]; linarith
      exact hxeq ▸ hφ.apply_neg_cutoff_eq_zero hL

/-- Any window function $\varphi \in \Phi_{m,L}$ with $L > 0$ necessarily has $m > 0$. -/
theorem pos_m {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (hL : 0 < L) : 0 < m := by
  by_contra! hm
  obtain rfl : m = 0 := Nat.le_zero.mp hm
  have h0 := hφ.apply_cutoff_eq_zero hL
  simp [hφ.apply_zero] at h0

/-- Every window function in $\Phi_{m,L}$ belongs to $L_2(\mathbb{R})$. -/
theorem memLp_two {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    MeasureTheory.MemLp φ 2 MeasureTheory.volume :=
  hφ.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport

end IsWindowFunction

/-! ### Concrete window functions ($\sinh$-type and continuous Kaiser--Bessel) -/

private lemma tendsto_cocompact_of_support_subset_Icc {φ : ℝ → ℝ} {a b : ℝ}
    (hsupp : Function.support φ ⊆ Set.Icc a b) :
    Tendsto φ (Filter.cocompact ℝ) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [isCompact_Icc.compl_mem_cocompact] with x hx
  exact (Function.notMem_support.mp fun hmem ↦ hx (hsupp hmem)).symm

private lemma integrable_of_continuous_of_support_subset_Icc {φ : ℝ → ℝ} {a b : ℝ}
    (hcont : Continuous φ) (hsupp : Function.support φ ⊆ Set.Icc a b) :
    Integrable φ volume :=
  hcont.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ)
      (closure_minimal hsupp isClosed_Icc))

private lemma one_sub_sq_nonneg_iff_mem_Icc {m L : ℕ} (hm : 0 < m) (hL : 0 < L) (x : ℝ) :
    x ∈ Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ)) ↔
      0 ≤ 1 - ((L : ℝ) * x / (m : ℝ)) ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [Set.mem_Icc, neg_div, ← abs_le, sub_nonneg, sq_le_one_iff_abs_le_one, abs_div, abs_mul,
    abs_of_pos hL', abs_of_pos hm', div_le_one hm', ← le_div_iff₀' hL']

/-- The $\sinh$-type window function
$\varphi_{\sinh}(x) = (\sinh \beta)^{-1} \sinh\bigl(\beta \sqrt{1 - (Lx/m)^2}\bigr)\,
\chi_{[-m/L, m/L]}(x)$. -/
noncomputable def sinhWindow (m L : ℕ) (β : ℝ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ)))
    (fun y ↦ (Real.sinh β)⁻¹ *
      Real.sinh (β * Real.sqrt (1 - ((L : ℝ) * y / (m : ℝ)) ^ 2))) x

/-- Unfolds `sinhWindow` as an indicator on $[-m/L, m/L]$. -/
theorem sinhWindow_def (m L : ℕ) (β x : ℝ) :
    sinhWindow m L β x =
      Set.indicator (Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ)))
        (fun y ↦ (Real.sinh β)⁻¹ *
          Real.sinh (β * Real.sqrt (1 - ((L : ℝ) * y / (m : ℝ)) ^ 2))) x := by rfl

private lemma sinhWindow_eq_max {m L : ℕ} (hm : 0 < m) (hL : 0 < L) (β x : ℝ) :
    sinhWindow m L β x =
      (Real.sinh β)⁻¹ *
        Real.sinh (β * Real.sqrt (max 0 (1 - ((L : ℝ) * x / (m : ℝ)) ^ 2))) := by
  rw [sinhWindow_def]
  by_cases hx : x ∈ Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ))
  · rw [Set.indicator_of_mem hx, max_eq_right ((one_sub_sq_nonneg_iff_mem_Icc hm hL x).mp hx)]
  · have hneg : 1 - ((L : ℝ) * x / (m : ℝ)) ^ 2 < 0 :=
      lt_of_not_ge (mt (one_sub_sq_nonneg_iff_mem_Icc hm hL x).mpr hx)
    simp [Set.indicator_of_notMem hx, max_eq_left hneg.le]

/-- For $m, L > 0$ and $\beta > 0$, the $\sinh$-type window $\varphi_{\sinh}$ belongs to
$\Phi_{m,L}$. -/
theorem isWindowFunction_sinhWindow {m L : ℕ} {β : ℝ} (hm : 0 < m) (hL : 0 < L) (hβ : 0 < β) :
    IsWindowFunction m L (sinhWindow m L β) := by
  have hsinhβ : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hsupp : Function.support (sinhWindow m L β) ⊆
      Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ)) := Set.support_indicator_subset
  have hcont : Continuous (sinhWindow m L β) := by
    rw [funext (sinhWindow_eq_max hm hL β)]
    fun_prop
  refine
    { mem_Icc := fun x ↦ ?_
      support_subset := hsupp
      integrable := integrable_of_continuous_of_support_subset_Icc hcont hsupp
      continuous := hcont
      tendsto_cocompact := tendsto_cocompact_of_support_subset_Icc hsupp
      even := fun x ↦ ?_
      antitoneOn := fun x hx y _ hxy ↦ ?_
      apply_zero := ?_ }
  · rw [sinhWindow_eq_max hm hL β x]
    set u := max 0 (1 - ((L : ℝ) * x / (m : ℝ)) ^ 2)
    have hu1 : u ≤ 1 := max_le zero_le_one (sub_le_self 1 (sq_nonneg _))
    have hsqrt1 : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu1
    have hs0 : 0 ≤ Real.sinh (β * Real.sqrt u) := by
      simpa using Real.sinh_le_sinh.mpr (mul_nonneg hβ.le (Real.sqrt_nonneg u))
    have hsβ : Real.sinh (β * Real.sqrt u) ≤ Real.sinh β := Real.sinh_le_sinh.mpr (by nlinarith)
    exact ⟨mul_nonneg (inv_nonneg.mpr hsinhβ.le) hs0,
      (mul_le_mul_of_nonneg_left hsβ (inv_nonneg.mpr hsinhβ.le)).trans_eq
        (inv_mul_cancel₀ hsinhβ.ne')⟩
  · have hsq : ((L : ℝ) * (-x) / (m : ℝ)) ^ 2 = ((L : ℝ) * x / (m : ℝ)) ^ 2 := by ring
    rw [sinhWindow_eq_max hm hL β (-x), sinhWindow_eq_max hm hL β x, hsq]
  · rw [sinhWindow_eq_max hm hL β x, sinhWindow_eq_max hm hL β y]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have h1 : (L : ℝ) * x / (m : ℝ) ≤ (L : ℝ) * y / (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hL'.le) hm'.le
    have h2 : ((L : ℝ) * x / (m : ℝ)) ^ 2 ≤ ((L : ℝ) * y / (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg hL'.le hx) hm'.le) h1 2
    have h3 : max 0 (1 - ((L : ℝ) * y / (m : ℝ)) ^ 2) ≤
        max 0 (1 - ((L : ℝ) * x / (m : ℝ)) ^ 2) := max_le_max_left 0 (sub_le_sub_left h2 1)
    exact mul_le_mul_of_nonneg_left
      (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) hβ.le))
      (inv_nonneg.mpr hsinhβ.le)
  · rw [sinhWindow_eq_max hm hL β 0]; simp [inv_mul_cancel₀ hsinhβ.ne']

private lemma monotoneOn_besselI_zero : MonotoneOn (Real.besselI 0) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  have hx' := Real.hasSum_besselI_natCast 0 x
  have hy' := Real.hasSum_besselI_natCast 0 y
  norm_num at hx' hy'
  refine hasSum_le (fun j ↦ ?_) hx' hy'
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (by positivity)

private lemma one_lt_besselI_zero_of_pos {β : ℝ} (hβ : 0 < β) : 1 < Real.besselI 0 β := by
  have hle := sum_le_hasSum ({0, 1} : Finset ℕ) (fun j _ ↦ by positivity)
    (Real.hasSum_besselI_natCast 0 β)
  rw [Finset.sum_pair zero_ne_one] at hle
  norm_num at hle
  linarith [show 0 < (β / 2) ^ 2 by positivity]

/-- The continuous Kaiser--Bessel window function
$\varphi_{\mathrm{cKB}}(x) = \frac{I_0(\beta \sqrt{1 - (Lx/m)^2}) - 1}{I_0(\beta) - 1}\,
\chi_{[-m/L, m/L]}(x)$. -/
noncomputable def cKBWindow (m L : ℕ) (β : ℝ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ)))
    (fun y ↦ (Real.besselI 0 (β * Real.sqrt (1 - ((L : ℝ) * y / (m : ℝ)) ^ 2)) - 1) /
      (Real.besselI 0 β - 1)) x

/-- Unfolds `cKBWindow` as an indicator on $[-m/L, m/L]$. -/
theorem cKBWindow_def (m L : ℕ) (β x : ℝ) :
    cKBWindow m L β x =
      Set.indicator (Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ)))
        (fun y ↦ (Real.besselI 0 (β * Real.sqrt (1 - ((L : ℝ) * y / (m : ℝ)) ^ 2)) - 1) /
          (Real.besselI 0 β - 1)) x := by rfl

private lemma cKBWindow_eq_max {m L : ℕ} (hm : 0 < m) (hL : 0 < L) (β x : ℝ) :
    cKBWindow m L β x =
      (Real.besselI 0 (β * Real.sqrt (max 0 (1 - ((L : ℝ) * x / (m : ℝ)) ^ 2))) - 1) /
        (Real.besselI 0 β - 1) := by
  rw [cKBWindow_def]
  by_cases hx : x ∈ Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ))
  · rw [Set.indicator_of_mem hx, max_eq_right ((one_sub_sq_nonneg_iff_mem_Icc hm hL x).mp hx)]
  · have hneg : 1 - ((L : ℝ) * x / (m : ℝ)) ^ 2 < 0 :=
      lt_of_not_ge (mt (one_sub_sq_nonneg_iff_mem_Icc hm hL x).mpr hx)
    simp [Set.indicator_of_notMem hx, max_eq_left hneg.le]

/-- For $m, L > 0$ and $\beta > 0$, the continuous Kaiser--Bessel window $\varphi_{\mathrm{cKB}}$
belongs to $\Phi_{m,L}$. -/
theorem isWindowFunction_cKBWindow {m L : ℕ} {β : ℝ} (hm : 0 < m) (hL : 0 < L) (hβ : 0 < β) :
    IsWindowFunction m L (cKBWindow m L β) := by
  have hbβ : 0 < Real.besselI 0 β - 1 := sub_pos.mpr (one_lt_besselI_zero_of_pos hβ)
  have hsupp : Function.support (cKBWindow m L β) ⊆
      Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ)) := Set.support_indicator_subset
  have hcont_I0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have hcont : Continuous (cKBWindow m L β) := by
    rw [funext (cKBWindow_eq_max hm hL β)]
    exact ((hcont_I0.comp (by fun_prop)).sub continuous_const).div_const _
  refine { mem_Icc := fun x ↦ ?_, support_subset := hsupp,
           integrable := integrable_of_continuous_of_support_subset_Icc hcont hsupp,
           continuous := hcont, tendsto_cocompact := tendsto_cocompact_of_support_subset_Icc hsupp,
           even := fun x ↦ ?_, antitoneOn := fun x hx y _ hxy ↦ ?_, apply_zero := ?_ }
  · rw [cKBWindow_eq_max hm hL β x]
    set u := max 0 (1 - ((L : ℝ) * x / (m : ℝ)) ^ 2)
    have hu1 : u ≤ 1 := max_le zero_le_one (sub_le_self 1 (sq_nonneg _))
    have hsqrt1 : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu1
    have harg0 : 0 ≤ β * Real.sqrt u := mul_nonneg hβ.le (Real.sqrt_nonneg u)
    have hnum0 : 0 ≤ Real.besselI 0 (β * Real.sqrt u) - 1 :=
      sub_nonneg.mpr (Real.one_le_besselI_zero_left _)
    have hnumβ : Real.besselI 0 (β * Real.sqrt u) - 1 ≤ Real.besselI 0 β - 1 :=
      sub_le_sub_right (monotoneOn_besselI_zero harg0 hβ.le (by nlinarith)) 1
    exact ⟨div_nonneg hnum0 hbβ.le, (div_le_one hbβ).mpr hnumβ⟩
  · have hsq : ((L : ℝ) * (-x) / (m : ℝ)) ^ 2 = ((L : ℝ) * x / (m : ℝ)) ^ 2 := by ring
    rw [cKBWindow_eq_max hm hL β (-x), cKBWindow_eq_max hm hL β x, hsq]
  · rw [cKBWindow_eq_max hm hL β x, cKBWindow_eq_max hm hL β y]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have h1 : (L : ℝ) * x / (m : ℝ) ≤ (L : ℝ) * y / (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hL'.le) hm'.le
    have h2 : ((L : ℝ) * x / (m : ℝ)) ^ 2 ≤ ((L : ℝ) * y / (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg hL'.le hx) hm'.le) h1 2
    have h3 : max 0 (1 - ((L : ℝ) * y / (m : ℝ)) ^ 2) ≤
        max 0 (1 - ((L : ℝ) * x / (m : ℝ)) ^ 2) := max_le_max_left 0 (sub_le_sub_left h2 1)
    have hmono := monotoneOn_besselI_zero (mul_nonneg hβ.le (Real.sqrt_nonneg _))
      (mul_nonneg hβ.le (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) hβ.le)
    exact div_le_div_of_nonneg_right (sub_le_sub_right hmono 1) hbβ.le
  · rw [cKBWindow_eq_max hm hL β 0]; simp [div_self hbβ.ne']

/-! ### Multivariate window, regularized `sinc` $\psi$, and Fourier product factorization -/

/-- The tensor-product multivariate window function
$\varphi(\boldsymbol{x}) = \prod_{i=1}^d \varphi(x_i)$ on $\mathbb{R}^d$. -/
noncomputable def mvWindow {d : ℕ} (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, φ (x i)

/-- Unfolds `mvWindow` as the coordinatewise product of $\varphi$. -/
theorem mvWindow_def {d : ℕ} (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mvWindow φ x = ∏ i : Fin d, φ (x i) := by rfl

/-- For $\varphi \in \Phi_{m,L}$, $\varphi(\boldsymbol{0}) = 1$. -/
theorem mvWindow_zero {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    mvWindow φ (0 : EuclideanSpace ℝ (Fin d)) = 1 := by simp [mvWindow_def, hφ.apply_zero]

/-- For $\varphi \in \Phi_{m,L}$, `mvWindow φ` is even. -/
theorem mvWindow_neg {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (x : EuclideanSpace ℝ (Fin d)) : mvWindow φ (-x) = mvWindow φ x := by
  simp [mvWindow_def, hφ.apply_neg]

/-- For $\varphi \in \Phi_{m,L}$, `mvWindow φ x ∈ [0, 1]` for all
$\boldsymbol{x} \in \mathbb{R}^d$. -/
theorem mvWindow_mem_Icc {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (x : EuclideanSpace ℝ (Fin d)) : mvWindow φ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mvWindow_def, Set.mem_Icc]
  exact ⟨Finset.prod_nonneg fun i _ ↦ hφ.nonneg (x i),
    Finset.prod_le_one₀ (fun i _ ↦ hφ.nonneg (x i)) fun i _ ↦ hφ.le_one (x i)⟩

/-- Continuity of `mvWindow φ` for $\varphi \in \Phi_{m,L}$. -/
theorem continuous_mvWindow {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    Continuous (mvWindow (d := d) φ) := by
  unfold mvWindow
  have := hφ.continuous
  fun_prop

/-- The multivariate regularized sinc function
$\psi(\boldsymbol{x}) = \mathrm{sinc}(L\pi\boldsymbol{x})\,\varphi(\boldsymbol{x})$. -/
noncomputable def regSinc {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mvSinc (((L : ℝ) * Real.pi) • x) * mvWindow φ x

/-- Unfolds `regSinc` into `mvSinc (((L : ℝ) * Real.pi) • x) * mvWindow φ x`. -/
theorem regSinc_def {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regSinc L φ x = mvSinc (((L : ℝ) * Real.pi) • x) * mvWindow φ x := by rfl

/-- Coordinatewise product decomposition
$\psi(\boldsymbol{x}) = \prod_{i=1}^d \mathrm{sinc}(L\pi x_i)\,\varphi(x_i)$. -/
theorem regSinc_eq_prod {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regSinc L φ x = ∏ i : Fin d, (Real.sinc ((L : ℝ) * Real.pi * x i) * φ (x i)) := by
  rw [regSinc_def, mvSinc_def, mvWindow_def, ← Finset.prod_mul_distrib]
  rfl

/-- Complex-valued coercion of the multivariate regularized sinc function $\psi$. -/
noncomputable def regSincComplex {d : ℕ} (L : ℕ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (regSinc L φ x : ℂ)

/-- Unfolds `regSincComplex` as `(regSinc L φ x : ℂ)`. -/
theorem regSincComplex_def {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regSincComplex L φ x = (regSinc L φ x : ℂ) := by rfl

/-- Evaluation of `regSincComplex` coerces `regSinc`. -/
@[simp, grind =]
theorem regSincComplex_apply {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regSincComplex L φ x = (regSinc L φ x : ℂ) := by rfl

/-- The Fourier transform $\hat{\psi}(\boldsymbol{v}) = \int_{\mathbb{R}^d}
\psi(\boldsymbol{x})\, e^{-2\pi i \langle \boldsymbol{x}, \boldsymbol{v}\rangle}\,
\mathrm{d}\boldsymbol{x}$ of the regularized sinc kernel. -/
noncomputable def regSincFourier {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  𝓕 (regSincComplex L φ)

/-- Unfolds `regSincFourier` to the Fourier transform `𝓕 (regSincComplex L φ)`. -/
theorem regSincFourier_def {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) :
    regSincFourier (d := d) L φ = 𝓕 (regSincComplex L φ) := by rfl

/-- The univariate regularized sinc Fourier transform
$\hat{\psi}_1(v) = \int_{\mathbb{R}} \mathrm{sinc}(L\pi x)\,\varphi(x)\,e^{-2\pi i x v}\,
\mathrm{d}x$. -/
noncomputable def regSincFourier1D (L : ℕ) (φ : ℝ → ℝ) (v : ℝ) : ℂ :=
  𝓕 (fun x : ℝ ↦ (Real.sinc ((L : ℝ) * Real.pi * x) * φ x : ℂ)) v

/-- Unfolds `regSincFourier1D` to the 1D Fourier transform. -/
theorem regSincFourier1D_def (L : ℕ) (φ : ℝ → ℝ) (v : ℝ) :
    regSincFourier1D L φ v =
      𝓕 (fun x : ℝ ↦ (Real.sinc ((L : ℝ) * Real.pi * x) * φ x : ℂ)) v := by rfl

/-- At the origin, $\psi(\boldsymbol{0}) = 1$ for every $\varphi \in \Phi_{m,L}$. -/
theorem regSinc_zero {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    regSinc L φ (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  rw [regSinc_def, smul_zero, mvSinc_zero, mvWindow_zero hφ, one_mul]

/-- Symmetry $\psi(-\boldsymbol{x}) = \psi(\boldsymbol{x})$ for $\varphi \in \Phi_{m,L}$. -/
theorem regSinc_neg {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (x : EuclideanSpace ℝ (Fin d)) : regSinc L φ (-x) = regSinc L φ x := by
  rw [regSinc_def, smul_neg, mvSinc_neg, mvWindow_neg hφ, regSinc_def]

/-- Uniform bound $|\psi(\boldsymbol{x})| \le 1$ for $\varphi \in \Phi_{m,L}$. -/
theorem abs_regSinc_le_one {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (x : EuclideanSpace ℝ (Fin d)) : |regSinc L φ x| ≤ 1 := by
  rw [regSinc_def, abs_mul, abs_of_nonneg (mvWindow_mem_Icc hφ x).1]
  nlinarith [abs_mvSinc_le_one (((L : ℝ) * Real.pi) • x),
    (mvWindow_mem_Icc hφ x).1, (mvWindow_mem_Icc hφ x).2]

/-- Continuity of $\psi$ on $\mathbb{R}^d$ for $\varphi \in \Phi_{m,L}$. -/
theorem continuous_regSinc {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    Continuous (regSinc (d := d) L φ) := by
  unfold regSinc
  have := continuous_mvWindow (d := d) hφ
  fun_prop

/-- The support of $\psi$ is contained in the cube $[-m/L, m/L]^d$. -/
theorem support_regSinc_subset {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    Function.support (regSinc (d := d) L φ) ⊆
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, x i ∈ Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ))} := by
  intro x hx i
  rw [Function.mem_support, regSinc_eq_prod] at hx
  exact hφ.support_subset (right_ne_zero_of_mul fun h0 ↦
    hx (Finset.prod_eq_zero (Finset.mem_univ i) h0))

/-- For $\varphi \in \Phi_{m,L}$, $\psi$ has compact topological support in $\mathbb{R}^d$. -/
theorem hasCompactSupport_regSinc {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    HasCompactSupport (regSinc (d := d) L φ) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm ''
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-(m : ℝ) / (L : ℝ)) ((m : ℝ) / (L : ℝ)))
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hsub : Function.support (regSinc (d := d) L φ) ⊆ K := fun x hx ↦
    ⟨EuclideanSpace.equiv (Fin d) ℝ x, fun i _ ↦ support_regSinc_subset hφ hx i,
      (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply x⟩
  exact IsCompact.of_isClosed_subset hK (isClosed_tsupport _) (closure_minimal hsub hK.isClosed)

/-- For $\varphi \in \Phi_{m,L}$, $\psi$ is integrable on $\mathbb{R}^d$. -/
theorem integrable_regSinc {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    MeasureTheory.Integrable (regSinc (d := d) L φ) MeasureTheory.volume :=
  (continuous_regSinc hφ).integrable_of_hasCompactSupport (hasCompactSupport_regSinc hφ)

/-- For $\varphi \in \Phi_{m,L}$, the complexified kernel `regSincComplex L φ` is integrable on
$\mathbb{R}^d$. -/
theorem integrable_regSincComplex {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    MeasureTheory.Integrable (regSincComplex (d := d) L φ) MeasureTheory.volume :=
  Complex.ofRealCLM.integrable_comp (integrable_regSinc hφ)

/-- For $\varphi \in \Phi_{m,L}$, `regSincComplex L φ` belongs to $L_2(\mathbb{R}^d)$. -/
theorem memLp_two_regSincComplex {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    MeasureTheory.MemLp (regSincComplex (d := d) L φ) 2 MeasureTheory.volume :=
  (Complex.continuous_ofReal.comp (continuous_regSinc hφ)).memLp_of_hasCompactSupport
    ((hasCompactSupport_regSinc hφ).comp_left Complex.ofReal_zero)

/-- $\psi(\boldsymbol{x}) = 0$ whenever some coordinate satisfies $|x_i| > m/L$. -/
theorem regSinc_eq_zero_of_abs_gt {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hx : (m : ℝ) / (L : ℝ) < |x i|) :
    regSinc L φ x = 0 := by
  rw [regSinc_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hφ.eq_zero_of_lt_abs hx, mul_zero])

/-- For $L > 0$, $\psi(\boldsymbol{x}) = 0$ whenever some coordinate lies on the cutoff boundary
$|x_i| = m/L$. -/
theorem regSinc_eq_zero_of_coord_eq_cutoff {d m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L) {x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hx : |x i| = (m : ℝ) / (L : ℝ)) : regSinc L φ x = 0 := by
  rw [regSinc_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [hφ.eq_zero_of_le_abs hL hx.symm.le, mul_zero])

/-- For $L > 0$, $\psi(\boldsymbol{x}) = 0$ whenever some coordinate satisfies $|x_i| \ge m/L$. -/
theorem regSinc_eq_zero_of_abs_ge {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (hL : 0 < L) {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hx : (m : ℝ) / (L : ℝ) ≤ |x i|) :
    regSinc L φ x = 0 := by
  rw [regSinc_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hφ.eq_zero_of_le_abs hL hx, mul_zero])

/-- Tensor-product Fubini factorization
$\hat{\psi}(\boldsymbol{v}) = \prod_{i=1}^d \hat{\psi}_1(v_i)$ on $\mathbb{R}^d$. -/
theorem regSincFourier_eq_prod {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    regSincFourier L φ v = ∏ i : Fin d, regSincFourier1D L φ (v i) := by
  rw [regSincFourier_def, Real.fourier_eq',
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  simp_rw [regSincFourier1D_def, Real.fourier_real_eq_integral_exp_smul,
    ← MeasureTheory.integral_fintype_prod_volume_eq_prod]
  congr 1 with x
  have hinner : (-2 * Real.pi * ⟪WithLp.toLp 2 x, v⟫ : ℝ) =
      ∑ i : Fin d, (-2 * Real.pi * x i * v i) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [hinner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, regSincComplex_apply,
    regSinc_eq_prod, Complex.ofReal_prod, Complex.ofReal_mul, smul_eq_mul,
    ← Finset.prod_mul_distrib]

/-- For $\varphi \in \Phi_{m,L}$, $\hat{\psi}$ is continuous on $\mathbb{R}^d$. -/
theorem continuous_regSincFourier {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    Continuous (regSincFourier (d := d) L φ) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (integrable_regSincComplex hφ)

/-! ### Unconditional positivity and nonvanishing of $\hat{\psi}$ on $[-L/2, L/2]^d$ -/

private lemma integrable_regSinc1D {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    Integrable (fun x : ℝ ↦ Real.sinc ((L : ℝ) * Real.pi * x) * φ x) volume :=
  integrable_of_continuous_of_support_subset_Icc
    (a := -(m : ℝ) / (L : ℝ)) (b := (m : ℝ) / (L : ℝ))
    (by have := hφ.continuous; fun_prop)
    (fun _ hx ↦ hφ.support_subset (right_ne_zero_of_mul hx))

private lemma integrable_fourier_regSinc1D {m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (v : ℝ) :
    Integrable (fun x : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I) •
        (Real.sinc ((L : ℝ) * Real.pi * x) * φ x : ℂ)) volume := by
  have hc : Integrable (fun x : ℝ ↦ (Real.sinc ((L : ℝ) * Real.pi * x) * φ x : ℂ)) volume := by
    simpa [Complex.ofReal_mul] using Complex.ofRealCLM.integrable_comp (integrable_regSinc1D hφ)
  have hiff := (Real.fourierIntegral_convergent_iff (V := ℝ) (E := ℂ) (μ := volume)
    (f := fun x : ℝ ↦ (Real.sinc ((L : ℝ) * Real.pi * x) * φ x : ℂ)) v).mpr hc
  exact hiff.congr (Eventually.of_forall fun x ↦ by
    simp [Circle.smul_def, Real.fourierChar_apply, mul_comm x v, mul_assoc])

/-- Since $x \mapsto \mathrm{sinc}(L\pi x)\,\varphi(x)$ is even and integrable, the imaginary part
of $\hat{\psi}_1(v)$ vanishes for every $v \in \mathbb{R}$. -/
theorem regSincFourier1D_im_eq_zero {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (v : ℝ) : (regSincFourier1D L φ v).im = 0 := by
  rw [regSincFourier1D_def, Real.fourier_real_eq_integral_exp_smul]
  have him : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I) •
      (Real.sinc ((L : ℝ) * Real.pi * x) * φ x : ℂ)).im =
      ∫ x : ℝ, (Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I) •
        (Real.sinc ((L : ℝ) * Real.pi * x) * φ x : ℂ)).im := by
    simpa using (Complex.imCLM.integral_comp_comm (integrable_fourier_regSinc1D hφ v)).symm
  rw [him]
  let g : ℝ → ℝ := fun x ↦ (Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I) •
    (Real.sinc ((L : ℝ) * Real.pi * x) * φ x : ℂ)).im
  change ∫ x : ℝ, g x = 0
  have hodd : ∀ x : ℝ, g (-x) = -g x := fun x ↦ by
    simp only [g, smul_eq_mul, Complex.exp_mul_I, Complex.mul_im, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.ofReal_re, Complex.ofReal_im, hφ.apply_neg]
    have h1 : -2 * Real.pi * -x * v = -(-2 * Real.pi * x * v) := by ring
    have h2 : (L : ℝ) * Real.pi * -x = -((L : ℝ) * Real.pi * x) := by ring
    rw [h1, h2, Real.sin_neg, Real.sinc_neg]; ring
  have hneg : ∫ x : ℝ, g (-x) = ∫ x : ℝ, g x := integral_neg_eq_self g volume
  simp_rw [hodd, integral_neg] at hneg
  linarith

/-- For $\varphi \in \Phi_{m,L}$ and $L > 0$, the real part of $\hat{\psi}_1(v)$ equals the
half-interval cosine integral
$2 \int_0^{m/L} \varphi(x)\,\mathrm{sinc}(L\pi x)\,\cos(2\pi v x)\,\mathrm{d}x$. -/
theorem regSincFourier1D_re_eq {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (hL : 0 < L)
    (v : ℝ) :
    (regSincFourier1D L φ v).re =
      2 * ∫ x in (0 : ℝ)..((m : ℝ) / (L : ℝ)),
        φ x * Real.sinc ((L : ℝ) * Real.pi * x) * Real.cos (2 * Real.pi * v * x) := by
  let c : ℝ := (m : ℝ) / (L : ℝ)
  let H : ℝ → ℝ := fun x ↦
    φ x * Real.sinc ((L : ℝ) * Real.pi * x) * Real.cos (2 * Real.pi * v * x)
  have hH_cont : Continuous H := by have := hφ.continuous; fun_prop
  have hre : (regSincFourier1D L φ v).re = ∫ x : ℝ, H x := by
    rw [regSincFourier1D_def, Real.fourier_real_eq_integral_exp_smul]
    have hcomm : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I) •
        (Real.sinc ((L : ℝ) * Real.pi * x) * φ x : ℂ)).re =
        ∫ x : ℝ, (Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I) •
          (Real.sinc ((L : ℝ) * Real.pi * x) * φ x : ℂ)).re := by
      simpa using (Complex.reCLM.integral_comp_comm (integrable_fourier_regSinc1D hφ v)).symm
    rw [hcomm]
    congr 1 with x
    simp only [H, smul_eq_mul, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im]
    have hc : -2 * Real.pi * x * v = -(2 * Real.pi * v * x) := by ring
    rw [hc, Real.cos_neg]; ring
  have hsupp : Function.support H ⊆ Set.Ioc (-c) c := fun x hx ↦ by
    have hφx : φ x ≠ 0 := fun h0 ↦ hx (by simp [H, h0])
    have hmem := hφ.support_subset hφx
    rw [neg_div] at hmem
    exact ⟨lt_of_le_of_ne hmem.1 fun heq ↦ hφx (by
      rw [← heq, ← neg_div]; exact hφ.apply_neg_cutoff_eq_zero hL), hmem.2⟩
  rw [hre, ← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hH_cont.intervalIntegrable _ _) (hH_cont.intervalIntegrable _ _)]
  have heven : ∀ x : ℝ, H (-x) = H x := fun x ↦ by
    simp only [H, hφ.apply_neg]
    have h1 : (L : ℝ) * Real.pi * -x = -((L : ℝ) * Real.pi * x) := by ring
    have h2 : 2 * Real.pi * v * -x = -(2 * Real.pi * v * x) := by ring
    rw [h1, h2, Real.sinc_neg, Real.cos_neg]
  have hleft : (∫ x in (-c)..0, H x) = ∫ x in (0 : ℝ)..c, H x := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := c) H
    simp only [neg_zero, heven] at hcomp; exact hcomp.symm
  rw [hleft]; ring

private lemma sinc_mul_cos_decomp (L : ℕ) (v x : ℝ) :
    (L : ℝ) * Real.pi * (2 * Real.sinc ((L : ℝ) * Real.pi * x) * Real.cos (2 * Real.pi * v * x)) =
      Real.pi * ((L : ℝ) + 2 * v) * Real.sinc (Real.pi * ((L : ℝ) + 2 * v) * x) +
        Real.pi * ((L : ℝ) - 2 * v) * Real.sinc (Real.pi * ((L : ℝ) - 2 * v) * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp; ring
  · refine mul_right_cancel₀ hx ?_
    set A := (L : ℝ) * Real.pi * x
    set B := 2 * Real.pi * v * x
    set ω₁ := Real.pi * ((L : ℝ) + 2 * v)
    set ω₂ := Real.pi * ((L : ℝ) - 2 * v)
    have hLHS : (L : ℝ) * Real.pi * (2 * Real.sinc A * Real.cos B) * x =
        2 * (A * Real.sinc A) * Real.cos B := by simp only [A]; ring
    have hRHS : (ω₁ * Real.sinc (ω₁ * x) + ω₂ * Real.sinc (ω₂ * x)) * x =
        (ω₁ * x) * Real.sinc (ω₁ * x) + (ω₂ * x) * Real.sinc (ω₂ * x) := by ring
    have h1 : ω₁ * x = A + B := by simp only [ω₁, A, B]; ring
    have h2 : ω₂ * x = A - B := by simp only [ω₂, A, B]; ring
    rw [hLHS, hRHS, Real.mul_sinc, Real.mul_sinc, Real.mul_sinc, h1, h2,
      Real.sin_add, Real.sin_sub]
    ring

private lemma sum_adjacent_periods {g : ℝ → ℝ} (hg : Continuous g) (T : ℝ) (n : ℕ) :
    (∫ x in (0 : ℝ)..((n : ℝ) * T), g x) =
      ∑ k ∈ Finset.range n, ∫ x in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T), g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih,
      intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)]

private lemma period_pair_eq_on_Ioo {φ : ℝ → ℝ} {ω : ℝ} (hω : 0 < ω) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.pi / ω)) :
    let p := Real.pi / ω
    let a := (k : ℝ) * (2 * p)
    let g := fun x ↦ ω * φ x * Real.sinc (ω * x)
    g (t + a) + g (t + (a + p)) =
      (φ (t + a) / (t + a) - φ (t + a + p) / (t + a + p)) * Real.sin (ω * t) := by
  intro p a g
  have hp : 0 < p := div_pos Real.pi_pos hω
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) (by positivity)
  have hta : 0 < t + a := add_pos_of_pos_of_nonneg ht.1 ha
  have htap : 0 < t + (a + p) := add_pos ht.1 (add_pos_of_nonneg_of_pos ha hp)
  have hωta : ω * (t + a) ≠ 0 := mul_ne_zero hω.ne' hta.ne'
  have hωtap : ω * (t + (a + p)) ≠ 0 := mul_ne_zero hω.ne' htap.ne'
  have harg1 : ω * (t + a) = ω * t + (k : ℝ) * (2 * Real.pi) := by
    simp only [a, p]; field_simp
  have harg2 : ω * (t + (a + p)) = (ω * t + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
    simp only [a, p]; field_simp; ring
  have hsin1 : Real.sin (ω * (t + a)) = Real.sin (ω * t) := by
    rw [harg1, Real.sin_add_nat_mul_two_pi]
  have hsin2 : Real.sin (ω * (t + (a + p))) = -Real.sin (ω * t) := by
    rw [harg2, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  simp only [g, Real.sinc_of_ne_zero hωta, Real.sinc_of_ne_zero hωtap, hsin1, hsin2]
  have hta' : t + (a + p) = t + a + p := by ring
  rw [hta']
  have hta_ne : t + a ≠ 0 := hta.ne'
  have htap_ne : t + a + p ≠ 0 := by linarith
  have hω_ne : ω ≠ 0 := hω.ne'
  field_simp
  ring

private lemma period_pair_nonneg_on_Ioo {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    {ω : ℝ} (hω : 0 < ω) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / ω)) :
    let p := Real.pi / ω
    let a := (k : ℝ) * (2 * p)
    let g := fun x ↦ ω * φ x * Real.sinc (ω * x)
    0 ≤ g (t + a) + g (t + (a + p)) := by
  intro p a g
  rw [period_pair_eq_on_Ioo hω k ht]
  have hp : 0 < p := div_pos Real.pi_pos hω
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) (by positivity)
  have hta : 0 < t + a := add_pos_of_pos_of_nonneg ht.1 ha
  have htap : 0 < t + a + p := add_pos hta hp
  have hsin : 0 < Real.sin (ω * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ht.1) ((lt_div_iff₀' hω).mp ht.2)
  have hant : φ (t + a + p) ≤ φ (t + a) := hφ.antitoneOn hta.le htap.le (by linarith)
  have hdiv1 : φ (t + a + p) / (t + a + p) ≤ φ (t + a) / (t + a + p) :=
    div_le_div_of_nonneg_right hant htap.le
  have hdiv2 : φ (t + a) / (t + a + p) ≤ φ (t + a) / (t + a) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hta (by linarith)) (hφ.nonneg _)
  exact mul_nonneg (sub_nonneg.mpr (hdiv1.trans hdiv2)) hsin.le

private lemma integral_nonneg_of_nonneg_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hnonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ f t) : 0 ≤ ∫ t in a..b, f t := by
  rcases hab.eq_or_lt with rfl | _
  · simp
  · rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_)
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall hnonneg

private lemma integral_mul_sinc_pos {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    {ω : ℝ} (hω : 0 < ω) :
    0 < ∫ x in (0 : ℝ)..((m : ℝ) / (L : ℝ)), ω * φ x * Real.sinc (ω * x) := by
  let c : ℝ := (m : ℝ) / (L : ℝ)
  let p : ℝ := Real.pi / ω
  let g : ℝ → ℝ := fun x ↦ ω * φ x * Real.sinc (ω * x)
  have hp : 0 < p := div_pos Real.pi_pos hω
  have hg : Continuous g := by have := hφ.continuous; fun_prop
  let K : ℕ := Nat.ceil (c / (2 * p)) + 1
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hcB : c ≤ (K : ℝ) * (2 * p) :=
    (div_le_iff₀ (by positivity : 0 < 2 * p)).mp
      ((Nat.le_ceil (c / (2 * p))).trans (by exact_mod_cast Nat.le_succ _))
  have hext : (∫ x in (0 : ℝ)..c, g x) = ∫ x in (0 : ℝ)..((K : ℝ) * (2 * p)), g x := by
    symm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 c) (hg.intervalIntegrable c ((K : ℝ) * (2 * p)))]
    have htail : (∫ x in c..((K : ℝ) * (2 * p)), g x) = 0 := by
      rw [intervalIntegral.integral_of_le hcB]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      simp [g, hφ.eq_zero_of_lt_abs (hx.1.trans_le (le_abs_self x))]
    rw [htail, add_zero]
  rw [hext, sum_adjacent_periods hg (2 * p) K]
  have hperiod_eq : ∀ k : ℕ,
      (∫ x in ((k : ℝ) * (2 * p))..(((k + 1 : ℕ) : ℝ) * (2 * p)), g x) =
        ∫ t in (0 : ℝ)..p,
          (g (t + (k : ℝ) * (2 * p)) + g (t + ((k : ℝ) * (2 * p) + p))) := by
    intro k
    set a := (k : ℝ) * (2 * p)
    have ha2 : ((k + 1 : ℕ) : ℝ) * (2 * p) = (a + p) + p := by simp only [a]; push_cast; ring
    rw [ha2, ← intervalIntegral.integral_add_adjacent_intervals (b := a + p)
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have h1 : (∫ t in (0 : ℝ)..p, g (t + a)) = ∫ x in a..(a + p), g x := by
      rw [intervalIntegral.integral_comp_add_right]; simp [add_comm p a]
    have h2 : (∫ t in (0 : ℝ)..p, g (t + (a + p))) = ∫ x in (a + p)..((a + p) + p), g x := by
      rw [intervalIntegral.integral_comp_add_right]; simp [add_comm p (a + p)]
    rw [← h1, ← h2, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t ↦ g (t + a)).intervalIntegrable 0 p)
      ((by fun_prop : Continuous fun t ↦ g (t + (a + p))).intervalIntegrable 0 p)]
  have hnonneg : ∀ k ∈ Finset.range K,
      0 ≤ ∫ x in ((k : ℝ) * (2 * p))..(((k + 1 : ℕ) : ℝ) * (2 * p)), g x := by
    intro k _
    rw [hperiod_eq k]
    exact integral_nonneg_of_nonneg_on_Ioo hp.le fun t ht ↦ period_pair_nonneg_on_Ioo hφ hω k ht
  refine Finset.sum_pos' hnonneg ⟨0, Finset.mem_range.mpr hK1, ?_⟩
  rw [hperiod_eq 0]
  let f₀ : ℝ → ℝ := fun t ↦ g (t + (0 : ℕ) * (2 * p)) + g (t + ((0 : ℕ) * (2 * p) + p))
  have hf₀ : Continuous f₀ := by fun_prop
  have h0pos : 0 < φ 0 := by rw [hφ.apply_zero]; exact zero_lt_one
  have hpos_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < φ t :=
    hφ.continuous.continuousAt.eventually (lt_mem_nhds h0pos)
  obtain ⟨r, hr0, hrφ⟩ := Metric.eventually_nhds_iff.mp hpos_nhds
  let δ : ℝ := min p (r / 2)
  have hδ0 : 0 < δ := lt_min hp (half_pos hr0)
  have hδp : δ ≤ p := min_le_left _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ)
    (hf₀.intervalIntegrable _ _) (hf₀.intervalIntegrable _ _)]
  have hleft_pos : 0 < ∫ t in (0 : ℝ)..δ, f₀ t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hf₀.intervalIntegrable _ _) ?_ hδ0
    intro t ht
    have htp : t ∈ Set.Ioo 0 p := ⟨ht.1, ht.2.trans_le hδp⟩
    change 0 < g (t + (0 : ℕ) * (2 * p)) + g (t + ((0 : ℕ) * (2 * p) + p))
    rw [period_pair_eq_on_Ioo hω 0 htp]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hφt : 0 < φ t := by
      refine hrφ (y := t) ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans (lt_of_le_of_lt (min_le_right p (r / 2)) (half_lt_self hr0))
    have hsin : 0 < Real.sin (ω * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hω htp.1) ((lt_div_iff₀' hω).mp htp.2)
    have hant : φ (t + p) ≤ φ t := hφ.antitoneOn htp.1.le (add_pos htp.1 hp).le (by linarith)
    have hdiv1 : φ (t + p) / (t + p) ≤ φ t / (t + p) :=
      div_le_div_of_nonneg_right hant (add_pos htp.1 hp).le
    have hdiv2 : φ t / (t + p) < φ t / t := div_lt_div_of_pos_left hφt htp.1 (by linarith)
    exact mul_pos (sub_pos.mpr (hdiv1.trans_lt hdiv2)) hsin
  have hright_nonneg : 0 ≤ ∫ t in δ..p, f₀ t :=
    integral_nonneg_of_nonneg_on_Ioo hδp fun t ht ↦
      period_pair_nonneg_on_Ioo hφ hω 0 ⟨hδ0.trans ht.1, ht.2⟩
  linarith

private lemma integral_mul_sinc_nonneg_of_nonneg {m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ ∫ x in (0 : ℝ)..((m : ℝ) / (L : ℝ)), ω * φ x * Real.sinc (ω * x) := by
  rcases hω.eq_or_lt with rfl | hpos
  · simp
  · exact (integral_mul_sinc_pos hφ hpos).le

/-- **1D regularized sinc Fourier positivity**: for every window function $\varphi \in \Phi_{m,L}$,
$L > 0$, and $|v| \le L/2$, the real part of $\hat{\psi}_1(v)$ is strictly positive. -/
theorem regSincFourier1D_re_pos {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (hL : 0 < L) {v : ℝ} (hv : |v| ≤ (L : ℝ) / 2) :
    0 < (regSincFourier1D L φ v).re := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hLpi : 0 < (L : ℝ) * Real.pi := mul_pos hL' Real.pi_pos
  suffices hpos : 0 < ((L : ℝ) * Real.pi) * (regSincFourier1D L φ v).re by
    exact pos_of_mul_pos_right hpos hLpi.le
  let c : ℝ := (m : ℝ) / (L : ℝ)
  let ω₁ : ℝ := Real.pi * ((L : ℝ) + 2 * v)
  let ω₂ : ℝ := Real.pi * ((L : ℝ) - 2 * v)
  have hdecomp : ((L : ℝ) * Real.pi) * (regSincFourier1D L φ v).re =
      (∫ x in (0 : ℝ)..c, ω₁ * φ x * Real.sinc (ω₁ * x)) +
        (∫ x in (0 : ℝ)..c, ω₂ * φ x * Real.sinc (ω₂ * x)) := by
    rw [regSincFourier1D_re_eq hφ hL v]
    have hmul : ((L : ℝ) * Real.pi) *
        (2 * ∫ x in (0 : ℝ)..c,
          φ x * Real.sinc ((L : ℝ) * Real.pi * x) * Real.cos (2 * Real.pi * v * x)) =
        ∫ x in (0 : ℝ)..c, ((L : ℝ) * Real.pi * 2) *
          (φ x * Real.sinc ((L : ℝ) * Real.pi * x) * Real.cos (2 * Real.pi * v * x)) := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    rw [hmul, ← intervalIntegral.integral_add
      ((by have := hφ.continuous; fun_prop : Continuous _).intervalIntegrable _ _)
      ((by have := hφ.continuous; fun_prop : Continuous _).intervalIntegrable _ _)]
    congr 1 with x
    have hs := sinc_mul_cos_decomp L v x
    calc ((L : ℝ) * Real.pi * 2) *
          (φ x * Real.sinc ((L : ℝ) * Real.pi * x) * Real.cos (2 * Real.pi * v * x))
        = φ x * ((L : ℝ) * Real.pi *
            (2 * Real.sinc ((L : ℝ) * Real.pi * x) * Real.cos (2 * Real.pi * v * x))) := by ring
      _ = φ x * (ω₁ * Real.sinc (ω₁ * x) + ω₂ * Real.sinc (ω₂ * x)) := by rw [hs]
      _ = ω₁ * φ x * Real.sinc (ω₁ * x) + ω₂ * φ x * Real.sinc (ω₂ * x) := by ring
  rw [hdecomp]
  obtain ⟨hv1, hv2⟩ := abs_le.mp hv
  have hω₁ : 0 ≤ ω₁ := mul_nonneg Real.pi_pos.le (by linarith)
  have hω₂ : 0 ≤ ω₂ := mul_nonneg Real.pi_pos.le (by linarith)
  have hsum_ω : 0 < ω₁ + ω₂ := by
    have h : ω₁ + ω₂ = 2 * ((L : ℝ) * Real.pi) := by simp only [ω₁, ω₂]; ring
    linarith
  rcases hω₁.eq_or_lt with _ | h1pos
  · exact add_pos_of_nonneg_of_pos (integral_mul_sinc_nonneg_of_nonneg hφ hω₁)
      (integral_mul_sinc_pos hφ (by linarith))
  · exact add_pos_of_pos_of_nonneg (integral_mul_sinc_pos hφ h1pos)
      (integral_mul_sinc_nonneg_of_nonneg hφ hω₂)

/-- For $\varphi \in \Phi_{m,L}$, $L > 0$, and $|v| \le L/2$, $\hat{\psi}_1(v) \ne 0$. -/
theorem regSincFourier1D_ne_zero {m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (hL : 0 < L) {v : ℝ} (hv : |v| ≤ (L : ℝ) / 2) : regSincFourier1D L φ v ≠ 0 := by
  intro h0; simpa [h0] using (regSincFourier1D_re_pos hφ hL hv).ne'

private lemma regSincFourier1D_eq_ofReal_re {m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (v : ℝ) :
    regSincFourier1D L φ v = ((regSincFourier1D L φ v).re : ℂ) :=
  Complex.ext rfl (by simpa using regSincFourier1D_im_eq_zero hφ v)

private lemma regSincFourier_eq_ofReal_prod_re {d m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (v : EuclideanSpace ℝ (Fin d)) :
    regSincFourier L φ v = ((∏ i : Fin d, (regSincFourier1D L φ (v i)).re : ℝ) : ℂ) := by
  rw [regSincFourier_eq_prod, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ regSincFourier1D_eq_ofReal_re hφ (v i)

/-- For $\varphi \in \Phi_{m,L}$, $\hat{\psi}(\boldsymbol{v})$ has zero imaginary part for every
$\boldsymbol{v} \in \mathbb{R}^d$. -/
theorem regSincFourier_im_eq_zero {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (v : EuclideanSpace ℝ (Fin d)) : (regSincFourier L φ v).im = 0 := by
  rw [regSincFourier_eq_ofReal_prod_re hφ v, Complex.ofReal_im]

/-- For $\varphi \in \Phi_{m,L}$, the real part of $\hat{\psi}(\boldsymbol{v})$ factors as the
product of the 1D real parts $\prod_{i=1}^d \mathrm{Re}\,\hat{\psi}_1(v_i)$. -/
theorem regSincFourier_re_eq_prod {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (regSincFourier L φ v).re = ∏ i : Fin d, (regSincFourier1D L φ (v i)).re := by
  rw [regSincFourier_eq_ofReal_prod_re hφ v, Complex.ofReal_re]

/-- **Multivariate regularized sinc Fourier positivity**: for every window function
$\varphi \in \Phi_{m,L}$, $L > 0$, and $\boldsymbol{v} \in [-L/2, L/2]^d$,
$\mathrm{Re}\,\hat{\psi}(\boldsymbol{v}) > 0$. -/
theorem regSincFourier_re_pos {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (hL : 0 < L) {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i : Fin d, |v i| ≤ (L : ℝ) / 2) :
    0 < (regSincFourier L φ v).re := by
  rw [regSincFourier_re_eq_prod hφ v]
  exact Finset.prod_pos fun i _ ↦ regSincFourier1D_re_pos hφ hL (hv i)

/-- **Nonvanishing of $\hat{\psi}$ on $[-L/2, L/2]^d$**: for every window function
$\varphi \in \Phi_{m,L}$, $L > 0$, and $\boldsymbol{v} \in [-L/2, L/2]^d$,
$\hat{\psi}(\boldsymbol{v}) \ne 0$. -/
theorem regSincFourier_ne_zero {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (hL : 0 < L) {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i : Fin d, |v i| ≤ (L : ℝ) / 2) :
    regSincFourier L φ v ≠ 0 := by
  intro h0; simpa [h0] using (regSincFourier_re_pos hφ hL hv).ne'

end Papers.arxiv_2502_07155
