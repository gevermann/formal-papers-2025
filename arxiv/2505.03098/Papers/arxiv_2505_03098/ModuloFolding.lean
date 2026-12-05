module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "USF Spectral
   Estimation: Prevalence of Gaussian Cramér-Rao Bounds Despite Modulo Folding",
   arXiv:2505.03098 (v1), https://arxiv.org/abs/2505.03098. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.ModuloSampling
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Centered Modulo Folding, Sum-of-Sinusoids, and Oversampling Residue Bounds

Formalization of Section I (`\eqref{eq:map}`), Section II (`\eqref{eq:samples}`), and the first
part of Section III (`\eqref{eq:moddec}`, Lemma 1 `\eqref{eq:os}`, `\eqref{eq:bound}`, $3\times$
Nyquist oversampling shrinkage, discrete impulse-train and step-function residue representations
with $M < N$, and the single-sinusoid binary folding jump corollary in Proof Box 1 of Theorem 1)
of:

* Ruiming Guo and Ayush Bhandari, *"USF Spectral Estimation: Prevalence of Gaussian Cramér-Rao
  Bounds Despite Modulo Folding"*, `arXiv:2505.03098v1` (2025).

All results are proved under standard Lean axioms using the canonical centered modulo carrier
from `PaperLib.Analysis.Fourier.ModuloSampling`.
-/

public section

namespace Papers.arxiv_2505_03098

open Finset Function Real Set fwdDiff

/-! ### Centered Modulo Operator `\mathscr{M}_\lambda` and Modular Decomposition -/

/-- The centered modulo non-linearity $\mathscr{M}_\lambda : \mathbb{R} \to [-\lambda, \lambda)$,
defined transparently via `Real.centeredModulo`. -/
noncomputable abbrev moduloFold : ℝ → ℝ → ℝ := Real.centeredModulo

/-- The modular decomposition residue $\varepsilon_g = g - \mathscr{M}_\lambda(g)$, defined
transparently via `Real.moduloResidue`. -/
noncomputable abbrev moduloResidue : ℝ → ℝ → ℝ := Real.moduloResidue

/-- Exact equivalence between `moduloFold` and the shifted-argument formula
$2\lambda (\mathrm{fract}((g + \lambda)/(2\lambda)) - 1/2)$ for all $\lambda, g \in \mathbb{R}$. -/
theorem moduloFold_eq_paper (lam g : ℝ) :
    moduloFold lam g = 2 * lam * (Int.fract ((g + lam) / (2 * lam)) - 1 / 2) := by
  change Real.centeredModulo lam g = _
  rw [Real.centeredModulo_def]
  by_cases hlam : lam = 0
  · simp [hlam]
  · have hdiv : g / (2 * lam) + 1 / 2 = (g + lam) / (2 * lam) := by field_simp
    rw [hdiv]

/-- Definitional equation for `moduloResidue`. -/
theorem moduloResidue_def (lam g : ℝ) : moduloResidue lam g = g - moduloFold lam g :=
  Real.moduloResidue_def lam g

/-- Modular decomposition identity $\mathscr{M}_\lambda(g) + \varepsilon_g = g$. -/
theorem moduloFold_add_moduloResidue (lam g : ℝ) :
    moduloFold lam g + moduloResidue lam g = g :=
  Real.centeredModulo_add_moduloResidue lam g

/-- Commuted modular decomposition identity $\varepsilon_g + \mathscr{M}_\lambda(g) = g$. -/
theorem moduloResidue_add_moduloFold (lam g : ℝ) :
    moduloResidue lam g + moduloFold lam g = g :=
  Real.moduloResidue_add_centeredModulo lam g

/-- Additive decomposition $g = \mathscr{M}_\lambda(g) + \varepsilon_g$. -/
theorem eq_moduloFold_add_moduloResidue (lam g : ℝ) :
    g = moduloFold lam g + moduloResidue lam g :=
  Real.eq_centeredModulo_add_moduloResidue lam g

/-- For $\lambda > 0$, $\varepsilon_g = 2\lambda \lfloor (g + \lambda) / (2\lambda) \rfloor$. -/
theorem moduloResidue_eq_two_mul_lam_mul_floor {lam : ℝ} (hlam : 0 < lam) (g : ℝ) :
    moduloResidue lam g = 2 * lam * (⌊(g + lam) / (2 * lam)⌋ : ℝ) := by
  change Real.moduloResidue lam g = _
  rw [Real.moduloResidue_eq_two_mul_floor hlam g]
  have hdiv : g / (2 * lam) + 1 / 2 = (g + lam) / (2 * lam) := by field_simp
  rw [hdiv]

/-- For $\lambda > 0$, the residue $\varepsilon_g$ lies in the lattice $2\lambda\mathbb{Z}$. -/
theorem moduloResidue_mem_zmultiples {lam : ℝ} (hlam : 0 < lam) (g : ℝ) :
    ∃ k : ℤ, moduloResidue lam g = (k : ℝ) * (2 * lam) :=
  Real.exists_int_moduloResidue_eq hlam g

/-- Lower range bound $-\lambda \le \mathscr{M}_\lambda(g)$ for $\lambda > 0$. -/
theorem neg_lam_le_moduloFold {lam : ℝ} (hlam : 0 < lam) (g : ℝ) : -lam ≤ moduloFold lam g :=
  Real.neg_le_centeredModulo hlam g

/-- Strict upper range bound $\mathscr{M}_\lambda(g) < \lambda$ for $\lambda > 0$. -/
theorem moduloFold_lt_lam {lam : ℝ} (hlam : 0 < lam) (g : ℝ) : moduloFold lam g < lam :=
  Real.centeredModulo_lt hlam g

/-- The centered modulo operator takes values in $[-\lambda, \lambda)$ for $\lambda > 0$. -/
theorem moduloFold_mem_Ico {lam : ℝ} (hlam : 0 < lam) (g : ℝ) :
    moduloFold lam g ∈ Ico (-lam) lam :=
  Real.centeredModulo_mem_Ico hlam g

/-- Dynamic range bound $|\mathscr{M}_\lambda(g)| \le \lambda$ for $\lambda > 0$. -/
theorem abs_moduloFold_le {lam : ℝ} (hlam : 0 < lam) (g : ℝ) : |moduloFold lam g| ≤ lam :=
  Real.abs_centeredModulo_le hlam g

/-- Any two folded values differ by strictly less than $2\lambda$ for $\lambda > 0$. -/
theorem abs_moduloFold_sub_moduloFold_lt {lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    |moduloFold lam b - moduloFold lam a| < 2 * lam :=
  abs_lt.mpr
    ⟨by linarith [Real.neg_le_centeredModulo hlam b, Real.centeredModulo_lt hlam a],
      by linarith [Real.neg_le_centeredModulo hlam a, Real.centeredModulo_lt hlam b]⟩

/-- On the fundamental interval $[-\lambda, \lambda)$, $\mathscr{M}_\lambda$ is the identity. -/
theorem moduloFold_eq_self {lam g : ℝ} (hlam : 0 < lam) (h1 : -lam ≤ g) (h2 : g < lam) :
    moduloFold lam g = g :=
  (Real.centeredModulo_eq_self_iff hlam g).mpr ⟨h1, h2⟩

/-- On the fundamental interval $[-\lambda, \lambda)$, the folding residue vanishes. -/
theorem moduloResidue_eq_zero {lam g : ℝ} (hlam : 0 < lam) (h1 : -lam ≤ g) (h2 : g < lam) :
    moduloResidue lam g = 0 :=
  (Real.moduloResidue_eq_zero_iff hlam g).mpr ⟨h1, h2⟩

/-- The centered modulo operator vanishes at $0$. -/
theorem moduloFold_zero (lam : ℝ) : moduloFold lam 0 = 0 := Real.centeredModulo_zero lam

/-- The modulo residue vanishes at $0$. -/
theorem moduloResidue_zero (lam : ℝ) : moduloResidue lam 0 = 0 := Real.moduloResidue_zero lam

/-- Periodicity of $\mathscr{M}_\lambda$ under shifts by integer multiples of $2\lambda$. -/
theorem moduloFold_add_int_mul_two_mul_lam {lam : ℝ} (hlam : 0 < lam) (g : ℝ) (k : ℤ) :
    moduloFold lam (g + (k : ℝ) * (2 * lam)) = moduloFold lam g :=
  Real.centeredModulo_add_int_mul hlam g k

/-- The centered modulo operator $\mathscr{M}_\lambda$ is $2\lambda$-periodic for $\lambda > 0$. -/
theorem moduloFold_periodic {lam : ℝ} (hlam : 0 < lam) :
    Function.Periodic (moduloFold lam) (2 * lam) :=
  fun g ↦ Real.centeredModulo_add_two_mul hlam g

/-- Modular arithmetic ceiling inequality: if $|b - a| \le \kappa$ and $\lambda > 0$, then
$|\varepsilon_b - \varepsilon_a| \le 2\lambda \lceil \kappa / (2\lambda) \rceil$. -/
theorem abs_moduloResidue_sub_le_two_mul_lam_mul_ceil {lam κ : ℝ} (hlam : 0 < lam)
    {a b : ℝ} (hab : |b - a| ≤ κ) :
    |moduloResidue lam b - moduloResidue lam a| ≤ 2 * lam * (⌈κ / (2 * lam)⌉ : ℝ) := by
  have h2lam : 0 < 2 * lam := by linarith
  obtain ⟨k, hk⟩ := Real.exists_int_sub_moduloResidue_eq hlam a b
  have habs_eq : |moduloResidue lam b - moduloResidue lam a| = 2 * lam * ((|k| : ℤ) : ℝ) := by
    rw [hk, abs_mul, abs_of_pos h2lam, Int.cast_abs, mul_comm]
  have hdecomp :
      moduloResidue lam b - moduloResidue lam a =
        (b - a) - (moduloFold lam b - moduloFold lam a) := by
    linarith [Real.sub_centeredModulo_eq_sub_moduloResidue lam a b]
  have hlt : |moduloResidue lam b - moduloResidue lam a| < κ + 2 * lam := by
    calc
      |moduloResidue lam b - moduloResidue lam a|
        = |(b - a) - (moduloFold lam b - moduloFold lam a)| := by rw [hdecomp]
      _ ≤ |b - a| + |moduloFold lam b - moduloFold lam a| := abs_sub _ _
      _ < κ + 2 * lam :=
        add_lt_add_of_le_of_lt hab (abs_moduloFold_sub_moduloFold_lt hlam a b)
  have hk_lt : ((|k| : ℤ) : ℝ) - 1 < κ / (2 * lam) := by
    rw [habs_eq] at hlt
    rw [lt_div_iff₀ h2lam]
    linarith
  have hk_le_ceil : |k| ≤ ⌈κ / (2 * lam)⌉ := Int.le_ceil_iff.mpr hk_lt
  rw [habs_eq]
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hk_le_ceil) h2lam.le

/-- Pointwise forward-difference form of the modular arithmetic ceiling inequality:
if $|\Delta_T s(t)| \le \kappa$, then
$|\Delta_T \varepsilon_s(t)| \le 2\lambda \lceil \kappa / (2\lambda) \rceil$. -/
theorem abs_fwdDiff_moduloResidue_le {lam κ T : ℝ} (hlam : 0 < lam)
    (s : ℝ → ℝ) (t : ℝ) (hs : |Δ_[T] s t| ≤ κ) :
    |Δ_[T] (fun u ↦ moduloResidue lam (s u)) t| ≤ 2 * lam * (⌈κ / (2 * lam)⌉ : ℝ) :=
  abs_moduloResidue_sub_le_two_mul_lam_mul_ceil hlam hs

/-- Uniform forward-difference form of the modular arithmetic ceiling inequality. -/
theorem abs_fwdDiff_moduloResidue_le_of_forall {lam κ T : ℝ} (hlam : 0 < lam)
    (s : ℝ → ℝ) (hs : ∀ u, |Δ_[T] s u| ≤ κ) (t : ℝ) :
    |Δ_[T] (fun u ↦ moduloResidue lam (s u)) t| ≤ 2 * lam * (⌈κ / (2 * lam)⌉ : ℝ) :=
  abs_fwdDiff_moduloResidue_le hlam s t (hs t)

/-- For $\lambda > 0$, $\lceil \lambda / (2\lambda) \rceil = 1$. -/
theorem ceil_lam_div_two_mul_lam {lam : ℝ} (hlam : 0 < lam) :
    ⌈lam / (2 * lam)⌉ = 1 := by
  have hdiv : lam / (2 * lam) = 1 / 2 := by
    field_simp [hlam.ne']
  rw [hdiv, Int.ceil_eq_iff]
  norm_num

/-- Binary residue jump property: when $|b - a| \le \lambda$ and $\lambda > 0$, the residue jump
$\varepsilon_b - \varepsilon_a$ belongs to $\{-2\lambda, 0, 2\lambda\}$. -/
theorem moduloResidue_sub_mem_three_values {lam : ℝ} (hlam : 0 < lam)
    {a b : ℝ} (hab : |b - a| ≤ lam) :
    moduloResidue lam b - moduloResidue lam a ∈ ({-2 * lam, 0, 2 * lam} : Set ℝ) := by
  have hbound := abs_moduloResidue_sub_le_two_mul_lam_mul_ceil hlam hab
  rw [ceil_lam_div_two_mul_lam hlam, Int.cast_one, mul_one] at hbound
  obtain ⟨k, hk⟩ := Real.exists_int_sub_moduloResidue_eq hlam a b
  have h2lam : 0 < 2 * lam := by linarith
  have hk_abs : |(k : ℝ)| ≤ 1 := by
    rw [hk, abs_mul, abs_of_pos h2lam] at hbound
    exact le_of_mul_le_mul_right (by linarith) h2lam
  have hk_int : |k| ≤ 1 := by exact_mod_cast hk_abs
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
    rw [abs_le] at hk_int
    omega
  simp only [mem_insert_iff, mem_singleton_iff, hk]
  rcases hk_cases with rfl | rfl | rfl
  · left; push_cast; ring
  · right; left; push_cast; ring
  · right; right; push_cast; ring

/-- Any non-zero residue jump under $|b - a| \le \lambda$ takes values in
$\{-2\lambda, 2\lambda\}$. -/
theorem moduloResidue_sub_mem_two_values_of_ne_zero {lam : ℝ} (hlam : 0 < lam)
    {a b : ℝ} (hab : |b - a| ≤ lam) (hne : moduloResidue lam b - moduloResidue lam a ≠ 0) :
    moduloResidue lam b - moduloResidue lam a ∈ ({-2 * lam, 2 * lam} : Set ℝ) := by
  rcases moduloResidue_sub_mem_three_values hlam hab with h | h | h
  · exact Or.inl h
  · exact False.elim (hne h)
  · exact Or.inr h

/-! ### Sum-of-Sinusoids Signal Model and Folded Samples -/

/-- A single sinusoid $g(t) = a_1 \sin(\omega_1 t + \varphi_1)$. -/
noncomputable def singleSinusoid (a₁ ω₁ φ₁ t : ℝ) : ℝ :=
  a₁ * Real.sin (ω₁ * t + φ₁)

/-- A $K$-component sum-of-sinusoids signal
$g(t) = \sum_{k=1}^K a_k \sin(\omega_k t + \varphi_k)$. -/
noncomputable def sumOfSinusoids {K : ℕ} (a ω φ : Fin K → ℝ) (t : ℝ) : ℝ :=
  ∑ k, a k * Real.sin (ω k * t + φ k)

/-- The $\ell_1$-norm $\|\mathbf{a}\|_{\ell_1} = \sum_{k=1}^K |a_k|$ of the amplitude vector
$\mathbf{a}$. -/
noncomputable def ell1Norm {K : ℕ} (a : Fin K → ℝ) : ℝ :=
  ∑ k, |a k|

/-- The $\ell_\infty$-norm $\|\boldsymbol{\omega}\|_\infty = \max_k |\omega_k|$ of the frequency
vector $\boldsymbol{\omega}$ (defined as $0$ when $K = 0$). -/
noncomputable def freqInfNorm {K : ℕ} (ω : Fin K → ℝ) : ℝ :=
  Finset.univ.fold max 0 fun k ↦ |ω k|

/-- The continuous-time modulo-folded sum-of-sinusoids signal $y(t) = \mathscr{M}_\lambda(g(t))$. -/
noncomputable def foldedSignal {K : ℕ} (lam : ℝ) (a ω φ : Fin K → ℝ) (t : ℝ) : ℝ :=
  moduloFold lam (sumOfSinusoids a ω φ t)

/-- The noiseless pointwise modulo-folded samples $y[n] = \mathscr{M}_\lambda(g(nT))$. -/
noncomputable def foldedSample {K : ℕ} (lam T : ℝ) (a ω φ : Fin K → ℝ) (n : ℤ) : ℝ :=
  moduloFold lam (sumOfSinusoids a ω φ ((n : ℝ) * T))

/-- The noisy modulo-folded measurements $y_w[n] = y[n] + w[n]$. -/
noncomputable def noisyFoldedSample {K : ℕ} (lam T : ℝ) (a ω φ : Fin K → ℝ)
    (w : ℤ → ℝ) (n : ℤ) : ℝ :=
  foldedSample lam T a ω φ n + w n

theorem sumOfSinusoids_eq_sum_singleSinusoid {K : ℕ} (a ω φ : Fin K → ℝ) (t : ℝ) :
    sumOfSinusoids a ω φ t = ∑ k, singleSinusoid (a k) (ω k) (φ k) t := by
  rfl

theorem sumOfSinusoids_fun_eq_sum_singleSinusoid {K : ℕ} (a ω φ : Fin K → ℝ) :
    sumOfSinusoids a ω φ = ∑ k, singleSinusoid (a k) (ω k) (φ k) := by
  ext t
  simp [sumOfSinusoids, singleSinusoid]

@[simp]
theorem sumOfSinusoids_one (a ω φ : Fin 1 → ℝ) (t : ℝ) :
    sumOfSinusoids a ω φ t = singleSinusoid (a 0) (ω 0) (φ 0) t := by
  simp [sumOfSinusoids, singleSinusoid]

@[simp]
theorem ell1Norm_one (a : Fin 1 → ℝ) :
    ell1Norm a = |a 0| := by
  simp [ell1Norm]

theorem ell1Norm_nonneg {K : ℕ} (a : Fin K → ℝ) :
    0 ≤ ell1Norm a :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem ell1Norm_def {K : ℕ} (a : Fin K → ℝ) :
    ell1Norm a = ∑ k, |a k| := by
  rfl

theorem ell1Norm_eq_zero_iff {K : ℕ} (a : Fin K → ℝ) :
    ell1Norm a = 0 ↔ ∀ k, a k = 0 := by
  rw [ell1Norm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp

theorem freqInfNorm_def {K : ℕ} (ω : Fin K → ℝ) :
    freqInfNorm ω = Finset.univ.fold max 0 fun k ↦ |ω k| := by
  rfl

theorem freqInfNorm_nonneg {K : ℕ} (ω : Fin K → ℝ) :
    0 ≤ freqInfNorm ω :=
  ((Finset.fold_max_le (freqInfNorm ω)).mp le_rfl).1

theorem abs_le_freqInfNorm {K : ℕ} (ω : Fin K → ℝ) (k : Fin K) :
    |ω k| ≤ freqInfNorm ω :=
  ((Finset.fold_max_le (freqInfNorm ω)).mp le_rfl).2 k (Finset.mem_univ k)

theorem freqInfNorm_le_iff {K : ℕ} (ω : Fin K → ℝ) {Ω : ℝ} :
    freqInfNorm ω ≤ Ω ↔ 0 ≤ Ω ∧ ∀ k, |ω k| ≤ Ω := by
  simp [freqInfNorm, Finset.fold_max_le]

@[simp]
theorem freqInfNorm_one (ω : Fin 1 → ℝ) :
    freqInfNorm ω = |ω 0| := by
  simp [freqInfNorm]

theorem abs_singleSinusoid_le (a₁ ω₁ φ₁ t : ℝ) :
    |singleSinusoid a₁ ω₁ φ₁ t| ≤ |a₁| := by
  rw [singleSinusoid, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg a₁) (abs_sin_le_one _)

/-- Uniform $L_\infty$ bound on a sum of sinusoids: $|g(t)| \le \|\mathbf{a}\|_{\ell_1}$. -/
theorem abs_sumOfSinusoids_le_ell1Norm {K : ℕ} (a ω φ : Fin K → ℝ) (t : ℝ) :
    |sumOfSinusoids a ω φ t| ≤ ell1Norm a := by
  rw [sumOfSinusoids_eq_sum_singleSinusoid, ell1Norm]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ abs_singleSinusoid_le (a k) (ω k) (φ k) t)

@[simp]
theorem foldedSignal_add_moduloResidue {K : ℕ} (lam : ℝ) (a ω φ : Fin K → ℝ) (t : ℝ) :
    foldedSignal lam a ω φ t + moduloResidue lam (sumOfSinusoids a ω φ t) =
      sumOfSinusoids a ω φ t :=
  moduloFold_add_moduloResidue lam _

@[simp]
theorem foldedSample_add_moduloResidue {K : ℕ} (lam T : ℝ) (a ω φ : Fin K → ℝ) (n : ℤ) :
    foldedSample lam T a ω φ n + moduloResidue lam (sumOfSinusoids a ω φ ((n : ℝ) * T)) =
      sumOfSinusoids a ω φ ((n : ℝ) * T) :=
  moduloFold_add_moduloResidue lam _

/-! ### Iterated Finite Differences `\Delta^L`, Oversampling Bounds, and Lemma 1 -/

/-- First-order forward difference $\Delta_T$ of a single sinusoid shifts its phase by
$\omega_1 T / 2 + \pi / 2$ and scales its amplitude by $2 \sin(\omega_1 T / 2)$. -/
theorem fwdDiff_singleSinusoid (T a₁ ω₁ φ₁ : ℝ) :
    Δ_[T] (singleSinusoid a₁ ω₁ φ₁) =
      singleSinusoid (a₁ * (2 * Real.sin (ω₁ * T / 2))) ω₁
        (φ₁ + ω₁ * T / 2 + Real.pi / 2) := by
  ext t
  simp only [fwdDiff, singleSinusoid]
  rw [← mul_sub, Real.sin_sub_sin]
  have hsub : (ω₁ * (t + T) + φ₁ - (ω₁ * t + φ₁)) / 2 = ω₁ * T / 2 := by ring
  have hadd : (ω₁ * (t + T) + φ₁ + (ω₁ * t + φ₁)) / 2 + Real.pi / 2 =
      ω₁ * t + (φ₁ + ω₁ * T / 2 + Real.pi / 2) := by ring
  rw [hsub, ← Real.sin_add_pi_div_two, hadd]
  ring

/-- Closed-form formula for the $L$-th order forward difference $\Delta_T^L$ of a single
sinusoid. -/
theorem fwdDiff_iter_singleSinusoid (T a₁ ω₁ φ₁ : ℝ) (L : ℕ) (t : ℝ) :
    Δ_[T]^[L] (singleSinusoid a₁ ω₁ φ₁) t =
      a₁ * (2 * Real.sin (ω₁ * T / 2)) ^ L *
        Real.sin (ω₁ * t + (L : ℝ) * (ω₁ * T / 2) + φ₁ + (L : ℝ) * (Real.pi / 2)) := by
  induction L generalizing a₁ φ₁ with
  | zero =>
    simp [singleSinusoid]
  | succ L ih =>
    rw [Function.iterate_succ_apply, fwdDiff_singleSinusoid, ih]
    congr 1
    · ring
    · congr 1
      push_cast
      ring

/-- Linearity of the $L$-th order forward difference $\Delta_T^L$ over the $K$ sinusoidal
components of `sumOfSinusoids`. -/
theorem fwdDiff_iter_sumOfSinusoids {K : ℕ} (T : ℝ) (a ω φ : Fin K → ℝ) (L : ℕ) (t : ℝ) :
    Δ_[T]^[L] (sumOfSinusoids a ω φ) t =
      ∑ k, Δ_[T]^[L] (singleSinusoid (a k) (ω k) (φ k)) t := by
  rw [sumOfSinusoids_fun_eq_sum_singleSinusoid, fwdDiff_iter_finsetSum, Finset.sum_apply]

/-- Helper bound on $|2 \sin(\omega_1 T / 2)|$ when $0 \le T$, $|\omega_1| \le \Omega$, and
$\Omega T \le \pi$. -/
private theorem abs_two_mul_sin_half_le {T ω₁ Ω : ℝ} (hT : 0 ≤ T) (hω : |ω₁| ≤ Ω)
    (hΩT : Ω * T ≤ Real.pi) :
    |2 * Real.sin (ω₁ * T / 2)| ≤ 2 * Real.sin (Ω * T / 2) := by
  have hΩ : 0 ≤ Ω := (abs_nonneg ω₁).trans hω
  have habs_arg : |ω₁ * T / 2| ≤ Ω * T / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hT, Nat.abs_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hω hT) zero_le_two
  have habs_pi : |ω₁ * T / 2| ≤ Real.pi := by linarith [Real.pi_pos]
  rw [abs_mul, Nat.abs_ofNat, Real.abs_sin_eq_sin_abs_of_abs_le_pi habs_pi]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [abs_nonneg (ω₁ * T / 2), Real.pi_pos]) (by linarith) habs_arg

/-- Pointwise bound on the $L$-th order forward difference of a single sinusoid. -/
theorem abs_fwdDiff_iter_singleSinusoid_le {T a₁ ω₁ φ₁ Ω : ℝ} (hT : 0 ≤ T)
    (hω : |ω₁| ≤ Ω) (hΩT : Ω * T ≤ Real.pi) (L : ℕ) (t : ℝ) :
    |Δ_[T]^[L] (singleSinusoid a₁ ω₁ φ₁) t| ≤
      2 ^ L * Real.sin (Ω * T / 2) ^ L * |a₁| := by
  rw [fwdDiff_iter_singleSinusoid, abs_mul, abs_mul, abs_pow]
  have h1 : |Real.sin (ω₁ * t + (L : ℝ) * (ω₁ * T / 2) + φ₁ + (L : ℝ) * (Real.pi / 2))| ≤ 1 :=
    Real.abs_sin_le_one _
  have h2 : |2 * Real.sin (ω₁ * T / 2)| ^ L ≤ (2 * Real.sin (Ω * T / 2)) ^ L :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_two_mul_sin_half_le hT hω hΩT) L
  calc
    |a₁| * |2 * Real.sin (ω₁ * T / 2)| ^ L *
        |Real.sin (ω₁ * t + (L : ℝ) * (ω₁ * T / 2) + φ₁ + (L : ℝ) * (Real.pi / 2))|
      ≤ |a₁| * |2 * Real.sin (ω₁ * T / 2)| ^ L * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ |a₁| * (2 * Real.sin (Ω * T / 2)) ^ L * 1 := by gcongr
    _ = 2 ^ L * Real.sin (Ω * T / 2) ^ L * |a₁| := by ring

/-- Uniform bound on the $L$-th order forward difference of a sum of sinusoids:
when $\max_k |\omega_k| \le \Omega$, $0 \le T$, and $\Omega T \le \pi$,
$|\Delta_T^L g(t)| \le 2^L \sin^L(\Omega T / 2) \|\mathbf{a}\|_{\ell_1}$. -/
theorem abs_fwdDiff_iter_sumOfSinusoids_le {K : ℕ} {T Ω : ℝ} (a ω φ : Fin K → ℝ)
    (hT : 0 ≤ T) (hω : ∀ k, |ω k| ≤ Ω) (hΩT : Ω * T ≤ Real.pi) (L : ℕ) (t : ℝ) :
    |Δ_[T]^[L] (sumOfSinusoids a ω φ) t| ≤
      2 ^ L * Real.sin (Ω * T / 2) ^ L * ell1Norm a := by
  rw [fwdDiff_iter_sumOfSinusoids, ell1Norm, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦
      abs_fwdDiff_iter_singleSinusoid_le hT (hω k) hΩT L t)

/-- The oversampling threshold
$\mathscr{T}_\lambda^\Omega(\kappa) = \frac{2}{\Omega} \arcsin\left(\frac{1}{2}
\left(\frac{\kappa}{\|\mathbf{a}\|_{\ell_1}}\right)^{1/L}\right)$. -/
noncomputable def oversamplingThreshold (L : ℕ) (Ω ell1 κ : ℝ) : ℝ :=
  (2 / Ω) * Real.arcsin ((1 / 2) * (κ / ell1) ^ (1 / (L : ℝ)))

theorem oversamplingThreshold_def (L : ℕ) (Ω ell1 κ : ℝ) :
    oversamplingThreshold L Ω ell1 κ =
      (2 / Ω) * Real.arcsin ((1 / 2) * (κ / ell1) ^ (1 / (L : ℝ))) := by
  rfl

/-- Under $T \le \mathscr{T}_\lambda^\Omega(\kappa)$ with $\Omega > 0$, we automatically have
$\Omega T \le \pi$. -/
theorem mul_le_pi_of_le_oversamplingThreshold {L : ℕ} {Ω ell1 κ T : ℝ} (hΩ : 0 < Ω)
    (hT_le : T ≤ oversamplingThreshold L Ω ell1 κ) :
    Ω * T ≤ Real.pi := by
  have harcsin : Real.arcsin ((1 / 2) * (κ / ell1) ^ (1 / (L : ℝ))) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  have hT_pi : T ≤ (2 / Ω) * (Real.pi / 2) :=
    hT_le.trans (mul_le_mul_of_nonneg_left harcsin (by positivity))
  calc
    Ω * T ≤ Ω * ((2 / Ω) * (Real.pi / 2)) := mul_le_mul_of_nonneg_left hT_pi hΩ.le
    _ = Real.pi := by field_simp [hΩ.ne']

/-- First part of the oversampling bound: if $L \ge 1$, $\kappa > 0$, $\Omega > 0$,
$|\omega_k| \le \Omega$, and $0 \le T \le \mathscr{T}_\lambda^\Omega(\kappa)$, then
$|\Delta_T^L g(t)| \le \kappa$ for all $t \in \mathbb{R}$. -/
theorem lemma1_fwdDiff_iter_bound {K L : ℕ} {Ω κ T : ℝ} (a ω φ : Fin K → ℝ)
    (hL : 0 < L) (hκ : 0 < κ) (hΩ : 0 < Ω) (hω : ∀ k, |ω k| ≤ Ω)
    (hT₀ : 0 ≤ T) (hT : T ≤ oversamplingThreshold L Ω (ell1Norm a) κ) (t : ℝ) :
    |Δ_[T]^[L] (sumOfSinusoids a ω φ) t| ≤ κ := by
  have hΩT : Ω * T ≤ Real.pi := mul_le_pi_of_le_oversamplingThreshold hΩ hT
  have hbound := abs_fwdDiff_iter_sumOfSinusoids_le a ω φ hT₀ hω hΩT L t
  rcases (ell1Norm_nonneg a).eq_or_lt with hell1 | hell1
  · rw [← hell1, mul_zero] at hbound
    exact hbound.trans hκ.le
  · have hhalf_le : Ω * T / 2 ≤
        Real.arcsin ((1 / 2) * (κ / ell1Norm a) ^ (1 / (L : ℝ))) := by
      rw [oversamplingThreshold] at hT
      have h1 : Ω * T ≤ 2 * Real.arcsin ((1 / 2) * (κ / ell1Norm a) ^ (1 / (L : ℝ))) := by
        calc
          Ω * T ≤ Ω * ((2 / Ω) * Real.arcsin ((1 / 2) * (κ / ell1Norm a) ^ (1 / (L : ℝ)))) :=
            mul_le_mul_of_nonneg_left hT hΩ.le
          _ = 2 * Real.arcsin ((1 / 2) * (κ / ell1Norm a) ^ (1 / (L : ℝ))) := by
            field_simp [hΩ.ne']
      linarith
    have hmem : Ω * T / 2 ∈ Ioc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, mul_nonneg hΩ.le hT₀], by linarith⟩
    have hsin_le :
        Real.sin (Ω * T / 2) ≤ (1 / 2) * (κ / ell1Norm a) ^ (1 / (L : ℝ)) :=
      (Real.le_arcsin_iff_sin_le' hmem).mp hhalf_le
    have h2sin_le :
        2 * Real.sin (Ω * T / 2) ≤ (κ / ell1Norm a) ^ (1 / (L : ℝ)) := by linarith
    have hsin_nonneg : 0 ≤ 2 * Real.sin (Ω * T / 2) := by
      have : 0 ≤ Real.sin (Ω * T / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      linarith
    have hpow_le :
        (2 * Real.sin (Ω * T / 2)) ^ L ≤ ((κ / ell1Norm a) ^ (1 / (L : ℝ))) ^ L :=
      pow_le_pow_left₀ hsin_nonneg h2sin_le L
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hrpow : ((κ / ell1Norm a) ^ (1 / (L : ℝ))) ^ L = κ / ell1Norm a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hL_ne, Real.rpow_one]
    calc
      |Δ_[T]^[L] (sumOfSinusoids a ω φ) t|
        ≤ 2 ^ L * Real.sin (Ω * T / 2) ^ L * ell1Norm a := hbound
      _ = (2 * Real.sin (Ω * T / 2)) ^ L * ell1Norm a := by ring
      _ ≤ (κ / ell1Norm a) * ell1Norm a := by
        rw [← hrpow]
        exact mul_le_mul_of_nonneg_right hpow_le hell1.le
      _ = κ := div_mul_cancel₀ κ hell1.ne'

/-- Oversampling residue bound: for a sum of sinusoids with $L \ge 1$, $\lambda > 0$,
$\kappa > 0$, $\Omega > 0$, $|\omega_k| \le \Omega$, and
$0 \le T \le \mathscr{T}_\lambda^\Omega(\kappa)$,
$|\Delta_T \varepsilon_{\Delta_T^{L-1} g}(t)| \le 2\lambda \lceil \kappa / (2\lambda) \rceil$. -/
theorem lemma1_oversampling_residue_bound {K L : ℕ} {lam Ω κ T : ℝ} (a ω φ : Fin K → ℝ)
    (hL : 0 < L) (hlam : 0 < lam) (hκ : 0 < κ) (hΩ : 0 < Ω) (hω : ∀ k, |ω k| ≤ Ω)
    (hT₀ : 0 ≤ T) (hT : T ≤ oversamplingThreshold L Ω (ell1Norm a) κ) (t : ℝ) :
    |Δ_[T] (fun u ↦ moduloResidue lam (Δ_[T]^[L - 1] (sumOfSinusoids a ω φ) u)) t| ≤
      2 * lam * (⌈κ / (2 * lam)⌉ : ℝ) := by
  refine abs_fwdDiff_moduloResidue_le hlam (Δ_[T]^[L - 1] (sumOfSinusoids a ω φ)) t ?_
  have hiter :
      Δ_[T] (Δ_[T]^[L - 1] (sumOfSinusoids a ω φ)) t =
        Δ_[T]^[L] (sumOfSinusoids a ω φ) t := by
    conv_rhs => rw [← Nat.sub_add_cancel hL, Function.iterate_succ_apply']
  rw [hiter]
  exact lemma1_fwdDiff_iter_bound a ω φ hL hκ hΩ hω hT₀ hT t

/-- Exact $\Omega = \|\boldsymbol{\omega}\|_\infty$ specialization of the oversampling residue
bound. -/
theorem lemma1_oversampling_residue_bound_freqInfNorm {K L : ℕ} {lam κ T : ℝ}
    (a ω φ : Fin K → ℝ) (hL : 0 < L) (hlam : 0 < lam) (hκ : 0 < κ)
    (hω : 0 < freqInfNorm ω) (hT₀ : 0 ≤ T)
    (hT : T ≤ oversamplingThreshold L (freqInfNorm ω) (ell1Norm a) κ) (t : ℝ) :
    |Δ_[T] (fun u ↦ moduloResidue lam (Δ_[T]^[L - 1] (sumOfSinusoids a ω φ) u)) t| ≤
      2 * lam * (⌈κ / (2 * lam)⌉ : ℝ) :=
  lemma1_oversampling_residue_bound a ω φ hL hlam hκ hω (abs_le_freqInfNorm ω) hT₀ hT t

/-! ### $3\times$ Nyquist Oversampling Shrinkage -/

/-- When $0 \le T \le \pi / (3\Omega)$ and $|\omega_k| \le \Omega$ ($\Omega > 0$), the discrete
frequencies satisfy $|\omega_k T| \le \pi / 3$. -/
theorem three_times_nyquist_discrete_freq_le {K : ℕ} {Ω T : ℝ} (ω : Fin K → ℝ)
    (hΩ : 0 < Ω) (hω : ∀ k, |ω k| ≤ Ω) (hT₀ : 0 ≤ T) (hT : T ≤ Real.pi / (3 * Ω))
    (k : Fin K) :
    |ω k * T| ≤ Real.pi / 3 := by
  rw [abs_mul, abs_of_nonneg hT₀]
  calc
    |ω k| * T ≤ Ω * (Real.pi / (3 * Ω)) := mul_le_mul (hω k) hT hT₀ hΩ.le
    _ = Real.pi / 3 := by field_simp [hΩ.ne']

/-- At $3\times$ the Nyquist rate ($0 \le T \le \pi / (3\Omega)$), the per-order finite-difference
gain factor satisfies $2 \sin(\Omega T / 2) \le 1$. -/
theorem three_times_nyquist_two_mul_sin_le_one {Ω T : ℝ} (hΩ : 0 < Ω)
    (hT₀ : 0 ≤ T) (hT : T ≤ Real.pi / (3 * Ω)) :
    2 * Real.sin (Ω * T / 2) ≤ 1 := by
  have harg : Ω * T / 2 ≤ Real.pi / 6 := by
    have h1 : Ω * T ≤ Ω * (Real.pi / (3 * Ω)) := mul_le_mul_of_nonneg_left hT hΩ.le
    have h2 : Ω * (Real.pi / (3 * Ω)) = Real.pi / 3 := by field_simp [hΩ.ne']
    linarith
  have hsin : Real.sin (Ω * T / 2) ≤ Real.sin (Real.pi / 6) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, mul_nonneg hΩ.le hT₀]) (by linarith [Real.pi_pos]) harg
  rw [Real.sin_pi_div_six] at hsin
  linarith

/-- At $3\times$ the Nyquist rate ($0 \le T \le \pi / (3\Omega)$),
$|\Delta_T^L g(t)| \le \|\mathbf{a}\|_{\ell_1}$ for all $L \in \mathbb{N}$ without amplitude
amplification. -/
theorem three_times_nyquist_fwdDiff_iter_bound {K : ℕ} {Ω T : ℝ} (a ω φ : Fin K → ℝ)
    (hΩ : 0 < Ω) (hω : ∀ k, |ω k| ≤ Ω) (hT₀ : 0 ≤ T) (hT : T ≤ Real.pi / (3 * Ω))
    (L : ℕ) (t : ℝ) :
    |Δ_[T]^[L] (sumOfSinusoids a ω φ) t| ≤ ell1Norm a := by
  have harg : Ω * T ≤ Real.pi := by
    have h1 : Ω * T ≤ Ω * (Real.pi / (3 * Ω)) := mul_le_mul_of_nonneg_left hT hΩ.le
    have h2 : Ω * (Real.pi / (3 * Ω)) = Real.pi / 3 := by field_simp [hΩ.ne']
    linarith [Real.pi_pos]
  have hbound := abs_fwdDiff_iter_sumOfSinusoids_le a ω φ hT₀ hω harg L t
  have hsin_nonneg : 0 ≤ 2 * Real.sin (Ω * T / 2) := by
    have : 0 ≤ Real.sin (Ω * T / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hpow : (2 * Real.sin (Ω * T / 2)) ^ L ≤ 1 := by
    calc
      (2 * Real.sin (Ω * T / 2)) ^ L ≤ 1 ^ L :=
        pow_le_pow_left₀ hsin_nonneg (three_times_nyquist_two_mul_sin_le_one hΩ hT₀ hT) L
      _ = 1 := one_pow L
  calc
    |Δ_[T]^[L] (sumOfSinusoids a ω φ) t|
      ≤ 2 ^ L * Real.sin (Ω * T / 2) ^ L * ell1Norm a := hbound
    _ = (2 * Real.sin (Ω * T / 2)) ^ L * ell1Norm a := by ring
    _ ≤ 1 * ell1Norm a := mul_le_mul_of_nonneg_right hpow (ell1Norm_nonneg a)
    _ = ell1Norm a := one_mul _

/-- Strict exponential shrinkage strictly beyond $3\times$ the Nyquist rate
($0 \le T < \pi / (3\Omega)$): the gain factor satisfies $2 \sin(\Omega T / 2) < 1$,
$|\Delta_T^L g(t)| \le (2 \sin(\Omega T / 2))^L \|\mathbf{a}\|_{\ell_1}$ for all $L, t$, and
this upper bound tends to $0$ as $L \to \infty$. -/
theorem three_times_nyquist_strict_decay {K : ℕ} {Ω T : ℝ} (a ω φ : Fin K → ℝ)
    (hΩ : 0 < Ω) (hω : ∀ k, |ω k| ≤ Ω) (hT₀ : 0 ≤ T) (hT : T < Real.pi / (3 * Ω)) :
    2 * Real.sin (Ω * T / 2) < 1 ∧
      (∀ (L : ℕ) (t : ℝ),
        |Δ_[T]^[L] (sumOfSinusoids a ω φ) t| ≤
          (2 * Real.sin (Ω * T / 2)) ^ L * ell1Norm a) ∧
      Filter.Tendsto
        (fun L : ℕ ↦ (2 * Real.sin (Ω * T / 2)) ^ L * ell1Norm a)
        Filter.atTop (nhds 0) := by
  have hΩT_lt : Ω * T < Real.pi / 3 := by
    calc
      Ω * T < Ω * (Real.pi / (3 * Ω)) := mul_lt_mul_of_pos_left hT hΩ
      _ = Real.pi / 3 := by field_simp [hΩ.ne']
  have hsin_lt : 2 * Real.sin (Ω * T / 2) < 1 := by
    have hsin : Real.sin (Ω * T / 2) < Real.sin (Real.pi / 6) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos, mul_nonneg hΩ.le hT₀])
        (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.sin_pi_div_six] at hsin
    linarith
  have hsin_nonneg : 0 ≤ 2 * Real.sin (Ω * T / 2) := by
    have : 0 ≤ Real.sin (Ω * T / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hΩT_le : Ω * T ≤ Real.pi := by linarith [Real.pi_pos]
  refine ⟨hsin_lt, fun L t ↦ ?_, ?_⟩
  · calc
      |Δ_[T]^[L] (sumOfSinusoids a ω φ) t|
        ≤ 2 ^ L * Real.sin (Ω * T / 2) ^ L * ell1Norm a :=
          abs_fwdDiff_iter_sumOfSinusoids_le a ω φ hT₀ hω hΩT_le L t
      _ = (2 * Real.sin (Ω * T / 2)) ^ L * ell1Norm a := by ring
  · simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hsin_nonneg hsin_lt).mul_const (ell1Norm a)

/-! ### Discrete Impulse-Train Representation and Step-Function Residue Decomposition -/

/-- The set of discrete folding instants $n_m \in \{1, \ldots, N - 1\}$ at which the first-order
residue difference $\Delta_T \varepsilon_g(n T)$ is non-zero. -/
noncomputable def foldingSpikeIndices {K : ℕ} (lam T : ℝ) (a ω φ : Fin K → ℝ) (N : ℕ) :
    Finset ℕ :=
  let _ := Classical.propDecidable
  (Finset.Icc 1 (N - 1)).filter fun n ↦
    Δ_[T] (fun u ↦ moduloResidue lam (sumOfSinusoids a ω φ u)) ((n : ℝ) * T) ≠ 0

/-- The total number $M$ of discrete folding instants in $\{1, \ldots, N - 1\}$. -/
noncomputable def foldingSpikeCount {K : ℕ} (lam T : ℝ) (a ω φ : Fin K → ℝ) (N : ℕ) : ℕ :=
  (foldingSpikeIndices lam T a ω φ N).card

@[simp]
theorem mem_foldingSpikeIndices {K : ℕ} (lam T : ℝ) (a ω φ : Fin K → ℝ) (N n : ℕ) :
    n ∈ foldingSpikeIndices lam T a ω φ N ↔
      1 ≤ n ∧ n ≤ N - 1 ∧
        Δ_[T] (fun u ↦ moduloResidue lam (sumOfSinusoids a ω φ u)) ((n : ℝ) * T) ≠ 0 := by
  simp [foldingSpikeIndices, Finset.mem_Icc, and_assoc]

theorem foldingSpikeCount_def {K : ℕ} (lam T : ℝ) (a ω φ : Fin K → ℝ) (N : ℕ) :
    foldingSpikeCount lam T a ω φ N = (foldingSpikeIndices lam T a ω φ N).card := by
  rfl

/-- Strict spike-count bound $M < N$ for $N \ge 1$ consecutive samples. -/
theorem foldingSpikeCount_lt {K : ℕ} (lam T : ℝ) (a ω φ : Fin K → ℝ) {N : ℕ}
    (hN : 1 ≤ N) :
    foldingSpikeCount lam T a ω φ N < N := by
  have hsub : foldingSpikeIndices lam T a ω φ N ⊆ Finset.Icc 1 (N - 1) := by
    intro n hn
    rw [mem_foldingSpikeIndices] at hn
    exact Finset.mem_Icc.mpr ⟨hn.1, hn.2.1⟩
  have hcard : foldingSpikeCount lam T a ω φ N ≤ (Finset.Icc 1 (N - 1)).card :=
    Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

/-- Discrete impulse-train representation of the first-order residue difference:
for every $n \in \{1, \ldots, N - 1\}$,
$\Delta_T \varepsilon_g(n T) = \sum_{m \in \mathcal{I}_N} c_m \delta[n - m]$. -/
theorem fwdDiff_moduloResidue_eq_sum_delta {K : ℕ} (lam T : ℝ) (a ω φ : Fin K → ℝ)
    {N n : ℕ} (hn : n ∈ Finset.Icc 1 (N - 1)) :
    Δ_[T] (fun u ↦ moduloResidue lam (sumOfSinusoids a ω φ u)) ((n : ℝ) * T) =
      ∑ m ∈ foldingSpikeIndices lam T a ω φ N,
        if n = m then
          Δ_[T] (fun u ↦ moduloResidue lam (sumOfSinusoids a ω φ u)) ((m : ℝ) * T)
        else 0 := by
  rw [Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · simp only [mem_foldingSpikeIndices, not_and, not_not] at hmem
    rw [Finset.mem_Icc] at hn
    exact hmem hn.1 hn.2

/-- Telescoping discrete step-function decomposition of the sampled modulo residue:
for every $n \in \{1, \ldots, N\}$,
$\varepsilon_g(n T) = \varepsilon_g(T) + \sum_{m \in \mathcal{I}_N,\, m < n}
\Delta_T \varepsilon_g(m T)$. -/
theorem moduloResidue_sample_eq_add_sum_step {K : ℕ} (lam T : ℝ) (a ω φ : Fin K → ℝ)
    {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    moduloResidue lam (sumOfSinusoids a ω φ ((n : ℝ) * T)) =
      moduloResidue lam (sumOfSinusoids a ω φ T) +
        ∑ m ∈ (foldingSpikeIndices lam T a ω φ N).filter (· < n),
          Δ_[T] (fun u ↦ moduloResidue lam (sumOfSinusoids a ω φ u)) ((m : ℝ) * T) := by
  classical
  rw [Finset.mem_Icc] at hn
  let f : ℕ → ℝ := fun k ↦ moduloResidue lam (sumOfSinusoids a ω φ ((k : ℝ) * T))
  have hstep : ∀ m : ℕ,
      Δ_[T] (fun u ↦ moduloResidue lam (sumOfSinusoids a ω φ u)) ((m : ℝ) * T) =
        f (m + 1) - f m := by
    intro m
    simp only [fwdDiff, f, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hfilter :
      (foldingSpikeIndices lam T a ω φ N).filter (· < n) =
        (Finset.Ico 1 n).filter fun m : ℕ ↦
          Δ_[T] (fun u ↦ moduloResidue lam (sumOfSinusoids a ω φ u)) ((m : ℝ) * T) ≠ 0 := by
    ext m
    simp only [Finset.mem_filter, mem_foldingSpikeIndices, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hm1, _, hne⟩, hmn⟩
      exact ⟨⟨hm1, hmn⟩, hne⟩
    · rintro ⟨⟨hm1, hmn⟩, hne⟩
      exact ⟨⟨hm1, by omega, hne⟩, hmn⟩
  rw [hfilter, Finset.sum_filter_ne_zero]
  have hsum :
      ∑ m ∈ Finset.Ico 1 n,
          Δ_[T] (fun u ↦ moduloResidue lam (sumOfSinusoids a ω φ u)) ((m : ℝ) * T) =
        f n - f 1 := by
    rw [← Finset.sum_Ico_sub f hn.1]
    exact Finset.sum_congr rfl fun m _ ↦ hstep m
  rw [hsum]
  simp only [f, Nat.cast_one, one_mul]
  ring

/-! ### Single-Sinusoid Binary Residue Jump Corollary -/

/-- For a single sinusoid $g(t) = a_1 \sin(\omega_1 t + \varphi_1)$ with $\omega_1 \ne 0$,
$\lambda > 0$, and $0 \le T \le (2 / |\omega_1|) \arcsin(\lambda / (2|a_1|))$, we have
$|\Delta_T g(t)| \le \lambda$ for all $t \in \mathbb{R}$. -/
theorem singleSinusoid_abs_fwdDiff_le_lam {a₁ ω₁ φ₁ lam T : ℝ}
    (hω₁ : ω₁ ≠ 0) (hlam : 0 < lam) (hT₀ : 0 ≤ T)
    (hT : T ≤ (2 / |ω₁|) * Real.arcsin (lam / (2 * |a₁|))) (t : ℝ) :
    |Δ_[T] (singleSinusoid a₁ ω₁ φ₁) t| ≤ lam := by
  have hfun : singleSinusoid a₁ ω₁ φ₁ =
      sumOfSinusoids (fun _ : Fin 1 ↦ a₁) (fun _ ↦ ω₁) (fun _ ↦ φ₁) := by
    ext u
    simp [sumOfSinusoids, singleSinusoid]
  have hthresh :
      oversamplingThreshold 1 |ω₁| (ell1Norm (fun _ : Fin 1 ↦ a₁)) lam =
        (2 / |ω₁|) * Real.arcsin (lam / (2 * |a₁|)) := by
    rw [oversamplingThreshold, ell1Norm_one]
    congr 2
    rw [Nat.cast_one, div_one, Real.rpow_one]
    ring
  rw [hfun]
  simpa using lemma1_fwdDiff_iter_bound (L := 1)
    (fun _ : Fin 1 ↦ a₁) (fun _ ↦ ω₁) (fun _ ↦ φ₁)
    Nat.one_pos hlam (abs_pos.mpr hω₁) (fun _ ↦ le_rfl) hT₀ (hthresh.symm ▸ hT) t

/-- Under $0 \le T \le (2 / |\omega_1|) \arcsin(\lambda / (2|a_1|))$, the first difference of the
residue of a single sinusoid takes values exclusively in $\{-2\lambda, 0, 2\lambda\}$. -/
theorem singleSinusoid_fwdDiff_moduloResidue_mem {a₁ ω₁ φ₁ lam T : ℝ}
    (hω₁ : ω₁ ≠ 0) (hlam : 0 < lam) (hT₀ : 0 ≤ T)
    (hT : T ≤ (2 / |ω₁|) * Real.arcsin (lam / (2 * |a₁|))) (t : ℝ) :
    Δ_[T] (fun u ↦ moduloResidue lam (singleSinusoid a₁ ω₁ φ₁ u)) t ∈
      ({-2 * lam, 0, 2 * lam} : Set ℝ) :=
  moduloResidue_sub_mem_three_values hlam
    (singleSinusoid_abs_fwdDiff_le_lam hω₁ hlam hT₀ hT t)

/-- Non-zero single-sinusoid residue jumps under
$0 \le T \le (2 / |\omega_1|) \arcsin(\lambda / (2|a_1|))$ lie in $\{-2\lambda, 2\lambda\}$. -/
theorem singleSinusoid_fwdDiff_moduloResidue_mem_of_ne_zero {a₁ ω₁ φ₁ lam T : ℝ}
    (hω₁ : ω₁ ≠ 0) (hlam : 0 < lam) (hT₀ : 0 ≤ T)
    (hT : T ≤ (2 / |ω₁|) * Real.arcsin (lam / (2 * |a₁|))) (t : ℝ)
    (hne : Δ_[T] (fun u ↦ moduloResidue lam (singleSinusoid a₁ ω₁ φ₁ u)) t ≠ 0) :
    Δ_[T] (fun u ↦ moduloResidue lam (singleSinusoid a₁ ω₁ φ₁ u)) t ∈
      ({-2 * lam, 2 * lam} : Set ℝ) :=
  moduloResidue_sub_mem_two_values_of_ne_zero hlam
    (singleSinusoid_abs_fwdDiff_le_lam hω₁ hlam hT₀ hT t) hne

end Papers.arxiv_2505_03098
