module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.WSGD

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weighted and Shifted Grünwald–Letnikov Operators and Fourier Symbol Bound

Formalizes the Grünwald–Letnikov coefficient properties on $(1, 2)$, the weighted and shifted
Grünwald–Letnikov (WSGD) operators, and the global $\mathcal{O}(|\theta|^{\alpha + 2})$ WSGD
Fourier symbol estimate from Section 4.2 (`\label{defgrun}`, `\eqref{coeffgrun}`, `\label{lemgrun}`,
`ex_article.tex`, lines 1154–1175) of Cypres Verbeeck and Nikolaos Sfakianakis, *"Beyond Classical
Diffusion: Fractional Derivatives in Transport and Stochastic Systems"* (`arXiv:2503.13096v1`),
under standard Lean axioms:

1. **Grünwald coefficients on $(1, 2)$ and closed-disk generating series**:
   `grunwaldCoeff_eq_gamma_of_mem_Ioo_one_two`, `grunwaldCoeff_pos_of_two_le`,
   `summable_abs_grunwaldCoeff`, and `hasSum_grunwaldCoeff_closedUnitDisk`.
2. **WSGD shift weights and whole-line operators**: `wsgdLambda1`, `wsgdLambda2`,
   `wsgdLambda1_add_wsgdLambda2`, `mul_wsgdLambda1_add_mul_wsgdLambda2`, `leftWSGDOp`,
   `rightWSGDOp`, and `rightWSGDOp_eq_leftWSGDOp_comp_neg`.
3. **WSGD Fourier symbol and global approximation estimate**: `wsgdFourierSymbol` and
   `exists_norm_wsgdFourierSymbol_sub_cpow_le`.

## Source correspondence

* `\label{defgrun}`, `\eqref{coeffgrun}` (`ex_article.tex`, lines 1156–1166):
  `grunwaldCoeff_eq_gamma_of_mem_Ioo_one_two`, `grunwaldCoeff_pos_of_two_le`,
  `summable_abs_grunwaldCoeff`, `hasSum_grunwaldCoeff_closedUnitDisk`, `wsgdLambda1`,
  `wsgdLambda2`, `leftWSGDOp`, `rightWSGDOp`.
* `\label{lemgrun}` (`ex_article.tex`, lines 1168–1175): `wsgdFourierSymbol`,
  `exists_norm_wsgdFourierSymbol_sub_cpow_le`.

## Formalization notes

None in this module; see `WSGDErrorBounds.lean` and `WSGDCounterexample.lean` for the support
condition in `\label{lemgrun}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter NumericalAnalysis Set
open scoped Topology

/-! ### 1. Grünwald Coefficients on $(1, 2)$, Closed-Disk Generating Series, and WSGD Operators -/

/-- For $\alpha \in (1, 2)$ and $j \in \mathbb{N}$, `grunwaldCoeff α j` equals its Gamma-function
representation `grunwaldCoeffGamma α j`. -/
theorem grunwaldCoeff_eq_gamma_of_mem_Ioo_one_two {α : ℝ} (hα : α ∈ Ioo 1 2) (j : ℕ) :
    grunwaldCoeff α j = grunwaldCoeffGamma α j :=
  grunwaldCoeff_eq_grunwaldCoeffGamma_of_not_int (fun k hk ↦ by
    rcases le_or_gt k 1 with hle | hgt
    · linarith [hα.1, show (k : ℝ) ≤ 1 by exact_mod_cast hle]
    · linarith [hα.2, show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hgt]) j

/-- For $\alpha \in (1, 2)$ and $j \ge 2$, the Grünwald coefficient $g_j^{(\alpha)}$ is strictly
positive. -/
theorem grunwaldCoeff_pos_of_two_le {α : ℝ} (hα : α ∈ Ioo 1 2) {j : ℕ} (hj : 2 ≤ j) :
    0 < grunwaldCoeff α j := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [grunwaldCoeff_two]
    exact div_pos (mul_pos (zero_lt_one.trans hα.1) (sub_pos.mpr hα.1)) two_pos
  | succ k hk ih =>
    rw [grunwaldCoeff_succ]
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact mul_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [hα.2]))) ih

/-- For $\alpha \in (1, 2)$, $(g_j^{(\alpha)})_{j \in \mathbb{N}}$ is absolutely summable. -/
theorem summable_abs_grunwaldCoeff {α : ℝ} (hα : α ∈ Ioo 1 2) :
    Summable (fun j : ℕ ↦ |grunwaldCoeff α j|) := by
  have hpos : ∀ k : ℕ, 0 ≤ grunwaldCoeff α (k + 2) := fun k ↦
    (grunwaldCoeff_pos_of_two_le hα (by omega)).le
  have htail : Summable (fun k : ℕ ↦ grunwaldCoeff α (k + 2)) := by
    refine summable_of_sum_range_le hpos (c := α) fun N ↦ ?_
    let r : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
    have hr_mem : ∀ n : ℕ, r n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      have hd : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)),
        sub_lt_self 1 (inv_pos.mpr (by linarith))⟩
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      simpa [r] using tendsto_const_nhds.sub
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hbd : ∀ n : ℕ, ∑ k ∈ Finset.range N, grunwaldCoeff α (k + 2) * r n ^ (k + 2) ≤ α :=
      fun n ↦ by
        obtain ⟨hr0, hr1⟩ := hr_mem n
        have hhas := (hasSum_nat_add_iff' 2).mpr
          (hasSum_grunwaldCoeff_real α (x := r n) (by rw [abs_of_pos hr0]; exact hr1))
        rw [show ∑ i ∈ Finset.range 2, grunwaldCoeff α i * r n ^ i = 1 - α * r n by
          rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; ring] at hhas
        have hle := sum_le_hasSum (Finset.range N)
          (fun k _ ↦ mul_nonneg (hpos k) (pow_nonneg hr0.le _)) hhas
        nlinarith [hα.1, Real.rpow_le_one (by linarith : 0 ≤ 1 - r n) (by linarith)
          (zero_lt_one.trans hα.1).le]
    have hsum_lim : Tendsto
        (fun n : ℕ ↦ ∑ k ∈ Finset.range N, grunwaldCoeff α (k + 2) * r n ^ (k + 2))
        atTop (𝓝 (∑ k ∈ Finset.range N, grunwaldCoeff α (k + 2) * (1 : ℝ) ^ (k + 2))) := by
      clear hbd
      induction N with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((hr_lim.pow (m + 2)).const_mul _)
    simpa using le_of_tendsto hsum_lim (Filter.Eventually.of_forall hbd)
  exact (summable_nat_add_iff 2).mp (htail.congr fun k ↦ (abs_of_nonneg (hpos k)).symm)

/-- Closed-unit-disk binomial generating identity: for $\alpha \in (1, 2)$ and $\|\zeta\| \le 1$,
$\sum_{j=0}^\infty g_j^{(\alpha)} \zeta^j = (1 - \zeta)^\alpha$. -/
theorem hasSum_grunwaldCoeff_closedUnitDisk {α : ℝ} (hα : α ∈ Ioo 1 2) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    HasSum (fun j : ℕ ↦ (grunwaldCoeff α j : ℂ) * ζ ^ j) ((1 - ζ) ^ (α : ℂ)) := by
  rcases hζ.lt_or_eq with hlt | heq
  · exact hasSum_grunwaldCoeff α hlt
  · have habs := summable_abs_grunwaldCoeff hα
    have hsum_ζ : Summable (fun j : ℕ ↦ (grunwaldCoeff α j : ℂ) * ζ ^ j) :=
      Summable.of_norm_bounded habs fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, heq, one_pow, mul_one]
    suffices htsum : (∑' j : ℕ, (grunwaldCoeff α j : ℂ) * ζ ^ j) = (1 - ζ) ^ (α : ℂ) from
      htsum ▸ hsum_ζ.hasSum
    let r : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
    have hr_mem : ∀ n : ℕ, r n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      have hd : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)),
        sub_lt_self 1 (inv_pos.mpr (by linarith))⟩
    have hrC : Tendsto (fun n : ℕ ↦ (r n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have hr_lim : Tendsto r atTop (𝓝 1) := by
        simpa [r] using tendsto_const_nhds.sub
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim
    have hlim_tsum : Tendsto
        (fun n : ℕ ↦ ∑' j : ℕ, (grunwaldCoeff α j : ℂ) * ((r n : ℂ) * ζ) ^ j)
        atTop (𝓝 (∑' j : ℕ, (grunwaldCoeff α j : ℂ) * ζ ^ j)) :=
      tendsto_tsum_of_dominated_convergence habs
        (fun j ↦ by simpa using (((hrC.mul tendsto_const_nhds).pow j).const_mul _))
        (Filter.Eventually.of_forall fun n j ↦ by
          obtain ⟨hr0, hr1⟩ := hr_mem n
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
            Complex.norm_of_nonneg hr0.le, heq, mul_one]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr0.le hr1.le))
    rw [show (fun n : ℕ ↦ ∑' j : ℕ, (grunwaldCoeff α j : ℂ) * ((r n : ℂ) * ζ) ^ j) =
        fun n : ℕ ↦ (1 - (r n : ℂ) * ζ) ^ (α : ℂ) from funext fun n ↦ by
      obtain ⟨hr0, hr1⟩ := hr_mem n
      exact (hasSum_grunwaldCoeff α (by
        rw [norm_mul, Complex.norm_of_nonneg hr0.le, heq, mul_one]; exact hr1)).tsum_eq]
      at hlim_tsum
    have hre : 0 ≤ (1 - ζ).re := by
      rw [Complex.sub_re, Complex.one_re, sub_nonneg]; exact (Complex.re_le_norm ζ).trans hζ
    exact tendsto_nhds_unique hlim_tsum
      ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre)
        (by simpa using zero_lt_one.trans hα.1)).tendsto.comp
        (by simpa using tendsto_const_nhds.sub (hrC.mul tendsto_const_nhds)))

/-- First WSGD shift weight $\lambda_1 = \frac{\alpha - 2 q}{2 (p - q)}$. -/
def wsgdLambda1 (α : ℝ) (p q : ℤ) : ℝ := (α - 2 * (q : ℝ)) / (2 * ((p : ℝ) - (q : ℝ)))

lemma wsgdLambda1_def (α : ℝ) (p q : ℤ) :
    wsgdLambda1 α p q = (α - 2 * (q : ℝ)) / (2 * ((p : ℝ) - (q : ℝ))) := by rfl

/-- Second WSGD shift weight $\lambda_2 = \frac{2 p - \alpha}{2 (p - q)}$. -/
def wsgdLambda2 (α : ℝ) (p q : ℤ) : ℝ := (2 * (p : ℝ) - α) / (2 * ((p : ℝ) - (q : ℝ)))

lemma wsgdLambda2_def (α : ℝ) (p q : ℤ) :
    wsgdLambda2 α p q = (2 * (p : ℝ) - α) / (2 * ((p : ℝ) - (q : ℝ))) := by rfl

/-- Consistency identity $\lambda_1 + \lambda_2 = 1$ for $p \ne q$. -/
theorem wsgdLambda1_add_wsgdLambda2 (α : ℝ) {p q : ℤ} (hpq : p ≠ q) :
    wsgdLambda1 α p q + wsgdLambda2 α p q = 1 := by
  have hsub : (p : ℝ) - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hpq)
  rw [wsgdLambda1_def, wsgdLambda2_def]; field_simp; ring

/-- First-moment identity $p \lambda_1 + q \lambda_2 = \alpha / 2$ for $p \ne q$. -/
theorem mul_wsgdLambda1_add_mul_wsgdLambda2 (α : ℝ) {p q : ℤ} (hpq : p ≠ q) :
    (p : ℝ) * wsgdLambda1 α p q + (q : ℝ) * wsgdLambda2 α p q = α / 2 := by
  have hsub : (p : ℝ) - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hpq)
  rw [wsgdLambda1_def, wsgdLambda2_def]; field_simp; ring

@[simp] theorem wsgdLambda1_one_zero (α : ℝ) : wsgdLambda1 α 1 0 = α / 2 := by
  simp [wsgdLambda1_def]

@[simp] theorem wsgdLambda2_one_zero (α : ℝ) : wsgdLambda2 α 1 0 = (2 - α) / 2 := by
  rw [wsgdLambda2_def]; norm_num

/-- Left weighted and shifted Grünwald–Letnikov operator ${}_{\mathrm{L}} D_{h, p, q}^\alpha u$. -/
def leftWSGDOp (α h : ℝ) (p q : ℤ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  wsgdLambda1 α p q / h ^ α *
      (∑' j : ℕ, grunwaldCoeff α j * u (x - ((j : ℝ) - (p : ℝ)) * h)) +
    wsgdLambda2 α p q / h ^ α *
      (∑' j : ℕ, grunwaldCoeff α j * u (x - ((j : ℝ) - (q : ℝ)) * h))

lemma leftWSGDOp_def (α h : ℝ) (p q : ℤ) (u : ℝ → ℝ) (x : ℝ) :
    leftWSGDOp α h p q u x =
      wsgdLambda1 α p q / h ^ α *
          (∑' j : ℕ, grunwaldCoeff α j * u (x - ((j : ℝ) - (p : ℝ)) * h)) +
        wsgdLambda2 α p q / h ^ α *
          (∑' j : ℕ, grunwaldCoeff α j * u (x - ((j : ℝ) - (q : ℝ)) * h)) := by rfl

/-- Right weighted and shifted Grünwald–Letnikov operator ${}_{\mathrm{R}} D_{h, p, q}^\alpha u$.
-/
def rightWSGDOp (α h : ℝ) (p q : ℤ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  wsgdLambda1 α p q / h ^ α *
      (∑' j : ℕ, grunwaldCoeff α j * u (x + ((j : ℝ) - (p : ℝ)) * h)) +
    wsgdLambda2 α p q / h ^ α *
      (∑' j : ℕ, grunwaldCoeff α j * u (x + ((j : ℝ) - (q : ℝ)) * h))

lemma rightWSGDOp_def (α h : ℝ) (p q : ℤ) (u : ℝ → ℝ) (x : ℝ) :
    rightWSGDOp α h p q u x =
      wsgdLambda1 α p q / h ^ α *
          (∑' j : ℕ, grunwaldCoeff α j * u (x + ((j : ℝ) - (p : ℝ)) * h)) +
        wsgdLambda2 α p q / h ^ α *
          (∑' j : ℕ, grunwaldCoeff α j * u (x + ((j : ℝ) - (q : ℝ)) * h)) := by rfl

/-- Reflection duality between the right and left WSGD operators. -/
theorem rightWSGDOp_eq_leftWSGDOp_comp_neg (α h : ℝ) (p q : ℤ) (u : ℝ → ℝ) (x : ℝ) :
    rightWSGDOp α h p q u x = leftWSGDOp α h p q (fun y ↦ u (-y)) (-x) := by
  simp only [rightWSGDOp_def, leftWSGDOp_def]
  congr 2 <;> refine tsum_congr fun j ↦ ?_ <;> congr 2 <;> ring

/-! ### 2. WSGD Fourier Symbol and Global Approximation Bound -/

/-- Dimensionless WSGD Fourier symbol
$(\lambda_1 e^{i p \theta} + \lambda_2 e^{i q \theta}) (1 - e^{-i \theta})^\alpha$. -/
def wsgdFourierSymbol (α : ℝ) (p q : ℤ) (θ : ℝ) : ℂ :=
  ((wsgdLambda1 α p q : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) +
      (wsgdLambda2 α p q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ))) *
    (1 - Complex.exp (-Complex.I * (θ : ℂ))) ^ (α : ℂ)

lemma wsgdFourierSymbol_def (α : ℝ) (p q : ℤ) (θ : ℝ) :
    wsgdFourierSymbol α p q θ =
      ((wsgdLambda1 α p q : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) +
          (wsgdLambda2 α p q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ))) *
        (1 - Complex.exp (-Complex.I * (θ : ℂ))) ^ (α : ℂ) := by rfl

private lemma norm_cexp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_linear_cexp_le (a b r s : ℝ) :
    ‖(a : ℂ) * Complex.exp (Complex.I * (r : ℂ)) +
      (b : ℂ) * Complex.exp (Complex.I * (s : ℂ))‖ ≤ |a| + |b| :=
  (norm_add_le _ _).trans_eq (by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, norm_cexp_I_mul_real, norm_cexp_I_mul_real, mul_one, mul_one])

private lemma norm_cpow_ofReal {α : ℝ} (hα : 0 < α) (z : ℂ) : ‖z ^ (α : ℂ)‖ = ‖z‖ ^ α := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα.ne'), norm_zero, Real.zero_rpow hα.ne']
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp,
      Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
    simp [Complex.log_re]

private lemma norm_I_mul_ofReal_cpow {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    ‖(Complex.I * (θ : ℂ)) ^ (α : ℂ)‖ = |θ| ^ α := by
  rw [norm_cpow_ofReal hα]; simp

private lemma mul_ofReal_pos_cpow (z : ℂ) {h : ℝ} (hh : 0 < h) (α : ℝ) :
    (z * (h : ℂ)) ^ (α : ℂ) = z ^ (α : ℂ) * ((h ^ α : ℝ) : ℂ) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα)]
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [Complex.ofReal_cpow hh.le, Complex.cpow_def_of_ne_zero (mul_ne_zero hz hh'),
    Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hh',
    Complex.log_mul_ofReal h hh z hz, Complex.ofReal_log hh.le, ← Complex.exp_add]
  congr 1; ring

private lemma one_add_cpow_quad_bound {α : ℝ} (hα : α ∈ Ioo 1 2) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖(1 + u) ^ (α : ℂ) - (1 + (α : ℂ) * u)‖ ≤
      (∑' k : ℕ, |grunwaldCoeff α (k + 2)|) * ‖u‖ ^ 2 := by
  have hhas := (hasSum_nat_add_iff' 2).mpr (hasSum_grunwaldCoeff α (ζ := -u) (by
    rw [norm_neg]; linarith))
  rw [sub_neg_eq_add, show ∑ i ∈ Finset.range 2, (grunwaldCoeff α i : ℂ) * (-u) ^ i =
    1 + (α : ℂ) * u by rw [Finset.sum_range_succ, Finset.sum_range_one]; simp] at hhas
  rw [← hhas.tsum_eq]
  have habs := (summable_nat_add_iff 2).mpr (summable_abs_grunwaldCoeff hα)
  have hterm : ∀ k : ℕ, ‖(grunwaldCoeff α (k + 2) : ℂ) * (-u) ^ (k + 2)‖ ≤
      |grunwaldCoeff α (k + 2)| * ‖u‖ ^ 2 := fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg, pow_add,
      show |grunwaldCoeff α (k + 2)| * (‖u‖ ^ k * ‖u‖ ^ 2) =
        (|grunwaldCoeff α (k + 2)| * ‖u‖ ^ 2) * ‖u‖ ^ k by ring]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg u) (by linarith))
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (habs.mul_right (‖u‖ ^ 2))
  exact (norm_tsum_le_tsum_norm hsn).trans
    ((hsn.tsum_le_tsum hterm (habs.mul_right (‖u‖ ^ 2))).trans_eq tsum_mul_right)

/-- Global Fourier symbol bound: for $\alpha \in (1, 2)$ and $p \ne q$, there exists $C > 0$ with
$\|(\lambda_1 e^{i p \theta} + \lambda_2 e^{i q \theta})(1 - e^{-i \theta})^\alpha -
(i\theta)^\alpha\| \le C |\theta|^{\alpha + 2}$ for all $\theta \in \mathbb{R}$. -/
theorem exists_norm_wsgdFourierSymbol_sub_cpow_le {α : ℝ} (hα : α ∈ Ioo 1 2) {p q : ℤ}
    (hpq : p ≠ q) :
    ∃ C > 0, ∀ θ : ℝ,
      ‖wsgdFourierSymbol α p q θ - (Complex.I * (θ : ℂ)) ^ (α : ℂ)‖ ≤ C * |θ| ^ (α + 2) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  let P : ℝ := |(p : ℝ)| + |(q : ℝ)| + 1
  have hP_pos : 0 < P := by dsimp [P]; positivity
  let δ : ℝ := (4 * P)⁻¹
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    dsimp [P]; nlinarith [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ)]
  let lam1 : ℝ := wsgdLambda1 α p q; let lam2 : ℝ := wsgdLambda2 α p q
  let S : ℝ := ∑' k : ℕ, |grunwaldCoeff α (k + 2)|
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ abs_nonneg _
  let C₁ : ℝ := |lam1| * (p : ℝ) ^ 2 + |lam2| * (q : ℝ) ^ 2; let C₂ : ℝ := S + α
  let C_s : ℝ := α ^ 2 / 4 + C₁ * (2 + C₂) + 2 * C₂
  let C_l : ℝ := ((|lam1| + |lam2|) * 2 ^ α + δ ^ α) / δ ^ (α + 2)
  let C : ℝ := max C_s C_l + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max C_s C_l := le_max_of_le_left (by dsimp [C_s, C₁, C₂]; positivity)
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun θ ↦ ?_⟩
  rcases eq_or_ne θ 0 with rfl | hθ0
  · simp [wsgdFourierSymbol_def, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα0.ne'),
      Real.zero_rpow (by linarith : α + 2 ≠ 0)]
  rcases le_or_gt |θ| δ with hsmall | hlarge
  · have hθ4 : |θ| ≤ 1 / 4 := hsmall.trans hδ_le
    let w : ℂ := Complex.I * (θ : ℂ)
    have hw_norm : ‖w‖ = |θ| := by simp [w]
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm.symm ▸ abs_ne_zero.mpr hθ0)
    let φ : ℂ := (1 - Complex.exp (-w)) / w
    have hmul_φ : 1 - Complex.exp (-w) = w * φ := (mul_div_cancel₀ _ hw_ne).symm
    have hquad_exp : ‖1 - Complex.exp (-w) - (w - w ^ 2 / 2)‖ ≤ |θ| ^ 3 := by
      have hb := Complex.exp_bound (x := -w) (by rw [norm_neg, hw_norm]; linarith) (n := 3)
        (by decide)
      rw [show (∑ m ∈ Finset.range 3, (-w) ^ m / (m.factorial : ℂ)) = 1 - w + w ^ 2 / 2 by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat]; ring] at hb
      rw [show 1 - Complex.exp (-w) - (w - w ^ 2 / 2) =
        -(Complex.exp (-w) - (1 - w + w ^ 2 / 2)) by ring, norm_neg]
      exact hb.trans (by
        rw [norm_neg, hw_norm]
        exact mul_le_of_le_one_right (by positivity)
          (by norm_num [Nat.factorial, Nat.succ_eq_add_one]))
    let u : ℂ := φ - 1
    have hu_approx : ‖u + w / 2‖ ≤ |θ| ^ 2 := by
      rw [show u + w / 2 = (1 - Complex.exp (-w) - (w - w ^ 2 / 2)) / w by
        dsimp [u, φ]; field_simp [hw_ne]; ring,
        norm_div, hw_norm, div_le_iff₀ (abs_pos.mpr hθ0)]
      simpa [pow_succ] using hquad_exp
    have hu_norm : ‖u‖ ≤ |θ| := by
      have h1 := norm_sub_le (u + w / 2) (w / 2)
      rw [add_sub_cancel_right, norm_div, hw_norm, Complex.norm_ofNat] at h1
      nlinarith [abs_pos.mpr hθ0]
    have hφ_re : 3 / 4 ≤ φ.re := by
      have h1 : |u.re| ≤ 1 / 4 := (Complex.abs_re_le_norm u).trans (hu_norm.trans hθ4)
      linarith [(abs_le.mp h1).1, show u.re = φ.re - 1 by simp [u]]
    have hφ_ne : φ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hφ_re; linarith
    have hφ_arg : |φ.arg| ≤ 1 / 3 := by
      have hre_pos : 0 < φ.re := by linarith
      have hlt : |φ.arg| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
      have harg : φ.arg = Real.arctan (φ.im / φ.re) := by
        rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]
      have him : |φ.im| ≤ 1 / 4 :=
        (show φ.im = u.im by simp [u]) ▸ (Complex.abs_im_le_norm u).trans (hu_norm.trans hθ4)
      exact (harg ▸ Real.abs_arctan_le_abs).trans
        ((by rw [abs_div, abs_of_pos hre_pos] : |φ.im / φ.re| = |φ.im| / φ.re).trans_le
          ((div_le_div₀ (by norm_num) him (by norm_num) hφ_re).trans_eq (by norm_num)))
    have hw_arg : |w.arg| = Real.pi / 2 := by
      rcases lt_or_gt_of_ne hθ0 with hneg | hpos
      · rw [show w = ((-θ : ℝ) : ℂ) * (-Complex.I) by dsimp [w]; push_cast; ring,
          Complex.arg_real_mul _ (neg_pos.mpr hneg), Complex.arg_neg_I, abs_neg,
          abs_of_pos (by positivity)]
      · rw [show w = (θ : ℂ) * Complex.I by dsimp [w]; ring,
          Complex.arg_real_mul _ hpos, Complex.arg_I, abs_of_pos (by positivity)]
    have hcpow_fac : (1 - Complex.exp (-Complex.I * (θ : ℂ))) ^ (α : ℂ) =
        w ^ (α : ℂ) * φ ^ (α : ℂ) := by
      rw [show -Complex.I * (θ : ℂ) = -w by dsimp [w]; ring, hmul_φ,
        Complex.cpow_def_of_ne_zero (mul_ne_zero hw_ne hφ_ne), Complex.cpow_def_of_ne_zero hw_ne,
        Complex.cpow_def_of_ne_zero hφ_ne, Complex.log_mul hw_ne hφ_ne
          ⟨by linarith [Real.two_le_pi, (abs_le.mp hw_arg.le).1, (abs_le.mp hφ_arg).1],
           by linarith [Real.two_le_pi, (abs_le.mp hw_arg.le).2, (abs_le.mp hφ_arg).2]⟩,
        add_mul, Complex.exp_add]
    have hφ_pow : ‖φ ^ (α : ℂ) - (1 - (α : ℂ) / 2 * w)‖ ≤ C₂ * |θ| ^ 2 := by
      have hq := one_add_cpow_quad_bound hα (u := u) (hu_norm.trans (by linarith))
      rw [show 1 + u = φ by dsimp [u]; ring] at hq
      have htri := norm_add_le (φ ^ (α : ℂ) - (1 + (α : ℂ) * u)) ((α : ℂ) * (u + w / 2))
      rw [show (φ ^ (α : ℂ) - (1 + (α : ℂ) * u)) + (α : ℂ) * (u + w / 2) =
        φ ^ (α : ℂ) - (1 - (α : ℂ) / 2 * w) by ring,
        norm_mul, Complex.norm_of_nonneg hα0.le] at htri
      have hu2 : ‖u‖ ^ 2 ≤ |θ| ^ 2 := by gcongr
      dsimp [C₂]; nlinarith
    let L : ℂ :=
      (lam1 : ℂ) * Complex.exp ((p : ℂ) * w) + (lam2 : ℂ) * Complex.exp ((q : ℂ) * w)
    have hmw_le : ∀ m : ℤ, |(m : ℝ)| ≤ P → ‖(m : ℂ) * w‖ ≤ 1 := fun m hm ↦ by
      rw [norm_mul, Complex.norm_intCast, hw_norm]
      have h1 : |(m : ℝ)| * |θ| ≤ P * δ := mul_le_mul hm hsmall (abs_nonneg θ) hP_pos.le
      have h2 : P * δ = 1 / 4 := by dsimp [δ]; field_simp
      linarith
    have hL_approx : ‖L - (1 + (α : ℂ) / 2 * w)‖ ≤ C₁ * |θ| ^ 2 := by
      have hsumC : (lam1 : ℂ) + (lam2 : ℂ) = 1 := by
        exact_mod_cast wsgdLambda1_add_wsgdLambda2 α hpq
      have hmomC : (p : ℂ) * (lam1 : ℂ) + (q : ℂ) * (lam2 : ℂ) = (α : ℂ) / 2 := by
        exact_mod_cast mul_wsgdLambda1_add_mul_wsgdLambda2 α hpq
      have hsplit : L - (1 + (α : ℂ) / 2 * w) =
          (lam1 : ℂ) * (Complex.exp ((p : ℂ) * w) - 1 - (p : ℂ) * w) +
            (lam2 : ℂ) * (Complex.exp ((q : ℂ) * w) - 1 - (q : ℂ) * w) := by
        dsimp [L]; linear_combination hsumC + w * hmomC
      have hep := Complex.norm_exp_sub_one_sub_id_le
        (hmw_le p (by dsimp [P]; linarith [abs_nonneg (q : ℝ)]))
      have heq := Complex.norm_exp_sub_one_sub_id_le
        (hmw_le q (by dsimp [P]; linarith [abs_nonneg (p : ℝ)]))
      rw [norm_mul, Complex.norm_intCast, hw_norm, mul_pow, sq_abs] at hep heq
      have htri := norm_add_le ((lam1 : ℂ) * (Complex.exp ((p : ℂ) * w) - 1 - (p : ℂ) * w))
        ((lam2 : ℂ) * (Complex.exp ((q : ℂ) * w) - 1 - (q : ℂ) * w))
      rw [← hsplit, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at htri
      dsimp [C₁]; nlinarith [abs_nonneg lam1, abs_nonneg lam2]
    have h1αw_bd : ‖(α : ℂ) / 2 * w‖ ≤ 1 := by
      rw [norm_mul, norm_div, Complex.norm_of_nonneg hα0.le, Complex.norm_ofNat, hw_norm]
      nlinarith [hα.2, hθ4]
    have h1αw_sub : ‖1 - (α : ℂ) / 2 * w‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h1αw_add : ‖1 + (α : ℂ) / 2 * w‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hφ_le : ‖φ ^ (α : ℂ)‖ ≤ 2 + C₂ := by
      have h1 := norm_add_le (φ ^ (α : ℂ) - (1 - (α : ℂ) / 2 * w)) (1 - (α : ℂ) / 2 * w)
      rw [sub_add_cancel] at h1
      have hθ2 : |θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ, hθ4]
      have hC2 : 0 ≤ C₂ := by dsimp [C₂]; positivity
      nlinarith
    have hprod : ‖L * φ ^ (α : ℂ) - 1‖ ≤ C_s * |θ| ^ 2 := by
      let E₁ : ℂ := L - (1 + (α : ℂ) / 2 * w)
      let E₂ : ℂ := φ ^ (α : ℂ) - (1 - (α : ℂ) / 2 * w)
      have hid : L * φ ^ (α : ℂ) - 1 =
          -((α : ℂ) ^ 2 / 4 * w ^ 2) + E₁ * φ ^ (α : ℂ) + (1 + (α : ℂ) / 2 * w) * E₂ := by
        dsimp [E₁, E₂]; ring
      have ht1 : ‖-((α : ℂ) ^ 2 / 4 * w ^ 2)‖ = α ^ 2 / 4 * |θ| ^ 2 := by
        rw [norm_neg, norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg hα0.le,
          Complex.norm_ofNat, norm_pow, hw_norm]
      have htri := (norm_add_le (-((α : ℂ) ^ 2 / 4 * w ^ 2) + E₁ * φ ^ (α : ℂ))
        ((1 + (α : ℂ) / 2 * w) * E₂)).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [← hid, ht1, norm_mul, norm_mul] at htri
      have hp1 : ‖E₁‖ * ‖φ ^ (α : ℂ)‖ ≤ (C₁ * |θ| ^ 2) * (2 + C₂) :=
        mul_le_mul hL_approx hφ_le (norm_nonneg _) (by dsimp [C₁]; positivity)
      have hp2 : ‖1 + (α : ℂ) / 2 * w‖ * ‖E₂‖ ≤ 2 * (C₂ * |θ| ^ 2) :=
        mul_le_mul h1αw_add hφ_pow (norm_nonneg _) zero_le_two
      dsimp [C_s]; linarith
    have hsym_eq : wsgdFourierSymbol α p q θ - (Complex.I * (θ : ℂ)) ^ (α : ℂ) =
        w ^ (α : ℂ) * (L * φ ^ (α : ℂ) - 1) := by
      rw [wsgdFourierSymbol_def, hcpow_fac]; dsimp [L, w, lam1, lam2]
      rw [show Complex.I * (p : ℂ) * (θ : ℂ) = (p : ℂ) * (Complex.I * (θ : ℂ)) by ring,
        show Complex.I * (q : ℂ) * (θ : ℂ) = (q : ℂ) * (Complex.I * (θ : ℂ)) by ring]; ring
    calc ‖wsgdFourierSymbol α p q θ - (Complex.I * (θ : ℂ)) ^ (α : ℂ)‖
        = |θ| ^ α * ‖L * φ ^ (α : ℂ) - 1‖ := by
          rw [hsym_eq, norm_mul, norm_I_mul_ofReal_cpow hα0]
      _ ≤ |θ| ^ α * (C_s * |θ| ^ 2) := by gcongr
      _ = C_s * |θ| ^ (α + 2) := by
          rw [← mul_left_comm, Real.rpow_add (abs_pos.mpr hθ0), Real.rpow_two]
      _ ≤ C * |θ| ^ (α + 2) := by gcongr; dsimp [C]; linarith [le_max_left C_s C_l]
  · have hθ_pos : 0 < |θ| := hδ_pos.trans hlarge
    have h1_sub : ‖1 - Complex.exp (-Complex.I * (θ : ℂ))‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by
        rw [norm_one, show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring,
          norm_cexp_I_mul_real]; norm_num)
    have hL_bd : ‖(lam1 : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) +
        (lam2 : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ))‖ ≤ |lam1| + |lam2| := by
      simpa [mul_assoc] using norm_linear_cexp_le lam1 lam2 ((p : ℝ) * θ) ((q : ℝ) * θ)
    have hsym_bd : ‖wsgdFourierSymbol α p q θ‖ ≤ (|lam1| + |lam2|) * 2 ^ α := by
      rw [wsgdFourierSymbol_def, norm_mul, norm_cpow_ofReal hα0]
      exact mul_le_mul hL_bd (Real.rpow_le_rpow (norm_nonneg _) h1_sub hα0.le) (by positivity)
        (by positivity)
    have hpow1 : δ ^ (α + 2) ≤ |θ| ^ (α + 2) :=
      Real.rpow_le_rpow hδ_pos.le hlarge.le (by linarith)
    have hpow2 : |θ| ^ α * δ ^ 2 ≤ |θ| ^ (α + 2) := by
      rw [Real.rpow_add hθ_pos α 2, Real.rpow_two]; gcongr
    have hδp : 0 < δ ^ (α + 2) := Real.rpow_pos_of_pos hδ_pos _
    calc ‖wsgdFourierSymbol α p q θ - (Complex.I * (θ : ℂ)) ^ (α : ℂ)‖
        ≤ (|lam1| + |lam2|) * 2 ^ α + |θ| ^ α := by
          rw [← norm_I_mul_ofReal_cpow hα0]
          exact (norm_sub_le _ _).trans (add_le_add hsym_bd le_rfl)
      _ = ((|lam1| + |lam2|) * 2 ^ α) / δ ^ (α + 2) * δ ^ (α + 2) +
            (δ ^ α / δ ^ (α + 2)) * (|θ| ^ α * δ ^ 2) := by
          have hδ_split : δ ^ α * δ ^ 2 = δ ^ (α + 2) := by
            rw [Real.rpow_add hδ_pos α 2, Real.rpow_two]
          field_simp [hδp.ne']
          rw [← hδ_split]; ring
      _ ≤ ((|lam1| + |lam2|) * 2 ^ α) / δ ^ (α + 2) * |θ| ^ (α + 2) +
            (δ ^ α / δ ^ (α + 2)) * |θ| ^ (α + 2) := by gcongr
      _ ≤ C * |θ| ^ (α + 2) := by
          rw [show ((|lam1| + |lam2|) * 2 ^ α) / δ ^ (α + 2) * |θ| ^ (α + 2) +
            (δ ^ α / δ ^ (α + 2)) * |θ| ^ (α + 2) = C_l * |θ| ^ (α + 2) by dsimp [C_l]; ring]
          gcongr; dsimp [C]; linarith [le_max_right C_s C_l]

end Papers.arxiv_2503_13096
