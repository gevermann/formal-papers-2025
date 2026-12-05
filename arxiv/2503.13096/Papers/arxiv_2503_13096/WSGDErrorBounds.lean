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

public import Papers.arxiv_2503_13096.TwoSidedRiemannLiouville
public import Papers.arxiv_2503_13096.WSGDOperators

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Uniform $\mathcal{O}(h^2)$ WSGD Error Bounds and Compact-Support Interval Repair

Formalizes the uniform $\mathcal{O}(h^2)$ spatial accuracy estimates for the weighted and shifted
Grünwald–Letnikov (WSGD) operators from Section 4.2 (`\label{lemgrun}`, `ex_article.tex`, lines
1168–1175) of Cypres Verbeeck and Nikolaos Sfakianakis, *"Beyond Classical Diffusion: Fractional
Derivatives in Transport and Stochastic Systems"* (`arXiv:2503.13096v1`), under standard Lean
axioms:

1. **Whole-line Weyl approximation**: `exists_uniform_bound_leftWSGDOp_weylLeftDeriv` and
   `exists_uniform_bound_rightWSGDOp_weylRightDeriv`.
2. **Compact-support interval Riemann–Liouville repair**:
   `exists_uniform_bound_wsgd_intervalRL_of_support`.

## Source correspondence

* `\label{lemgrun}` (`ex_article.tex`, lines 1168–1175):
  `exists_uniform_bound_leftWSGDOp_weylLeftDeriv`,
  `exists_uniform_bound_rightWSGDOp_weylRightDeriv`,
  `exists_uniform_bound_wsgd_intervalRL_of_support`.

## Formalization notes

* In `\label{lemgrun}` (`ex_article.tex`, lines 1168–1175, `arXiv:2503.13096v1`), stating the
  uniform $\mathcal{O}(h^2)$ WSGD bound for finite-endpoint Riemann–Liouville operators without
  $\mathrm{supp}\, u \subseteq [a, b]$ fails even on $(a, b)$ (see
  `exists_counterexample_lemgrun_without_support` in `WSGDCounterexample.lean`); it holds uniformly
  on $\mathbb{R}$ for the whole-line Weyl operators and on $(a, b)$ under support in $[a, b]$.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter MeasureTheory NumericalAnalysis Set
open scoped ContDiff FourierTransform Topology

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

private lemma angularFourier_inversion {f : ℝ → ℂ} (hcont : Continuous f)
    (hf : Integrable f volume) (hF : Integrable (angularFourier f) volume) (x : ℝ) :
    f x = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * angularFourier f k := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hF_std : Integrable (𝓕 f) volume :=
    (show (fun ξ : ℝ ↦ angularFourier f ((2 * Real.pi) * ξ)) = 𝓕 f from
      funext fun ξ ↦ by rw [angularFourier_eq_fourier, mul_div_cancel_left₀ ξ hpi_ne]) ▸
      hF.comp_mul_left' hpi_ne
  let G : ℝ → ℂ := fun ξ ↦
    Complex.exp (Complex.I * (((2 * Real.pi) * ξ : ℝ) : ℂ) * (x : ℂ)) * 𝓕 f ξ
  have hchg' : ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * angularFourier f k =
      ((2 * Real.pi : ℝ) : ℂ) * 𝓕⁻ (𝓕 f) x := by
    rw [show (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * angularFourier f k) =
        fun k : ℝ ↦ G ((2 * Real.pi)⁻¹ * k) from funext fun k ↦ by
      dsimp only [G]
      rw [mul_inv_cancel_left₀ hpi_ne, angularFourier_eq_fourier, div_eq_inv_mul],
      Measure.integral_comp_mul_left G (2 * Real.pi)⁻¹, inv_inv, abs_of_pos hpi_pos,
      Complex.real_smul, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [G]; simp only [smul_eq_mul]; congr 2; push_cast; ring
  rw [hchg', congr_fun (hcont.fourierInv_fourier_eq hf hF_std) x,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpi_ne)]

private lemma integrable_cexp_mul_angularFourier {g : ℝ → ℂ} (hg : Integrable g volume) (y : ℝ) :
    Integrable (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g k) volume :=
  hg.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable)
    (ae_of_all _ fun k ↦ by
      rw [norm_mul, show Complex.I * (k : ℂ) * (y : ℂ) = Complex.I * ((k * y : ℝ) : ℂ) by
        push_cast; ring, norm_cexp_I_mul_real, one_mul])

private lemma integrable_angularFourier_of_weighted {α : ℝ} (hα : 0 < α) {f : ℝ → ℂ}
    (hf : Integrable f volume)
    (hw : Integrable (fun k : ℝ ↦ |k| ^ (α + 2) * ‖angularFourier f k‖) volume) :
    Integrable (angularFourier f) volume := by
  have hcont := continuous_angularFourier hf
  have h_compl : IntegrableOn (angularFourier f) (Icc (-1 : ℝ) 1)ᶜ volume := by
    refine hw.integrableOn.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with k hk
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hk
    have hk1 : 1 < |k| := by
      rcases hk with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hk1.le (by linarith))
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1)]
  exact hcont.integrableOn_Icc.union h_compl

/-- **Uniform whole-line $\mathcal{O}(h^2)$ approximation for the left WSGD operator**: for
$\alpha \in (1, 2)$, $p \ne q$, and continuous $u \in L^1(\mathbb{R})$ with $D_+^\alpha u$,
$D_+^{\alpha + 2} u$, and $\mathcal{F}[D_+^{\alpha + 2} u]$ in $L^1(\mathbb{R})$, there exists
$M \ge 0$ such that $\|({}_{\mathrm{L}} D_{h, p, q}^\alpha u)(x) - (D_+^\alpha u)(x)\| \le M h^2$
for all $h > 0$ and all $x \in \mathbb{R}$. -/
theorem exists_uniform_bound_leftWSGDOp_weylLeftDeriv {α : ℝ} (hα : α ∈ Ioo 1 2) {p q : ℤ}
    (hpq : p ≠ q) {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_int : Integrable u volume)
    (hcd_α : ContDiff ℝ (⌊α⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ (u y : ℂ))))
    (hint_α : Integrable (weylLeftDeriv α (fun y ↦ (u y : ℂ))) volume)
    (hcd_α2 : ContDiff ℝ (⌊α + 2⌋₊ + 1)
      (weylComplexIntegral (((α + 2 : ℝ) : ℂ) - ((⌊α + 2⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ (u y : ℂ))))
    (hint_α2 : Integrable (weylLeftDeriv (α + 2) (fun y ↦ (u y : ℂ))) volume)
    (hF_α2 : Integrable (angularFourier (weylLeftDeriv (α + 2) (fun y ↦ (u y : ℂ)))) volume) :
    ∃ M ≥ 0, ∀ ⦃h : ℝ⦄, 0 < h → ∀ x : ℝ,
      ‖(leftWSGDOp α h p q u x : ℂ) - weylLeftDeriv α (fun y ↦ (u y : ℂ)) x‖ ≤ M * h ^ 2 := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  let uc : ℝ → ℂ := fun y ↦ (u y : ℂ)
  have huc_cont : Continuous uc := Complex.continuous_ofReal.comp hu_cont
  have huc_int : Integrable uc volume := hu_int.ofReal
  have hw_eq : ∀ ν : ℝ, weylLeftDeriv ν uc = weylComplexDifferintegral (ν : ℂ) uc :=
    fun ν ↦ funext (weylLeftDeriv_def ν uc)
  have hmult_α2 : ∀ k : ℝ, angularFourier (weylLeftDeriv (α + 2) uc) k =
      (Complex.I * (k : ℂ)) ^ ((α + 2 : ℝ) : ℂ) * angularFourier uc k := fun k ↦ by
    rw [hw_eq (α + 2)]
    exact angularFourier_weyl_multiplier_of_integrable_of_re_nonneg (by simp; linarith) huc_int
      (by simpa using hcd_α2) (hw_eq (α + 2) ▸ hint_α2) k
  have hw_int : Integrable (fun k : ℝ ↦ |k| ^ (α + 2) * ‖angularFourier uc k‖) volume :=
    hF_α2.norm.congr (ae_of_all _ fun k ↦ by
      dsimp only; rw [hmult_α2 k, norm_mul, norm_I_mul_ofReal_cpow (by linarith)])
  have hF_uc : Integrable (angularFourier uc) volume :=
    integrable_angularFourier_of_weighted hα0 huc_int hw_int
  have hmult_α : ∀ k : ℝ, angularFourier (weylLeftDeriv α uc) k =
      (Complex.I * (k : ℂ)) ^ (α : ℂ) * angularFourier uc k := fun k ↦ by
    rw [hw_eq α]
    exact angularFourier_weyl_multiplier_of_integrable_of_re_nonneg (by simp [hα0.le]) huc_int
      (by simpa using hcd_α) (hw_eq α ▸ hint_α) k
  have hF_α : Integrable (angularFourier (weylLeftDeriv α uc)) volume := by
    refine (hF_uc.norm.add hw_int).mono'
      (continuous_angularFourier hint_α).aestronglyMeasurable (ae_of_all _ fun k ↦ ?_)
    dsimp only [Pi.add_apply]; rw [hmult_α k, norm_mul, norm_I_mul_ofReal_cpow hα0]
    rcases le_or_gt |k| 1 with hk1 | hk1
    · nlinarith [Real.rpow_le_one (abs_nonneg k) hk1 hα0.le, norm_nonneg (angularFourier uc k),
        Real.rpow_nonneg (abs_nonneg k) (α + 2)]
    · nlinarith [Real.rpow_le_rpow_of_exponent_le hk1.le (by linarith : α ≤ α + 2),
        norm_nonneg (angularFourier uc k)]
  have hcont_wα : Continuous (weylLeftDeriv α uc) :=
    (show weylLeftDeriv α uc =
        iteratedDeriv (⌊α⌋₊ + 1) (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) uc) from
      funext fun y ↦ by rw [weylLeftDeriv_def, weylComplexDifferintegral_of_re_nonneg
        (by simp [hα0.le])]; simp) ▸ hcd_α.continuous_iteratedDeriv _ le_rfl
  obtain ⟨C, hC_pos, hC_sym⟩ := exists_norm_wsgdFourierSymbol_sub_cpow_le hα hpq
  let M : ℝ := (2 * Real.pi)⁻¹ * C * ∫ k : ℝ, |k| ^ (α + 2) * ‖angularFourier uc k‖
  refine ⟨M, mul_nonneg (mul_nonneg (by positivity) hC_pos.le)
    (integral_nonneg fun _ ↦ by positivity), fun h hh x ↦ ?_⟩
  let lam1 : ℝ := wsgdLambda1 α p q; let lam2 : ℝ := wsgdLambda2 α p q
  have hu_bdd : ∀ y : ℝ, |u y| ≤ (2 * Real.pi)⁻¹ * ∫ k : ℝ, ‖angularFourier uc k‖ := fun y ↦ by
    have hy := congr_arg Norm.norm (angularFourier_inversion huc_cont huc_int hF_uc y)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv,
      Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at hy
    rw [hy]; gcongr
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun k ↦ by
      dsimp only
      rw [norm_mul, show Complex.I * (k : ℂ) * (y : ℂ) = Complex.I * ((k * y : ℝ) : ℂ) by
        push_cast; ring, norm_cexp_I_mul_real, one_mul]))
  have hsum_real : ∀ m : ℤ, Summable (fun j : ℕ ↦ grunwaldCoeff α j *
      u (x - ((j : ℝ) - (m : ℝ)) * h)) := fun m ↦
    Summable.of_norm_bounded ((summable_abs_grunwaldCoeff hα).mul_right _) fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hu_bdd _) (abs_nonneg _)
  let F : ℕ → ℝ → ℂ := fun j k ↦ (grunwaldCoeff α j : ℂ) *
    (((lam1 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((x - ((j : ℝ) - (p : ℝ)) * h : ℝ) : ℂ)) +
      (lam2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((x - ((j : ℝ) - (q : ℝ)) * h : ℝ) : ℂ))) *
      angularFourier uc k)
  have hF_le : ∀ j k, ‖F j k‖ ≤
      (|lam1| + |lam2|) * |grunwaldCoeff α j| * ‖angularFourier uc k‖ := fun j k ↦ by
    dsimp [F]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmid : ‖(lam1 : ℂ) * Complex.exp
          (Complex.I * (k : ℂ) * ((x - ((j : ℝ) - (p : ℝ)) * h : ℝ) : ℂ)) +
        (lam2 : ℂ) * Complex.exp
          (Complex.I * (k : ℂ) * ((x - ((j : ℝ) - (q : ℝ)) * h : ℝ) : ℂ))‖ ≤ |lam1| + |lam2| := by
      simpa [mul_assoc] using norm_linear_cexp_le lam1 lam2
        (k * (x - ((j : ℝ) - (p : ℝ)) * h)) (k * (x - ((j : ℝ) - (q : ℝ)) * h))
    calc |grunwaldCoeff α j| * (‖(lam1 : ℂ) * Complex.exp
            (Complex.I * (k : ℂ) * ((x - ((j : ℝ) - (p : ℝ)) * h : ℝ) : ℂ)) +
          (lam2 : ℂ) * Complex.exp
            (Complex.I * (k : ℂ) * ((x - ((j : ℝ) - (q : ℝ)) * h : ℝ) : ℂ))‖ *
          ‖angularFourier uc k‖)
        ≤ |grunwaldCoeff α j| * ((|lam1| + |lam2|) * ‖angularFourier uc k‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid (norm_nonneg _))
            (abs_nonneg _)
      _ = (|lam1| + |lam2|) * |grunwaldCoeff α j| * ‖angularFourier uc k‖ := by ring
  have hF_int : ∀ j : ℕ, Integrable (F j) volume := fun j ↦
    (hF_uc.norm.const_mul ((|lam1| + |lam2|) * |grunwaldCoeff α j|)).mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul
        hF_uc.aestronglyMeasurable).const_mul _) (ae_of_all _ fun k ↦ hF_le j k)
  have hF_sum : Summable (fun j : ℕ ↦ ∫ k : ℝ, ‖F j k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ (integral_mono (hF_int j).norm (hF_uc.norm.const_mul _) (hF_le j)).trans_eq
        (integral_const_mul _ _))
      (((summable_abs_grunwaldCoeff hα).mul_left (|lam1| + |lam2|)).mul_right _)
  have htsum_F : ∀ k : ℝ, (∑' j : ℕ, F j k) = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
      wsgdFourierSymbol α p q (k * h) * angularFourier uc k := fun k ↦ by
    have hrew : (F · k) = fun j : ℕ ↦ (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        ((lam1 : ℂ) * Complex.exp (Complex.I * (p : ℂ) * ((k * h : ℝ) : ℂ)) +
          (lam2 : ℂ) * Complex.exp (Complex.I * (q : ℂ) * ((k * h : ℝ) : ℂ))) *
        angularFourier uc k) *
        ((grunwaldCoeff α j : ℂ) * (Complex.exp (-Complex.I * ((k * h : ℝ) : ℂ))) ^ j) := by
      ext j; dsimp [F]
      have hexp : ∀ m : ℤ,
          Complex.exp (Complex.I * (k : ℂ) * ((x - ((j : ℝ) - (m : ℝ)) * h : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
              Complex.exp (Complex.I * (m : ℂ) * ((k * h : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * ((k * h : ℝ) : ℂ))) ^ j := fun m ↦ by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp p, hexp q]; ring
    have hζ : ‖Complex.exp (-Complex.I * ((k * h : ℝ) : ℂ))‖ ≤ 1 := by
      rw [show -Complex.I * ((k * h : ℝ) : ℂ) = Complex.I * ((-(k * h) : ℝ) : ℂ) by
        push_cast; ring, norm_cexp_I_mul_real]
    rw [hrew, tsum_mul_left, (hasSum_grunwaldCoeff_closedUnitDisk hα hζ).tsum_eq,
      wsgdFourierSymbol_def]; dsimp [lam1, lam2]; ring
  have hlhs_eq : (leftWSGDOp α h p q u x : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((h ^ α : ℝ) : ℂ)⁻¹ *
      ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        wsgdFourierSymbol α p q (k * h) * angularFourier uc k := by
    have hcomb : leftWSGDOp α h p q u x = (h ^ α)⁻¹ * ∑' j : ℕ, grunwaldCoeff α j *
        (lam1 * u (x - ((j : ℝ) - (p : ℝ)) * h) + lam2 * u (x - ((j : ℝ) - (q : ℝ)) * h)) := by
      rw [leftWSGDOp_def, div_eq_mul_inv, div_eq_mul_inv, mul_comm lam1, mul_comm lam2,
        mul_assoc, mul_assoc, ← mul_add, ← tsum_mul_left, ← tsum_mul_left,
        ← ((hsum_real p).mul_left lam1).tsum_add ((hsum_real q).mul_left lam2)]
      congr 1; exact tsum_congr fun j ↦ by dsimp [lam1, lam2]; ring
    rw [hcomb, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_tsum]
    have hj_eq : ∀ j : ℕ, ((grunwaldCoeff α j * (lam1 * u (x - ((j : ℝ) - (p : ℝ)) * h) +
        lam2 * u (x - ((j : ℝ) - (q : ℝ)) * h)) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ k : ℝ, F j k := fun j ↦ by
      have hp_inv := angularFourier_inversion huc_cont huc_int hF_uc (x - ((j : ℝ) - (p : ℝ)) * h)
      have hq_inv := angularFourier_inversion huc_cont huc_int hF_uc (x - ((j : ℝ) - (q : ℝ)) * h)
      have hp_int :=
        (integrable_cexp_mul_angularFourier hF_uc (x - ((j : ℝ) - (p : ℝ)) * h)).const_mul
          (lam1 : ℂ)
      have hq_int :=
        (integrable_cexp_mul_angularFourier hF_uc (x - ((j : ℝ) - (q : ℝ)) * h)).const_mul
          (lam2 : ℂ)
      calc ((grunwaldCoeff α j * (lam1 * u (x - ((j : ℝ) - (p : ℝ)) * h) +
              lam2 * u (x - ((j : ℝ) - (q : ℝ)) * h)) : ℝ) : ℂ)
          = (grunwaldCoeff α j : ℂ) * ((lam1 : ℂ) * uc (x - ((j : ℝ) - (p : ℝ)) * h) +
              (lam2 : ℂ) * uc (x - ((j : ℝ) - (q : ℝ)) * h)) := by push_cast; rfl
        _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((grunwaldCoeff α j : ℂ) *
              ((lam1 : ℂ) * (∫ k : ℝ, Complex.exp
                  (Complex.I * (k : ℂ) * ((x - ((j : ℝ) - (p : ℝ)) * h : ℝ) : ℂ)) *
                  angularFourier uc k) +
                (lam2 : ℂ) * (∫ k : ℝ, Complex.exp
                  (Complex.I * (k : ℂ) * ((x - ((j : ℝ) - (q : ℝ)) * h : ℝ) : ℂ)) *
                  angularFourier uc k))) := by rw [hp_inv, hq_inv]; ring
        _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ k : ℝ, F j k := by
            rw [← integral_const_mul (lam1 : ℂ), ← integral_const_mul (lam2 : ℂ),
              ← integral_add hp_int hq_int, ← integral_const_mul (grunwaldCoeff α j : ℂ)]
            congr 1; refine integral_congr_ae (ae_of_all _ fun k ↦ ?_); dsimp [F]; ring
    simp_rw [hj_eq, tsum_mul_left, integral_tsum_of_summable_integral_norm hF_int hF_sum, htsum_F]
    ring
  have hrhs_eq : weylLeftDeriv α uc x = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((h ^ α : ℝ) : ℂ)⁻¹ *
      ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (Complex.I * ((k * h : ℝ) : ℂ)) ^ (α : ℂ) * angularFourier uc k := by
    have hhα_ne : ((h ^ α : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hh α).ne'
    rw [angularFourier_inversion hcont_wα hint_α hF_α x]
    have hscale : ∀ k : ℝ,
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * angularFourier (weylLeftDeriv α uc) k =
          ((h ^ α : ℝ) : ℂ)⁻¹ * (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            (Complex.I * ((k * h : ℝ) : ℂ)) ^ (α : ℂ) * angularFourier uc k) := fun k ↦ by
      rw [hmult_α k, show Complex.I * ((k * h : ℝ) : ℂ) = (Complex.I * (k : ℂ)) * (h : ℂ) by
        push_cast; ring, mul_ofReal_pos_cpow _ hh α]; field_simp [hhα_ne]
    simp_rw [hscale, integral_const_mul]; ring
  have hint_lhs : Integrable (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
      wsgdFourierSymbol α p q (k * h) * angularFourier uc k) volume := by
    have hcont_sym : Continuous (fun k : ℝ ↦ wsgdFourierSymbol α p q (k * h)) := by
      simp_rw [wsgdFourierSymbol_def]
      refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.mpr fun k ↦ ?_)
      have hre : 0 ≤ (1 - Complex.exp (-Complex.I * ((k * h : ℝ) : ℂ))).re := by
        rw [Complex.sub_re, Complex.one_re, sub_nonneg]
        exact (Complex.re_le_norm _).trans_eq (by
          rw [show -Complex.I * ((k * h : ℝ) : ℂ) = Complex.I * ((-(k * h) : ℝ) : ℂ) by
            push_cast; ring, norm_cexp_I_mul_real])
      exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre)
        (by simpa using hα0 : (0 : ℝ) < (α : ℂ).re)).comp
        (f := fun k : ℝ ↦ 1 - Complex.exp (-Complex.I * ((k * h : ℝ) : ℂ)))
        (Continuous.continuousAt (by fun_prop))
    refine (hF_uc.norm.const_mul ((|lam1| + |lam2|) * 2 ^ α)).mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul hcont_sym.aestronglyMeasurable).mul
        hF_uc.aestronglyMeasurable) (ae_of_all _ fun k ↦ ?_)
    rw [norm_mul, norm_mul, show Complex.I * (k : ℂ) * (x : ℂ) = Complex.I * ((k * x : ℝ) : ℂ) by
      push_cast; ring, norm_cexp_I_mul_real, one_mul, wsgdFourierSymbol_def, norm_mul,
      norm_cpow_ofReal hα0]
    have h1 : ‖(lam1 : ℂ) * Complex.exp (Complex.I * (p : ℂ) * ((k * h : ℝ) : ℂ)) +
        (lam2 : ℂ) * Complex.exp (Complex.I * (q : ℂ) * ((k * h : ℝ) : ℂ))‖ ≤ |lam1| + |lam2| := by
      simpa [mul_assoc] using norm_linear_cexp_le lam1 lam2 ((p : ℝ) * (k * h)) ((q : ℝ) * (k * h))
    have h2 : ‖1 - Complex.exp (-Complex.I * ((k * h : ℝ) : ℂ))‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by
        rw [norm_one, show -Complex.I * ((k * h : ℝ) : ℂ) =
          Complex.I * ((-(k * h) : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul_real]; norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 (Real.rpow_le_rpow (norm_nonneg _) h2 hα0.le) (by positivity) (by positivity))
      (norm_nonneg _)
  have hint_rhs : Integrable (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
      (Complex.I * ((k * h : ℝ) : ℂ)) ^ (α : ℂ) * angularFourier uc k) volume := by
    have hcont_pow : Continuous (fun k : ℝ ↦ (Complex.I * ((k * h : ℝ) : ℂ)) ^ (α : ℂ)) :=
      continuous_iff_continuousAt.mpr fun k ↦
        (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp))
          (by simpa using hα0 : (0 : ℝ) < (α : ℂ).re)).comp (Continuous.continuousAt (by fun_prop))
    refine (hF_α.norm.const_mul (h ^ α)).mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul hcont_pow.aestronglyMeasurable).mul
        hF_uc.aestronglyMeasurable) (ae_of_all _ fun k ↦ ?_)
    rw [norm_mul, norm_mul, show Complex.I * (k : ℂ) * (x : ℂ) = Complex.I * ((k * x : ℝ) : ℂ) by
      push_cast; ring, norm_cexp_I_mul_real, one_mul, norm_I_mul_ofReal_cpow hα0, abs_mul,
      abs_of_pos hh, Real.mul_rpow (abs_nonneg k) hh.le, hmult_α k, norm_mul,
      norm_I_mul_ofReal_cpow hα0]
    exact le_of_eq (by ring)
  rw [hlhs_eq, hrhs_eq, ← mul_sub, ← integral_sub hint_lhs hint_rhs]
  have hsub_fn : (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        wsgdFourierSymbol α p q (k * h) * angularFourier uc k -
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (Complex.I * ((k * h : ℝ) : ℂ)) ^ (α : ℂ) * angularFourier uc k) =
      fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (wsgdFourierSymbol α p q (k * h) - (Complex.I * ((k * h : ℝ) : ℂ)) ^ (α : ℂ)) *
        angularFourier uc k := funext fun k ↦ by ring
  have hint_sub : Integrable (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
      (wsgdFourierSymbol α p q (k * h) - (Complex.I * ((k * h : ℝ) : ℂ)) ^ (α : ℂ)) *
      angularFourier uc k) volume :=
    (hint_lhs.sub hint_rhs).congr (ae_of_all _ (congr_fun hsub_fn))
  rw [hsub_fn, norm_mul, norm_mul, norm_inv, norm_inv,
    Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    Complex.norm_of_nonneg (Real.rpow_pos_of_pos hh α).le]
  calc (2 * Real.pi)⁻¹ * (h ^ α)⁻¹ * ‖∫ k : ℝ, _‖
      ≤ (2 * Real.pi)⁻¹ * (h ^ α)⁻¹ *
          ∫ k : ℝ, C * h ^ (α + 2) * (|k| ^ (α + 2) * ‖angularFourier uc k‖) := by
        gcongr
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono hint_sub.norm (hw_int.const_mul _) fun k ↦ by
            dsimp only
            rw [norm_mul, norm_mul, show Complex.I * (k : ℂ) * (x : ℂ) =
              Complex.I * ((k * x : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul_real, one_mul]
            refine (mul_le_mul_of_nonneg_right (hC_sym (k * h)) (norm_nonneg _)).trans_eq ?_
            rw [abs_mul, abs_of_pos hh, Real.mul_rpow (abs_nonneg k) hh.le]; ring)
    _ = M * h ^ 2 := by
        rw [integral_const_mul, Real.rpow_add hh α 2, Real.rpow_two]
        have hhα_ne : h ^ α ≠ 0 := (Real.rpow_pos_of_pos hh α).ne'
        dsimp [M]; field_simp [hhα_ne]

/-- **Uniform whole-line $\mathcal{O}(h^2)$ approximation for the right WSGD operator**. -/
theorem exists_uniform_bound_rightWSGDOp_weylRightDeriv {α : ℝ} (hα : α ∈ Ioo 1 2) {p q : ℤ}
    (hpq : p ≠ q) {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_int : Integrable u volume)
    (hcd_α : ContDiff ℝ (⌊α⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ (u (-y) : ℂ))))
    (hint_α : Integrable (weylRightDeriv α (fun y ↦ (u y : ℂ))) volume)
    (hcd_α2 : ContDiff ℝ (⌊α + 2⌋₊ + 1)
      (weylComplexIntegral (((α + 2 : ℝ) : ℂ) - ((⌊α + 2⌋₊ + 1 : ℕ) : ℂ))
        (fun y ↦ (u (-y) : ℂ))))
    (hint_α2 : Integrable (weylRightDeriv (α + 2) (fun y ↦ (u y : ℂ))) volume)
    (hF_α2 : Integrable (angularFourier (weylRightDeriv (α + 2) (fun y ↦ (u y : ℂ)))) volume) :
    ∃ M ≥ 0, ∀ ⦃h : ℝ⦄, 0 < h → ∀ x : ℝ,
      ‖(rightWSGDOp α h p q u x : ℂ) - weylRightDeriv α (fun y ↦ (u y : ℂ)) x‖ ≤ M * h ^ 2 := by
  let v : ℝ → ℝ := fun y ↦ u (-y)
  have hv_cont : Continuous v := hu_cont.comp continuous_neg
  have hv_int : Integrable v volume := hu_int.comp_neg
  have hwR : ∀ ν : ℝ, weylLeftDeriv ν (fun y ↦ (v y : ℂ)) =
      fun x ↦ weylRightDeriv ν (fun y ↦ (u y : ℂ)) (-x) := fun ν ↦
    funext fun x ↦ by simp [weylLeftDeriv_def, weylRightDeriv_def, v]
  have hFR : angularFourier (weylLeftDeriv (α + 2) (fun y ↦ (v y : ℂ))) =
      fun k ↦ angularFourier (weylRightDeriv (α + 2) (fun y ↦ (u y : ℂ))) (-k) := by
    ext k; rw [hwR, angularFourier_def, angularFourier_def,
      ← integral_neg_eq_self (fun x : ℝ ↦ Complex.exp (-(Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ))) *
        weylRightDeriv (α + 2) (fun y ↦ (u y : ℂ)) x) volume]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; congr 2; push_cast; ring)
  obtain ⟨M, hM, hbd⟩ := exists_uniform_bound_leftWSGDOp_weylLeftDeriv hα hpq hv_cont hv_int hcd_α
    (by rw [hwR]; exact hint_α.comp_neg) hcd_α2 (by rw [hwR]; exact hint_α2.comp_neg)
    (by rw [hFR]; exact hF_α2.comp_neg)
  refine ⟨M, hM, fun h hh x ↦ ?_⟩
  have h1 := hbd hh (-x)
  rw [← rightWSGDOp_eq_leftWSGDOp_comp_neg α h p q u x, weylLeftDeriv_def] at h1
  simpa [weylRightDeriv_def, v] using h1

/-- **Compact-support interval $\mathcal{O}(h^2)$ WSGD approximation**: when $u$ vanishes on
$(-\infty, a]$ and $[b, \infty)$, both WSGD operators approximate the interval Riemann–Liouville
derivatives of order $\alpha \in (1, 2)$ uniformly on $(a, b)$ to $\mathcal{O}(h^2)$. -/
theorem exists_uniform_bound_wsgd_intervalRL_of_support {α a b : ℝ} (hα : α ∈ Ioo 1 2)
    {p q : ℤ} (hpq : p ≠ q) {u : ℝ → ℝ} (hsupp_L : ∀ y ≤ a, u y = 0)
    (hsupp_R : ∀ y ≥ b, u y = 0) (hu_cont : Continuous u) (hu_int : Integrable u volume)
    (hcd_Lα : ContDiff ℝ (⌊α⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ (u y : ℂ))))
    (hint_Lα : Integrable (weylLeftDeriv α (fun y ↦ (u y : ℂ))) volume)
    (hcd_Lα2 : ContDiff ℝ (⌊α + 2⌋₊ + 1)
      (weylComplexIntegral (((α + 2 : ℝ) : ℂ) - ((⌊α + 2⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ (u y : ℂ))))
    (hint_Lα2 : Integrable (weylLeftDeriv (α + 2) (fun y ↦ (u y : ℂ))) volume)
    (hF_Lα2 : Integrable (angularFourier (weylLeftDeriv (α + 2) (fun y ↦ (u y : ℂ)))) volume)
    (hcd_Rα : ContDiff ℝ (⌊α⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ (u (-y) : ℂ))))
    (hint_Rα : Integrable (weylRightDeriv α (fun y ↦ (u y : ℂ))) volume)
    (hcd_Rα2 : ContDiff ℝ (⌊α + 2⌋₊ + 1)
      (weylComplexIntegral (((α + 2 : ℝ) : ℂ) - ((⌊α + 2⌋₊ + 1 : ℕ) : ℂ))
        (fun y ↦ (u (-y) : ℂ))))
    (hint_Rα2 : Integrable (weylRightDeriv (α + 2) (fun y ↦ (u y : ℂ))) volume)
    (hF_Rα2 : Integrable (angularFourier (weylRightDeriv (α + 2) (fun y ↦ (u y : ℂ)))) volume) :
    ∃ M ≥ 0, ∀ ⦃h : ℝ⦄, 0 < h → ∀ x ∈ Ioo a b,
      |leftWSGDOp α h p q u x - riemannLiouvilleDerivOrder 2 α a u x| ≤ M * h ^ 2 ∧
        |rightWSGDOp α h p q u x - riemannLiouvilleDerivRightOrder 2 α b u x| ≤ M * h ^ 2 := by
  have hfloor : ⌊α⌋₊ + 1 = 2 := by
    have hf : ⌊α⌋₊ = 1 := (Nat.floor_eq_iff (by linarith [hα.1])).mpr
      ⟨by norm_num; exact hα.1.le, by norm_num; exact hα.2⟩
    omega
  obtain ⟨M₁, hM₁, hL⟩ := exists_uniform_bound_leftWSGDOp_weylLeftDeriv hα hpq hu_cont hu_int
    hcd_Lα hint_Lα hcd_Lα2 hint_Lα2 hF_Lα2
  obtain ⟨M₂, _, hR⟩ := exists_uniform_bound_rightWSGDOp_weylRightDeriv hα hpq hu_cont hu_int
    hcd_Rα hint_Rα hcd_Rα2 hint_Rα2 hF_Rα2
  refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun h hh x hx ↦ ⟨?_, ?_⟩⟩
  · have heq := hfloor ▸ riemannLiouvilleDerivOrder_eq_weylLeftDeriv_of_support
      (zero_lt_one.trans hα.1).le hx.1 hsupp_L
    have hb := hL hh x
    rw [← heq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h))
  · have heq := hfloor ▸ riemannLiouvilleDerivRightOrder_eq_weylRightDeriv_of_support
      (zero_lt_one.trans hα.1).le hx.2 hsupp_R
    have hb := hR hh x
    rw [← heq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h))

end Papers.arxiv_2503_13096
