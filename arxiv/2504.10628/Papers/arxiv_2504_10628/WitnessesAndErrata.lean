module

public import Papers.arxiv_2504_10628.Corollary14

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Intended-Domain Non-Vacuity Witness and Compiling Corollary 1.4 Erratum Counterexample

This module provides two concrete, self-contained analytical constructions for
Efendiev–Vougalter (`arXiv:2504.10628`):

1. **Smooth Gaussian kernel (`gaussianKernel`, `assumption11_gaussianKernel`)**:
   $G(x) = e^{-x^2/2}$ satisfies Assumption 1.1 (`Assumption11`), possesses a classical and weak
   sixth derivative $G^{(6)} \in L^1(\mathbb{R})$, and has unitary Fourier transform
   $\widehat{G}(p) = e^{-p^2/2} > 0$ (`fourier1DReal_gaussianKernel`).
2. **Intended-domain non-vacuity witness (`exists_intended_domain_witness`)**:
   explicit parameters $a = \frac{1}{2}\log 2 > 0$, $b = 1 \neq 0$, $T = 1 > 0$,
   $G(x) = e^{-x^2/2}$, nonlinear forcing $F(u, x) = \frac{1}{8q}\sin(u) + \frac{1}{8q}e^{-x^2/2}$,
   and nonzero initial datum $u_0 \in H^6(\mathbb{R})$ (with $L^2$ representative
   $e^{-x^2/2}$) jointly satisfy every hypothesis of Theorem 1.3 (`theorem_1_3`) and
   Corollary 1.4 (`corollary_1_4`), including the strict contraction bound and the
   positive-measure Fourier-support non-vanishing condition.
3. **Compiling Corollary 1.4 erratum counterexample (`erratum_corollary_1_4_not_global_L2`)**:
   for $a = 0$, $b = 0$, $T = 1$, $G(x) = e^{-x^2/2}$, $u_0 = 0$, and time-independent forcing
   $F(u, x) = \frac{1}{4q}e^{-x^2/2}$, all hypotheses of Theorem 1.3 and Corollary 1.4 hold and
   a unique global solution $(u, u_6, u_t)$ exists in
   $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ (`IsGlobalSolution`), yet
   $u \notin L^2(\mathbb{R} \times \mathbb{R}^+)$ (`¬ IsGlobalW162 u u6 ut`), confirming that the
   global space in Corollary 1.4 (`main.tex:396`, `main.tex:1063`) is
   $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ rather than global
   $W^{1,(6,2)}(\mathbb{R} \times \mathbb{R}^+)$.

## Main declarations

* `gaussianKernel`, `assumption11_gaussianKernel`, `fourier1DReal_gaussianKernel`
* `exists_intended_domain_witness` — joint non-vacuity witness on genuine non-degenerate
  functions for Theorem 1.3 and Corollary 1.4.
* `erratum_corollary_1_4_not_global_L2` — compiling counterexample showing that the global
  solution in Corollary 1.4 lies in $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$
  but not in global $W^{1,(6,2)}(\mathbb{R} \times \mathbb{R}^+)$.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`):
  * Assumption 1.1 (`main.tex:224-229`) and Assumption 1.2 (`main.tex:295-313`):
    `assumption11_gaussianKernel`, `exists_intended_domain_witness`.
  * Corollary 1.4 (`main.tex:394-400`, `main.tex:1059-1067`):
    `erratum_corollary_1_4_not_global_L2`.

## Formalization Notes

* `erratum_corollary_1_4_not_global_L2` formalizes the counterexample documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Smooth Gaussian Kernel $G(x) = e^{-x^2/2}$ -/

/-- Standard Gaussian kernel $G(x) = e^{-x^2/2}$ on $\mathbb{R}$. -/
@[expose] def gaussianKernel (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2)

lemma gaussianKernel_pos (x : ℝ) : 0 < gaussianKernel x :=
  Real.exp_pos _

lemma gaussianKernel_le_one (x : ℝ) : gaussianKernel x ≤ 1 := by
  dsimp only [gaussianKernel]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])

lemma contDiff_gaussianKernel : ContDiff ℝ (↑(⊤ : ℕ∞)) gaussianKernel := by
  unfold gaussianKernel
  fun_prop

lemma integrable_gaussianKernel : Integrable gaussianKernel volume := by
  have heq : gaussianKernel = fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; dsimp only [gaussianKernel]; ring_nf
  rw [heq]
  exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

lemma memLp_gaussianKernel : MemLp gaussianKernel 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm contDiff_gaussianKernel.continuous.aestronglyMeasurable]
  refine integrable_gaussianKernel.mono'
    ((continuous_pow 2).comp contDiff_gaussianKernel.continuous.norm).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (gaussianKernel_pos x).le]
  have hle := gaussianKernel_le_one x
  have hpos := gaussianKernel_pos x
  nlinarith

lemma gaussianKernel_not_ae_zero : ¬ (gaussianKernel =ᵐ[volume] 0) := by
  intro h0
  have hcont0 : gaussianKernel = (0 : ℝ → ℝ) :=
    (contDiff_gaussianKernel.continuous.ae_eq_iff_eq volume continuous_const).mp h0
  have hval := congrFun hcont0 0
  dsimp only [gaussianKernel, Pi.zero_apply] at hval
  norm_num at hval

/-- Unitary Fourier transform of the Gaussian kernel: $\widehat{G}(p) = e^{-p^2/2}$. -/
theorem fourier1DReal_gaussianKernel (p : ℝ) :
    fourier1DReal gaussianKernel p = (gaussianKernel p : ℂ) := by
  have h := MeasureTheory.bochnerFourier_gaussian_real (1 : ℂ) p
  have heq : (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • (1 : ℂ)) =
      fun x : ℝ ↦ (gaussianKernel x : ℂ) := by
    ext x
    dsimp only [gaussianKernel]
    rw [Complex.real_smul, mul_one]
  rw [heq] at h
  rw [fourier1DReal_def]
  change MeasureTheory.bochnerFourier (fun x : ℝ ↦ (gaussianKernel x : ℂ)) p = _
  rw [h, Complex.real_smul, mul_one]
  rfl

private lemma coeFn_fourier1DRealLp_const_mul_gaussianKernel (c : ℝ) :
    (⇑(fourier1DRealLp
      ((memLp_gaussianKernel.const_mul c).toLp (fun x : ℝ ↦ c * gaussianKernel x))) :
        ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ ((c * gaussianKernel p : ℝ) : ℂ) := by
  filter_upwards [coeFn_fourier1DRealLp_toLp
    (integrable_gaussianKernel.const_mul c) (memLp_gaussianKernel.const_mul c)] with p hp
  have hboch : fourier1D (fun x : ℝ ↦ ((c * gaussianKernel x : ℝ) : ℂ)) p =
      (c : ℂ) * fourier1DReal gaussianKernel p := by
    rw [fourier1D_def, fourier1DReal_def, fourier1D_def]
    have hsm : (fun x : ℝ ↦ Complex.exp (-(x * p : ℝ) * Complex.I) •
        ((c * gaussianKernel x : ℝ) : ℂ)) =
        fun x : ℝ ↦ (c : ℂ) * (Complex.exp (-(x * p : ℝ) * Complex.I) •
          (gaussianKernel x : ℂ)) := by
      ext x; simp only [smul_eq_mul]; push_cast; ring
    rw [hsm, integral_const_mul, Complex.real_smul, Complex.real_smul]
    ring
  rw [hp, fourier1DReal_def, hboch, fourier1DReal_gaussianKernel]
  push_cast; ring

private lemma integrable_pow_mul_gaussianKernel (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * gaussianKernel x) volume := by
  let C : ℝ := (2 : ℝ) ^ k * (1 + (4 : ℝ) ^ k * (k.factorial : ℝ))
  have hdom : Integrable (fun x : ℝ ↦ C * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  refine hdom.mono'
    ((continuous_pow k).mul contDiff_gaussianKernel.continuous).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (gaussianKernel_pos x)]
  have ha : |x| ≤ 1 + x ^ 2 := by
    rcases le_total |x| 1 with hle | hgt
    · linarith [sq_nonneg x]
    · have hsq : |x| ≤ |x| ^ 2 := by nlinarith
      rw [sq_abs] at hsq
      linarith
  have hstep : ∀ m : ℕ, (1 + x ^ 2) ^ m ≤ (2 : ℝ) ^ m * (1 + (x ^ 2) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
        have h_cross : (x ^ 2) ^ m + x ^ 2 ≤ 1 + (x ^ 2) ^ (m + 1) := by
          have hprod : 0 ≤ (1 - (x ^ 2) ^ m) * (1 - x ^ 2) := by
            rcases le_total (x ^ 2) 1 with hle1 | hgt1
            · exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hnonneg hle1))
                (sub_nonneg.mpr hle1)
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (one_le_pow₀ hgt1))
                (sub_nonpos.mpr hgt1)
          have hexp : (1 - (x ^ 2) ^ m) * (1 - x ^ 2) =
              1 + (x ^ 2) ^ (m + 1) - (x ^ 2) ^ m - x ^ 2 := by
            rw [pow_succ]; ring
          linarith
        calc (1 + x ^ 2) ^ (m + 1)
            = (1 + x ^ 2) ^ m * (1 + x ^ 2) := pow_succ _ _
          _ ≤ ((2 : ℝ) ^ m * (1 + (x ^ 2) ^ m)) * (1 + x ^ 2) :=
              mul_le_mul_of_nonneg_right ihm (by positivity)
          _ = (2 : ℝ) ^ m * (1 + (x ^ 2) ^ m + x ^ 2 + (x ^ 2) ^ (m + 1)) := by
              rw [pow_succ]; ring
          _ ≤ (2 : ℝ) ^ m * (2 * (1 + (x ^ 2) ^ (m + 1))) := by
              gcongr; linarith
          _ = (2 : ℝ) ^ (m + 1) * (1 + (x ^ 2) ^ (m + 1)) := by
              rw [pow_succ]; ring
  let y : ℝ := x ^ 2 / 4
  have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
  have h_sum_le : ∑ i ∈ Finset.range (k + 1), y ^ i / (i.factorial : ℝ) ≤ Real.exp y :=
    Real.sum_le_exp_of_nonneg hy_nn (k + 1)
  have h_term_le : y ^ k / (k.factorial : ℝ) ≤ Real.exp y :=
    (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hy_nn i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans h_sum_le
  have hyk : y ^ k ≤ (k.factorial : ℝ) * Real.exp y := by
    have hmul : y ^ k ≤ Real.exp y * (k.factorial : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h_term_le
    linarith
  have h1_exp : (1 : ℝ) ≤ Real.exp y := Real.one_le_exp hy_nn
  have h_xk : |x| ^ k ≤ C * Real.exp y := by
    calc |x| ^ k ≤ (1 + x ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg x) ha k
      _ ≤ (2 : ℝ) ^ k * (1 + (x ^ 2) ^ k) := hstep k
      _ = (2 : ℝ) ^ k * (1 + (4 : ℝ) ^ k * y ^ k) := by
          dsimp only [y]
          rw [← mul_pow, show (4 : ℝ) * (x ^ 2 / 4) = x ^ 2 by ring]
      _ ≤ (2 : ℝ) ^ k * (Real.exp y + (4 : ℝ) ^ k * ((k.factorial : ℝ) * Real.exp y)) := by
          gcongr
      _ = C * Real.exp y := by dsimp only [C]; ring
  have hexp_split : Real.exp y * gaussianKernel x = Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    dsimp only [y, gaussianKernel]
    rw [← Real.exp_add]
    congr 1; ring
  calc |x| ^ k * gaussianKernel x
      ≤ (C * Real.exp y) * gaussianKernel x :=
        mul_le_mul_of_nonneg_right h_xk (gaussianKernel_pos x).le
    _ = C * (Real.exp y * gaussianKernel x) := by ring
    _ = C * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by rw [hexp_split]

private lemma iteratedDeriv_gaussianKernel_eq_poly (n : ℕ) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ, iteratedDeriv n gaussianKernel x = P.eval x * gaussianKernel x :=
      by
  induction n with
  | zero =>
      refine ⟨1, fun x ↦ ?_⟩
      simp [iteratedDeriv_zero]
  | succ n ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨P.derivative - Polynomial.X * P, fun x ↦ ?_⟩
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv n gaussianKernel = fun y : ℝ ↦ P.eval y * gaussianKernel y :=
        funext hP
      rw [heq]
      have hd1 : HasDerivAt (fun y : ℝ ↦ P.eval y) (P.derivative.eval x) x :=
        P.hasDerivAt x
      have hd2 : HasDerivAt gaussianKernel (-x * gaussianKernel x) x := by
        have hinner : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-x) x := by
          convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
          ring
        change HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2) / 2))
          (-x * Real.exp (-(x ^ 2) / 2)) x
        convert hinner.exp using 1
        ring
      have hd_prod := hd1.mul hd2
      change deriv ((fun y : ℝ ↦ P.eval y) * gaussianKernel) x = _
      rw [hd_prod.deriv]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      ring

lemma hasWeakIterDeriv1D_six_gaussianKernel :
    HasWeakIterDeriv1D 6 gaussianKernel (iteratedDeriv 6 gaussianKernel) :=
  ContDiff.hasWeakIterDeriv1D (contDiff_gaussianKernel.of_le (by simp))

lemma integrable_iteratedDeriv_six_gaussianKernel :
    Integrable (iteratedDeriv 6 gaussianKernel) volume := by
  obtain ⟨P, hP⟩ := iteratedDeriv_gaussianKernel_eq_poly 6
  have heq : iteratedDeriv 6 gaussianKernel =
      fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * (x ^ i * gaussianKernel x) := by
    ext x
    rw [hP x, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  have hsum : ∀ s : Finset ℕ,
      Integrable (fun x : ℝ ↦ ∑ i ∈ s, P.coeff i * (x ^ i * gaussianKernel x)) volume := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have hstep : (fun x : ℝ ↦ ∑ i ∈ insert a s, P.coeff i * (x ^ i * gaussianKernel x)) =
            fun x : ℝ ↦ P.coeff a * (x ^ a * gaussianKernel x) +
              ∑ i ∈ s, P.coeff i * (x ^ i * gaussianKernel x) := by
          ext x; exact Finset.sum_insert ha
        rw [hstep]
        exact ((integrable_pow_mul_gaussianKernel a).const_mul _).add ih
  exact hsum _

lemma memLp_iteratedDeriv_six_gaussianKernel :
    MemLp (iteratedDeriv 6 gaussianKernel) 2 volume := by
  obtain ⟨P, hP⟩ := iteratedDeriv_gaussianKernel_eq_poly 6
  have hsum : ∀ s : Finset ℕ,
      MemLp (fun x : ℝ ↦ ∑ i ∈ s, P.coeff i * (x ^ i * gaussianKernel x)) 2 volume := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have hstep : (fun x : ℝ ↦ ∑ i ∈ insert a s, P.coeff i * (x ^ i * gaussianKernel x)) =
            fun x : ℝ ↦ P.coeff a * (x ^ a * gaussianKernel x) +
              ∑ i ∈ s, P.coeff i * (x ^ i * gaussianKernel x) := by
          ext x; exact Finset.sum_insert ha
        rw [hstep]
        have hterm : MemLp (fun x : ℝ ↦ P.coeff a * (x ^ a * gaussianKernel x)) 2 volume := by
          refine MemLp.const_mul ?_ (P.coeff a)
          have hcont : Continuous (fun x : ℝ ↦ x ^ a * gaussianKernel x) :=
            (continuous_pow a).mul contDiff_gaussianKernel.continuous
          rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
          refine (integrable_pow_mul_gaussianKernel (2 * a)).norm.mono'
            (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
          have hle1 : gaussianKernel x ≤ 1 := gaussianKernel_le_one x
          have hpos : 0 < gaussianKernel x := gaussianKernel_pos x
          calc (x ^ a * gaussianKernel x) ^ 2
              = (x ^ (2 * a) * gaussianKernel x) * gaussianKernel x := by rw [pow_mul']; ring
            _ ≤ |x ^ (2 * a) * gaussianKernel x| := by
                have hnonneg : 0 ≤ x ^ (2 * a) * gaussianKernel x := by
                  rw [pow_mul']; exact mul_nonneg (sq_nonneg _) hpos.le
                rw [abs_of_nonneg hnonneg]
                exact (mul_le_mul_of_nonneg_left hle1 hnonneg).trans_eq (mul_one _)
        exact hterm.add ih
  have heq : iteratedDeriv 6 gaussianKernel =
      fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * (x ^ i * gaussianKernel x) := by
    ext x
    rw [hP x, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  exact hsum _

/-- The Gaussian kernel $G(x) = e^{-x^2/2}$ satisfies Assumption 1.1 (`Assumption11`). -/
theorem assumption11_gaussianKernel : Assumption11 gaussianKernel where
  not_ae_zero := gaussianKernel_not_ae_zero
  integrable := integrable_gaussianKernel
  hasWeakSixthDeriv :=
    ⟨iteratedDeriv 6 gaussianKernel, hasWeakIterDeriv1D_six_gaussianKernel,
      integrable_iteratedDeriv_six_gaussianKernel⟩

/-! ### 2. Intended-Domain Non-Vacuity Witness for Theorem 1.3 and Corollary 1.4 -/

/-- **Intended-domain non-vacuity witness**: there exist genuine non-degenerate parameters
$a \ge 0$, $b \neq 0$, $T > 0$,
smooth kernel $G \in L^1(\mathbb{R})$ with $G^{(6)} \in L^1(\mathbb{R})$,
nonlinear Carathéodory–Lipschitz forcing $F(u, x)$, and initial datum $u_0 \in H^6(\mathbb{R})$
jointly satisfying every hypothesis of Theorem 1.3 (`theorem_1_3`) and Corollary 1.4
(`corollary_1_4`), including the strict contraction condition and the
positive-measure Fourier-support non-vanishing hypothesis. -/
theorem exists_intended_domain_witness :
    ∃ (a b T : ℝ) (G G6 : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (hF : Assumption12 F) (u₀ : SpaceH6),
      0 < a ∧ 0 < T ∧ b ≠ 0 ∧ u₀ ≠ 0 ∧
      Assumption11 G ∧ HasWeakIterDeriv1D 6 G G6 ∧ Integrable G6 volume ∧
      contractionConst a b (kernelQ G G6) hF.l T < 1 ∧
      (0 : ℝ≥0∞) < MeasureTheory.volume
        { p : ℝ |
          fourier1DRealLp
            (nemytskiiSliceLp hF (MemLp.zero (p := 2) (μ := volume))) p ≠ 0 ∧
          fourier1DReal G p ≠ 0 } := by
  let a : ℝ := Real.log 2 / 2
  have ha_pos : 0 < a := by
    dsimp only [a]
    exact div_pos (Real.log_pos (by norm_num)) zero_lt_two
  have ha_lt : a < 1 / 2 := by
    have hexp_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (zero_le_one (α := ℝ)) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      exact hs
    have hlog_lt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
    dsimp only [a]
    linarith
  let G := gaussianKernel
  let G6 := iteratedDeriv 6 gaussianKernel
  let q := kernelQ G G6
  have hq_pos : 0 < q := kernelQ_pos G6 gaussianKernel_not_ae_zero integrable_gaussianKernel
  let c : ℝ := 1 / (8 * q)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let F : ℝ → ℝ → ℝ := fun u x ↦ c * Real.sin u + c * gaussianKernel x
  let hF : Assumption12 F := {
    meas_right := fun u ↦ by
      dsimp only [F]
      exact (continuous_const.add
        (continuous_const.mul contDiff_gaussianKernel.continuous)).measurable
    k := c
    k_pos := hc_pos
    h := fun x ↦ c * gaussianKernel x
    h_nonneg := fun x ↦ mul_nonneg hc_pos.le (gaussianKernel_pos x).le
    h_memLp := memLp_gaussianKernel.const_mul c
    growth := fun u x ↦ by
      dsimp only [F]
      have hsin : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
      calc |c * Real.sin u + c * gaussianKernel x|
          ≤ |c * Real.sin u| + |c * gaussianKernel x| := abs_add_le _ _
        _ = c * |Real.sin u| + c * gaussianKernel x := by
            rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (gaussianKernel_pos x)]
        _ ≤ c * |u| + c * gaussianKernel x := by nlinarith
    l := c
    l_pos := hc_pos
    lipschitz := fun u₁ u₂ x ↦ by
      dsimp only [F]
      have hdiff : (c * Real.sin u₁ + c * gaussianKernel x) -
          (c * Real.sin u₂ + c * gaussianKernel x) = c * (Real.sin u₁ - Real.sin u₂) := by ring
      rw [hdiff, abs_mul, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u₁ u₂) hc_pos.le
  }
  let f₀ : Lp ℝ 2 (volume : Measure ℝ) := memLp_gaussianKernel.toLp gaussianKernel
  let f₆ : Lp ℝ 2 (volume : Measure ℝ) :=
    memLp_iteratedDeriv_six_gaussianKernel.toLp (iteratedDeriv 6 gaussianKernel)
  have hf₆_eq : (⇑(fourier1DRealLp f₆) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) * fourier1DRealLp f₀ p := by
    filter_upwards [coeFn_fourier1DRealLp_toLp integrable_iteratedDeriv_six_gaussianKernel
        memLp_iteratedDeriv_six_gaussianKernel,
      coeFn_fourier1DRealLp_toLp integrable_gaussianKernel memLp_gaussianKernel] with p hp6 hp0
    rw [hp6, hp0, fourier1DReal_of_hasWeakIterDeriv1D integrable_gaussianKernel
      integrable_iteratedDeriv_six_gaussianKernel hasWeakIterDeriv1D_six_gaussianKernel p]
    have hI6 : (Complex.I * (p : ℂ)) ^ 6 = ((-p ^ 6 : ℝ) : ℂ) := by
      calc (Complex.I * (p : ℂ)) ^ 6 = (Complex.I ^ 2) ^ 3 * (p : ℂ) ^ 6 := by ring
        _ = (-1 : ℂ) ^ 3 * (p : ℂ) ^ 6 := by rw [Complex.I_sq]
        _ = ((-p ^ 6 : ℝ) : ℂ) := by push_cast; ring
    rw [hI6]
  obtain ⟨u₀, hu₀_eq, _⟩ := existsUnique_spaceH6_of_fourier_pow_six hf₆_eq
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hf₀_0 : f₀ = 0 := by
      rw [← hu₀_eq.1, h0]
      simp
    have hae0 : gaussianKernel =ᵐ[volume] 0 := by
      filter_upwards [memLp_gaussianKernel.coeFn_toLp, Lp.ext_iff.mp hf₀_0,
        Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx1 hx2 hx3
      change f₀ x = gaussianKernel x at hx1
      rw [← hx1, hx2, hx3]
    exact gaussianKernel_not_ae_zero hae0
  refine ⟨a, 1, 1, G, G6, F, hF, u₀, ha_pos, zero_lt_one, one_ne_zero, hu₀_ne,
    assumption11_gaussianKernel, hasWeakIterDeriv1D_six_gaussianKernel,
    integrable_iteratedDeriv_six_gaussianKernel, ?_, ?_⟩
  · have hl : hF.l = c := rfl
    rw [contractionConst_def, hl]
    dsimp only [c, a]
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have h1 : q * (1 / (8 * q)) = 1 / 8 := by field_simp [hq_ne]
    have hexp2 : Real.exp (2 * (Real.log 2 / 2) * 1) = 2 := by
      rw [show 2 * (Real.log 2 / 2) * 1 = Real.log 2 by ring, Real.exp_log (by norm_num)]
    have h_sq : (Real.log 2 / 2 + |(1 : ℝ)| + 1) ^ 2 < (5 / 2) ^ 2 := by
      rw [abs_one]
      dsimp only [a] at ha_pos ha_lt
      nlinarith [ha_pos, ha_lt]
    have h_rad : (1 : ℝ) ^ 2 * Real.exp (2 * (Real.log 2 / 2) * 1) *
        (1 + 2 * (Real.log 2 / 2 + |(1 : ℝ)| + 1) ^ 2) + 2 < 64 := by
      rw [hexp2]
      linarith [h_sq]
    have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 * Real.exp (2 * (Real.log 2 / 2) * 1) *
        (1 + 2 * (Real.log 2 / 2 + |(1 : ℝ)| + 1) ^ 2) + 2) < 8 :=
      (Real.sqrt_lt' (by norm_num)).mpr (h_rad.trans_eq (by norm_num))
    rw [h1]
    linarith
  · have hF0_eq : nemytskiiSliceLp hF (MemLp.zero (p := 2) (μ := volume)) =
        (memLp_gaussianKernel.const_mul c).toLp (fun x : ℝ ↦ c * gaussianKernel x) := by
      apply Lp.ext
      have hc1 := (memLp_nemytskiiSlice hF (MemLp.zero (p := 2) (μ := volume))).coeFn_toLp
      have hc2 := (memLp_gaussianKernel.const_mul c).coeFn_toLp
      filter_upwards [hc1, hc2] with x hx1 hx2
      rw [nemytskiiSliceLp_def, hx1, hx2, nemytskiiSlice_def]; dsimp only [F]; simp
    have hfour_F0 : (⇑(fourier1DRealLp
        (nemytskiiSliceLp hF (MemLp.zero (p := 2) (μ := volume)))) : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ ((c * gaussianKernel p : ℝ) : ℂ) := by
      rw [hF0_eq]
      exact coeFn_fourier1DRealLp_const_mul_gaussianKernel c
    let s : Set ℝ :=
      { p : ℝ |
        fourier1DRealLp
          (nemytskiiSliceLp hF (MemLp.zero (p := 2) (μ := volume))) p ≠ 0 ∧
        fourier1DReal G p ≠ 0 }
    have hcomp_null : MeasureTheory.volume (sᶜ) = 0 := by
      change ∀ᵐ p ∂volume, _ at hfour_F0
      rw [ae_iff] at hfour_F0
      refine measure_mono_null (fun p hp ↦ ?_) hfour_F0
      simp only [s, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hp ⊢
      rcases hp with h0 | hG0
      · rw [h0]
        exact Ne.symm (Complex.ofReal_ne_zero.mpr
          (mul_pos hc_pos (gaussianKernel_pos p)).ne')
      · dsimp only [G] at hG0
        rw [fourier1DReal_gaussianKernel] at hG0
        exact False.elim (Complex.ofReal_ne_zero.mpr (gaussianKernel_pos p).ne' hG0)
    have hfull : MeasureTheory.volume s = ⊤ := by
      have huniv : MeasureTheory.volume (Set.univ : Set ℝ) ≤
          MeasureTheory.volume s + MeasureTheory.volume sᶜ := by
        simpa [Set.union_compl_self] using measure_union_le (μ := (volume : Measure ℝ)) s sᶜ
      rw [hcomp_null, add_zero, Real.volume_univ, top_le_iff] at huniv
      exact huniv
    change (0 : ℝ≥0∞) < MeasureTheory.volume s
    rw [hfull]
    simp

/-! ### 3. Compiling Counterexample to Global $L^2(\mathbb{R} \times \mathbb{R}^+)$ Integrability
  in Corollary 1.4 -/

private lemma integral_norm_sq_lp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : Lp E 2 (volume : Measure ℝ)) :
    (∫ p : ℝ, ‖g p‖ ^ 2) = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq g, L2.inner_def]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  exact (real_inner_self_eq_norm_sq (g p)).symm

/-- **Compiling Corollary 1.4 erratum counterexample (`README.md#formalization-notes`)**:
for $a = 0$, $b = 0$, $T = 1$, $G(x) = e^{-x^2/2}$, $u_0 = 0 \in H^6(\mathbb{R})$, and
time-independent forcing $F(u, x) = \frac{1}{4q} e^{-x^2/2}$, all hypotheses of Theorem 1.3 and
Corollary 1.4 hold and the unique global solution $(u, u_6, u_t)$ lies in
$W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ (`IsGlobalSolution`), yet
$u \notin L^2(\mathbb{R} \times \mathbb{R}^+)$, so no global solution $(u', u_6', u_t')$ satisfies
`IsGlobalW162 u' u6' ut'`. -/
theorem erratum_corollary_1_4_not_global_L2 :
    ∃ (a b T : ℝ) (G G6 : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (hF : Assumption12 F) (u₀ : SpaceH6)
      (u u6 ut : ℝ × ℝ → ℝ),
      0 ≤ a ∧ 0 < T ∧
      ∃ (hG : Assumption11 G), HasWeakIterDeriv1D 6 G G6 ∧ Integrable G6 volume ∧
        contractionConst a b (kernelQ G G6) hF.l T < 1 ∧
        IsGlobalSolution (a := a) b G hG.integrable hF u₀ u u6 ut ∧
        ¬ IsGlobalW162 u u6 ut ∧
        (∀ u' u6' ut' : ℝ × ℝ → ℝ,
          IsGlobalSolution (a := a) b G hG.integrable hF u₀ u' u6' ut' →
          ¬ IsGlobalW162 u' u6' ut') := by
  let G := gaussianKernel
  let G6 := iteratedDeriv 6 gaussianKernel
  let q := kernelQ G G6
  have hq_pos : 0 < q := kernelQ_pos G6 gaussianKernel_not_ae_zero integrable_gaussianKernel
  let c : ℝ := 1 / (4 * q)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let F : ℝ → ℝ → ℝ := fun _ x ↦ c * gaussianKernel x
  let hF : Assumption12 F := {
    meas_right := fun _ ↦ (continuous_const.mul contDiff_gaussianKernel.continuous).measurable
    k := c
    k_pos := hc_pos
    h := fun x ↦ c * gaussianKernel x
    h_nonneg := fun x ↦ mul_nonneg hc_pos.le (gaussianKernel_pos x).le
    h_memLp := memLp_gaussianKernel.const_mul c
    growth := fun u x ↦ by
      dsimp only [F]
      rw [abs_of_pos (mul_pos hc_pos (gaussianKernel_pos x))]
      nlinarith [abs_nonneg u]
    l := c
    l_pos := hc_pos
    lipschitz := fun u₁ u₂ x ↦ by
      dsimp only [F]
      rw [sub_self, abs_zero]
      exact mul_nonneg hc_pos.le (abs_nonneg _)
  }
  have h_contr : contractionConst 0 0 q hF.l 1 < 1 := by
    have hl : hF.l = c := rfl
    rw [contractionConst_def, hl]
    dsimp only [c]
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have h1 : q * (1 / (4 * q)) = 1 / 4 := by field_simp [hq_ne]
    rw [h1]
    norm_num
    have hsqrt : Real.sqrt 5 < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  let u := globalSolVal le_rfl zero_lt_one 0 assumption11_gaussianKernel
    hasWeakIterDeriv1D_six_gaussianKernel integrable_iteratedDeriv_six_gaussianKernel hF 0 h_contr
  let u6 := globalSolDx6 le_rfl zero_lt_one 0 assumption11_gaussianKernel
    hasWeakIterDeriv1D_six_gaussianKernel integrable_iteratedDeriv_six_gaussianKernel hF 0 h_contr
  let ut := globalSolDt le_rfl zero_lt_one 0 assumption11_gaussianKernel
    hasWeakIterDeriv1D_six_gaussianKernel integrable_iteratedDeriv_six_gaussianKernel hF 0 h_contr
  have hsol : IsGlobalSolution (a := 0) 0 G assumption11_gaussianKernel.integrable hF 0 u u6 ut :=
    isGlobalSolution_globalSol le_rfl zero_lt_one 0 assumption11_gaussianKernel
      hasWeakIterDeriv1D_six_gaussianKernel integrable_iteratedDeriv_six_gaussianKernel hF 0 h_contr
  suffices hu_not_mem : ¬ MemLp u 2 μHalfSpace by
    refine ⟨0, 0, 1, G, G6, F, hF, 0, u, u6, ut, le_rfl, zero_lt_one,
      assumption11_gaussianKernel, hasWeakIterDeriv1D_six_gaussianKernel,
      integrable_iteratedDeriv_six_gaussianKernel, h_contr, hsol,
      fun hglobal ↦ hu_not_mem hglobal.1, fun u' u6' ut' hsol' hglobal' ↦ ?_⟩
    have hae := (globalSolution_ae_eq le_rfl zero_lt_one 0 assumption11_gaussianKernel
      hasWeakIterDeriv1D_six_gaussianKernel integrable_iteratedDeriv_six_gaussianKernel
      hF 0 h_contr hsol' hsol).1
    exact hu_not_mem (hglobal'.1.ae_eq hae)
  intro hu_mem
  have hfour_F : ∀ (T' : ℝ) (w : W162 T') (s : ℝ),
      (⇑(fourier1DRealLp
        (nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T' (W162.val w) s)))) : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ ((c * gaussianKernel p : ℝ) : ℂ) := by
    intro T' w s
    have hF_eq : nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T' (W162.val w) s)) =
        (memLp_gaussianKernel.const_mul c).toLp (fun x : ℝ ↦ c * gaussianKernel x) := by
      apply Lp.ext
      have hc1 := (memLp_nemytskiiSlice hF (Lp.memLp (stripSliceLp T' (W162.val w) s))).coeFn_toLp
      have hc2 := (memLp_gaussianKernel.const_mul c).coeFn_toLp
      filter_upwards [hc1, hc2] with x hx1 hx2
      rw [nemytskiiSliceLp_def, hx1, hx2, nemytskiiSlice_def]
    rw [hF_eq]
    exact coeFn_fourier1DRealLp_const_mul_gaussianKernel c
  let α : ℝ := Real.sqrt (2 * Real.pi) * c * Real.exp (-1) * (1 - Real.exp (-((1 / 2 : ℝ) ^ 6)))
  have hα_pos : 0 < α := by
    dsimp only [α]
    have h1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
    have h2 : 0 < Real.exp (-1) := Real.exp_pos _
    have h3 : 0 < 1 - Real.exp (-((1 / 2 : ℝ) ^ 6)) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      norm_num
    positivity
  let c₀_sq : ℝ := (α / 2) ^ 2
  have hc₀_pos : 0 < c₀_sq := by dsimp only [c₀_sq]; positivity
  have hslab_lower : ∀ (n : ℕ), 1 ≤ n →
      c₀_sq ≤ ∫ q_pt : ℝ × ℝ in Set.univ ×ˢ Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), (u q_pt) ^ 2 := by
    intro n hn1
    let T_n : ℝ := ((n + 1 : ℕ) : ℝ)
    have hT_n : 0 < T_n := by dsimp only [T_n]; positivity
    obtain ⟨hu_n, hu6_n, hut_n, hw_n, hstrip_n⟩ := hsol.2 T_n hT_n
    let w_n : W162 T_n := W162.mk' (hu_n.toLp u) (hu6_n.toLp u6) (hut_n.toLp ut) hw_n
    have hfix_n : duhamelOp le_rfl hT_n.le 0 G G6 assumption11_gaussianKernel.integrable
        hasWeakIterDeriv1D_six_gaussianKernel integrable_iteratedDeriv_six_gaussianKernel hF 0 w_n =
        w_n :=
      (duhamelOp_fixedPoint_iff_isSolutionOnStrip (a := 0) le_rfl hT_n.le 0 G G6
        assumption11_gaussianKernel.integrable hasWeakIterDeriv1D_six_gaussianKernel
        integrable_iteratedDeriv_six_gaussianKernel hF 0 w_n).mpr hstrip_n
    have hval_n : W162.val w_n =
        duhamelU le_rfl 0 G assumption11_gaussianKernel.integrable hF 0 w_n :=
      congrArg W162.val hfix_n.symm
    have hslice_n : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T_n)),
        stripSliceLp T_n (W162.val w_n) t =
          duhamelUSlice 0 0 le_rfl G assumption11_gaussianKernel.integrable hF T_n 0 w_n t := by
      rw [hval_n, duhamelU_def]
      exact stripSliceLp_liftSliceLp_ae _
        (memLp_duhamelUSlice le_rfl 0 G assumption11_gaussianKernel.integrable hF 0 w_n)
    have hsub_n : Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Ioc 0 T_n := by
      intro t ht
      refine ⟨lt_of_le_of_lt (Nat.cast_nonneg n) ht.1, ht.2⟩
    let ψ_mem : MemLp ((Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm
        (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable]
      have heq_sq : (fun p : ℝ ↦
          ‖(Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) p‖ ^ 2) =
          (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
        ext p
        rw [Set.indicator_apply, Set.indicator_apply]
        split_ifs <;> simp
      rw [heq_sq]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)
        (hC := by simp)).integrable_indicator measurableSet_Icc
    let ψ_Lp : Lp ℂ 2 (volume : Measure ℝ) :=
      ψ_mem.toLp ((Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)))
    let L_ψ_lin : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] ℂ :=
      { toFun := fun g ↦ ∫ p : ℝ, g p * ψ_Lp p
        map_add' := fun g₁ g₂ ↦ by
          have h1 := (Lp.memLp g₁).integrable_mul (Lp.memLp ψ_Lp)
          have h2 := (Lp.memLp g₂).integrable_mul (Lp.memLp ψ_Lp)
          have heq : (fun p : ℝ ↦ (g₁ + g₂) p * ψ_Lp p) =ᵐ[volume]
              fun p : ℝ ↦ g₁ p * ψ_Lp p + g₂ p * ψ_Lp p := by
            filter_upwards [Lp.coeFn_add g₁ g₂] with p hp
            rw [hp, Pi.add_apply]; ring
          exact (integral_congr_ae heq).trans (integral_add h1 h2)
        map_smul' := fun r g ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul r g] with p hp
          rw [hp, Pi.smul_apply, smul_eq_mul]; ring }
    have hL_bound : ∀ g : Lp ℂ 2 (volume : Measure ℝ), ‖L_ψ_lin g‖ ≤ 1 * ‖g‖ := by
      intro g
      rw [one_mul]
      calc ‖L_ψ_lin g‖ = ‖∫ p : ℝ, g p * ψ_Lp p‖ := rfl
        _ ≤ ∫ p : ℝ, ‖g p‖ * ‖ψ_Lp p‖ := by
            refine (norm_integral_le_integral_norm _).trans_eq ?_
            refine integral_congr_ae (.of_forall fun p ↦ norm_mul _ _)
        _ ≤ (∫ p : ℝ, ‖g p‖ ^ 2) ^ ((1 : ℝ) / 2) *
              (∫ p : ℝ, ‖ψ_Lp p‖ ^ 2) ^ ((1 : ℝ) / 2) :=
            MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
              (by simpa using Lp.memLp g) (by simpa using Lp.memLp ψ_Lp)
        _ = ‖g‖ * ‖ψ_Lp‖ := by
            simp_rw [Real.rpow_two]
            rw [integral_norm_sq_lp g, integral_norm_sq_lp ψ_Lp,
              ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
              Real.sqrt_sq (norm_nonneg g), Real.sqrt_sq (norm_nonneg ψ_Lp)]
        _ ≤ ‖g‖ * 1 := by
            gcongr
            rw [← Real.sqrt_one, Real.le_sqrt (norm_nonneg _) zero_le_one,
              ← integral_norm_sq_lp ψ_Lp]
            have heq_p : (fun p : ℝ ↦ ‖ψ_Lp p‖ ^ 2) =ᵐ[volume]
                (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
              filter_upwards [ψ_mem.coeFn_toLp] with p hp
              rw [hp, Set.indicator_apply, Set.indicator_apply]
              split_ifs <;> simp
            rw [integral_congr_ae heq_p, integral_indicator measurableSet_Icc,
              setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
            norm_num
        _ = ‖g‖ := mul_one _
    let L_ψ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ :=
      L_ψ_lin.mkContinuous 1 hL_bound
    have hL_norm : ‖L_ψ‖ ≤ 1 :=
      L_ψ_lin.mkContinuous_norm_le zero_le_one hL_bound
    let f₀_Lp : Lp ℝ 2 (volume : Measure ℝ) :=
      (memLp_gaussianKernel.const_mul c).toLp (fun x : ℝ ↦ c * gaussianKernel x)
    let f₀_hat : Lp ℂ 2 (volume : Measure ℝ) :=
      kernelMultOp G assumption11_gaussianKernel.integrable (fourier1DRealLp f₀_Lp)
    have hf₀_hat_ae : (⇑f₀_hat : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ (((Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2 : ℝ) : ℂ)) := by
      have hfour_f0 : (⇑(fourier1DRealLp f₀_Lp) : ℝ → ℂ) =ᵐ[volume]
          fun p : ℝ ↦ ((c * gaussianKernel p : ℝ) : ℂ) := by
        dsimp only [f₀_Lp]
        exact coeFn_fourier1DRealLp_const_mul_gaussianKernel c
      filter_upwards [coeFn_kernelMultOp G assumption11_gaussianKernel.integrable
        (fourier1DRealLp f₀_Lp), hfour_f0] with p hp1 hp2
      rw [hp1, hp2]
      dsimp only [G]
      rw [fourier1DReal_gaussianKernel]
      push_cast; ring
    have hslice_slab : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))),
        α / 2 ≤ ‖stripSliceLp T_n (W162.val w_n) t‖ := by
      have hs_sub := ae_mono (Measure.restrict_mono hsub_n le_rfl) hslice_n
      change ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))), _ at hs_sub
      rw [ae_restrict_iff' measurableSet_Ioc] at hs_sub ⊢
      filter_upwards [hs_sub] with t ht ht_mem
      have ht_ge1 : (1 : ℝ) ≤ t := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith [ht_mem.1]
      have ht0 : 0 ≤ t := by positivity
      have htT : t ≤ T_n := ht_mem.2
      rw [ht ht_mem]
      rw [← norm_fourier1DRealLp,
        fourier1DRealLp_duhamelUSlice le_rfl ht0 htT 0 G assumption11_gaussianKernel.integrable hF
          0 w_n]
      have h_le_norm : ‖L_ψ (duhamelUHat 0 0 le_rfl G assumption11_gaussianKernel.integrable
          hF T_n 0 w_n t)‖ ≤
          ‖duhamelUHat 0 0 le_rfl G assumption11_gaussianKernel.integrable hF T_n 0 w_n t‖ :=
        calc ‖L_ψ _‖
            ≤ ‖L_ψ‖ * ‖duhamelUHat 0 0 le_rfl G assumption11_gaussianKernel.integrable
                hF T_n 0 w_n t‖ := L_ψ.le_opNorm _
          _ ≤ 1 * ‖duhamelUHat 0 0 le_rfl G assumption11_gaussianKernel.integrable
                hF T_n 0 w_n t‖ := mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
          _ = _ := one_mul _
      refine le_trans ?_ h_le_norm
      have hint_du := intervalIntegrable_duhamelIntegrandU le_rfl ht0 htT 0 G
        assumption11_gaussianKernel.integrable hF w_n
      have hu0_zero : semigroupOp 0 0 t le_rfl (u0Hat 0) = 0 := by
        have hv0 : h6Value (0 : SpaceH6) = 0 := by simp
        have hf0 : fourier1DRealLp (0 : Lp ℝ 2 (volume : Measure ℝ)) = 0 := by
          rw [fourier1DRealLp_def]
          have hcomp0 : Complex.ofRealCLM.compLp (0 : Lp ℝ 2 (volume : Measure ℝ)) = 0 := by
            apply Lp.ext
            filter_upwards [Complex.ofRealCLM.coeFn_compLp (0 : Lp ℝ 2 (volume : Measure ℝ)),
              Lp.coeFn_zero ℝ 2 (volume : Measure ℝ), Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
              with x hx1 hx2 hx3
            rw [hx1, hx2, hx3]; simp
          rw [hcomp0, map_zero]
        rw [u0Hat_def, hv0, hf0, map_zero]
      have hL_val : L_ψ
        (duhamelUHat 0 0 le_rfl G assumption11_gaussianKernel.integrable hF T_n 0 w_n t) =
          ∫ s in (0 : ℝ)..t,
            ∫ p in Set.Icc (1 / 2 : ℝ) 1,
              Complex.exp ((t - s : ℝ) • symbol 0 0 p) *
                (((Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2 : ℝ) : ℂ)) := by
        rw [duhamelUHat_def, hu0_zero, zero_add, ← L_ψ.intervalIntegral_comp_comm hint_du]
        refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
        have hts : 0 ≤ t - s := sub_nonneg.mpr ((Set.uIoc_of_le ht0 ▸ hs).2)
        have h_du_s : duhamelIntegrandU 0 0 le_rfl G assumption11_gaussianKernel.integrable
            hF T_n w_n t s = semigroupOp 0 0 (t - s) le_rfl f₀_hat := by
          dsimp only [f₀_hat, f₀_Lp]
          rw [duhamelIntegrandU_def]
          congr 3
        rw [h_du_s]
        change ∫ p : ℝ, (semigroupOp 0 0 (t - s) le_rfl f₀_hat) p * ψ_Lp p = _
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_semigroupOp 0 0 (t - s) le_rfl f₀_hat,
          hf₀_hat_ae, ψ_mem.coeFn_toLp] with p hp1 hp2 hpψ
        rw [hp1, hp2, hpψ, max_eq_right hts]
        by_cases hmem : p ∈ Set.Icc (1 / 2 : ℝ) 1
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_one, Complex.real_smul]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
      rw [hL_val]
      let μ_st : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
      let μ_p : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (1 / 2 : ℝ) 1)
      have hfin_st : IsFiniteMeasure μ_st := ⟨by simp [μ_st]⟩
      have hfin_p : IsFiniteMeasure μ_p := ⟨by simp [μ_p]⟩
      let K_sp : ℝ × ℝ → ℂ := fun q ↦
        Complex.exp ((t - q.1 : ℝ) • symbol 0 0 q.2) *
          (((Real.sqrt (2 * Real.pi) * c * gaussianKernel q.2 ^ 2 : ℝ) : ℂ))
      have hK_cont : Continuous K_sp := by
        dsimp only [K_sp, gaussianKernel]
        simp_rw [symbol_def]
        fun_prop
      have hK_int : Integrable K_sp (μ_st.prod μ_p) := by
        have hcomp : IntegrableOn K_sp (Set.Icc 0 t ×ˢ Set.Icc (1 / 2 : ℝ) 1)
            ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
          ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hK_cont.continuousOn
        have hmono : μ_st.prod μ_p ≤
            ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
              (Set.Icc 0 t ×ˢ Set.Icc (1 / 2 : ℝ) 1) := by
          dsimp only [μ_st, μ_p]
          rw [Measure.prod_restrict]
          exact Measure.restrict_mono (Set.prod_mono Set.Ioc_subset_Icc_self le_rfl) le_rfl
        exact Integrable.mono_measure hcomp hmono
      have h_fub :
          (∫ s in (0 : ℝ)..t,
            ∫ p in Set.Icc (1 / 2 : ℝ) 1, K_sp (s, p)) =
          ∫ p in Set.Icc (1 / 2 : ℝ) 1,
            (∫ s in (0 : ℝ)..t,
              Complex.exp ((t - s : ℝ) • symbol 0 0 p)) *
              (((Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2 : ℝ) : ℂ)) := by
        rw [intervalIntegral.integral_of_le ht0]
        change (∫ s : ℝ, ∫ p : ℝ, K_sp (s, p) ∂μ_p ∂μ_st) = _
        rw [integral_integral_swap hK_int]
        refine setIntegral_congr_fun measurableSet_Icc fun p _ ↦ ?_
        rw [intervalIntegral.integral_of_le ht0, ← integral_mul_const]
      rw [h_fub]
      have hint_p : Integrable
          (fun p : ℝ ↦ (∫ s in (0 : ℝ)..t, Complex.exp ((t - s : ℝ) • symbol 0 0 p)) *
            (((Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2 : ℝ) : ℂ))) μ_p :=
        hK_int.integral_prod_right.congr (.of_forall fun p ↦ by
          dsimp only [K_sp]
          rw [intervalIntegral.integral_of_le ht0, ← integral_mul_const])
      have h_re_le :
          (∫ p in Set.Icc (1 / 2 : ℝ) 1,
            ((∫ s in (0 : ℝ)..t,
              Complex.exp ((t - s : ℝ) • symbol 0 0 p)) *
              (((Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2 : ℝ) : ℂ))).re) ≤
          ‖∫ p in Set.Icc (1 / 2 : ℝ) 1,
            (∫ s in (0 : ℝ)..t,
              Complex.exp ((t - s : ℝ) • symbol 0 0 p)) *
              (((Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2 : ℝ) : ℂ))‖ := by
        change (∫ p : ℝ, _ ∂μ_p) ≤ ‖∫ p : ℝ, _ ∂μ_p‖
        have hre : (∫ p : ℝ, ((∫ s in (0 : ℝ)..t,
              Complex.exp ((t - s : ℝ) • symbol 0 0 p)) *
              (((Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2 : ℝ) : ℂ))).re ∂μ_p) =
            (∫ p : ℝ, (∫ s in (0 : ℝ)..t,
              Complex.exp ((t - s : ℝ) • symbol 0 0 p)) *
              (((Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2 : ℝ) : ℂ)) ∂μ_p).re := by
          simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_p
        rw [hre]
        exact Complex.re_le_norm _
      refine le_trans ?_ h_re_le
      have h_const_int : α / 2 = ∫ _ in Set.Icc (1 / 2 : ℝ) 1, α := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
        norm_num; ring
      rw [h_const_int]
      have hint_p_re : IntegrableOn
          (fun p : ℝ ↦ ((∫ s in (0 : ℝ)..t, Complex.exp ((t - s : ℝ) • symbol 0 0 p)) *
            (((Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2 : ℝ) : ℂ))).re)
          (Set.Icc (1 / 2 : ℝ) 1) volume := by
        dsimp only [μ_p] at hint_p
        change Integrable _ (volume.restrict (Set.Icc (1 / 2 : ℝ) 1))
        simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hint_p
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hint_p_re measurableSet_Icc fun p hp ↦ ?_
      have hp_pos : 0 < p := by linarith [hp.1]
      have hp6_pos : 0 < p ^ 6 := pow_pos hp_pos 6
      have hp6_le : p ^ 6 ≤ 1 := pow_le_one₀ hp_pos.le hp.2
      have hp6_ge : (1 / 2 : ℝ) ^ 6 ≤ p ^ 6 := pow_le_pow_left₀ (by norm_num) hp.1 6
      have h_int_s : (∫ s in (0 : ℝ)..t, Complex.exp ((t - s : ℝ) • symbol 0 0 p)) =
          (((1 - Real.exp (-p ^ 6 * t)) / p ^ 6 : ℝ) : ℂ) := by
        have hderiv : ∀ s ∈ Set.uIcc 0 t,
            HasDerivAt (fun r : ℝ ↦
              ((Real.exp (-p ^ 6 * (t - r)) / p ^ 6 : ℝ) : ℂ))
              (Complex.exp ((t - s : ℝ) • symbol 0 0 p)) s := by
          intro s _
          have hd_real : HasDerivAt (fun r : ℝ ↦ Real.exp (-p ^ 6 * (t - r)) / p ^ 6)
              (Real.exp (-p ^ 6 * (t - s))) s := by
            have h1 : HasDerivAt (fun r : ℝ ↦ -p ^ 6 * (t - r)) (p ^ 6) s := by
              simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-p ^ 6)
            have h2 := h1.exp.div_const (p ^ 6)
            convert h2 using 1
            field_simp [hp6_pos.ne']
          have hd_c := hd_real.ofReal_comp
          convert hd_c using 1
          rw [symbol_def, Complex.real_smul, Complex.ofReal_exp]
          congr 1; push_cast; ring
        have hcont_s : Continuous (fun s : ℝ ↦ Complex.exp ((t - s : ℝ) • symbol 0 0 p)) := by
          rw [symbol_def]; fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_s.intervalIntegrable 0 t)]
        simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
        push_cast; ring
      rw [h_int_s]
      have hre_eq : ((((1 - Real.exp (-p ^ 6 * t)) / p ^ 6 : ℝ) : ℂ) *
          (((Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2 : ℝ) : ℂ))).re =
          ((1 - Real.exp (-p ^ 6 * t)) / p ^ 6) *
            (Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre_eq]
      have h_frac_ge : 1 - Real.exp (-((1 / 2 : ℝ) ^ 6)) ≤ (1 - Real.exp (-p ^ 6 * t)) / p ^ 6 := by
        have hexp_le : Real.exp (-p ^ 6 * t) ≤ Real.exp (-((1 / 2 : ℝ) ^ 6)) := by
          rw [Real.exp_le_exp]
          nlinarith [hp6_ge, ht_ge1]
        have hnum_ge : 1 - Real.exp (-((1 / 2 : ℝ) ^ 6)) ≤ 1 - Real.exp (-p ^ 6 * t) := by linarith
        have hnum_nn : 0 ≤ 1 - Real.exp (-((1 / 2 : ℝ) ^ 6)) := by
          rw [sub_nonneg, Real.exp_le_one_iff]; norm_num
        calc 1 - Real.exp (-((1 / 2 : ℝ) ^ 6))
            = (1 - Real.exp (-((1 / 2 : ℝ) ^ 6))) / 1 := (div_one _).symm
          _ ≤ (1 - Real.exp (-p ^ 6 * t)) / p ^ 6 :=
              div_le_div₀ (by linarith) hnum_ge hp6_pos hp6_le
      have h_gauss_ge : Real.exp (-1) ≤ gaussianKernel p ^ 2 := by
        dsimp only [gaussianKernel]
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        nlinarith [hp.1, hp.2]
      dsimp only [α]
      have h_pi_c_nn : 0 ≤ Real.sqrt (2 * Real.pi) * c := by positivity
      have h_frac_nn : 0 ≤ 1 - Real.exp (-((1 / 2 : ℝ) ^ 6)) := by
        rw [sub_nonneg, Real.exp_le_one_iff]; norm_num
      calc Real.sqrt (2 * Real.pi) * c * Real.exp (-1) * (1 - Real.exp (-((1 / 2 : ℝ) ^ 6)))
          = (1 - Real.exp (-((1 / 2 : ℝ) ^ 6))) * (Real.sqrt (2 * Real.pi) * c * Real.exp (-1)) :=
            by
            ring
        _ ≤ ((1 - Real.exp (-p ^ 6 * t)) / p ^ 6) *
              (Real.sqrt (2 * Real.pi) * c * gaussianKernel p ^ 2) := by
            gcongr
            exact h_frac_nn.trans h_frac_ge
    have hu_sq_slab : IntegrableOn (fun q_pt : ℝ × ℝ ↦ (u q_pt) ^ 2)
        (Set.univ ×ˢ Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have hsub_half : (Set.univ : Set ℝ) ×ˢ Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆
          (Set.univ : Set ℝ) ×ˢ Set.Ioi 0 := by
        intro ⟨x, t⟩ ⟨_, ht1, _⟩
        exact ⟨trivial, lt_of_le_of_lt (Nat.cast_nonneg n) ht1⟩
      have hmono_m : ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.univ ×ˢ Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) ≤ μHalfSpace := by
        rw [μHalfSpace_eq_restrict]
        exact Measure.restrict_mono hsub_half le_rfl
      exact (hu_mem.mono_measure hmono_m).integrable_sq
    have hu_sq_prod_r : Integrable (fun q_pt : ℝ × ℝ ↦ (u q_pt) ^ 2)
        ((volume : Measure ℝ).prod
          ((volume : Measure ℝ).restrict (Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)))) := by
      have h1 : Integrable (fun q_pt : ℝ × ℝ ↦ (u q_pt) ^ 2)
          (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            (Set.univ ×ˢ Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))) := hu_sq_slab
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod_symm _ hu_sq_prod_r]
    have h_const_t : c₀_sq = ∫ _ in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), c₀_sq := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc]
      have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hlen, max_eq_left zero_le_one, one_mul]
    rw [h_const_t]
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hu_sq_prod_r.integral_prod_right ?_
    have hu_wn_ae : u =ᵐ[μStrip T_n] W162.val w_n := by
      simpa [w_n] using hu_n.coeFn_toLp.symm
    let μ_n : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))
    have hfin_n : IsFiniteMeasure μ_n := ⟨by
      rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hmono_n : μ_n ≤ (volume : Measure ℝ).restrict (Set.Ioc 0 T_n) :=
      Measure.restrict_mono hsub_n le_rfl
    have hswap_u := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ_n) (ν :=
        (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp
        (ae_mono (Measure.prod_mono le_rfl hmono_n) hu_wn_ae))
    filter_upwards [hslice_slab, hswap_u,
      ae_mono hmono_n (ae_coeFn_stripSliceLp T_n (W162.val w_n))] with t hnorm hu_t hc_t
    have h_norm_sq : c₀_sq ≤ ‖stripSliceLp T_n (W162.val w_n) t‖ ^ 2 := by
      dsimp only [c₀_sq]
      exact pow_le_pow_left₀ (by positivity) hnorm 2
    rw [← integral_norm_sq_lp] at h_norm_sq
    refine h_norm_sq.trans_eq ?_
    refine integral_congr_ae ?_
    filter_upwards [hu_t, hc_t] with x hx1 hx2
    dsimp only [Function.comp_apply, Prod.swap_prod_mk] at hx1
    rw [hx2, stripSlice_def, ← hx1, Real.norm_eq_abs, sq_abs]
  have hu_sq_half : Integrable (fun q_pt : ℝ × ℝ ↦ (u q_pt) ^ 2) μHalfSpace :=
    hu_mem.integrable_sq
  have h_unbounded : ∀ N : ℕ, (N : ℝ) * c₀_sq ≤ ∫ q_pt : ℝ × ℝ, (u q_pt) ^ 2 ∂μHalfSpace := by
    intro N
    let S : ℕ → Set (ℝ × ℝ) := fun k ↦ Set.univ ×ˢ Set.Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)
    have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun _ ↦
      MeasurableSet.univ.prod measurableSet_Ioc
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro i j hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro ⟨x, t⟩ ⟨_, hti1, hti2⟩ ⟨_, htj1, htj2⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hlt 1
        linarith
      · exact hij rfl
      · have : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hgt 1
        linarith
    have hS_sub : (⋃ k ∈ Finset.range N, S k) ⊆ Set.univ ×ˢ Set.Ioi 0 := by
      rintro ⟨x, t⟩ ht
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at ht
      obtain ⟨k, _, _, ht1, _⟩ := ht
      exact ⟨trivial, lt_of_le_of_lt (Nat.cast_nonneg _) ht1⟩
    have hμ_half : μHalfSpace = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        (Set.univ ×ˢ Set.Ioi 0) := μHalfSpace_eq_restrict
    have hu_sq_prod : IntegrableOn (fun q_pt : ℝ × ℝ ↦ (u q_pt) ^ 2) (Set.univ ×ˢ Set.Ioi 0)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rwa [IntegrableOn, ← hμ_half]
    have hsum_eq : (∑ k ∈ Finset.range N, ∫ q_pt : ℝ × ℝ in S k, (u q_pt) ^ 2) =
        ∫ q_pt : ℝ × ℝ in ⋃ k ∈ Finset.range N, S k, (u q_pt) ^ 2 :=
      (integral_biUnion_finset (Finset.range N) (fun k _ ↦ hS_meas k)
        (fun i _ j _ hij ↦ hS_disj hij)
        (fun k hk ↦ hu_sq_prod.mono_set (fun p hp ↦ hS_sub (Set.mem_biUnion hk hp)))).symm
    have h_sum_ge : (N : ℝ) * c₀_sq ≤ ∑ k ∈ Finset.range N, ∫ q_pt : ℝ × ℝ in S k, (u q_pt) ^ 2 :=
      by
      have h1 : (N : ℝ) * c₀_sq = ∑ _ ∈ Finset.range N, c₀_sq := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa [S, Nat.add_assoc] using hslab_lower (k + 1) (Nat.le_add_left 1 k)
    rw [hμ_half]
    exact h_sum_ge.trans (hsum_eq.le.trans (setIntegral_mono_set hu_sq_prod
      (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hS_sub)))
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ q_pt : ℝ × ℝ, (u q_pt) ^ 2 ∂μHalfSpace) / c₀_sq)
  have hlt : ∫ q_pt : ℝ × ℝ, (u q_pt) ^ 2 ∂μHalfSpace < (N : ℝ) * c₀_sq :=
    (div_lt_iff₀ hc₀_pos).mp hN
  linarith [h_unbounded N]

end Papers.arxiv_2504_10628

end
