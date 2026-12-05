module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi,
   "The sequence of partial sums of a unimodular power series is not ultraflat",
   arXiv:2504.19336 (v1), https://arxiv.org/abs/2504.19336.
   Original paper copyright (c) 2025 Tamás Erdélyi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.BernsteinFactors.EntireLimit
public import Mathlib.RingTheory.PowerSeries.Trunc

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Ultraflat Kahane Polynomials, Reciprocal Partial Sums, and Cesàro Bounds

This module formalizes Section 1 and the algebraic and Cesàro-sum steps of Section 2 of
Tamás Erdélyi, *"The sequence of partial sums of a unimodular power series is not ultraflat"*
(`arXiv:2504.19336v1`).

Starting from the classes `Polynomial.kahanePolynomials` ($\mathcal{K}_n$) of complex unimodular
polynomials and `Polynomial.realUnimodularPolynomials` ($\mathcal{L}_n$) of real unimodular
polynomials, we establish inside `namespace Papers.«arxiv-2504.19336»`:
1. Attainment of the minimum and maximum of $t \mapsto |P(e^{it})|$ on $[0, 2\pi]$, Parseval's
   identity $\int_0^{2\pi} |P_n(e^{it})|^2\,\mathrm{d}t = 2\pi(n + 1)$ for $P_n \in \mathcal{K}_n$,
   the sandwich $\min_{t \in [0, 2\pi]} |P_n(e^{it})| \le \sqrt{n + 1} \le
   \max_{t \in [0, 2\pi]} |P_n(e^{it})|$, and the impossibility of $|P_n(e^{it})| = \sqrt{n + 1}$
   for all $t \in \mathbb{R}$ when $n \ge 1$ (contrasted with $n = 0$).
2. $\varepsilon$-flatness `IsEpsFlatKahane`, $(\varepsilon_n)$-ultraflatness
   `IsEpsUltraflatKahaneSeq`, ultraflatness `IsUltraflatKahaneSeq` for Kahane sequences, the exact
   equivalence with `Polynomial.IsUltraflat`, and the conditional non-existence of ultraflat
   sequences in $\mathcal{L}_n$ under `Polynomial.ErdosNewmanUltraflatConjecture`.
3. Partial sums $P_n(z) = \sum_{j=0}^n a_j z^j$ (`unimodularPartialSum`), the associated
   reciprocal sequence $Q_0 = 1$, $Q_{n+1}(z) = 1 + z^{n+1} P_n(1/z)$
   (`associatedReciprocalSeq`), preservation of ultraflatness from $(P_n)$ to $(Q_n)$,
   the derivative identity $\sum_{k=0}^n P_k(z) = \sum_{k=0}^n (n + 1 - k) a_k z^k =
   z^n Q_{n+1}'(1/z)$, and the Cesàro upper bound
   $\bigl|\sum_{k=0}^n P_k(e^{it})\bigr| \le \frac{2}{3}(1 + \varepsilon_n^{**})(n + 2)^{3/2}$
   with $\varepsilon_n^{**} \to 0$ (`cesaroFlatError`).

## Main declarations

- `Papers.«arxiv-2504.19336».sSup_norm_eval_exp_Icc_eq_circleSupNorm`,
  `Papers.«arxiv-2504.19336».sInf_norm_eval_exp_Icc_eq_sInf_sphere`,
  `Papers.«arxiv-2504.19336».isLeast_norm_eval_exp_Icc`,
  `Papers.«arxiv-2504.19336».isGreatest_norm_eval_exp_Icc`,
  `Papers.«arxiv-2504.19336».integral_norm_eval_exp_sq_of_mem_kahanePolynomials`,
  `Papers.«arxiv-2504.19336».sInf_le_sqrt_and_sqrt_le_sSup_of_mem_kahanePolynomials`,
  `Papers.«arxiv-2504.19336».not_forall_norm_eval_exp_eq_sqrt_of_mem_kahanePolynomials`,
  `Papers.«arxiv-2504.19336».forall_norm_eval_exp_eq_sqrt_zero_of_mem_kahanePolynomials`.
- `Papers.«arxiv-2504.19336».IsEpsFlatKahane`, `Papers.«arxiv-2504.19336».isEpsFlatKahane_def`,
  `Papers.«arxiv-2504.19336».isEpsFlatKahane_iff`,
  `Papers.«arxiv-2504.19336».IsEpsFlatKahane.nonneg`,
  `Papers.«arxiv-2504.19336».IsEpsFlatKahane.mono`,
  `Papers.«arxiv-2504.19336».IsEpsFlatKahane.circleFlatDeviation_le`,
  `Papers.«arxiv-2504.19336».isEpsFlatKahane_iff_circleFlatDeviation_le`,
  `Papers.«arxiv-2504.19336».IsEpsUltraflatKahaneSeq`,
  `Papers.«arxiv-2504.19336».isEpsUltraflatKahaneSeq_def`,
  `Papers.«arxiv-2504.19336».isEpsUltraflatKahaneSeq_iff`,
  `Papers.«arxiv-2504.19336».IsUltraflatKahaneSeq`,
  `Papers.«arxiv-2504.19336».isUltraflatKahaneSeq_def`,
  `Papers.«arxiv-2504.19336».isUltraflatKahaneSeq_iff`,
  `Papers.«arxiv-2504.19336».isUltraflatKahaneSeq_iff_isUltraflat`,
  `Papers.«arxiv-2504.19336».not_isUltraflatKahaneSeq_of_erdosNewmanUltraflatConjecture`.
- `Papers.«arxiv-2504.19336».unimodularPartialSum`,
  `Papers.«arxiv-2504.19336».unimodularPartialSum_def`,
  `Papers.«arxiv-2504.19336».coeff_unimodularPartialSum`,
  `Papers.«arxiv-2504.19336».eval_unimodularPartialSum`,
  `Papers.«arxiv-2504.19336».unimodularPartialSum_zero`,
  `Papers.«arxiv-2504.19336».unimodularPartialSum_succ`,
  `Papers.«arxiv-2504.19336».unimodularPartialSum_eq_powerSeries_trunc`,
  `Papers.«arxiv-2504.19336».mem_kahanePolynomials_unimodularPartialSum`.
- `Papers.«arxiv-2504.19336».associatedReciprocalSeq`,
  `Papers.«arxiv-2504.19336».associatedReciprocalSeq_zero`,
  `Papers.«arxiv-2504.19336».associatedReciprocalSeq_succ`,
  `Papers.«arxiv-2504.19336».coeff_associatedReciprocalSeq_succ`,
  `Papers.«arxiv-2504.19336».eval_associatedReciprocalSeq_succ_of_ne_zero`,
  `Papers.«arxiv-2504.19336».mem_kahanePolynomials_associatedReciprocalSeq`,
  `Papers.«arxiv-2504.19336».IsEpsUltraflatKahaneSeq.isUltraflatKahaneSeq_associatedReciprocalSeq`,
  `Papers.«arxiv-2504.19336».IsUltraflatKahaneSeq.associatedReciprocalSeq`,
  `Papers.«arxiv-2504.19336».sum_eval_unimodularPartialSum_eq_weighted` and derivative identity
  `sum_eval_unimodularPartialSum_eq_mul_derivative_associatedReciprocalSeq`,
  `Papers.«arxiv-2504.19336».norm_sum_eval_unimodularPartialSum_exp_eq`.
- `Papers.«arxiv-2504.19336».cesaroFlatError`, `Papers.«arxiv-2504.19336».cesaroFlatError_def`,
  `Papers.«arxiv-2504.19336».cesaroFlatError_pos`,
  `Papers.«arxiv-2504.19336».tendsto_cesaroFlatError_zero`,
  `Papers.«arxiv-2504.19336».sum_sqrt_add_one_le_integral_rpow`,
  `Papers.«arxiv-2504.19336».norm_sum_eval_unimodularPartialSum_exp_le`.

## Source correspondence

- `main.tex` (`arXiv:2504.19336v1`):
  - Section 1, Parseval identity and `[0, 2π]` extrema (lines 64–67):
    `sSup_norm_eval_exp_Icc_eq_circleSupNorm`, `sInf_norm_eval_exp_Icc_eq_sInf_sphere`,
    `isLeast_norm_eval_exp_Icc`, `isGreatest_norm_eval_exp_Icc`,
    `integral_norm_eval_exp_sq_of_mem_kahanePolynomials`,
    `sInf_le_sqrt_and_sqrt_le_sSup_of_mem_kahanePolynomials`.
  - Section 1, Problem 1.1 and equation (1.1) (lines 70–75):
    `not_forall_norm_eval_exp_eq_sqrt_of_mem_kahanePolynomials`,
    `forall_norm_eval_exp_eq_sqrt_zero_of_mem_kahanePolynomials`.
  - Section 1, Definition 1.2 (lines 83–86): `IsEpsFlatKahane`, `IsEpsFlatKahane.mono`,
    `IsEpsFlatKahane.circleFlatDeviation_le`, `isEpsFlatKahane_iff_circleFlatDeviation_le`.
  - Section 1, Definition 1.3 and Erdős conjecture remark on $\mathcal{L}_n$ (lines 88–107):
    `IsEpsUltraflatKahaneSeq`, `IsUltraflatKahaneSeq`, `isUltraflatKahaneSeq_iff_isUltraflat`,
    `not_isUltraflatKahaneSeq_of_erdosNewmanUltraflatConjecture`.
  - Section 2, Proof of Theorem 2.1, reciprocal construction and equation (2.1) (lines 143–153):
    `unimodularPartialSum`, `unimodularPartialSum_eq_powerSeries_trunc`,
    `mem_kahanePolynomials_unimodularPartialSum`, `associatedReciprocalSeq`,
    `eval_associatedReciprocalSeq_succ_of_ne_zero`, `mem_kahanePolynomials_associatedReciprocalSeq`,
    `IsEpsUltraflatKahaneSeq.isUltraflatKahaneSeq_associatedReciprocalSeq`,
    `IsUltraflatKahaneSeq.associatedReciprocalSeq`, `sum_eval_unimodularPartialSum_eq_weighted`,
    `sum_eval_unimodularPartialSum_eq_mul_derivative_associatedReciprocalSeq`,
    `norm_sum_eval_unimodularPartialSum_exp_eq`.
  - Section 2, Proof of Theorem 2.1, Cesàro estimate and equation (2.2) (lines 154–160):
    `cesaroFlatError`, `cesaroFlatError_pos`, `tendsto_cesaroFlatError_zero`,
    `sum_sqrt_add_one_le_integral_rpow`, `norm_sum_eval_unimodularPartialSum_exp_le`.

-/

@[expose] public section

noncomputable section

open scoped Polynomial Real Topology

namespace Papers.arxiv_2504_19336

open Polynomial

/-! ### Section 1: Parseval Identity, `[0, 2π]` Extrema, and Constant-Modulus Impossibility -/

section ParsevalAndExtrema

private lemma image_exp_mul_I_Icc :
    (fun t : ℝ ↦ Complex.exp (t * Complex.I)) '' Set.Icc 0 (2 * Real.pi) =
      Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp only [Set.mem_image, Set.mem_Icc, mem_sphere_zero_iff_norm]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨t, _, rfl⟩
    exact Complex.norm_exp_ofReal_mul_I t
  · have hexp : Complex.exp (z.arg * Complex.I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul] at h
    rcases le_or_gt 0 z.arg with harg | harg
    · exact ⟨z.arg, ⟨harg, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩, hexp⟩
    · refine ⟨z.arg + 2 * Real.pi, ⟨?_, by linarith⟩, ?_⟩
      · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one]

private lemma image_norm_eval_exp_Icc_eq_image_sphere (p : ℂ[X]) :
    (fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi) =
      (fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 1 := by
  rw [show (fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖) =
      (fun z : ℂ ↦ ‖p.eval z‖) ∘ (fun t : ℝ ↦ Complex.exp (t * Complex.I)) from rfl,
    Set.image_comp, image_exp_mul_I_Icc]

/-- The supremum of $t \mapsto |p(e^{it})|$ over $t \in [0, 2\pi]$ equals `p.circleSupNorm`. -/
theorem sSup_norm_eval_exp_Icc_eq_circleSupNorm (p : ℂ[X]) :
    sSup ((fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi)) =
      p.circleSupNorm := by
  rw [image_norm_eval_exp_Icc_eq_image_sphere, circleSupNorm_def]

/-- The infimum of $t \mapsto |p(e^{it})|$ over $t \in [0, 2\pi]$ equals the infimum of $|p(z)|$
over the unit circle $|z| = 1$. -/
theorem sInf_norm_eval_exp_Icc_eq_sInf_sphere (p : ℂ[X]) :
    sInf ((fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi)) =
      sInf ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 1) := by
  rw [image_norm_eval_exp_Icc_eq_image_sphere]

/-- On the compact interval $[0, 2\pi]$, $t \mapsto |p(e^{it})|$ attains its infimum as a least
element. -/
theorem isLeast_norm_eval_exp_Icc (p : ℂ[X]) :
    IsLeast ((fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi))
      (sInf ((fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi))) := by
  have hcont : Continuous fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖ := by fun_prop
  have hcomp : IsCompact
      ((fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image hcont
  have hne : ((fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖) ''
      Set.Icc 0 (2 * Real.pi)).Nonempty :=
    (Set.nonempty_Icc.mpr Real.two_pi_pos.le).image _
  exact ⟨hcomp.sInf_mem hne, fun _ hy ↦ csInf_le hcomp.bddBelow hy⟩

/-- On the compact interval $[0, 2\pi]$, $t \mapsto |p(e^{it})|$ attains its supremum as a greatest
element. -/
theorem isGreatest_norm_eval_exp_Icc (p : ℂ[X]) :
    IsGreatest ((fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi))
      (sSup ((fun t : ℝ ↦ ‖p.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi))) := by
  rw [sSup_norm_eval_exp_Icc_eq_circleSupNorm, image_norm_eval_exp_Icc_eq_image_sphere]
  exact p.isGreatest_circleSupNorm

/-- Parseval formula $\int_0^{2\pi} |P(e^{it})|^2\,\mathrm{d}t = 2\pi(n + 1)$ for every Kahane
polynomial $P \in \mathcal{K}_n$. -/
theorem integral_norm_eval_exp_sq_of_mem_kahanePolynomials {n : ℕ} {P : ℂ[X]}
    (hP : P ∈ kahanePolynomials n) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖P.eval (Complex.exp (t * Complex.I))‖ ^ 2 =
      2 * Real.pi * ((n : ℝ) + 1) := by
  have hcongr :
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖P.eval (Complex.exp (t * Complex.I))‖ ^ 2) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ‖P.eval (Complex.exp (Complex.I * t))‖ ^ 2 :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm]
  rw [hcongr]
  exact (mem_kahanePolynomials_iff.mp hP).integral_norm_eval_exp_sq

/-- For every Kahane polynomial $P \in \mathcal{K}_n$, the minimum and maximum of
$t \mapsto |P(e^{it})|$ on $[0, 2\pi]$ bracket $\sqrt{n + 1}$:
$\min_{t \in [0, 2\pi]} |P(e^{it})| \le \sqrt{n + 1} \le \max_{t \in [0, 2\pi]} |P(e^{it})|$. -/
theorem sInf_le_sqrt_and_sqrt_le_sSup_of_mem_kahanePolynomials {n : ℕ} {P : ℂ[X]}
    (hP : P ∈ kahanePolynomials n) :
    sInf ((fun t : ℝ ↦ ‖P.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi)) ≤
        √((n : ℝ) + 1) ∧
      √((n : ℝ) + 1) ≤
        sSup ((fun t : ℝ ↦ ‖P.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi)) := by
  rw [sInf_norm_eval_exp_Icc_eq_sInf_sphere, sSup_norm_eval_exp_Icc_eq_circleSupNorm]
  have hK := mem_kahanePolynomials_iff.mp hP
  exact ⟨hK.sInf_norm_eval_sphere_le_sqrt, hK.sqrt_le_circleSupNorm⟩

/-- No Kahane polynomial $P \in \mathcal{K}_n$ of degree $n \ge 1$ can satisfy
$|P(e^{it})| = \sqrt{n + 1}$ for all $t \in \mathbb{R}$. -/
theorem not_forall_norm_eval_exp_eq_sqrt_of_mem_kahanePolynomials {n : ℕ} (hn : 1 ≤ n)
    {P : ℂ[X]} (hP : P ∈ kahanePolynomials n) :
    ¬ ∀ t : ℝ, ‖P.eval (Complex.exp (t * Complex.I))‖ = √((n : ℝ) + 1) := by
  intro hall
  refine (mem_kahanePolynomials_iff.mp hP).not_forall_norm_eval_sphere_eq_sqrt hn fun z hz ↦ ?_
  obtain ⟨t, _, rfl⟩ := image_exp_mul_I_Icc.symm ▸ hz
  exact hall t

/-- At degree $n = 0$, every Kahane polynomial $P \in \mathcal{K}_0$ satisfies
$|P(e^{it})| = \sqrt{0 + 1}$ identically for all $t \in \mathbb{R}$. -/
theorem forall_norm_eval_exp_eq_sqrt_zero_of_mem_kahanePolynomials {P : ℂ[X]}
    (hP : P ∈ kahanePolynomials 0) (t : ℝ) :
    ‖P.eval (Complex.exp (t * Complex.I))‖ = √((0 : ℝ) + 1) := by
  have hK := mem_kahanePolynomials_iff.mp hP
  have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hK.natDegree_eq
  rw [hC, eval_C, hK.1 0 le_rfl]
  norm_num

end ParsevalAndExtrema

/-! ### Section 1: $\varepsilon$-Flat and Ultraflat Kahane Sequences -/

section UltraflatKahane

/-- A Kahane polynomial $P \in \mathcal{K}_n$ is **$\varepsilon$-flat** if
$(1 - \varepsilon)\sqrt{n + 1} \le |P(e^{it})| \le (1 + \varepsilon)\sqrt{n + 1}$ for all
$t \in \mathbb{R}$. -/
def IsEpsFlatKahane (n : ℕ) (ε : ℝ) (P : ℂ[X]) : Prop :=
  P ∈ kahanePolynomials n ∧
    ∀ t : ℝ,
      (1 - ε) * √((n : ℝ) + 1) ≤ ‖P.eval (Complex.exp (t * Complex.I))‖ ∧
        ‖P.eval (Complex.exp (t * Complex.I))‖ ≤ (1 + ε) * √((n : ℝ) + 1)

/-- Unfolding equation for `IsEpsFlatKahane`. -/
theorem isEpsFlatKahane_def (n : ℕ) (ε : ℝ) (P : ℂ[X]) :
    IsEpsFlatKahane n ε P ↔
      P ∈ kahanePolynomials n ∧
        ∀ t : ℝ,
          (1 - ε) * √((n : ℝ) + 1) ≤ ‖P.eval (Complex.exp (t * Complex.I))‖ ∧
            ‖P.eval (Complex.exp (t * Complex.I))‖ ≤ (1 + ε) * √((n : ℝ) + 1) := Iff.rfl

@[simp, grind =]
theorem isEpsFlatKahane_iff {n : ℕ} {ε : ℝ} {P : ℂ[X]} :
    IsEpsFlatKahane n ε P ↔
      P ∈ kahanePolynomials n ∧
        ∀ t : ℝ,
          (1 - ε) * √((n : ℝ) + 1) ≤ ‖P.eval (Complex.exp (t * Complex.I))‖ ∧
            ‖P.eval (Complex.exp (t * Complex.I))‖ ≤ (1 + ε) * √((n : ℝ) + 1) := Iff.rfl

/-- Every flatness parameter $\varepsilon$ witnessing `IsEpsFlatKahane n ε P` is nonnegative. -/
theorem IsEpsFlatKahane.nonneg {n : ℕ} {ε : ℝ} {P : ℂ[X]} (h : IsEpsFlatKahane n ε P) :
    0 ≤ ε := by
  have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h0 := (h.2 0).1.trans (h.2 0).2
  have hle : 1 - ε ≤ 1 + ε := le_of_mul_le_mul_right h0 hs_pos
  linarith

/-- Monotonicity of `IsEpsFlatKahane` in the flatness tolerance $\varepsilon$. -/
theorem IsEpsFlatKahane.mono {n : ℕ} {ε₁ ε₂ : ℝ} {P : ℂ[X]} (hε : ε₁ ≤ ε₂)
    (h : IsEpsFlatKahane n ε₁ P) : IsEpsFlatKahane n ε₂ P := by
  refine ⟨h.1, fun t ↦ ?_⟩
  have hs : 0 ≤ √((n : ℝ) + 1) := Real.sqrt_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hs).trans (h.2 t).1,
    (h.2 t).2.trans (mul_le_mul_of_nonneg_right (by linarith) hs)⟩

/-- If $P \in \mathcal{K}_n$ is $\varepsilon$-flat with $\varepsilon \ge 0$, then its unit-circle
flatness deviation `P.circleFlatDeviation` is at most $\varepsilon$. -/
theorem IsEpsFlatKahane.circleFlatDeviation_le {n : ℕ} {ε : ℝ} {P : ℂ[X]} (hε : 0 ≤ ε)
    (h : IsEpsFlatKahane n ε P) : P.circleFlatDeviation ≤ ε := by
  rw [circleFlatDeviation_def]
  refine Real.sSup_le ?_ hε
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨t, _, rfl⟩ := image_exp_mul_I_Icc.symm ▸ hz
  have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [(mem_kahanePolynomials_iff.mp h.1).l2Norm_eq_sqrt, abs_le]
  obtain ⟨hlow, hupp⟩ := h.2 t
  exact ⟨by rw [le_sub_iff_add_le, le_div_iff₀ hs_pos]; linarith,
    by rw [sub_le_iff_le_add, div_le_iff₀ hs_pos]; linarith⟩

/-- Equivalence between `IsEpsFlatKahane` and membership in $\mathcal{K}_n$ with
`P.circleFlatDeviation ≤ ε`. -/
theorem isEpsFlatKahane_iff_circleFlatDeviation_le {n : ℕ} {ε : ℝ} {P : ℂ[X]} :
    IsEpsFlatKahane n ε P ↔ P ∈ kahanePolynomials n ∧ P.circleFlatDeviation ≤ ε := by
  refine ⟨fun h ↦ ⟨h.1, h.circleFlatDeviation_le h.nonneg⟩, fun ⟨hP, hdev⟩ ↦ ⟨hP, fun t ↦ ?_⟩⟩
  have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hz : Complex.exp (t * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_ofReal_mul_I t
  have habs := circleFlatDeviation_le_iff.mp hdev _ hz
  rw [(mem_kahanePolynomials_iff.mp hP).l2Norm_eq_sqrt, abs_le] at habs
  obtain ⟨hlow, hupp⟩ := habs
  exact ⟨(le_div_iff₀ hs_pos).mp (by linarith), (div_le_iff₀ hs_pos).mp (by linarith)⟩

/-- Given a sequence $\varepsilon \colon \mathbb{N} \to \mathbb{R}$, a sequence
$P \colon \mathbb{N} \to \mathbb{C}[X]$ is **$(\varepsilon_n)$-ultraflat** if $\varepsilon_n > 0$
for every $n$, $\varepsilon_n \to 0$ as $n \to \infty$, and each $P_n \in \mathcal{K}_n$ is
$\varepsilon_n$-flat. -/
def IsEpsUltraflatKahaneSeq (ε : ℕ → ℝ) (P : ℕ → ℂ[X]) : Prop :=
  (∀ n : ℕ, 0 < ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ n : ℕ, IsEpsFlatKahane n (ε n) (P n)

/-- Unfolding equation for `IsEpsUltraflatKahaneSeq`. -/
theorem isEpsUltraflatKahaneSeq_def (ε : ℕ → ℝ) (P : ℕ → ℂ[X]) :
    IsEpsUltraflatKahaneSeq ε P ↔
      (∀ n : ℕ, 0 < ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, IsEpsFlatKahane n (ε n) (P n) := Iff.rfl

@[simp, grind =]
theorem isEpsUltraflatKahaneSeq_iff {ε : ℕ → ℝ} {P : ℕ → ℂ[X]} :
    IsEpsUltraflatKahaneSeq ε P ↔
      (∀ n : ℕ, 0 < ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, IsEpsFlatKahane n (ε n) (P n) := Iff.rfl

/-- A sequence $P \colon \mathbb{N} \to \mathbb{C}[X]$ of Kahane polynomials is **ultraflat** if it
is $(\varepsilon_n)$-ultraflat for some sequence $(\varepsilon_n)$ of positive real numbers tending
to $0$. -/
def IsUltraflatKahaneSeq (P : ℕ → ℂ[X]) : Prop :=
  ∃ ε : ℕ → ℝ, IsEpsUltraflatKahaneSeq ε P

/-- Unfolding equation for `IsUltraflatKahaneSeq`. -/
theorem isUltraflatKahaneSeq_def (P : ℕ → ℂ[X]) :
    IsUltraflatKahaneSeq P ↔ ∃ ε : ℕ → ℝ, IsEpsUltraflatKahaneSeq ε P := Iff.rfl

/-- Explicit witness characterization of `IsUltraflatKahaneSeq`. -/
theorem isUltraflatKahaneSeq_iff {P : ℕ → ℂ[X]} :
    IsUltraflatKahaneSeq P ↔
      ∃ ε : ℕ → ℝ, (∀ n : ℕ, 0 < ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, IsEpsFlatKahane n (ε n) (P n) := Iff.rfl

/-- Every $(\varepsilon_n)$-ultraflat sequence of Kahane polynomials is ultraflat. -/
theorem IsEpsUltraflatKahaneSeq.isUltraflatKahaneSeq {ε : ℕ → ℝ} {P : ℕ → ℂ[X]}
    (h : IsEpsUltraflatKahaneSeq ε P) : IsUltraflatKahaneSeq P := ⟨ε, h⟩

/-- Exact equivalence between `IsUltraflatKahaneSeq` and degreewise membership in
$\mathcal{K}_n$ combined with `Polynomial.IsUltraflat`. -/
theorem isUltraflatKahaneSeq_iff_isUltraflat {P : ℕ → ℂ[X]} :
    IsUltraflatKahaneSeq P ↔ (∀ n : ℕ, P n ∈ kahanePolynomials n) ∧ IsUltraflat P := by
  constructor
  · rintro ⟨ε, hpos, htend, hflat⟩
    have hK : ∀ n : ℕ, P n ∈ kahanePolynomials n := fun n ↦ (hflat n).1
    refine ⟨hK, ?_⟩
    rw [isUltraflat_def]
    refine ⟨Filter.Eventually.of_forall fun n ↦ (mem_kahanePolynomials_iff.mp (hK n)).ne_zero, ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun n ↦ (P n).circleFlatDeviation_nonneg)
      (fun n ↦ (hflat n).circleFlatDeviation_le (hpos n).le)
  · rintro ⟨hK, hU⟩
    rw [isUltraflat_def] at hU
    refine ⟨fun n ↦ (P n).circleFlatDeviation + 1 / ((n : ℝ) + 1), ?_, ?_, ?_⟩
    · intro n
      exact add_pos_of_nonneg_of_pos (P n).circleFlatDeviation_nonneg (by positivity)
    · simpa only [add_zero] using hU.2.add tendsto_one_div_add_atTop_nhds_zero_nat
    · intro n
      refine isEpsFlatKahane_iff_circleFlatDeviation_le.mpr ⟨hK n, ?_⟩
      exact le_add_of_nonneg_right (by positivity)

/-- Every ultraflat Kahane sequence satisfies $P_n \in \mathcal{K}_n$ for all $n \in \mathbb{N}$. -/
theorem IsUltraflatKahaneSeq.mem_kahanePolynomials {P : ℕ → ℂ[X]} (hP : IsUltraflatKahaneSeq P)
    (n : ℕ) : P n ∈ kahanePolynomials n :=
  (isUltraflatKahaneSeq_iff_isUltraflat.mp hP).1 n

/-- Every ultraflat Kahane sequence satisfies `Polynomial.IsUltraflat`. -/
theorem IsUltraflatKahaneSeq.isUltraflat {P : ℕ → ℂ[X]} (hP : IsUltraflatKahaneSeq P) :
    IsUltraflat P :=
  (isUltraflatKahaneSeq_iff_isUltraflat.mp hP).2

/-- Conditional consequence of `Polynomial.ErdosNewmanUltraflatConjecture`: no sequence of real
unimodular polynomials $P_n \in \mathcal{L}_n$ ($n \in \mathbb{N}$) can be ultraflat. -/
theorem not_isUltraflatKahaneSeq_of_erdosNewmanUltraflatConjecture
    (hEN : ErdosNewmanUltraflatConjecture) {P : ℕ → ℂ[X]}
    (hL : ∀ n : ℕ, P n ∈ realUnimodularPolynomials n) : ¬ IsUltraflatKahaneSeq P := by
  intro hU
  have hUP : IsUltraflat P := hU.isUltraflat
  rw [isUltraflat_def] at hUP
  have hdev_X_mul : ∀ p : ℂ[X], (X * p).circleFlatDeviation = p.circleFlatDeviation := fun p ↦ by
    have hl2 : (X * p).l2Norm = p.l2Norm := by simpa using l2Norm_X_pow_mul 1 p
    rw [circleFlatDeviation_def, circleFlatDeviation_def, hl2]
    refine congrArg sSup (Set.image_congr fun z hz ↦ ?_)
    rw [eval_mul, eval_X, norm_mul, mem_sphere_zero_iff_norm.mp hz, one_mul]
  have hUQ : IsUltraflat (fun n ↦ X * P n) := by
    rw [isUltraflat_def]
    refine ⟨hUP.1.mono fun n hn ↦ mul_ne_zero X_ne_zero hn, ?_⟩
    simpa only [hdev_X_mul] using hUP.2
  exact not_isUltraflat_of_erdosNewmanUltraflatConjecture hEN (d := fun n ↦ n + 1)
    (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by omega)
    (Filter.Eventually.of_forall fun n ↦
      isRealUnimodularPoly_iff_isLittlewoodPoly_X_mul.mp (mem_realUnimodularPolynomials_iff.mp
        (hL n)))
    hUQ

end UltraflatKahane

/-! ### Section 2: Unimodular Partial Sums and the Associated Reciprocal Sequence -/

section PartialSumsAndReciprocal

/-- The $n$-th partial sum polynomial $P_n(X) = \sum_{j=0}^n a_j X^j \in \mathbb{C}[X]$ of a complex
coefficient sequence $a \colon \mathbb{N} \to \mathbb{C}$. -/
def unimodularPartialSum (a : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), monomial j (a j)

/-- Unfolding equation for `unimodularPartialSum`. -/
theorem unimodularPartialSum_def (a : ℕ → ℂ) (n : ℕ) :
    unimodularPartialSum a n = ∑ j ∈ Finset.range (n + 1), monomial j (a j) := rfl

@[simp, grind =]
theorem coeff_unimodularPartialSum (a : ℕ → ℂ) (n k : ℕ) :
    (unimodularPartialSum a n).coeff k = if k ≤ n then a k else 0 := by
  rw [unimodularPartialSum_def, finsetSum_coeff]
  simp_rw [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp

@[simp, grind =]
theorem eval_unimodularPartialSum (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    (unimodularPartialSum a n).eval z = ∑ j ∈ Finset.range (n + 1), a j * z ^ j := by
  rw [unimodularPartialSum_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ eval_monomial

@[simp, grind =]
theorem unimodularPartialSum_zero (a : ℕ → ℂ) :
    unimodularPartialSum a 0 = C (a 0) := by
  simp [unimodularPartialSum_def]

/-- Successor recurrence $P_{n+1}(X) = P_n(X) + a_{n+1} X^{n+1}$ for
`unimodularPartialSum`. -/
theorem unimodularPartialSum_succ (a : ℕ → ℂ) (n : ℕ) :
    unimodularPartialSum a (n + 1) = unimodularPartialSum a n + monomial (n + 1) (a (n + 1)) := by
  rw [unimodularPartialSum_def, Finset.sum_range_succ, ← unimodularPartialSum_def]

/-- Identification of `unimodularPartialSum` with the formal power series truncation
`PowerSeries.trunc (n + 1) φ`. -/
theorem unimodularPartialSum_eq_powerSeries_trunc (φ : PowerSeries ℂ) (n : ℕ) :
    unimodularPartialSum (fun j ↦ PowerSeries.coeff j φ) n = PowerSeries.trunc (n + 1) φ := by
  rw [unimodularPartialSum_def, PowerSeries.trunc_apply, Nat.Ico_zero_eq_range]

/-- If $|a_j| = 1$ for every $j \in \mathbb{N}$, then $P_n = \sum_{j=0}^n a_j X^j$ belongs to
$\mathcal{K}_n$ for every $n \in \mathbb{N}$. -/
theorem mem_kahanePolynomials_unimodularPartialSum {a : ℕ → ℂ} (ha : ∀ j : ℕ, ‖a j‖ = 1)
    (n : ℕ) : unimodularPartialSum a n ∈ kahanePolynomials n := by
  rw [mem_kahanePolynomials_iff, isKahanePoly_def]
  exact ⟨fun k hk ↦ by rw [coeff_unimodularPartialSum, ite_eq_left hk]; exact ha k,
    fun k hk ↦ by rw [coeff_unimodularPartialSum, ite_eq_right (not_le_of_gt hk)]⟩

/-- The associated reciprocal sequence $Q_n \in \mathbb{C}[X]$ attached to $a \colon \mathbb{N} \to
\mathbb{C}$, defined by $Q_0 = 1$ and $Q_{n+1}(X) = 1 + \sum_{j=1}^{n+1} a_{n+1-j} X^j$. -/
def associatedReciprocalSeq (a : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => 1 + ∑ j ∈ Finset.Icc 1 (n + 1), monomial j (a (n + 1 - j))

@[simp, grind =]
theorem associatedReciprocalSeq_zero (a : ℕ → ℂ) :
    associatedReciprocalSeq a 0 = 1 := rfl

/-- Successor formula $Q_{n+1}(X) = 1 + \sum_{j=1}^{n+1} a_{n+1-j} X^j$ for
`associatedReciprocalSeq`. -/
theorem associatedReciprocalSeq_succ (a : ℕ → ℂ) (n : ℕ) :
    associatedReciprocalSeq a (n + 1) =
      1 + ∑ j ∈ Finset.Icc 1 (n + 1), monomial j (a (n + 1 - j)) := rfl

@[simp, grind =]
theorem coeff_associatedReciprocalSeq_succ (a : ℕ → ℂ) (n k : ℕ) :
    (associatedReciprocalSeq a (n + 1)).coeff k =
      if k = 0 then 1 else if k ≤ n + 1 then a (n + 1 - k) else 0 := by
  rw [associatedReciprocalSeq_succ, coeff_add, coeff_one, finsetSum_coeff]
  simp_rw [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    simp [hk0, hk1]

private lemma sum_Icc_one_succ_eq_sum_range_reflect {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 (n + 1), f j = ∑ k ∈ Finset.range (n + 1), f (n + 1 - k) := by
  have hIcc : Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, show n + 2 - 1 = n + 1 by omega,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact congrArg f (by omega)

/-- Punctured-plane reciprocal evaluation formula
$Q_{n+1}(z) = 1 + z^{n+1} P_n(1/z)$ for every $z \ne 0$. -/
theorem eval_associatedReciprocalSeq_succ_of_ne_zero {a : ℕ → ℂ} {n : ℕ} {z : ℂ} (hz : z ≠ 0) :
    (associatedReciprocalSeq a (n + 1)).eval z =
      1 + z ^ (n + 1) * (unimodularPartialSum a n).eval z⁻¹ := by
  rw [associatedReciprocalSeq_succ, eval_add, eval_one, eval_finsetSum]
  simp_rw [eval_monomial]
  rw [sum_Icc_one_succ_eq_sum_range_reflect, eval_unimodularPartialSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hsub : n + 1 - (n + 1 - k) = k := by omega
  have hpow : z ^ (n + 1 - k) = z ^ (n + 1) * (z⁻¹) ^ k := by
    rw [inv_pow]
    exact (mul_inv_cancel_right₀ (pow_ne_zero k hz) (z ^ (n + 1 - k))).symm.trans
      (by rw [← pow_add, show n + 1 - k + k = n + 1 by omega])
  rw [hsub, hpow]
  ring

/-- If $|a_j| = 1$ for every $j \in \mathbb{N}$, then $Q_n \in \mathcal{K}_n$ for every
$n \in \mathbb{N}$. -/
theorem mem_kahanePolynomials_associatedReciprocalSeq {a : ℕ → ℂ} (ha : ∀ j : ℕ, ‖a j‖ = 1)
    (n : ℕ) : associatedReciprocalSeq a n ∈ kahanePolynomials n := by
  rw [mem_kahanePolynomials_iff, isKahanePoly_def]
  rcases n with _ | n
  · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · obtain rfl : k = 0 := Nat.le_zero.mp hk
      simp
    · simp [coeff_one, hk.ne']
  · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [coeff_associatedReciprocalSeq_succ]
      split_ifs with hk0
      · exact norm_one
      · exact ha (n + 1 - k)
    · rw [coeff_associatedReciprocalSeq_succ]
      have hk0 : k ≠ 0 := by omega
      simp [hk0, not_le_of_gt hk]

private lemma sqrt_add_two_sub_sqrt_add_one_le_one (n : ℕ) :
    √((n : ℝ) + 2) - √((n : ℝ) + 1) ≤ 1 := by
  have hs₁ : 0 ≤ √((n : ℝ) + 1) := Real.sqrt_nonneg _
  have hsq : √((n : ℝ) + 2) ^ 2 ≤ (√((n : ℝ) + 1) + 1) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity)]
    linarith
  have hle : √((n : ℝ) + 2) ≤ √((n : ℝ) + 1) + 1 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
  linarith

/-- If the partial sums $(P_n)$ of a unimodular sequence $(a_j)$ form an $(\varepsilon_n)$-ultraflat
Kahane sequence, then the associated reciprocal sequence $(Q_n)$ is an ultraflat Kahane sequence. -/
theorem IsEpsUltraflatKahaneSeq.isUltraflatKahaneSeq_associatedReciprocalSeq {a : ℕ → ℂ}
    {ε : ℕ → ℝ} (ha : ∀ j : ℕ, ‖a j‖ = 1)
    (hP : IsEpsUltraflatKahaneSeq ε (unimodularPartialSum a)) :
    IsUltraflatKahaneSeq (associatedReciprocalSeq a) := by
  let εStar : ℕ → ℝ
    | 0 => 1
    | n + 1 => ε n + 2 / √((n : ℝ) + 2)
  refine ⟨εStar, ?_, ?_, ?_⟩
  · intro m
    rcases m with _ | n
    · exact zero_lt_one
    · exact add_pos (hP.1 n) (by positivity)
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ √((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ 2 / √((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    simpa only [εStar, add_zero] using hP.2.1.add hdiv
  · intro m
    refine ⟨mem_kahanePolynomials_associatedReciprocalSeq ha m, fun t ↦ ?_⟩
    rcases m with _ | n
    · simp only [εStar, associatedReciprocalSeq_zero, eval_one, norm_one]
      norm_num
    · set z : ℂ := Complex.exp (t * Complex.I)
      have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz1.symm ▸ one_ne_zero)
      have hz_inv : z⁻¹ = Complex.exp ((-t : ℝ) * Complex.I) := by
        rw [← Complex.exp_neg, Complex.ofReal_neg, neg_mul]
      set s₁ : ℝ := √((n : ℝ) + 1)
      set s₂ : ℝ := √((n : ℝ) + 2)
      have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
      have hs_le : s₁ ≤ s₂ := Real.sqrt_le_sqrt (by linarith)
      have hs_diff : s₂ - s₁ ≤ 1 := sqrt_add_two_sub_sqrt_add_one_le_one n
      have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
      rw [eval_associatedReciprocalSeq_succ_of_ne_zero hz0, hz_inv, hcast]
      change (1 - (ε n + 2 / s₂)) * s₂ ≤
          ‖1 + z ^ (n + 1) * (unimodularPartialSum a n).eval (Complex.exp ((-t : ℝ) * Complex.I))‖ ∧
        ‖1 + z ^ (n + 1) * (unimodularPartialSum a n).eval (Complex.exp ((-t : ℝ) * Complex.I))‖ ≤
          (1 + (ε n + 2 / s₂)) * s₂
      set w : ℂ :=
        z ^ (n + 1) * (unimodularPartialSum a n).eval (Complex.exp ((-t : ℝ) * Complex.I))
      have hw_norm : ‖w‖ =
          ‖(unimodularPartialSum a n).eval (Complex.exp ((-t : ℝ) * Complex.I))‖ := by
        simp [w, hz1]
      obtain ⟨hlow, hupp⟩ := (hP.2.2 n).2 (-t)
      rw [← hw_norm] at hlow hupp
      have hε_nonneg : 0 ≤ ε n := (hP.1 n).le
      have hεs : ε n * s₁ ≤ ε n * s₂ := mul_le_mul_of_nonneg_left hs_le hε_nonneg
      have hdiv_mul : (2 / s₂) * s₂ = 2 := div_mul_cancel₀ 2 hs₂_pos.ne'
      have htri_low : ‖w‖ - 1 ≤ ‖1 + w‖ := by
        have h := norm_sub_le (1 + w) 1
        rw [add_sub_cancel_left, norm_one] at h
        linarith
      have htri_upp : ‖1 + w‖ ≤ 1 + ‖w‖ := by
        simpa only [norm_one] using norm_add_le (1 : ℂ) w
      refine ⟨?_, ?_⟩
      · have hexp_low : (1 - (ε n + 2 / s₂)) * s₂ = s₂ - ε n * s₂ - 2 := by
          linear_combination -hdiv_mul
        linarith
      · have hexp_upp : (1 + (ε n + 2 / s₂)) * s₂ = s₂ + ε n * s₂ + 2 := by
          linear_combination hdiv_mul
        linarith

/-- Preservation of `IsUltraflatKahaneSeq` from `(unimodularPartialSum a)` to
`(associatedReciprocalSeq a)` for any unimodular sequence $a \colon \mathbb{N} \to \mathbb{C}$. -/
theorem IsUltraflatKahaneSeq.associatedReciprocalSeq {a : ℕ → ℂ} (ha : ∀ j : ℕ, ‖a j‖ = 1)
    (hP : IsUltraflatKahaneSeq (unimodularPartialSum a)) :
    IsUltraflatKahaneSeq (associatedReciprocalSeq a) := by
  obtain ⟨ε, hε⟩ := hP
  exact hε.isUltraflatKahaneSeq_associatedReciprocalSeq ha

/-- Summation by parts for unimodular partial sums:
$\sum_{k=0}^n P_k(z) = \sum_{k=0}^n (n + 1 - k) a_k z^k$ for all $z \in \mathbb{C}$. -/
theorem sum_eval_unimodularPartialSum_eq_weighted (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (unimodularPartialSum a k).eval z =
      ∑ k ∈ Finset.range (n + 1), ((n + 1 - k : ℕ) : ℂ) * a k * z ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, eval_unimodularPartialSum a (n + 1) z,
      Finset.sum_range_succ (fun j ↦ a j * z ^ j) (n + 1), ← add_assoc,
      ← Finset.sum_add_distrib, Finset.sum_range_succ _ (n + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hsub : n + 1 + 1 - k = (n + 1 - k) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one]
      ring
    · simp

/-- Derivative representation of summed partial sums: for every $z \ne 0$,
$\sum_{k=0}^n P_k(z) = z^n Q_{n+1}'(1/z)$. -/
theorem sum_eval_unimodularPartialSum_eq_mul_derivative_associatedReciprocalSeq
    (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (unimodularPartialSum a k).eval z =
      z ^ n * (associatedReciprocalSeq a (n + 1)).derivative.eval z⁻¹ := by
  rw [sum_eval_unimodularPartialSum_eq_weighted, associatedReciprocalSeq_succ, derivative_add,
    derivative_one, zero_add, map_sum derivative, eval_finsetSum]
  simp_rw [derivative_monomial, eval_monomial]
  rw [sum_Icc_one_succ_eq_sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h1 : n + 1 - (n + 1 - k) = k := by omega
  have h2 : n + 1 - k - 1 = n - k := by omega
  have hpow : z ^ n * (z⁻¹) ^ (n - k) = z ^ k := by
    have hn : z ^ n = z ^ k * z ^ (n - k) := by rw [← pow_add, show k + (n - k) = n by omega]
    rw [inv_pow, hn, mul_inv_cancel_right₀ (pow_ne_zero (n - k) hz)]
  rw [h1, h2]
  calc
    ((n + 1 - k : ℕ) : ℂ) * a k * z ^ k
      = ((n + 1 - k : ℕ) : ℂ) * a k * (z ^ n * (z⁻¹) ^ (n - k)) := by rw [hpow]
    _ = z ^ n * (a k * ((n + 1 - k : ℕ) : ℂ) * (z⁻¹) ^ (n - k)) := by ring

/-- On the unit circle $z = e^{it}$, the modulus of $\sum_{k=0}^n P_k(e^{it})$ equals
$|Q_{n+1}'(e^{-it})|$. -/
theorem norm_sum_eval_unimodularPartialSum_exp_eq (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖∑ k ∈ Finset.range (n + 1), (unimodularPartialSum a k).eval (Complex.exp (t * Complex.I))‖ =
      ‖(associatedReciprocalSeq a (n + 1)).derivative.eval
        (Complex.exp ((-t : ℝ) * Complex.I))‖ := by
  have hz1 : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hz0 : Complex.exp (t * Complex.I) ≠ 0 := norm_ne_zero_iff.mp (hz1.symm ▸ one_ne_zero)
  have hz_inv : (Complex.exp (t * Complex.I))⁻¹ = Complex.exp ((-t : ℝ) * Complex.I) := by
    rw [← Complex.exp_neg, Complex.ofReal_neg, neg_mul]
  rw [sum_eval_unimodularPartialSum_eq_mul_derivative_associatedReciprocalSeq a n hz0, norm_mul,
    norm_pow, hz1, one_pow, one_mul, hz_inv]

end PartialSumsAndReciprocal

/-! ### Section 2: Cesàro Error Term and Integral Sum Estimate -/

section CesaroEstimate

/-- The Cesàro flatness error sequence
$\varepsilon_n^{**} = \frac{3}{2(n + 2)} \sum_{k=0}^n \varepsilon_k$. -/
def cesaroFlatError (ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  3 / (2 * ((n : ℝ) + 2)) * ∑ k ∈ Finset.range (n + 1), ε k

/-- Unfolding equation for `cesaroFlatError`. -/
theorem cesaroFlatError_def (ε : ℕ → ℝ) (n : ℕ) :
    cesaroFlatError ε n = 3 / (2 * ((n : ℝ) + 2)) * ∑ k ∈ Finset.range (n + 1), ε k := rfl

/-- If $\varepsilon_k > 0$ for every $k \in \mathbb{N}$, then $\varepsilon_n^{**} > 0$ for every
$n \in \mathbb{N}$. -/
theorem cesaroFlatError_pos {ε : ℕ → ℝ} (hε : ∀ k : ℕ, 0 < ε k) (n : ℕ) :
    0 < cesaroFlatError ε n := by
  rw [cesaroFlatError_def]
  refine mul_pos (by positivity) (Finset.sum_pos (fun k _ ↦ hε k) ?_)
  exact Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)

/-- If $\varepsilon_n \to 0$ as $n \to \infty$, then the Cesàro flatness error $\varepsilon_n^{**}$
tends to $0$ as $n \to \infty$. -/
theorem tendsto_cesaroFlatError_zero {ε : ℕ → ℝ}
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto (cesaroFlatError ε) Filter.atTop (nhds 0) := by
  have hcesaro :
      Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ε k)
        Filter.atTop (nhds 0) :=
    hε.cesaro.comp (Filter.tendsto_add_atTop_nat 1)
  have hbound :
      Filter.Tendsto
        (fun n : ℕ ↦ (3 / 2 : ℝ) * ‖((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ε k‖)
        Filter.atTop (nhds 0) := by
    simpa only [norm_zero, mul_zero] using hcesaro.norm.const_mul (3 / 2 : ℝ)
  refine squeeze_zero_norm (fun n ↦ ?_) hbound
  rw [cesaroFlatError_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * ((n : ℝ) + 2))),
    abs_of_pos (inv_pos.mpr hn1), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  have hle : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by push_cast; linarith
  have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) + 2) ≥ 1 := by
    rw [ge_iff_le, ← div_eq_inv_mul, one_le_div hn1]
    exact hle
  linarith

/-- Integral upper bound $\sum_{k=0}^n \sqrt{k + 1} \le \int_1^{n+2} x^{1/2}\,\mathrm{d}x$ for every
$n \in \mathbb{N}$. -/
theorem sum_sqrt_add_one_le_integral_rpow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), √((k : ℝ) + 1) ≤
      ∫ x in (1 : ℝ)..((n : ℝ) + 2), x ^ ((1 : ℝ) / 2) := by
  have hint_eval : ∀ a b : ℝ,
      ∫ x in a..b, x ^ ((1 : ℝ) / 2) = (2 / 3 : ℝ) * (b ^ ((3 : ℝ) / 2) - a ^ ((3 : ℝ) / 2)) := by
    intro a b
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2))]
    norm_num
    ring
  have hstep : ∀ k : ℕ,
      √((k : ℝ) + 1) ≤
        (2 / 3 : ℝ) * (((k : ℝ) + 2) ^ ((3 : ℝ) / 2) - ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    intro k
    rw [← hint_eval ((k : ℝ) + 1) ((k : ℝ) + 2)]
    have hconst : √((k : ℝ) + 1) =
        ∫ _x in ((k : ℝ) + 1)..((k : ℝ) + 2), √((k : ℝ) + 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst]
    have hcont : Continuous fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) :=
      Real.continuous_rpow_const (by norm_num)
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun x hx ↦ ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by positivity) hx.1 (by norm_num)
  calc
    ∑ k ∈ Finset.range (n + 1), √((k : ℝ) + 1)
      ≤ ∑ k ∈ Finset.range (n + 1),
          (2 / 3 : ℝ) * (((k : ℝ) + 2) ^ ((3 : ℝ) / 2) - ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (2 / 3 : ℝ) *
          ∑ k ∈ Finset.range (n + 1),
            ((((k + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) - ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring_nf
    _ = (2 / 3 : ℝ) * (((n : ℝ) + 2) ^ ((3 : ℝ) / 2) - (1 : ℝ) ^ ((3 : ℝ) / 2)) := by
        rw [Finset.sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) (n + 1)]
        push_cast
        ring_nf
    _ = ∫ x in (1 : ℝ)..((n : ℝ) + 2), x ^ ((1 : ℝ) / 2) := by
        rw [hint_eval]

/-- Cesàro upper bound on the summed partial sums of an $(\varepsilon_n)$-ultraflat unimodular
power series:
$\bigl|\sum_{k=0}^n P_k(e^{it})\bigr| \le \frac{2}{3}(1 + \varepsilon_n^{**})(n + 2)^{3/2}$
for all $n \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem norm_sum_eval_unimodularPartialSum_exp_le {a : ℕ → ℂ} {ε : ℕ → ℝ}
    (hP : IsEpsUltraflatKahaneSeq ε (unimodularPartialSum a)) (n : ℕ) (t : ℝ) :
    ‖∑ k ∈ Finset.range (n + 1), (unimodularPartialSum a k).eval (Complex.exp (t * Complex.I))‖ ≤
      (2 / 3 : ℝ) * (1 + cesaroFlatError ε n) * ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) := by
  have hint_le :
      (∫ x in (1 : ℝ)..((n : ℝ) + 2), x ^ ((1 : ℝ) / 2)) ≤
        (2 / 3 : ℝ) * ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2))]
    have h1 : (1 : ℝ) ^ ((1 : ℝ) / 2 + 1) = 1 := Real.one_rpow _
    rw [h1]
    have hexp : ((1 : ℝ) / 2 + 1) = (3 : ℝ) / 2 := by norm_num
    rw [hexp]
    linarith
  have herr_le :
      ∑ k ∈ Finset.range (n + 1), ε k * √((k : ℝ) + 1) ≤
        (2 / 3 : ℝ) * cesaroFlatError ε n * ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) := by
    have hsum_le :
        ∑ k ∈ Finset.range (n + 1), ε k * √((k : ℝ) + 1) ≤
          (∑ k ∈ Finset.range (n + 1), ε k) * ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) + 2 := by
        have : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
        linarith
      rw [← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk_le) (hP.1 k).le
    refine hsum_le.trans_eq ?_
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hrpow : ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) = ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hn2_pos, Real.rpow_one]
    rw [cesaroFlatError_def, hrpow]
    field_simp [hn2_pos.ne']
  calc
    ‖∑ k ∈ Finset.range (n + 1), (unimodularPartialSum a k).eval (Complex.exp (t * Complex.I))‖
      ≤ ∑ k ∈ Finset.range (n + 1),
          ‖(unimodularPartialSum a k).eval (Complex.exp (t * Complex.I))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (1 + ε k) * √((k : ℝ) + 1) :=
        Finset.sum_le_sum fun k _ ↦ ((hP.2.2 k).2 t).2
    _ = (∑ k ∈ Finset.range (n + 1), √((k : ℝ) + 1)) +
          ∑ k ∈ Finset.range (n + 1), ε k * √((k : ℝ) + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (∫ x in (1 : ℝ)..((n : ℝ) + 2), x ^ ((1 : ℝ) / 2)) +
          ∑ k ∈ Finset.range (n + 1), ε k * √((k : ℝ) + 1) :=
        add_le_add (sum_sqrt_add_one_le_integral_rpow n) le_rfl
    _ ≤ (2 / 3 : ℝ) * ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) +
          (2 / 3 : ℝ) * cesaroFlatError ε n * ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) :=
        add_le_add hint_le herr_le
    _ = (2 / 3 : ℝ) * (1 + cesaroFlatError ε n) * ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) := by ring

end CesaroEstimate

end Papers.arxiv_2504_19336
