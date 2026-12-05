module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Ghergu, Nikos I. Kavallaris,
   Yasuhito Miyamoto, "The Gierer-Meinhardt system in the entire space with non-local
   proliferation rates", arXiv:2506.12426, https://arxiv.org/abs/2506.12426, DOI:
   https://doi.org/10.1016/j.jde.2025.113559. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2506_12426.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.MetricSpace.Holder

/-!
# Benchmark Kernel Admissibility and Hölder Regularity of Non-Local Convolutions

This module establishes the admissibility and integrability properties of the benchmark kernels
and proves the global Hölder regularity of the non-local convolution operator
$\mathcal{T}f = J * f$ on $L^r(\mathbb{R}^N)$ for `arXiv:2506.12426v1`, proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2506.12426».isAdmissibleKernel_rieszKernel`,
  `Papers.«arxiv-2506.12426».not_memLp_rieszKernel`: the singular Riesz potential kernel
  $J(y) = \|y\|^{\theta - N}$ ($0 < \theta < N$) satisfies `IsAdmissibleKernel` and belongs to no
  Lebesgue space $L^r(\mathbb{R}^N)$ with $1 \le r \le \infty$.
* `Papers.«arxiv-2506.12426».isAdmissibleKernel_expPowerKernel`,
  `Papers.«arxiv-2506.12426».integrable_expPowerKernel`,
  `Papers.«arxiv-2506.12426».isAdmissibleKernel_powerKernel`,
  `Papers.«arxiv-2506.12426».integrable_powerKernel`: admissibility and $L^1(\mathbb{R}^N)$
  integrability of the exponential-power kernel $(1 + \|y\|)^{-\alpha} e^{-\beta \|y\|}$
  ($\alpha \ge 0$, $\beta > 0$) and the polynomial kernel $(1 + \|y\|)^{-\alpha}$ ($\alpha > N$).
* `Papers.«arxiv-2506.12426».integrable_sub_kernel_mul_and_abs_integral_le`: unconditional
  $L^1(\mathbb{R}^N)$ integrability of $z \mapsto (J(x - z) - J(y - z)) f(z)$ and the Hölder
  difference bound $|\int (J(x - z) - J(y - z)) f(z)\, dz| \le C \|x - y\|^{\theta - N/r} \|f\|_r$
  for every $f \in L^r(\mathbb{R}^N)$ when $1 < r$ and $\theta - 1 < N / r < \theta$.
* `Papers.«arxiv-2506.12426».integrable_kernelConv_and_abs_sub_le`,
  `Papers.«arxiv-2506.12426».holderWith_kernelConv`,
  `Papers.«arxiv-2506.12426».memHolder_kernelConv`: if in addition $z \mapsto J(x_0 - z) f(z)$ is
  integrable at a single basepoint $x_0 \in \mathbb{R}^N$, then $J * f$ is integrable at every
  $x \in \mathbb{R}^N$ and globally $(\theta - N/r)$-Hölder continuous with seminorm bounded by
  $C \|f\|_{L^r(\mathbb{R}^N)}$.
* `Papers.«arxiv-2506.12426».exists_memLp_not_integrable_kernelConv`: concrete witness on
  $\mathbb{R}^1$ ($\theta = 3/4$, $r = 2$, $f = \Phi_{5/8}$) showing that $f \in L^r(\mathbb{R}^N)$
  alone does not guarantee finiteness of $(J * f)(x)$ when $J$ is the Riesz kernel.

## Source correspondence

* Section 2, lines 228–231 (`\label{J}`), lines 278–285, line 324:
  `isAdmissibleKernel_rieszKernel`, `not_memLp_rieszKernel`,
  `isAdmissibleKernel_expPowerKernel`, `integrable_expPowerKernel`,
  `isAdmissibleKernel_powerKernel`, `integrable_powerKernel`.
* Section 3.1, Lemma 3.1 (`\label{l2}`) and Appendix (`\label{e1}`–`\label{e5}`):
  `integrable_sub_kernel_mul_and_abs_integral_le`, `integrable_kernelConv_and_abs_sub_le`,
  `holderWith_kernelConv`, `memHolder_kernelConv`.

## Formalization notes

In Lemma 3.1 (`\label{l2}`) of `arXiv:2506.12426`, the convolution $(J * f)(x)$ is written for an
arbitrary $f \in L^r(\mathbb{R}^N)$ under $\theta - 1 < N / r < \theta$ without assuming
$J \in L^1(\mathbb{R}^N)$ or finiteness of $(J * f)(x_0)$ at a point. When $J(y) = \|y\|^{\theta-N}$
is the singular Riesz kernel, the kernel-difference integral
$\int_{\mathbb{R}^N} (J(x - z) - J(y - z)) f(z)\, dz$ estimated in the Appendix converges
unconditionally (`integrable_sub_kernel_mul_and_abs_integral_le`), whereas the individual integrals
$\int_{\mathbb{R}^N} J(x - z) f(z)\, dz$ can diverge at every $x \in \mathbb{R}^N$ for smooth
positive functions $f \in L^r(\mathbb{R}^N)$ (`exists_memLp_not_integrable_kernelConv`). Assuming
integrability at one point $x_0$ restores integrability everywhere and yields the stated global
Hölder bound (`integrable_kernelConv_and_abs_sub_le`), matching condition `\label{Jpm}` imposed on
solutions in Section 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12426

open Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped NNReal ENNReal Topology

/-! ### 1. Benchmark kernels: admissibility, $L^1$ integrability, and Riesz non-$L^r$ property -/

/-- The singular Riesz potential kernel $J(y) = \|y\|^{\theta - N}$ with $0 < \theta < N$ satisfies
`IsAdmissibleKernel θ (rieszKernel N θ)`. -/
theorem isAdmissibleKernel_rieszKernel {N : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθN : θ < (N : ℝ)) :
    IsAdmissibleKernel θ (rieszKernel N θ) := by
  rw [isAdmissibleKernel_iff]
  refine ⟨hθ0, hθN, ?_, ?_, max 1 ((N : ℝ) - θ), by positivity, ?_⟩
  · rw [rieszKernel_def]
    intro z hz
    have hz_ne : z ≠ 0 := hz
    exact ((contDiffAt_norm ℝ hz_ne).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hz_ne)).contDiffWithinAt
  · intro z hz
    rw [rieszKernel_apply]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _
  · intro z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    constructor
    · rw [rieszKernel_apply]
      calc
        ‖z‖ ^ (θ - (N : ℝ)) = 1 * ‖z‖ ^ (θ - (N : ℝ)) := (one_mul _).symm
        _ ≤ max 1 ((N : ℝ) - θ) * ‖z‖ ^ (θ - (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz_pos.le _)
    · rw [TauCeti.norm_gradient_eq_norm_fderiv, rieszKernel_def,
        TauCeti.fderiv_norm_rpow_of_ne (θ - (N : ℝ)) hz, norm_smul, innerSL_apply_norm,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz_pos _),
        abs_of_neg (by linarith)]
      have hexp : θ - (N : ℝ) - 2 + 1 = θ - (N : ℝ) - 1 := by ring
      have hneg : -(θ - (N : ℝ)) = (N : ℝ) - θ := by ring
      rw [hneg, mul_assoc, ← Real.rpow_add_one hz_pos.ne', hexp]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz_pos.le _)

/-- For $0 < \theta < N$ and every exponent $1 \le r \le \infty$, the singular Riesz potential
kernel $J(y) = \|y\|^{\theta - N}$ does not belong to $L^r(\mathbb{R}^N)$. -/
theorem not_memLp_rieszKernel {N : ℕ} {θ : ℝ} {r : ℝ≥0∞} (hθ0 : 0 < θ) (hθN : θ < (N : ℝ))
    (hr : 1 ≤ r) :
    ¬ MeasureTheory.MemLp (rieszKernel N θ) r MeasureTheory.volume := by
  have hN : 1 ≤ N := by exact_mod_cast hθ0.trans hθN
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  intro hmem
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · set M : ℝ := (eLpNormEssSup (rieszKernel N θ) volume).toReal
    set K : ℝ := max M 1
    have hK_pos : 0 < K := by positivity
    have htop_lt : eLpNormEssSup (rieszKernel N θ) volume < ⊤ := by
      simpa [eLpNorm_exponent_top hmem.aestronglyMeasurable] using hmem.eLpNorm_lt_top
    have hae : ∀ᶠ z in ae volume, ‖rieszKernel N θ z‖ ≤ K := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup (rieszKernel N θ) volume] with z hz
      have hle : ‖rieszKernel N θ z‖ ≤ M := by
        rw [← ENNReal.ofReal_le_iff_le_toReal htop_lt.ne, ofReal_norm]
        exact hz
      exact hle.trans (le_max_left _ _)
    set s : ℝ := (N : ℝ) - θ
    have hs_pos : 0 < s := by dsimp [s]; linarith
    set δ : ℝ := (K + 1) ^ (-1 / s)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    set S : Set (EuclideanSpace ℝ (Fin N)) :=
      Metric.ball 0 δ \ ({0} : Set (EuclideanSpace ℝ (Fin N)))
    have hS_pos : volume S ≠ 0 := by
      rw [measure_sdiff_null (measure_singleton 0)]
      exact (Metric.measure_ball_pos volume 0 hδ_pos).ne'
    have hS_sub : S ⊆ {z | ¬ ‖rieszKernel N θ z‖ ≤ K} := by
      intro z hz
      rw [mem_ofPred_eq, not_le]
      have hz0 : z ≠ 0 := hz.2
      have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hz_lt : ‖z‖ < δ := mem_ball_zero_iff.mp hz.1
      have hpow_eq : δ ^ (θ - (N : ℝ)) = K + 1 := by
        dsimp [δ, s]
        rw [← Real.rpow_mul (by positivity)]
        have hexp : -1 / ((N : ℝ) - θ) * (θ - (N : ℝ)) = 1 := by
          field_simp [hs_pos.ne']
          ring
        rw [hexp, Real.rpow_one]
      have hge : K + 1 ≤ rieszKernel N θ z := by
        rw [rieszKernel_apply, ← hpow_eq]
        exact Real.rpow_le_rpow_of_nonpos hz_norm_pos hz_lt.le (by linarith)
      have hnorm : rieszKernel N θ z ≤ ‖rieszKernel N θ z‖ := le_abs_self _
      linarith
    exact hS_pos (measure_mono_null hS_sub (ae_iff.mp hae))
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hint_raw : Integrable (fun z ↦ ‖rieszKernel N θ z‖ ^ r.toReal) volume :=
      (integrable_norm_rpow_iff hmem.aestronglyMeasurable hr0 hr_top).mpr hmem
    have hint : Integrable
        (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ ((θ - (N : ℝ)) * r.toReal)) volume := by
      refine hint_raw.congr (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [rieszKernel_apply, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        ← Real.rpow_mul (norm_nonneg z)]
    rcases le_or_gt ((θ - (N : ℝ)) * r.toReal) (-(N : ℝ)) with hle | hgt
    · have hball : IntegrableOn
          (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ ((θ - (N : ℝ)) * r.toReal))
          (ball 0 1) volume := hint.integrableOn
      rw [TauCeti.integrableOn_norm_rpow_ball_iff zero_lt_one, finrank_euclideanSpace_fin] at hball
      linarith
    · have hcompl : IntegrableOn
          (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ ((θ - (N : ℝ)) * r.toReal))
          (closedBall 0 1)ᶜ volume := hint.integrableOn
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
        finrank_euclideanSpace_fin] at hcompl
      linarith

/-- Smoothness and Fréchet derivative of `expPowerKernel α β` away from the origin. -/
private theorem contDiffOn_and_norm_gradient_expPowerKernel {N : ℕ} (α β : ℝ) :
    ContDiffOn ℝ 1 (expPowerKernel (N := N) α β) ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ ∧
      ∀ z : EuclideanSpace ℝ (Fin N), z ≠ 0 →
        ‖gradient (expPowerKernel (N := N) α β) z‖ =
          |α * (1 + ‖z‖)⁻¹ + β| * (1 + ‖z‖) ^ (-α) * Real.exp (-β * ‖z‖) := by
  set g : ℝ → ℝ := fun t ↦ (1 + t) ^ (-α) * Real.exp (-β * t)
  have hcomp : expPowerKernel (N := N) α β = g ∘ fun z ↦ ‖z‖ := by
    ext z
    rw [expPowerKernel_apply, Function.comp_apply]
  constructor
  · rw [hcomp]
    intro z hz
    have hz_ne : z ≠ 0 := hz
    have h1z : 1 + ‖z‖ ≠ 0 := by positivity
    have hg_cd : ContDiffAt ℝ 1 g ‖z‖ := by
      have h1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ (1 + t) ^ (-α)) ‖z‖ :=
        ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne h1z)
      have h2 : ContDiffAt ℝ 1 (fun t : ℝ ↦ Real.exp (-β * t)) ‖z‖ :=
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
      exact h1.mul h2
    exact (hg_cd.comp z (contDiffAt_norm ℝ hz_ne)).contDiffWithinAt
  · intro z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set t : ℝ := ‖z‖
    have ht1 : 0 < 1 + t := by positivity
    set g' : ℝ := (-α * (1 + t) ^ (-α - 1)) * Real.exp (-β * t) +
      (1 + t) ^ (-α) * (Real.exp (-β * t) * (-β))
    have hg_deriv : HasDerivAt g g' t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (-α)) (-α * (1 + t) ^ (-α - 1)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).rpow_const (p := -α) (Or.inl ht1.ne')
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-β * s)) (Real.exp (-β * t) * (-β)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-β)).exp
      exact h1.mul h2
    have hfderiv : HasFDerivAt (expPowerKernel (N := N) α β)
        (g' • (t⁻¹ • innerSL ℝ z)) z := by
      rw [hcomp]
      exact hg_deriv.comp_hasFDerivAt z (TauCeti.hasFDerivAt_norm_of_ne hz)
    have hg'_eq : g' = -(α * (1 + t)⁻¹ + β) * ((1 + t) ^ (-α) * Real.exp (-β * t)) := by
      dsimp only [g']
      rw [Real.rpow_sub ht1, Real.rpow_one, div_eq_mul_inv]
      ring
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hfderiv.fderiv, norm_smul, norm_smul,
      innerSL_apply_norm, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
      inv_mul_cancel₀ hz_pos.ne', mul_one, hg'_eq, abs_mul, abs_neg,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht1 _) (Real.exp_pos _)), mul_assoc]

/-- Elementary bound $e^{-\beta t} \le \max(1, m! / \beta^m)\, t^{-s}$ for all $t > 0$ when
$\beta > 0$ and $0 \le s \le m$. -/
private theorem exp_neg_mul_le_rpow_of_pos {β s t : ℝ} {m : ℕ} (hβ : 0 < β) (hs0 : 0 ≤ s)
    (hsm : s ≤ (m : ℝ)) (ht : 0 < t) :
    Real.exp (-β * t) ≤ max 1 ((m.factorial : ℝ) / β ^ m) * t ^ (-s) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have hexp : Real.exp (-β * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hrpow : 1 ≤ t ^ (-s) := by
      simpa using Real.rpow_le_rpow_of_nonpos ht ht1 (neg_nonpos.mpr hs0)
    calc
      Real.exp (-β * t) ≤ 1 * 1 := by linarith
      _ ≤ max 1 ((m.factorial : ℝ) / β ^ m) * t ^ (-s) :=
        mul_le_mul (le_max_left _ _) hrpow zero_le_one (by positivity)
  · have hfact := Real.pow_div_factorial_le_exp (β * t) (by positivity) m
    have hpos_pow : 0 < (β * t) ^ m / (m.factorial : ℝ) := by positivity
    have hexp_m : Real.exp (-β * t) ≤ ((m.factorial : ℝ) / β ^ m) * t ^ (-(m : ℝ)) := by
      rw [neg_mul, Real.exp_neg]
      refine (inv_anti₀ hpos_pow hfact).trans_eq ?_
      rw [inv_div, mul_pow, div_mul_eq_div_div, Real.rpow_neg ht.le, Real.rpow_natCast,
        div_eq_mul_inv]
    have hrpow : t ^ (-(m : ℝ)) ≤ t ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    calc
      Real.exp (-β * t) ≤ ((m.factorial : ℝ) / β ^ m) * t ^ (-(m : ℝ)) := hexp_m
      _ ≤ max 1 ((m.factorial : ℝ) / β ^ m) * t ^ (-s) :=
        mul_le_mul (le_max_right _ _) hrpow (by positivity) (by positivity)

/-- For $\alpha \ge 0$, $\beta > 0$, and $0 < \theta < N$, the benchmark exponential-power kernel
$J(y) = (1 + \|y\|)^{-\alpha} e^{-\beta \|y\|}$ satisfies `IsAdmissibleKernel`. -/
theorem isAdmissibleKernel_expPowerKernel {N : ℕ} {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hθ0 : 0 < θ) (hθN : θ < (N : ℝ)) :
    IsAdmissibleKernel θ (expPowerKernel (N := N) α β) := by
  obtain ⟨hcd, hgrad⟩ := contDiffOn_and_norm_gradient_expPowerKernel (N := N) α β
  set K : ℝ := max 1 (((N + 1).factorial : ℝ) / β ^ (N + 1))
  have hK_pos : 0 < K := by positivity
  rw [isAdmissibleKernel_iff]
  refine ⟨hθ0, hθN, hcd, ?_, (1 + α + β) * K, by positivity, ?_⟩
  · intro z _
    rw [expPowerKernel_apply]
    positivity
  · intro z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpow_le : (1 + ‖z‖) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hinv_le : (1 + ‖z‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hexp0 : Real.exp (-β * ‖z‖) ≤ K * ‖z‖ ^ (θ - (N : ℝ)) := by
      have h := exp_neg_mul_le_rpow_of_pos (m := N + 1) hβ (s := (N : ℝ) - θ) (by linarith)
        (by push_cast; linarith) hz_pos
      have hneg : -((N : ℝ) - θ) = θ - (N : ℝ) := by ring
      rwa [hneg] at h
    have hexp1 : Real.exp (-β * ‖z‖) ≤ K * ‖z‖ ^ (θ - (N : ℝ) - 1) := by
      have h := exp_neg_mul_le_rpow_of_pos (m := N + 1) hβ (s := (N : ℝ) + 1 - θ) (by linarith)
        (by push_cast; linarith) hz_pos
      have hneg : -((N : ℝ) + 1 - θ) = θ - (N : ℝ) - 1 := by ring
      rwa [hneg] at h
    constructor
    · rw [expPowerKernel_apply]
      calc
        (1 + ‖z‖) ^ (-α) * Real.exp (-β * ‖z‖)
          ≤ 1 * (K * ‖z‖ ^ (θ - (N : ℝ))) :=
            mul_le_mul hpow_le hexp0 (Real.exp_nonneg _) zero_le_one
        _ = K * ‖z‖ ^ (θ - (N : ℝ)) := one_mul _
        _ ≤ (1 + α + β) * K * ‖z‖ ^ (θ - (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz_pos.le _)
            nlinarith
    · rw [hgrad z hz, abs_of_nonneg (by positivity)]
      calc
        (α * (1 + ‖z‖)⁻¹ + β) * (1 + ‖z‖) ^ (-α) * Real.exp (-β * ‖z‖)
          ≤ (α * 1 + β) * 1 * (K * ‖z‖ ^ (θ - (N : ℝ) - 1)) := by
            refine mul_le_mul (mul_le_mul (by nlinarith) hpow_le (by positivity) (by positivity))
              hexp1 (Real.exp_nonneg _) (by positivity)
        _ = (α + β) * K * ‖z‖ ^ (θ - (N : ℝ) - 1) := by ring
        _ ≤ (1 + α + β) * K * ‖z‖ ^ (θ - (N : ℝ) - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz_pos.le _)
            nlinarith

/-- For $\alpha \ge 0$ and $\beta > 0$, the benchmark exponential-power kernel
$J(y) = (1 + \|y\|)^{-\alpha} e^{-\beta \|y\|}$ belongs to $L^1(\mathbb{R}^N)$. -/
theorem integrable_expPowerKernel {N : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    MeasureTheory.Integrable (expPowerKernel (N := N) α β) MeasureTheory.volume := by
  obtain ⟨_, C, _, _, hb⟩ :=
    (asympEquiv_iff_mul_bounds (psiProfile_pos α β)).mp
      (asympEquiv_psiProfile_expPowerWeight (N := N) hα hβ.le).symm
  have hmeas : AEStronglyMeasurable (expPowerKernel (N := N) α β) volume := by
    have hcont : Continuous (expPowerKernel (N := N) α β) := by
      rw [expPowerKernel_def]
      refine Continuous.mul ?_ (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
      exact Continuous.rpow_const (continuous_const.add continuous_norm)
        (fun x ↦ Or.inl (by positivity))
    exact hcont.aestronglyMeasurable
  refine ((integrable_psiProfile_of_pos_exp (N := N) hα hβ).const_mul C).mono' hmeas
    (Eventually.of_forall fun y ↦ ?_)
  have hpos : 0 < expPowerKernel α β y := by rw [expPowerKernel_apply]; positivity
  rw [Real.norm_of_nonneg hpos.le, expPowerKernel_apply, ← expPowerWeight_apply]
  exact (hb y).2

/-- For $\alpha > N$ and $0 < \theta < N$, the benchmark polynomial-decay kernel
$J(y) = (1 + \|y\|)^{-\alpha}$ satisfies `IsAdmissibleKernel`. -/
theorem isAdmissibleKernel_powerKernel {N : ℕ} {α θ : ℝ} (hα : (N : ℝ) < α) (hθ0 : 0 < θ)
    (hθN : θ < (N : ℝ)) :
    IsAdmissibleKernel θ (powerKernel (N := N) α) := by
  have hpow_eq : powerKernel (N := N) α = expPowerKernel α 0 := by
    ext z
    simp [powerKernel_apply, expPowerKernel_apply]
  obtain ⟨hcd, hgrad⟩ := contDiffOn_and_norm_gradient_expPowerKernel (N := N) α 0
  have hα_pos : 0 < α := (Nat.cast_nonneg N).trans_lt hα
  rw [hpow_eq, isAdmissibleKernel_iff]
  refine ⟨hθ0, hθN, hcd, ?_, max 1 α, by positivity, ?_⟩
  · intro z _
    rw [expPowerKernel_apply]
    positivity
  · intro z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hval : (1 + ‖z‖) ^ (-α) ≤ ‖z‖ ^ (θ - (N : ℝ)) := by
      calc
        (1 + ‖z‖) ^ (-α) ≤ (1 + ‖z‖) ^ (θ - (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ ‖z‖ ^ (θ - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hz_pos (by linarith) (by linarith)
    have hder : (1 + ‖z‖) ^ (-α - 1) ≤ ‖z‖ ^ (θ - (N : ℝ) - 1) := by
      calc
        (1 + ‖z‖) ^ (-α - 1) ≤ (1 + ‖z‖) ^ (θ - (N : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ ‖z‖ ^ (θ - (N : ℝ) - 1) :=
          Real.rpow_le_rpow_of_nonpos hz_pos (by linarith) (by linarith)
    constructor
    · rw [expPowerKernel_apply, neg_zero, zero_mul, Real.exp_zero, mul_one]
      calc
        (1 + ‖z‖) ^ (-α) ≤ 1 * ‖z‖ ^ (θ - (N : ℝ)) := by linarith
        _ ≤ max 1 α * ‖z‖ ^ (θ - (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz_pos.le _)
    · rw [hgrad z hz, add_zero, neg_zero, zero_mul, Real.exp_zero, mul_one,
        abs_of_nonneg (by positivity), mul_assoc, ← Real.rpow_neg_one (1 + ‖z‖),
        ← Real.rpow_add (by positivity)]
      have hexp : -1 + -α = -α - 1 := by ring
      rw [hexp]
      calc
        α * (1 + ‖z‖) ^ (-α - 1) ≤ α * ‖z‖ ^ (θ - (N : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hder hα_pos.le
        _ ≤ max 1 α * ‖z‖ ^ (θ - (N : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz_pos.le _)

/-- For $\alpha > N$, the benchmark polynomial-decay kernel $J(y) = (1 + \|y\|)^{-\alpha}$ belongs
to $L^1(\mathbb{R}^N)$. -/
theorem integrable_powerKernel {N : ℕ} {α : ℝ} (hα : (N : ℝ) < α) :
    MeasureTheory.Integrable (powerKernel (N := N) α) MeasureTheory.volume := by
  have hα0 : 0 ≤ α := (Nat.cast_nonneg N).trans hα.le
  obtain ⟨_, C, _, _, hb⟩ :=
    (asympEquiv_iff_mul_bounds (phiProfile_pos α)).mp
      (asympEquiv_phiProfile_powerWeight (N := N) hα0).symm
  have hphi_int : Integrable (phiProfile (N := N) α) volume := by
    have hmem := memLp_phiProfile_ofReal (N := N) (a := α) (r := 1) zero_lt_one (by linarith)
    simpa [ENNReal.ofReal_one, memLp_one_iff_integrable] using hmem
  have hmeas : AEStronglyMeasurable (powerKernel (N := N) α) volume := by
    have hcont : Continuous (powerKernel (N := N) α) := by
      rw [powerKernel_def]
      exact Continuous.rpow_const (continuous_const.add continuous_norm)
        (fun x ↦ Or.inl (by positivity))
    exact hcont.aestronglyMeasurable
  refine (hphi_int.const_mul C).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  have hpos : 0 < powerKernel α y := by rw [powerKernel_apply]; positivity
  rw [Real.norm_of_nonneg hpos.le, powerKernel_apply, ← powerWeight_apply]
  exact (hb y).2

/-! ### 2. Unconditional kernel-difference integrability and Hölder estimate -/

/-- Weighted Hölder estimate on a measurable set $S$: if $\|g(z)\| \le K u(z)$ almost everywhere on
$S$ and $\int_S u^q \le M$, then $g \cdot f$ is integrable on $S$ with
$\int_S \|g(z) f(z)\| \le K M^{1/q} \|f\|_{L^r(\mathbb{R}^N)}$. -/
private theorem integrableOn_and_setIntegral_norm_mul_le {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} {q r K M : ℝ} (hqr : q.HolderConjugate r)
    (hK : 0 ≤ K) (hM : 0 ≤ M) {g f : EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hg : AEStronglyMeasurable g (volume.restrict S))
    (hu_meas : AEMeasurable u (volume.restrict S))
    (hf : MemLp f (ENNReal.ofReal r) volume)
    (hle : ∀ᶠ z in ae (volume.restrict S), ‖g z‖ₑ ≤ ENNReal.ofReal K * u z)
    (hu_int : ∫⁻ z in S, u z ^ q ≤ ENNReal.ofReal M) :
    IntegrableOn (fun z ↦ g z * f z) S volume ∧
      ∫ z in S, ‖g z * f z‖ ≤
        K * M ^ (1 / q) * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
  set μ : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict S
  have hq_pos : 0 < q := hqr.pos
  have hr_pos : 0 < r := hqr.symm.pos
  have hf_μ : MemLp f (ENNReal.ofReal r) μ := hf.restrict S
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hf_rpow_eq : (∫⁻ z, ‖f z‖ₑ ^ r ∂μ) ^ (1 / r) = eLpNorm f (ENNReal.ofReal r) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.ofReal_ne_top hf_μ.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr_pos.le]
  have hw_meas : AEMeasurable (fun z ↦ ENNReal.ofReal K * u z) μ :=
    aemeasurable_const.mul hu_meas
  have hw_rpow : ∫⁻ z, (ENNReal.ofReal K * u z) ^ q ∂μ ≤ ENNReal.ofReal (K ^ q * M) := by
    calc
      ∫⁻ z, (ENNReal.ofReal K * u z) ^ q ∂μ
        = ∫⁻ z, ENNReal.ofReal (K ^ q) * u z ^ q ∂μ := by
          refine lintegral_congr fun z ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ENNReal.ofReal_rpow_of_nonneg hK hq_pos.le]
      _ = ENNReal.ofReal (K ^ q) * ∫⁻ z, u z ^ q ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (K ^ q) * ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal (K ^ q * M) := (ENNReal.ofReal_mul (Real.rpow_nonneg hK _)).symm
  have hKM_rpow : (ENNReal.ofReal (K ^ q * M)) ^ (1 / q) = ENNReal.ofReal (K * M ^ (1 / q)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hK _) hM, ← Real.rpow_mul hK,
      mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hlint : ∫⁻ z, ‖g z * f z‖ₑ ∂μ ≤
      ENNReal.ofReal (K * M ^ (1 / q)) * eLpNorm f (ENNReal.ofReal r) volume := by
    calc
      ∫⁻ z, ‖g z * f z‖ₑ ∂μ
        ≤ ∫⁻ z, (ENNReal.ofReal K * u z) * ‖f z‖ₑ ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hle] with z hz
          rw [eNorm_mul]
          gcongr
      _ ≤ (∫⁻ z, (ENNReal.ofReal K * u z) ^ q ∂μ) ^ (1 / q) *
            (∫⁻ z, ‖f z‖ₑ ^ r ∂μ) ^ (1 / r) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hqr hw_meas hf_μ.aestronglyMeasurable.eNorm
      _ ≤ (ENNReal.ofReal (K ^ q * M)) ^ (1 / q) * eLpNorm f (ENNReal.ofReal r) volume := by
          rw [hf_rpow_eq]
          exact mul_le_mul' (ENNReal.rpow_le_rpow hw_rpow (by positivity))
            (eLpNorm_mono_measure f Measure.restrict_le_self)
      _ = ENNReal.ofReal (K * M ^ (1 / q)) * eLpNorm f (ENNReal.ofReal r) volume := by
          rw [hKM_rpow]
  have htop : ENNReal.ofReal (K * M ^ (1 / q)) * eLpNorm f (ENNReal.ofReal r) volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne
  have hint : Integrable (fun z ↦ g z * f z) μ :=
    ⟨hg.mul hf_μ.aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr (hlint.trans_lt htop.lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
  calc
    (∫⁻ z, ‖g z * f z‖ₑ ∂μ).toReal
      ≤ (ENNReal.ofReal (K * M ^ (1 / q)) * eLpNorm f (ENNReal.ofReal r) volume).toReal :=
        ENNReal.toReal_mono htop hlint
    _ = K * M ^ (1 / q) * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Local ball estimate on $\overline{B_\rho(w)}$: for an admissible kernel $J$ and $\rho > 0$,
$z \mapsto J(w - z) f(z)$ is integrable on $\overline{B_\rho(w)}$ with $L^1$ norm controlled by
$\rho^{\theta - N/r} \|f\|_{L^r}$. -/
private theorem integrableOn_closedBall_kernel_mul {N : ℕ} {θ r q c ρ : ℝ}
    {J f : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 1 ≤ N)
    (hJ_meas : AEStronglyMeasurable J volume) (hc : 0 < c)
    (hJ_pos : ∀ z ≠ 0, 0 < J z)
    (hJ_val : ∀ z ≠ 0, J z ≤ c * ‖z‖ ^ (θ - (N : ℝ)))
    (hqr : q.HolderConjugate r) (hr_high : (N : ℝ) / r < θ)
    (hf : MemLp f (ENNReal.ofReal r) volume)
    (w : EuclideanSpace ℝ (Fin N)) (hρ : 0 < ρ) :
    let s₁ := (θ - (N : ℝ)) * q
    let A₁ := ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) /
      ((N : ℝ) + s₁)) ^ (1 / q)
    IntegrableOn (fun z ↦ J (w - z) * f z) (closedBall w ρ) volume ∧
      ∫ z in closedBall w ρ, ‖J (w - z) * f z‖ ≤
        c * A₁ * ρ ^ (θ - (N : ℝ) / r) * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
  intro s₁ A₁
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hq_pos : 0 < q := hqr.pos
  have hq_inv : 1 / q = 1 - 1 / r := by
    have h := hqr.inv_add_inv_eq_one
    linarith [one_div q, one_div r]
  have hNs₁_eq : (N : ℝ) + s₁ = q * (θ - (N : ℝ) / r) := by
    dsimp [s₁]
    calc
      (N : ℝ) + (θ - (N : ℝ)) * q
        = q * ((N : ℝ) * (1 / q) + θ - (N : ℝ)) := by
            field_simp [hq_pos.ne']
            ring
      _ = q * (θ - (N : ℝ) / r) := by
            rw [hq_inv]
            ring
  have hNs₁_pos : 0 < (N : ℝ) + s₁ := by
    rw [hNs₁_eq]
    exact mul_pos hq_pos (by linarith)
  have hs₁ : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) < s₁ := by
    rw [finrank_euclideanSpace_fin]
    linarith
  set K₀ : ℝ := (N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / ((N : ℝ) + s₁)
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  set M : ℝ := K₀ * ρ ^ ((N : ℝ) + s₁)
  have hgw_meas : AEStronglyMeasurable (fun z ↦ J (w - z)) (volume.restrict (closedBall w ρ)) :=
    (hJ_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume w).quasiMeasurePreserving).restrict
  have hu_meas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖w - z‖ₑ ^ (θ - (N : ℝ)))
      (volume.restrict (closedBall w ρ)) := by fun_prop
  have hle : ∀ᶠ z in ae (volume.restrict (closedBall w ρ)),
      ‖J (w - z)‖ₑ ≤ ENNReal.ofReal c * ‖w - z‖ₑ ^ (θ - (N : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton w))] with z hz
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hwz_pos : 0 < ‖w - z‖ := norm_pos_iff.mpr hwz
    rw [← ofReal_norm, Real.norm_of_nonneg (hJ_pos (w - z) hwz).le,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hwz_pos, ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (hJ_val (w - z) hwz)
  have hu_int : ∫⁻ z in closedBall w ρ, (‖w - z‖ₑ ^ (θ - (N : ℝ))) ^ q ≤ ENNReal.ofReal M := by
    have hcongr : (fun z : EuclideanSpace ℝ (Fin N) ↦ (‖w - z‖ₑ ^ (θ - (N : ℝ))) ^ q) =
        fun z ↦ ‖w - z‖ₑ ^ s₁ := by
      ext z
      rw [← ENNReal.rpow_mul]
    rw [hcongr, TauCeti.setLIntegral_closedBall_enorm_sub_rpow hs₁ hρ.le w,
      finrank_euclideanSpace_fin]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp [M, K₀]
    ring
  obtain ⟨hint, hbd⟩ := integrableOn_and_setIntegral_norm_mul_le hqr hc.le (by positivity)
    hgw_meas hu_meas hf hle hu_int
  refine ⟨hint, hbd.trans_eq ?_⟩
  have hM_rpow : M ^ (1 / q) = A₁ * ρ ^ (θ - (N : ℝ) / r) := by
    dsimp only [M]
    rw [Real.mul_rpow hK₀_nonneg (Real.rpow_nonneg hρ.le _), hNs₁_eq, ← Real.rpow_mul hρ.le]
    have hKA : K₀ ^ (1 / q) = A₁ := rfl
    rw [hKA]
    congr 2
    field_simp [hq_pos.ne']
  rw [hM_rpow]
  ring

/-- Mean-value segment estimate on the exterior $\{z : 2 \|x - y\| < \mathrm{dist}(z, x)\}$:
$|J(x - z) - J(y - z)| \le
  c 2^{N + 1 - \theta} \|x - y\|\, \mathrm{dist}(z, x)^{\theta - N - 1}$. -/
private theorem abs_sub_kernel_le_on_compl_closedBall {N : ℕ} {θ c : ℝ}
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hθN : θ < (N : ℝ)) (hc : 0 < c)
    (hJ_c1 : ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ)
    (hJ_grad : ∀ z ≠ 0, ‖gradient J z‖ ≤ c * ‖z‖ ^ (θ - (N : ℝ) - 1))
    {x y z : EuclideanSpace ℝ (Fin N)} (hxy : x ≠ y)
    (hz : 2 * ‖x - y‖ < dist z x) :
    |J (x - z) - J (y - z)| ≤
      c * 2 ^ ((N : ℝ) + 1 - θ) * ‖x - y‖ * (dist z x) ^ (θ - (N : ℝ) - 1) := by
  set R : ℝ := ‖x - y‖
  have hR_pos : 0 < R := norm_sub_pos_iff.mpr hxy
  have hzx : dist z x = ‖x - z‖ := by rw [dist_comm, dist_eq_norm]
  have hz_gt : 2 * R < ‖x - z‖ := by rwa [← hzx]
  set seg : Set (EuclideanSpace ℝ (Fin N)) := segment ℝ (x - z) (y - z)
  have hseg_norm : ∀ w ∈ seg, ‖x - z‖ / 2 ≤ ‖w‖ := by
    intro w hw
    rcases hw with ⟨a, b, _, hb, hab, rfl⟩
    have hdiff : x - z - (a • (x - z) + b • (y - z)) = b • (x - y) := by
      calc
        x - z - (a • (x - z) + b • (y - z))
          = (a + b) • (x - z) - (a • (x - z) + b • (y - z)) := by rw [hab, one_smul]
        _ = b • (x - y) := by
            rw [add_smul]
            module
    have hb1 : b ≤ 1 := by linarith
    have hsub_le : ‖x - z - (a • (x - z) + b • (y - z))‖ ≤ R := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left hR_pos.le hb1
    have htri : ‖x - z‖ ≤ ‖x - z - (a • (x - z) + b • (y - z))‖ + ‖a • (x - z) + b • (y - z)‖ := by
      simpa using norm_add_le (x - z - (a • (x - z) + b • (y - z))) (a • (x - z) + b • (y - z))
    linarith
  have hseg_ne : ∀ w ∈ seg, w ≠ 0 := by
    intro w hw
    have hw_pos : 0 < ‖w‖ := by linarith [hseg_norm w hw]
    exact norm_pos_iff.mp hw_pos
  have hdiff_at : ∀ w ∈ seg, DifferentiableAt ℝ J w := by
    intro w hw
    exact (hJ_c1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (hseg_ne w hw))).differentiableAt one_ne_zero
  set Bnd : ℝ := c * 2 ^ ((N : ℝ) + 1 - θ) * ‖x - z‖ ^ (θ - (N : ℝ) - 1)
  have hfderiv_le : ∀ w ∈ seg, ‖fderiv ℝ J w‖ ≤ Bnd := by
    intro w hw
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    have hw_ge := hseg_norm w hw
    have hhalf_pos : 0 < ‖x - z‖ / 2 := by linarith
    have hrpow_le : ‖w‖ ^ (θ - (N : ℝ) - 1) ≤ (‖x - z‖ / 2) ^ (θ - (N : ℝ) - 1) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos hw_ge (by linarith)
    have hhalf_rpow : (‖x - z‖ / 2) ^ (θ - (N : ℝ) - 1) =
        2 ^ ((N : ℝ) + 1 - θ) * ‖x - z‖ ^ (θ - (N : ℝ) - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
      have hexp : -(θ - (N : ℝ) - 1) = (N : ℝ) + 1 - θ := by ring
      rw [hexp]
      ring
    calc
      ‖gradient J w‖ ≤ c * ‖w‖ ^ (θ - (N : ℝ) - 1) := hJ_grad w (hseg_ne w hw)
      _ ≤ c * (‖x - z‖ / 2) ^ (θ - (N : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hrpow_le hc.le
      _ = Bnd := by
        rw [hhalf_rpow]
        dsimp [Bnd]
        ring
  have hmvt := (convex_segment (x - z) (y - z)).norm_image_sub_le_of_norm_fderiv_le
    hdiff_at hfderiv_le (right_mem_segment ℝ (x - z) (y - z))
    (left_mem_segment ℝ (x - z) (y - z))
  have hsub_xy : (x - z) - (y - z) = x - y := by abel
  rw [Real.norm_eq_abs, hsub_xy] at hmvt
  refine hmvt.trans_eq ?_
  dsimp [Bnd, R]
  rw [hzx]
  ring

/-- Unconditional integrability and Hölder difference estimate for `(J (x - ·) - J (y - ·)) * f`
whenever $J$ is an admissible kernel with exponent $\theta \in (0, N)$, $r > 1$,
$\theta - 1 < N / r < \theta$, and $f \in L^r(\mathbb{R}^N)$. -/
theorem integrable_sub_kernel_mul_and_abs_integral_le {N : ℕ} {θ r : ℝ}
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsAdmissibleKernel θ J)
    (hr1 : 1 < r) (hr_low : θ - 1 < (N : ℝ) / r) (hr_high : (N : ℝ) / r < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin N) → ℝ,
      MeasureTheory.MemLp f (ENNReal.ofReal r) MeasureTheory.volume →
      ∀ x y : EuclideanSpace ℝ (Fin N),
        MeasureTheory.Integrable (fun z ↦ (J (x - z) - J (y - z)) * f z)
          MeasureTheory.volume ∧
        |∫ z, (J (x - z) - J (y - z)) * f z| ≤
          C * ‖x - y‖ ^ (θ - (N : ℝ) / r) *
            (MeasureTheory.eLpNorm f (ENNReal.ofReal r) MeasureTheory.volume).toReal := by
  have hN : 1 ≤ N := hJ.one_le_dim
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hJ_meas : AEStronglyMeasurable J volume := hJ.aestronglyMeasurable
  obtain ⟨_, hθN, hJ_c1, hJ_pos, c, hc_pos, hJ_bd⟩ := isAdmissibleKernel_iff.mp hJ
  set q : ℝ := r / (r - 1)
  have hr1_pos : 0 < r - 1 := by linarith
  have hr_pos : 0 < r := by linarith
  have hq_pos : 0 < q := div_pos hr_pos hr1_pos
  have hqr : q.HolderConjugate r := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · dsimp [q]
      rw [one_lt_div hr1_pos]
      linarith
    · dsimp [q]
      rw [inv_div]
      field_simp [hr_pos.ne']
      ring
  have hq_inv : 1 / q = 1 - 1 / r := by
    have h := hqr.inv_add_inv_eq_one
    linarith [one_div q, one_div r]
  set ν : ℝ := θ - (N : ℝ) / r
  have hν_pos : 0 < ν := by dsimp [ν]; linarith
  set s₁ : ℝ := (θ - (N : ℝ)) * q
  have hNs₁_pos : 0 < (N : ℝ) + s₁ := by
    have heq : (N : ℝ) + s₁ = q * ν := by
      dsimp [s₁, ν]
      calc
        (N : ℝ) + (θ - (N : ℝ)) * q = q * ((N : ℝ) * (1 / q) + θ - (N : ℝ)) := by
          field_simp [hq_pos.ne']
          ring
        _ = q * (θ - (N : ℝ) / r) := by rw [hq_inv]; ring
    rw [heq]
    exact mul_pos hq_pos hν_pos
  set A₁ : ℝ := ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) /
    ((N : ℝ) + s₁)) ^ (1 / q)
  set s₂ : ℝ := ((N : ℝ) + 1 - θ) * q
  have hNs₂_eq : (N : ℝ) - s₂ = q * (θ - 1 - (N : ℝ) / r) := by
    dsimp [s₂]
    calc
      (N : ℝ) - ((N : ℝ) + 1 - θ) * q
        = q * ((N : ℝ) * (1 / q) - ((N : ℝ) + 1 - θ)) := by
            field_simp [hq_pos.ne']
      _ = q * (θ - 1 - (N : ℝ) / r) := by
            rw [hq_inv]
            ring
  have hNs₂_neg : (N : ℝ) - s₂ < 0 := by
    rw [hNs₂_eq]
    exact mul_neg_of_pos_of_neg hq_pos (by linarith)
  have hNs₂_lt : (N : ℝ) < s₂ := by linarith
  have htwo_lt : (2 : ℝ) ^ ((N : ℝ) - s₂) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hNs₂_neg
  set K₂ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
    ((2 : ℝ) ^ (N : ℝ) / (1 - (2 : ℝ) ^ ((N : ℝ) - s₂)))
  have hball_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hA₁_pos : 0 < A₁ := by
    dsimp [A₁]
    positivity
  have hK₂_pos : 0 < K₂ := by
    dsimp [K₂]
    have h1 : 0 < 1 - (2 : ℝ) ^ ((N : ℝ) - s₂) := sub_pos.mpr htwo_lt
    positivity
  set C₁ : ℝ := c * A₁ * ((2 : ℝ) ^ ν + (3 : ℝ) ^ ν)
  set C₂ : ℝ := c * (2 : ℝ) ^ ((N : ℝ) + 1 - θ) * K₂ ^ (1 / q) * (2 : ℝ) ^ (ν - 1)
  refine ⟨C₁ + C₂, by positivity, fun f hf x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, zero_mul, norm_zero, Real.zero_rpow hν_pos.ne', mul_zero]
    exact ⟨integrable_zero _ _ _, by simp⟩
  · set R : ℝ := ‖x - y‖
    have hR_pos : 0 < R := norm_sub_pos_iff.mpr hxy
    set B : Set (EuclideanSpace ℝ (Fin N)) := closedBall x (2 * R)
    -- Inner region `B = closedBall x (2 * R)`
    obtain ⟨hint_x, hbd_x⟩ := integrableOn_closedBall_kernel_mul hN hJ_meas hc_pos hJ_pos
      (fun z hz ↦ (hJ_bd z hz).1) hqr hr_high hf x (by positivity : 0 < 2 * R)
    obtain ⟨hint_y3, hbd_y3⟩ := integrableOn_closedBall_kernel_mul hN hJ_meas hc_pos hJ_pos
      (fun z hz ↦ (hJ_bd z hz).1) hqr hr_high hf y (by positivity : 0 < 3 * R)
    have hB_sub : B ⊆ closedBall y (3 * R) := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      calc
        dist z y ≤ dist z x + dist x y := dist_triangle z x y
        _ ≤ 2 * R + R := by linarith [dist_eq_norm x y]
        _ = 3 * R := by ring
    have hint_y : IntegrableOn (fun z ↦ J (y - z) * f z) B volume := hint_y3.mono_set hB_sub
    have hbd_y : ∫ z in B, ‖J (y - z) * f z‖ ≤
        c * A₁ * (3 * R) ^ ν * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
      refine (setIntegral_mono_set hint_y3.norm
        (Eventually.of_forall fun z ↦ norm_nonneg _) (Eventually.of_forall hB_sub)).trans hbd_y3
    have hint_B : IntegrableOn (fun z ↦ (J (x - z) - J (y - z)) * f z) B volume := by
      refine (hint_x.sub hint_y).congr_fun (fun z _ ↦ ?_) isClosed_closedBall.measurableSet
      simp only [Pi.sub_apply]
      ring
    have hbd_B : ∫ z in B, ‖(J (x - z) - J (y - z)) * f z‖ ≤
        C₁ * R ^ ν * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
      have htri : ∫ z in B, ‖(J (x - z) - J (y - z)) * f z‖ ≤
          (∫ z in B, ‖J (x - z) * f z‖) + ∫ z in B, ‖J (y - z) * f z‖ := by
        rw [← integral_add hint_x.norm hint_y.norm]
        refine integral_mono hint_B.norm (hint_x.norm.add hint_y.norm) fun z ↦ ?_
        dsimp only
        rw [sub_mul]
        exact norm_sub_le _ _
      calc
        ∫ z in B, ‖(J (x - z) - J (y - z)) * f z‖
          ≤ c * A₁ * (2 * R) ^ ν * (eLpNorm f (ENNReal.ofReal r) volume).toReal +
              c * A₁ * (3 * R) ^ ν * (eLpNorm f (ENNReal.ofReal r) volume).toReal :=
            htri.trans (add_le_add hbd_x hbd_y)
        _ = C₁ * R ^ ν * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
            rw [Real.mul_rpow zero_le_two hR_pos.le, Real.mul_rpow (by positivity) hR_pos.le]
            dsimp [C₁]
            ring
    -- Outer region `Bᶜ = {z | 2 * R < dist z x}`
    have hBc_eq : Bᶜ = {z | 2 * R < dist z x} := by
      ext z
      simp [B, mem_closedBall, not_le]
    have hg_meas : AEStronglyMeasurable (fun z ↦ J (x - z) - J (y - z)) (volume.restrict Bᶜ) := by
      have hx_m := hJ_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
      have hy_m := hJ_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving
      exact (hx_m.sub hy_m).restrict
    set u₂ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal ((dist z x) ^ (-((N : ℝ) + 1 - θ)))
    have hu₂_meas : AEMeasurable u₂ (volume.restrict Bᶜ) := by fun_prop
    set K_out : ℝ := c * (2 : ℝ) ^ ((N : ℝ) + 1 - θ) * R
    have hle_Bc : ∀ᶠ z in ae (volume.restrict Bᶜ),
        ‖J (x - z) - J (y - z)‖ₑ ≤ ENNReal.ofReal K_out * u₂ z := by
      rw [ae_restrict_iff' isClosed_closedBall.measurableSet.compl]
      refine Eventually.of_forall fun z hz ↦ ?_
      rw [hBc_eq, mem_ofPred_eq] at hz
      have hmvt := abs_sub_kernel_le_on_compl_closedBall hθN hc_pos hJ_c1
        (fun w hw ↦ (hJ_bd w hw).2) hxy hz
      have hexp : θ - (N : ℝ) - 1 = -((N : ℝ) + 1 - θ) := by ring
      rw [hexp] at hmvt
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hmvt
    set M₂ : ℝ := K₂ * (2 * R) ^ ((N : ℝ) - s₂)
    have hu₂_int : ∫⁻ z in Bᶜ, u₂ z ^ q ≤ ENNReal.ofReal M₂ := by
      have hcongr : (fun z : EuclideanSpace ℝ (Fin N) ↦ u₂ z ^ q) =
          fun z ↦ ENNReal.ofReal ((dist z x) ^ (-s₂)) := by
        ext z
        dsimp [u₂, s₂]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
          ← Real.rpow_mul dist_nonneg]
        congr 2
        ring
      have htail := TauCeti.setLIntegral_ofReal_dist_rpow_neg_le
        (y := x) (μ := volume) (A := volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1))
        (n := (N : ℝ)) (s := s₂) (R := 2 * R)
        (fun ρ hρ ↦ by
          rw [Measure.addHaar_ball_of_pos volume x ((by positivity : 0 < 2 * R).trans hρ),
            finrank_euclideanSpace_fin, mul_comm, Real.rpow_natCast])
        hNs₂_lt (by positivity)
      rw [hcongr, hBc_eq]
      refine htail.trans_eq ?_
      rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
      congr 1
      dsimp [M₂, K₂]
      ring
    obtain ⟨hint_Bc, hbd_Bc_raw⟩ := integrableOn_and_setIntegral_norm_mul_le hqr
      (by positivity : 0 ≤ K_out) (by positivity : 0 ≤ M₂) hg_meas hu₂_meas hf hle_Bc hu₂_int
    have hbd_Bc : ∫ z in Bᶜ, ‖(J (x - z) - J (y - z)) * f z‖ ≤
        C₂ * R ^ ν * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
      refine hbd_Bc_raw.trans_eq ?_
      have hM₂_rpow : M₂ ^ (1 / q) = K₂ ^ (1 / q) * (2 : ℝ) ^ (ν - 1) * R ^ (ν - 1) := by
        dsimp [M₂]
        rw [Real.mul_rpow hK₂_pos.le (by positivity), hNs₂_eq,
          ← Real.rpow_mul (by positivity : 0 ≤ 2 * R)]
        have hexp : q * (θ - 1 - (N : ℝ) / r) * (1 / q) = ν - 1 := by
          dsimp [ν]
          field_simp [hq_pos.ne']
          ring
        rw [hexp, Real.mul_rpow zero_le_two hR_pos.le]
        ring
      have hR_mul : R * R ^ (ν - 1) = R ^ ν := by
        nth_rw 1 [← Real.rpow_one R]
        rw [← Real.rpow_add hR_pos]
        congr 1
        ring
      rw [hM₂_rpow]
      dsimp [K_out, C₂]
      calc
        c * 2 ^ ((N : ℝ) + 1 - θ) * R * (K₂ ^ (1 / q) * 2 ^ (ν - 1) * R ^ (ν - 1)) *
            (eLpNorm f (ENNReal.ofReal r) volume).toReal
          = c * 2 ^ ((N : ℝ) + 1 - θ) * K₂ ^ (1 / q) * 2 ^ (ν - 1) * (R * R ^ (ν - 1)) *
              (eLpNorm f (ENNReal.ofReal r) volume).toReal := by ring
        _ = c * 2 ^ ((N : ℝ) + 1 - θ) * K₂ ^ (1 / q) * 2 ^ (ν - 1) * R ^ ν *
              (eLpNorm f (ENNReal.ofReal r) volume).toReal := by rw [hR_mul]
    -- Combine `B` and `Bᶜ`
    have hint_all : Integrable (fun z ↦ (J (x - z) - J (y - z)) * f z) volume := by
      rw [← integrableOn_univ, ← union_compl_self B]
      exact hint_B.union hint_Bc
    refine ⟨hint_all, ?_⟩
    calc
      |∫ z, (J (x - z) - J (y - z)) * f z|
        = ‖∫ z, (J (x - z) - J (y - z)) * f z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z, ‖(J (x - z) - J (y - z)) * f z‖ := norm_integral_le_integral_norm _
      _ = (∫ z in B, ‖(J (x - z) - J (y - z)) * f z‖) +
            ∫ z in Bᶜ, ‖(J (x - z) - J (y - z)) * f z‖ :=
          (integral_add_compl isClosed_closedBall.measurableSet hint_all.norm).symm
      _ ≤ C₁ * R ^ ν * (eLpNorm f (ENNReal.ofReal r) volume).toReal +
            C₂ * R ^ ν * (eLpNorm f (ENNReal.ofReal r) volume).toReal :=
          add_le_add hbd_B hbd_Bc
      _ = (C₁ + C₂) * R ^ ν * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by ring

/-! ### 3. Global integrability and Hölder regularity of `kernelConv` -/

/-- If $J$ is an admissible kernel with exponent $\theta \in (0, N)$, $r > 1$ satisfies
$\theta - 1 < N / r < \theta$, $f \in L^r(\mathbb{R}^N)$, and $z \mapsto J(x_0 - z) f(z)$ is
integrable at one point $x_0 \in \mathbb{R}^N$, then $z \mapsto J(x - z) f(z)$ is integrable at
every $x \in \mathbb{R}^N$ and $J * f$ satisfies the global $(\theta - N/r)$-Hölder estimate
$|(J * f)(x) - (J * f)(y)| \le C \|x - y\|^{\theta - N/r} \|f\|_{L^r(\mathbb{R}^N)}$. -/
theorem integrable_kernelConv_and_abs_sub_le {N : ℕ} {θ r : ℝ}
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsAdmissibleKernel θ J)
    (hr1 : 1 < r) (hr_low : θ - 1 < (N : ℝ) / r) (hr_high : (N : ℝ) / r < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin N) → ℝ,
      MeasureTheory.MemLp f (ENNReal.ofReal r) MeasureTheory.volume →
      (∃ x₀ : EuclideanSpace ℝ (Fin N),
        MeasureTheory.Integrable (fun z ↦ J (x₀ - z) * f z) MeasureTheory.volume) →
      (∀ x : EuclideanSpace ℝ (Fin N),
        MeasureTheory.Integrable (fun z ↦ J (x - z) * f z) MeasureTheory.volume) ∧
      ∀ x y : EuclideanSpace ℝ (Fin N),
        |kernelConv J f x - kernelConv J f y| ≤
          C * ‖x - y‖ ^ (θ - (N : ℝ) / r) *
            (MeasureTheory.eLpNorm f (ENNReal.ofReal r) MeasureTheory.volume).toReal := by
  obtain ⟨C, hC_pos, hdiff⟩ := integrable_sub_kernel_mul_and_abs_integral_le hJ hr1 hr_low hr_high
  refine ⟨C, hC_pos, fun f hf ⟨x₀, hx₀⟩ ↦ ?_⟩
  have hint : ∀ x : EuclideanSpace ℝ (Fin N),
      Integrable (fun z ↦ J (x - z) * f z) volume := by
    intro x
    refine ((hdiff f hf x x₀).1.add hx₀).congr (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply]
    ring
  refine ⟨hint, fun x y ↦ ?_⟩
  rw [kernelConv_apply, kernelConv_apply, ← integral_sub (hint x) (hint y)]
  have heq : (∫ z, (J (x - z) * f z - J (y - z) * f z)) =
      ∫ z, (J (x - z) - J (y - z)) * f z :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; ring)
  rw [heq]
  exact (hdiff f hf x y).2

/-- Global `HolderWith` bound for `kernelConv J f` with uniform constant
$C \|f\|_{L^r(\mathbb{R}^N)}$ when $f \in L^r(\mathbb{R}^N)$ and $J * f$ is integrable at one
basepoint. -/
theorem holderWith_kernelConv {N : ℕ} {θ r : ℝ}
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsAdmissibleKernel θ J)
    (hr1 : 1 < r) (hr_low : θ - 1 < (N : ℝ) / r) (hr_high : (N : ℝ) / r < θ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin N) → ℝ,
      MeasureTheory.MemLp f (ENNReal.ofReal r) MeasureTheory.volume →
      (∃ x₀ : EuclideanSpace ℝ (Fin N),
        MeasureTheory.Integrable (fun z ↦ J (x₀ - z) * f z) MeasureTheory.volume) →
      HolderWith
        (C * (MeasureTheory.eLpNorm f (ENNReal.ofReal r) MeasureTheory.volume).toNNReal)
        (θ - (N : ℝ) / r).toNNReal (kernelConv J f) := by
  obtain ⟨C, hC_pos, hconv⟩ := integrable_kernelConv_and_abs_sub_le hJ hr1 hr_low hr_high
  have hν_nonneg : 0 ≤ θ - (N : ℝ) / r := by linarith
  refine ⟨C.toNNReal, Real.toNNReal_pos.mpr hC_pos, fun f hf hf_int ↦ ?_⟩
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hν_nonneg, NNReal.coe_mul,
    Real.coe_toNNReal _ hC_pos.le, ENNReal.coe_toNNReal_eq_toReal, mul_right_comm]
  exact (hconv f hf hf_int).2 x y

/-- Global `MemHolder` regularity of `kernelConv J f` on $\mathbb{R}^N$ when
$f \in L^r(\mathbb{R}^N)$ is integrable against $J$ at a single basepoint. -/
theorem memHolder_kernelConv {N : ℕ} {θ r : ℝ}
    {J f : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsAdmissibleKernel θ J)
    (hr1 : 1 < r) (hr_low : θ - 1 < (N : ℝ) / r) (hr_high : (N : ℝ) / r < θ)
    (hf : MeasureTheory.MemLp f (ENNReal.ofReal r) MeasureTheory.volume)
    (hf_int : ∃ x₀ : EuclideanSpace ℝ (Fin N),
      MeasureTheory.Integrable (fun z ↦ J (x₀ - z) * f z) MeasureTheory.volume) :
    MemHolder (θ - (N : ℝ) / r).toNNReal (kernelConv J f) := by
  obtain ⟨C, _, hC⟩ := holderWith_kernelConv hJ hr1 hr_low hr_high
  exact ⟨_, hC f hf hf_int⟩

/-! ### 4. Counterexample to unconditional integrability of $J * f$ on $L^r(\mathbb{R}^N)$ -/

/-- On $\mathbb{R}^1$ with Riesz exponent $\theta = 3/4$ and Lebesgue exponent $r = 2$, the
parameter bounds $1 < r$ and $\theta - 1 < 1 / r < \theta$ hold and `rieszKernel 1 (3 / 4)` is
admissible, yet the smooth positive $(1/2)$-Hölder profile $f = \Phi_{5/8} \in L^2(\mathbb{R}^1)$
satisfies $\int_{\mathbb{R}^1} \|x - z\|^{-1/4} f(z)\, dz = +\infty$ at every
$x \in \mathbb{R}^1$. -/
theorem exists_memLp_not_integrable_kernelConv :
    IsAdmissibleKernel (3 / 4) (rieszKernel 1 (3 / 4)) ∧
      (1 : ℝ) < 2 ∧
      (3 / 4 : ℝ) - 1 < ((1 : ℕ) : ℝ) / 2 ∧
      ((1 : ℕ) : ℝ) / 2 < 3 / 4 ∧
      ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ z, 0 < f z) ∧
        MemHolder (1 / 2) f ∧
        MeasureTheory.MemLp f (ENNReal.ofReal 2) MeasureTheory.volume ∧
        ∀ x : EuclideanSpace ℝ (Fin 1),
          ¬ MeasureTheory.Integrable (fun z ↦ rieszKernel 1 (3 / 4) (x - z) * f z)
            MeasureTheory.volume := by
  have hadm : IsAdmissibleKernel (3 / 4) (rieszKernel 1 (3 / 4)) :=
    isAdmissibleKernel_rieszKernel (by norm_num) (by norm_num)
  refine ⟨hadm, by norm_num, by norm_num, by norm_num, phiProfile (N := 1) (5 / 8),
    phiProfile_pos (5 / 8), memHolder_phiProfile (by norm_num) (by norm_num),
    memLp_phiProfile_ofReal (by norm_num) (by norm_num), fun x hint ↦ ?_⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set R : ℝ := max (2 * ‖x‖) 1
  have hR_pos : 0 < R := by positivity
  have hint_on : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ rieszKernel 1 (3 / 4) (x - z) * phiProfile (5 / 8) z)
      (closedBall 0 R)ᶜ volume := hint.integrableOn
  set c₀ : ℝ := (3 / 2 : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (-5 / 16 : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity
  have hmeas_dom : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ c₀ * ‖z‖ ^ (-7 / 8 : ℝ))
      (volume.restrict (closedBall 0 R)ᶜ) :=
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 1) ↦
      c₀ * ‖z‖ ^ (-7 / 8 : ℝ)).aestronglyMeasurable
  have hint_tail : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ c₀ * ‖z‖ ^ (-7 / 8 : ℝ))
      (closedBall 0 R)ᶜ volume := by
    refine hint_on.mono' hmeas_dom ?_
    rw [ae_restrict_iff' isClosed_closedBall.measurableSet.compl]
    refine Eventually.of_forall fun z hz ↦ ?_
    have hzR : R < ‖z‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hz)
    have hz1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hzR
    have hzx2 : 2 * ‖x‖ < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hzR
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
    have hxz_pos : 0 < ‖x - z‖ := by
      have htri : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
        calc
          ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
          _ = ‖x - z‖ + ‖x‖ := by rw [norm_sub_rev]
      linarith
    have hxz_le : ‖x - z‖ ≤ (3 / 2) * ‖z‖ := by
      have htri : ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
      linarith
    have hriesz_ge : (3 / 2 : ℝ) ^ (-1 / 4 : ℝ) * ‖z‖ ^ (-1 / 4 : ℝ) ≤
        rieszKernel 1 (3 / 4) (x - z) := by
      rw [rieszKernel_apply]
      have hexp : (3 / 4 : ℝ) - ((1 : ℕ) : ℝ) = -1 / 4 := by norm_num
      rw [hexp, ← Real.mul_rpow (by positivity) hz_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hxz_pos hxz_le (by norm_num)
    have hphi_ge : (2 : ℝ) ^ (-5 / 16 : ℝ) * ‖z‖ ^ (-5 / 8 : ℝ) ≤ phiProfile (5 / 8) z := by
      rw [phiProfile_apply]
      have hexp : -(5 / 8 : ℝ) / 2 = -5 / 16 := by norm_num
      have hsq_le : 1 + ‖z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by nlinarith
      have hsq_rpow : (2 * ‖z‖ ^ 2) ^ (-5 / 16 : ℝ) =
          (2 : ℝ) ^ (-5 / 16 : ℝ) * ‖z‖ ^ (-5 / 8 : ℝ) := by
        rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hz_pos.le]
        norm_num
      rw [hexp, ← hsq_rpow]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      c₀ * ‖z‖ ^ (-7 / 8 : ℝ)
        = ((3 / 2 : ℝ) ^ (-1 / 4 : ℝ) * ‖z‖ ^ (-1 / 4 : ℝ)) *
            ((2 : ℝ) ^ (-5 / 16 : ℝ) * ‖z‖ ^ (-5 / 8 : ℝ)) := by
          dsimp [c₀]
          have hmul : ‖z‖ ^ (-1 / 4 : ℝ) * ‖z‖ ^ (-5 / 8 : ℝ) = ‖z‖ ^ (-7 / 8 : ℝ) := by
            rw [← Real.rpow_add hz_pos]
            norm_num
          calc
            (3 / 2 : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (-5 / 16 : ℝ) * ‖z‖ ^ (-7 / 8 : ℝ)
              = (3 / 2 : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (-5 / 16 : ℝ) *
                  (‖z‖ ^ (-1 / 4 : ℝ) * ‖z‖ ^ (-5 / 8 : ℝ)) := by rw [hmul]
            _ = ((3 / 2 : ℝ) ^ (-1 / 4 : ℝ) * ‖z‖ ^ (-1 / 4 : ℝ)) *
                  ((2 : ℝ) ^ (-5 / 16 : ℝ) * ‖z‖ ^ (-5 / 8 : ℝ)) := by ring
      _ ≤ rieszKernel 1 (3 / 4) (x - z) * phiProfile (5 / 8) z :=
        mul_le_mul hriesz_ge hphi_ge (by positivity)
          (le_trans (by positivity) hriesz_ge)
  have hint_rpow : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ (-7 / 8 : ℝ))
      (closedBall 0 R)ᶜ volume := by
    refine (hint_tail.const_mul c₀⁻¹).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR_pos,
    finrank_euclideanSpace_fin] at hint_rpow
  norm_num at hint_rpow

end Papers.arxiv_2506_12426
