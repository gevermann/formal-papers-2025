module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability of some
   integro-differential equations with the bi-Laplacian and transport", arXiv:2509.11515,
   https://arxiv.org/abs/2509.11515, DOI: https://doi.org/10.1007/s44007-026-00194-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_11515/README.md.
-/

public import Papers.arxiv_2509_11515.AppendixInterval
public import Papers.arxiv_2509_11515.IntervalDefs
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Sobolev.Circle.Basic
import TauCeti.Analysis.Sobolev.Circle.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Periodic Interval Fourier-Sobolev Calculus and Convolution Formula

This module develops the discrete Fourier calculus on $L^2(0, 2\pi)$ and the periodic fourth-order
Sobolev spaces $H^4(I)$ and $H^4_0(I)$ on $I = [0, 2\pi]$, proving Parseval's identity, the
Nemytskii superposition bridge between `IntervalI` and `openIntervalI`, integration-by-parts
eigenvalue identities for $\mathcal{L}_{a,b}$, kernel triviality on $H^4(I)$ ($a > 0$) and on the
zero-mean subspace $H^4_0(I)$ ($a = 0$), graph-norm equivalence, inverse Fourier synthesis, and
the periodic nonlocal convolution Fourier formula (`arXiv:2509.11515`, under standard Lean
axioms).

## Main declarations

* `Papers.arxiv_2509_11515.intervalLpFourierCoeff`,
  `Papers.arxiv_2509_11515.sum_norm_sq_intervalLpFourierCoeff`,
  `Papers.arxiv_2509_11515.intervalLpFourierCoeff_injective`: $L^2(0, 2\pi)$ Fourier
  coefficients, Parseval's identity, and Fourier uniqueness.
* `Papers.arxiv_2509_11515.intervalNemytskiiLp`,
  `Papers.arxiv_2509_11515.norm_intervalNemytskiiLp_sub_le`,
  `Papers.arxiv_2509_11515.intervalLpFourierCoeff_intervalNemytskiiLp_zero`: Nemytskii
  superposition operator from $W^{4,2}(0, 2\pi)$ to $L^2(0, 2\pi)$ and Lipschitz bound.
* `Papers.arxiv_2509_11515.intervalLpFourierCoeff_wkpDerivL`,
  `Papers.arxiv_2509_11515.intervalLpFourierCoeff_biLaplacianTransportOp`,
  `Papers.arxiv_2509_11515.intervalBiLaplacianTransportOp_injOn_of_pos`,
  `Papers.arxiv_2509_11515.intervalBiLaplacianTransportOp_zero_injOn_zeroMean`: periodic weak
  derivative and operator symbol identities, and triviality of $\ker \mathcal{L}_{a,b}$ on
  $H^4(I)$ and $H^4_0(I)$.
* `Papers.arxiv_2509_11515.norm_le_two_mul_h4IntervalGraphNorm`,
  `Papers.arxiv_2509_11515.tendsto_periodicH4_iff_graphNorm`,
  `Papers.arxiv_2509_11515.periodicH4OfCoeff`: graph-norm equivalence on $H^4(I)$ and inverse
  Fourier synthesis from weighted square-summable conjugate-symmetric sequences.
* `Papers.arxiv_2509_11515.memLp_intervalNonlocalConv`,
  `Papers.arxiv_2509_11515.intervalFourierCoeff_intervalNonlocalConv`,
  `Papers.arxiv_2509_11515.solvesIntervalAuxProblem_iff_fourierCoeff`: $L^2(0, 2\pi)$ membership
  and Fourier convolution identity for the periodic nonlocal integral operator.

## Source correspondence

* Zero-mean constrained space and operator kernel (`nfnldbi.tex:506-509`, Remark 1):
  `mem_periodicH4ZeroMeanSubmodule_iff_fourierCoeff_zero`,
  `intervalBiLaplacianTransportOp_zero_eq_zero_of_zeroMean`,
  `intervalBiLaplacianTransportOp_zero_injOn_zeroMean`.
* Periodic operator eigenvalues, kernel triviality, Fourier synthesis, Parseval identity, and
  periodic convolution (`nfnldbi.tex:848-947`): `intervalLpFourierCoeff_biLaplacianTransportOp`,
  `intervalBiLaplacianTransportOp_injOn_of_pos`, `sum_norm_sq_intervalLpFourierCoeff`,
  `periodicH4OfCoeff`, `intervalFourierCoeff_intervalNonlocalConv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11515

open MeasureTheory Filter Topology TopologicalSpace Set ContinuousLinearMap TauCeti
open scoped ENNReal NNReal InnerProductSpace Convolution

local instance instFactTwoPiPosFourier : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: $L^2(0, 2\pi)$ Fourier Coefficients, Parseval, and Nemytskii Bridge -/

private lemma openIntervalI_eq_mk : openIntervalI = ⟨Set.Ioo 0 (2 * Real.pi), isOpen_Ioo⟩ :=
  SetLike.ext' coe_openIntervalI

private lemma restrict_openIntervalI_eq_Ioc :
    (volume : Measure ℝ).restrict (openIntervalI : Set ℝ) =
      (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)) := by
  rw [coe_openIntervalI]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

private lemma restrict_intervalI_eq_openIntervalI :
    (volume : Measure ℝ).restrict IntervalI =
      (volume : Measure ℝ).restrict (openIntervalI : Set ℝ) := by
  rw [coe_openIntervalI]; exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

private instance instIsFiniteMeasureOpenIntervalIFourier :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) := by
  have hfin : Fact ((volume : Measure ℝ) (openIntervalI : Set ℝ) < ⊤) :=
    ⟨by rw [coe_openIntervalI, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

private lemma ae_mem_intervalI_openIntervalI :
    ∀ᵐ x : ℝ ∂((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)), x ∈ IntervalI :=
  (ae_restrict_mem openIntervalI.isOpen.measurableSet).mono fun _ hx ↦ by
    rw [coe_openIntervalI] at hx; exact Set.Ioo_subset_Icc_self hx

/-- Discrete Fourier coefficient $f_n = \frac{1}{\sqrt{2\pi}} \int_0^{2\pi} e^{-inx} f(x)\,dx$
for $f \in L^2(0, 2\pi)$. -/
def intervalLpFourierCoeff
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) : ℂ :=
  intervalFourierCoeff f n

theorem intervalLpFourierCoeff_def
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    intervalLpFourierCoeff f n = intervalFourierCoeff f n := by rfl

/-- Functions agreeing almost everywhere on $(0, 2\pi)$ have identical `intervalFourierCoeff`s. -/
theorem intervalFourierCoeff_congr_ae {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (openIntervalI : Set ℝ)] g) (n : ℤ) :
    intervalFourierCoeff f n = intervalFourierCoeff g n := by
  rw [intervalFourierCoeff_def, intervalFourierCoeff_def]; congr 1
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_openIntervalI_eq_Ioc]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- `intervalLpFourierCoeff` on `MemLp.toLp` agrees with `intervalFourierCoeff`. -/
theorem intervalLpFourierCoeff_toLp {g : ℝ → ℝ}
    (hg : MemLp g 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    intervalLpFourierCoeff (hg.toLp g) n = intervalFourierCoeff g n :=
  intervalFourierCoeff_congr_ae hg.coeFn_toLp n

private lemma intervalIntegrable_lp_fourier
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * (f x : ℂ))
      volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.two_pi_pos.le]
  let g : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hg_int : IntegrableOn g (openIntervalI : Set ℝ) volume :=
    Complex.ofRealCLM.integrable_comp ((Lp.memLp f).integrable one_le_two)
  rw [coe_openIntervalI] at hg_int
  refine hg_int.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [show -(Complex.I * (n : ℂ) * (x : ℂ)) = ((-((n : ℝ) * x) : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem intervalLpFourierCoeff_zero (n : ℤ) : intervalLpFourierCoeff 0 n = 0 := by
  rw [intervalLpFourierCoeff_def, intervalFourierCoeff_congr_ae (Lp.coeFn_zero ℝ 2 _) n,
    intervalFourierCoeff_def]; simp

theorem intervalLpFourierCoeff_add
    (f₁ f₂ : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    intervalLpFourierCoeff (f₁ + f₂) n =
      intervalLpFourierCoeff f₁ n + intervalLpFourierCoeff f₂ n := by
  rw [intervalLpFourierCoeff_def, intervalFourierCoeff_congr_ae (Lp.coeFn_add f₁ f₂) n,
    intervalLpFourierCoeff_def, intervalLpFourierCoeff_def, intervalFourierCoeff_def,
    intervalFourierCoeff_def, intervalFourierCoeff_def, ← smul_add]; congr 1
  rw [← intervalIntegral.integral_add (intervalIntegrable_lp_fourier f₁ n)
    (intervalIntegrable_lp_fourier f₂ n)]
  exact intervalIntegral.integral_congr fun x _ ↦ by simp [Pi.add_apply, mul_add]

@[simp]
theorem intervalLpFourierCoeff_neg
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    intervalLpFourierCoeff (-f) n = -intervalLpFourierCoeff f n := by
  rw [intervalLpFourierCoeff_def, intervalFourierCoeff_congr_ae (Lp.coeFn_neg f) n,
    intervalLpFourierCoeff_def, intervalFourierCoeff_def, intervalFourierCoeff_def, ← smul_neg]
  congr 1; rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ by simp [Pi.neg_apply]

theorem intervalLpFourierCoeff_sub
    (f₁ f₂ : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    intervalLpFourierCoeff (f₁ - f₂) n =
      intervalLpFourierCoeff f₁ n - intervalLpFourierCoeff f₂ n := by
  rw [sub_eq_add_neg, intervalLpFourierCoeff_add, intervalLpFourierCoeff_neg, sub_eq_add_neg]

theorem intervalLpFourierCoeff_smul (c : ℝ)
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    intervalLpFourierCoeff (c • f) n = (c : ℂ) * intervalLpFourierCoeff f n := by
  rw [intervalLpFourierCoeff_def, intervalFourierCoeff_congr_ae (Lp.coeFn_smul c f) n,
    intervalLpFourierCoeff_def, intervalFourierCoeff_def, intervalFourierCoeff_def,
    Complex.real_smul, Complex.real_smul, mul_left_comm]; congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

/-- Conjugate symmetry $g_{-n} = \overline{g_n}$ of `intervalFourierCoeff` for real-valued
functions. -/
theorem intervalFourierCoeff_neg_freq (g : ℝ → ℝ) (n : ℤ) :
    intervalFourierCoeff g (-n) = star (intervalFourierCoeff g n) := by
  rw [intervalFourierCoeff_def, intervalFourierCoeff_def, Complex.real_smul, Complex.real_smul,
    Complex.star_def, map_mul, Complex.conj_ofReal]; congr 1
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change _ = (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ) (∫ x in Set.Ioc 0 (2 * Real.pi),
    Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * (g x : ℂ))
  rw [← (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change _ = starRingEnd ℂ (Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * (g x : ℂ))
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]; simp [Complex.conj_I]

/-- Conjugate symmetry $f_{-n} = \overline{f_n}$ of `intervalLpFourierCoeff`. -/
theorem intervalLpFourierCoeff_neg_freq
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    intervalLpFourierCoeff f (-n) = star (intervalLpFourierCoeff f n) :=
  intervalFourierCoeff_neg_freq f n

/-- Conjugate symmetry $G_{-n} = \overline{G_n}$ of `intervalContFourierCoeff`. -/
theorem intervalContFourierCoeff_neg_freq (G : C(IntervalI, ℝ)) (n : ℤ) :
    intervalContFourierCoeff G (-n) = star (intervalContFourierCoeff G n) := by
  rw [intervalContFourierCoeff_def, intervalContFourierCoeff_def,
    intervalFourierCoeffOnI_def, intervalFourierCoeffOnI_def]
  exact intervalFourierCoeff_neg_freq (extendZeroIntervalI G) n

/-- Conjugate symmetry $\lambda_{a,b}(-n) = \overline{\lambda_{a,b}(n)}$ of `intervalSymbol`. -/
theorem intervalSymbol_neg_freq (a b : ℝ) (n : ℤ) :
    intervalSymbol a b (-n) = star (intervalSymbol a b n) := by
  rw [intervalSymbol_apply, intervalSymbol_apply, Complex.star_def]
  simp only [Int.cast_neg, Even.neg_pow (by decide : Even 4), map_sub, map_pow, map_mul,
    map_intCast, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma haarAddCircle_singleton_zero :
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) {0} = 0 := by
  have hvol : (volume : Measure (AddCircle (2 * Real.pi))) {0} = 0 := by
    rw [← Metric.closedBall_zero (x := (0 : AddCircle (2 * Real.pi))),
      AddCircle.volume_closedBall]
    simp [min_eq_right Real.two_pi_pos.le]
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, mul_eq_zero] at hvol
  exact hvol.resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'

private lemma liftIco_ae_eq_liftIoc (g : ℝ → ℂ) :
    AddCircle.liftIco (2 * Real.pi) 0 g =ᵐ[AddCircle.haarAddCircle]
      AddCircle.liftIoc (2 * Real.pi) 0 g := by
  have hae0 : ∀ᵐ z : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle, z ≠ 0 :=
    ae_iff.mpr (by simp)
  filter_upwards [hae0] with z hz
  let y : ℝ := (AddCircle.equivIoc (2 * Real.pi) 0 z : ℝ)
  have hzx : (y : AddCircle (2 * Real.pi)) = z := AddCircle.coe_equivIoc
  have hy_mem : y ∈ Set.Ioc 0 (0 + 2 * Real.pi) := (AddCircle.equivIoc (2 * Real.pi) 0 z).2
  rw [zero_add] at hy_mem
  have hy_ne : y ≠ 2 * Real.pi := fun hy ↦
    hz (by rw [hy, AddCircle.coe_period] at hzx; exact hzx.symm)
  rw [← hzx, AddCircle.liftIco_zero_coe_apply ⟨hy_mem.1.le, lt_of_le_of_ne hy_mem.2 hy_ne⟩,
    AddCircle.liftIoc_coe_apply ⟨hy_mem.1, by simpa using hy_mem.2⟩]

private lemma norm_sq_lp_eq_integral_openIntervalI
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) := by
  rw [← (norm_sq_eq_re_inner (𝕜 := ℝ) f).symm,
    L2.inner_def (𝕜 := ℝ) (E := ℝ)
      (μ := (volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) f f]
  simp only [RCLike.re_to_real]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq])

private lemma norm_sq_lp_haarAddCircle
    (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    ‖F‖ ^ 2 = ∫ z, ‖F z‖ ^ 2 ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  rw [← (norm_sq_eq_re_inner (𝕜 := ℂ) F).symm,
    L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := AddCircle.haarAddCircle (T := 2 * Real.pi)) F F]
  change Complex.reCLM (∫ z, ⟪F z, F z⟫_ℂ ∂AddCircle.haarAddCircle) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner F F)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    (norm_sq_eq_re_inner (𝕜 := ℂ) (F z)).symm)

/-- Parseval's identity on $L^2(0, 2\pi)$:
$\sum_{n \in \mathbb{Z}} |f_n|^2 = \|f\|_{L^2(0, 2\pi)}^2$. -/
theorem sum_norm_sq_intervalLpFourierCoeff
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) :
    HasSum (fun n : ℤ ↦ ‖intervalLpFourierCoeff f n‖ ^ 2) (‖f‖ ^ 2) := by
  let fC : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hfC_mem : MemLp fC 2 (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi))) := by
    rw [zero_add, ← restrict_openIntervalI_eq_Ioc]
    exact Complex.ofRealCLM.comp_memLp' (Lp.memLp f)
  have hlift_mem : MemLp (AddCircle.liftIoc (2 * Real.pi) 0 fC) 2
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    memLp_haarAddCircle_iff.mpr hfC_mem.memLp_liftIoc
  let F_lp : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    hlift_mem.toLp (AddCircle.liftIoc (2 * Real.pi) 0 fC)
  have ha_sum : HasSum (fun n : ℤ ↦ ‖fourierCoeff F_lp n‖ ^ 2) (‖F_lp‖ ^ 2) := by
    have h0 := CircleSobolev.hasSum_norm_sq ((CircleSobolev.toLpₗᵢ (2 * Real.pi)).symm F_lp)
    simpa only [mul_zero, CircleSobolev.weight_zero_left, one_mul,
      CircleSobolev.coeff_toLpₗᵢ_symm, LinearIsometryEquiv.norm_map] using h0
  have hcoeff (n : ℤ) :
      ‖intervalLpFourierCoeff f n‖ ^ 2 = (2 * Real.pi) * ‖fourierCoeff F_lp n‖ ^ 2 := by
    have hl : (fun z : AddCircle (2 * Real.pi) ↦
        ((AddCircle.liftIco (2 * Real.pi) 0 f z : ℝ) : ℂ)) =
        AddCircle.liftIco (2 * Real.pi) 0 fC := rfl
    rw [intervalLpFourierCoeff_def, intervalFourierCoeff_eq_fourierCoeff, hl,
      congr_fun (fourierCoeff_congr_ae
        ((liftIco_ae_eq_liftIoc fC).trans hlift_mem.coeFn_toLp.symm)) n,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt Real.two_pi_pos.le]
  have hnorm : (2 * Real.pi) * ‖F_lp‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_lp_haarAddCircle F_lp, norm_sq_lp_eq_integral_openIntervalI f]
    have hint_ae : ∫ z, ‖F_lp z‖ ^ 2 ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) =
        ∫ z, AddCircle.liftIoc (2 * Real.pi) 0 (fun x ↦ ‖f x‖ ^ 2) z
          ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
      integral_congr_ae (hlift_mem.coeFn_toLp.mono fun z hz ↦ by
        dsimp only [F_lp]; rw [hz]
        change ‖fC (AddCircle.equivIoc (2 * Real.pi) 0 z : ℝ)‖ ^ 2 = _
        simp [fC]; rfl)
    rw [hint_ae, AddCircle.integral_haarAddCircle, smul_eq_mul,
      AddCircle.integral_liftIoc_eq_intervalIntegral, zero_add,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_openIntervalI_eq_Ioc,
      ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  simpa only [← hcoeff, hnorm] using ha_sum.mul_left (2 * Real.pi)

/-- Summability of squared Fourier coefficient norms for $f \in L^2(0, 2\pi)$. -/
theorem summable_norm_sq_intervalLpFourierCoeff
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) :
    Summable fun n : ℤ ↦ ‖intervalLpFourierCoeff f n‖ ^ 2 :=
  (sum_norm_sq_intervalLpFourierCoeff f).summable

/-- Series form of Parseval's identity
$\sum'_{n \in \mathbb{Z}} |f_n|^2 = \|f\|_{L^2(0, 2\pi)}^2$. -/
theorem tsum_norm_sq_intervalLpFourierCoeff
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) :
    (∑' n : ℤ, ‖intervalLpFourierCoeff f n‖ ^ 2) = ‖f‖ ^ 2 :=
  (sum_norm_sq_intervalLpFourierCoeff f).tsum_eq

/-- Single-mode $L^2(0, 2\pi)$ bound $|f_n| \le \|f\|_{L^2(0, 2\pi)}$. -/
theorem norm_intervalLpFourierCoeff_le
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    ‖intervalLpFourierCoeff f n‖ ≤ ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  refine hasSum_le (fun k ↦ ?_) (hasSum_ite_eq n (‖intervalLpFourierCoeff f n‖ ^ 2))
    (sum_norm_sq_intervalLpFourierCoeff f)
  split_ifs with h
  · subst h; exact le_rfl
  · exact sq_nonneg _

/-- Uniqueness of Fourier coefficients in $L^2(0, 2\pi)$. -/
theorem intervalLpFourierCoeff_injective : Function.Injective intervalLpFourierCoeff := by
  intro f₁ f₂ h
  have hsub : ∀ n : ℤ, intervalLpFourierCoeff (f₁ - f₂) n = 0 := fun n ↦ by
    rw [intervalLpFourierCoeff_sub, congr_fun h n, sub_self]
  have hsq : ‖f₁ - f₂‖ ^ 2 = 0 := by
    rw [← tsum_norm_sq_intervalLpFourierCoeff (f₁ - f₂)]; simp [hsub]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma measurePreserving_intervalI_coe :
    MeasurePreserving (Subtype.val : IntervalI → ℝ) intervalMeasure
      ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) := by
  rw [← restrict_intervalI_eq_openIntervalI, intervalMeasure_def]
  exact measurePreserving_subtype_coe measurableSet_Icc

private lemma memLp_extendZeroIntervalI {g : IntervalI → ℝ} {p : ℝ≥0∞}
    (hg : MemLp g p intervalMeasure) :
    MemLp (extendZeroIntervalI g) p ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) := by
  have hemb : MeasurableEmbedding (Subtype.val : IntervalI → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [← measurePreserving_intervalI_coe.map_eq, hemb.memLp_map_measure_iff]
  simpa only [Function.comp_def, extendZeroIntervalI_coe] using hg

/-- Under `IsCaratheodoryLipschitz`, the Nemytskii composition $y \mapsto F(v(y), y)$ on $I$
belongs to $L^2(I)$ for every $v \in W^{4,2}(0, 2\pi)$. -/
theorem memLp_intervalNemytskii {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    MemLp (fun y : IntervalI ↦ F (wkpDerivL openIntervalI 0 v y) y) 2 intervalMeasure :=
  memLp_nemytskii_of_caratheodoryLipschitz hF
    ((Lp.memLp (wkpDerivL openIntervalI 0 v)).comp_measurePreserving
      measurePreserving_intervalI_coe)

/-- Bundled Nemytskii superposition map sending $v \in W^{4,2}(0, 2\pi)$ to
$F(v(\cdot), \cdot) \in L^2(0, 2\pi)$. -/
def intervalNemytskiiLp {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) :=
  (memLp_extendZeroIntervalI (memLp_intervalNemytskii hF v)).toLp
    (extendZeroIntervalI fun y : IntervalI ↦ F (wkpDerivL openIntervalI 0 v y) y)

theorem coeFn_intervalNemytskiiLp {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    (intervalNemytskiiLp hF v : ℝ → ℝ) =ᵐ[volume.restrict (openIntervalI : Set ℝ)]
      extendZeroIntervalI fun y : IntervalI ↦ F (wkpDerivL openIntervalI 0 v y) y :=
  (memLp_extendZeroIntervalI (memLp_intervalNemytskii hF v)).coeFn_toLp

/-- $L^2(0, 2\pi)$ Lipschitz bound for `intervalNemytskiiLp`. -/
theorem norm_intervalNemytskiiLp_sub_le {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ}
    {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v₁ v₂ : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    ‖intervalNemytskiiLp hF v₁ - intervalNemytskiiLp hF v₂‖ ≤
      l * ‖wkpDerivL openIntervalI 0 v₁ - wkpDerivL openIntervalI 0 v₂‖ := by
  have hF' := isCaratheodoryLipschitz_iff.mp hF
  have hl_pos : 0 < l := hF'.2.2.2.2.2.2.1
  have hlip := hF'.2.2.2.2.2.2.2
  set w₁ := wkpDerivL openIntervalI 0 v₁
  set w₂ := wkpDerivL openIntervalI 0 v₂
  rw [Lp.norm_def, Lp.norm_def]
  have hae : ∀ᵐ x ∂((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)),
      ‖(intervalNemytskiiLp hF v₁ - intervalNemytskiiLp hF v₂ : Lp ℝ 2 _) x‖ ≤
        ‖(l • (w₁ - w₂) : Lp ℝ 2 _) x‖ := by
    filter_upwards [Lp.coeFn_sub (intervalNemytskiiLp hF v₁) (intervalNemytskiiLp hF v₂),
      coeFn_intervalNemytskiiLp hF v₁, coeFn_intervalNemytskiiLp hF v₂,
      Lp.coeFn_smul l (w₁ - w₂), Lp.coeFn_sub w₁ w₂, ae_mem_intervalI_openIntervalI]
      with x hxsub hx1 hx2 hxsmul hxwsub hxI
    rw [hxsub, Pi.sub_apply, hx1, hx2, extendZeroIntervalI_of_mem _ hxI,
      extendZeroIntervalI_of_mem _ hxI, hxsmul, Pi.smul_apply, hxwsub, Pi.sub_apply,
      smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hl_pos]
    exact hlip (w₁ x) (w₂ x) ⟨x, hxI⟩
  have he := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable _) hae
  calc (eLpNorm (intervalNemytskiiLp hF v₁ - intervalNemytskiiLp hF v₂) 2 _).toReal
      ≤ (eLpNorm (l • (w₁ - w₂) : Lp ℝ 2 _) 2 _).toReal :=
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) he
    _ = ‖(l • (w₁ - w₂) : Lp ℝ 2 _)‖ := (Lp.norm_def _).symm
    _ = l * ‖w₁ - w₂‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl_pos, Lp.norm_def]

/-- Fourier coefficients of `intervalNemytskiiLp hF v` agree with `intervalFourierCoeffOnI`. -/
theorem intervalLpFourierCoeff_intervalNemytskiiLp
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (n : ℤ) :
    intervalLpFourierCoeff (intervalNemytskiiLp hF v) n =
      intervalFourierCoeffOnI (fun y : IntervalI ↦ F (wkpDerivL openIntervalI 0 v y) y) n := by
  rw [intervalLpFourierCoeff_def, intervalFourierCoeffOnI_def]
  exact intervalFourierCoeff_congr_ae (coeFn_intervalNemytskiiLp hF v) n

/-- At $v = 0$, the $n$-th Fourier coefficient of `intervalNemytskiiLp hF 0` equals
$F(0, x)_n$. -/
theorem intervalLpFourierCoeff_intervalNemytskiiLp_zero
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) (n : ℤ) :
    intervalLpFourierCoeff (intervalNemytskiiLp hF 0) n =
      intervalFourierCoeffOnI (F 0) n := by
  rw [intervalLpFourierCoeff_def, intervalFourierCoeffOnI_def]
  refine intervalFourierCoeff_congr_ae ?_ n
  have hz : (wkpDerivL openIntervalI 0 (0 : Wkp (volume : Measure ℝ) openIntervalI 2 4) : ℝ → ℝ)
      =ᵐ[volume.restrict (openIntervalI : Set ℝ)] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [coeFn_intervalNemytskiiLp hF 0, hz, ae_mem_intervalI_openIntervalI]
    with x hx hzx hxI
  rw [hx, extendZeroIntervalI_of_mem _ hxI, extendZeroIntervalI_of_mem _ hxI]
  change F (wkpDerivL openIntervalI 0 (0 : Wkp _ openIntervalI 2 4) x) ⟨x, hxI⟩ = F 0 ⟨x, hxI⟩
  rw [hzx, Pi.zero_apply]

/-! ### Section 2: Periodic Sobolev Fourier Calculus, Kernel Triviality, and Synthesis -/

/-- Value injectivity: an element of $W^{4,2}(\Omega)$ is uniquely determined by
`wkpDerivL Ω 0 u`. -/
theorem wkpDerivL_zero_injective (Ω : Opens ℝ) : Function.Injective (wkpDerivL Ω 0) := by
  intro u₁ u₂ h; apply Wkp.ext 4; rwa [← wkpDerivL_zero_apply, ← wkpDerivL_zero_apply]

private lemma intervalLpFourierCoeff_wkpDerivL_step
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4}
    (hu : u ∈ periodicH4Submodule) (j : Fin 4) (n : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI j.succ u) n =
      (Complex.I * (n : ℂ)) *
        intervalLpFourierCoeff (wkpDerivL openIntervalI j.castSucc u) n := by
  obtain ⟨v, hv_cont, hae, hv_per⟩ := mem_periodicH4Submodule_iff.mp hu j
  let u₀ : ℝ → ℝ := wkpDerivL openIntervalI j.castSucc u
  let u₁ : ℝ → ℝ := wkpDerivL openIntervalI j.succ u
  have hw : HasWeakLineDerivOn volume openIntervalI u₀ u₁ 1 :=
    hasWeakLineDerivOn_wkpDerivL openIntervalI j u
  rw [openIntervalI_eq_mk] at hw
  have hu'_int : IntegrableOn u₁ (Set.Ioo 0 (2 * Real.pi)) volume := by
    have h1 : IntegrableOn u₁ (openIntervalI : Set ℝ) volume :=
      (Lp.memLp (wkpDerivL openIntervalI j.succ u)).integrable one_le_two
    rwa [coe_openIntervalI] at h1
  let φc : ℝ → ℝ := fun x ↦ Real.cos ((n : ℝ) * x)
  let φs : ℝ → ℝ := fun x ↦ Real.sin ((n : ℝ) * x)
  have hφc_deriv (x : ℝ) : deriv φc x = -Real.sin ((n : ℝ) * x) * (n : ℝ) := by
    simpa [φc] using (((hasDerivAt_id x).const_mul (n : ℝ)).cos).deriv
  have hφs_deriv (x : ℝ) : deriv φs x = Real.cos ((n : ℝ) * x) * (n : ℝ) := by
    simpa [φs] using (((hasDerivAt_id x).const_mul (n : ℝ)).sin).deriv
  have hφc_per : φc (2 * Real.pi) = φc 0 := by simp [φc]
  have hφs_per : φs (2 * Real.pi) = φs 0 := by
    have h := Real.sin_add_int_mul_two_pi 0 n
    rw [zero_add, Real.sin_zero] at h
    simp [φs, h]
  have hibp_c := hw.integral_deriv_smul_eq_sub hu'_int hv_cont hae Real.two_pi_pos.le
    (by fun_prop : ContDiff ℝ 1 φc)
  have hibp_s := hw.integral_deriv_smul_eq_sub hu'_int hv_cont hae Real.two_pi_pos.le
    (by fun_prop : ContDiff ℝ 1 φs)
  rw [hφc_per, ← hv_per, sub_self, zero_sub] at hibp_c
  rw [hφs_per, ← hv_per, sub_self, zero_sub] at hibp_s
  have hae_oc : u₀ =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] v := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hc_lhs : (∫ t in (0 : ℝ)..(2 * Real.pi), deriv φc t • v t) =
      -(n : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * t) * u₀ t := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_congr_ae (hae_oc.mono fun t ht ↦ by
      dsimp only; rw [hφc_deriv, smul_eq_mul, ht]; ring)
  have hs_lhs : (∫ t in (0 : ℝ)..(2 * Real.pi), deriv φs t • v t) =
      (n : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t) * u₀ t := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_congr_ae (hae_oc.mono fun t ht ↦ by
      dsimp only; rw [hφs_deriv, smul_eq_mul, ht]; ring)
  rw [hc_lhs] at hibp_c; rw [hs_lhs] at hibp_s
  have hdecomp (w : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) :
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * (w x : ℂ)) =
      ((∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * x) * w x : ℝ) : ℂ) -
        Complex.I * ((∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * x) * w x : ℝ) : ℂ) := by
    let gw : ℝ → ℝ := w
    have hw_int : IntervalIntegrable gw volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.two_pi_pos.le]
      have h1 : IntegrableOn gw (openIntervalI : Set ℝ) volume :=
        (Lp.memLp w).integrable one_le_two
      rwa [coe_openIntervalI] at h1
    have hwc : IntervalIntegrable (fun x ↦ Real.cos ((n : ℝ) * x) * gw x)
        volume 0 (2 * Real.pi) :=
      hw_int.continuousOn_mul (by fun_prop)
    have hws : IntervalIntegrable (fun x ↦ Real.sin ((n : ℝ) * x) * gw x)
        volume 0 (2 * Real.pi) :=
      hw_int.continuousOn_mul (by fun_prop)
    have hwc_c : IntervalIntegrable (fun x ↦ ((Real.cos ((n : ℝ) * x) * gw x : ℝ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ⟨Complex.ofRealCLM.integrable_comp hwc.1, Complex.ofRealCLM.integrable_comp hwc.2⟩
    have hws_c : IntervalIntegrable (fun x ↦ ((Real.sin ((n : ℝ) * x) * gw x : ℝ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ⟨Complex.ofRealCLM.integrable_comp hws.1, Complex.ofRealCLM.integrable_comp hws.2⟩
    have hexp (x : ℝ) : Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * (w x : ℂ) =
        ((Real.cos ((n : ℝ) * x) * gw x : ℝ) : ℂ) -
          Complex.I * ((Real.sin ((n : ℝ) * x) * gw x : ℝ) : ℂ) := by
      rw [show -(Complex.I * (n : ℂ) * (x : ℂ)) = ((-((n : ℝ) * x) : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]; dsimp [gw]; ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_sub hwc_c (hws_c.const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  rw [intervalLpFourierCoeff_def, intervalLpFourierCoeff_def, intervalFourierCoeff_def,
    intervalFourierCoeff_def, Complex.real_smul, Complex.real_smul, mul_left_comm]; congr 1
  rw [hdecomp (wkpDerivL openIntervalI j.succ u), hdecomp (wkpDerivL openIntervalI j.castSucc u)]
  have hc_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * x) * u₁ x) =
      (n : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * x) * u₀ x := by
    simp only [φc, smul_eq_mul] at hibp_c; linarith
  have hs_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * x) * u₁ x) =
      -((n : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * x) * u₀ x) := by
    simp only [φs, smul_eq_mul] at hibp_s; linarith
  change ((∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * x) * u₁ x : ℝ) : ℂ) -
      Complex.I * ((∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * x) * u₁ x : ℝ) : ℂ) =
    Complex.I * (n : ℂ) *
      (((∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * x) * u₀ x : ℝ) : ℂ) -
        Complex.I * ((∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * x) * u₀ x : ℝ) : ℂ))
  rw [hc_eq, hs_eq]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Periodic weak-derivative Fourier identity: for $u \in H^4(I)$ and $j \in \{0, \dots, 4\}$,
$(u^{(j)})_n = (i n)^j u_n$. -/
theorem intervalLpFourierCoeff_wkpDerivL
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4}
    (hu : u ∈ periodicH4Submodule) (j : Fin 5) (n : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI j u) n =
      (Complex.I * (n : ℂ)) ^ (j : ℕ) *
        intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n := by
  have h01 : intervalLpFourierCoeff (wkpDerivL openIntervalI 1 u) n =
      (Complex.I * (n : ℂ)) * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n :=
    intervalLpFourierCoeff_wkpDerivL_step hu 0 n
  have h12 : intervalLpFourierCoeff (wkpDerivL openIntervalI 2 u) n =
      (Complex.I * (n : ℂ)) * intervalLpFourierCoeff (wkpDerivL openIntervalI 1 u) n :=
    intervalLpFourierCoeff_wkpDerivL_step hu 1 n
  have h23 : intervalLpFourierCoeff (wkpDerivL openIntervalI 3 u) n =
      (Complex.I * (n : ℂ)) * intervalLpFourierCoeff (wkpDerivL openIntervalI 2 u) n :=
    intervalLpFourierCoeff_wkpDerivL_step hu 2 n
  have h34 : intervalLpFourierCoeff (wkpDerivL openIntervalI 4 u) n =
      (Complex.I * (n : ℂ)) * intervalLpFourierCoeff (wkpDerivL openIntervalI 3 u) n :=
    intervalLpFourierCoeff_wkpDerivL_step hu 3 n
  fin_cases j
  · simp
  · change intervalLpFourierCoeff (wkpDerivL openIntervalI 1 u) n =
      (Complex.I * (n : ℂ)) ^ 1 * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n
    rw [pow_one]; exact h01
  · change intervalLpFourierCoeff (wkpDerivL openIntervalI 2 u) n =
      (Complex.I * (n : ℂ)) ^ 2 * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n
    rw [h12, h01]; ring
  · change intervalLpFourierCoeff (wkpDerivL openIntervalI 3 u) n =
      (Complex.I * (n : ℂ)) ^ 3 * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n
    rw [h23, h12, h01]; ring
  · change intervalLpFourierCoeff (wkpDerivL openIntervalI 4 u) n =
      (Complex.I * (n : ℂ)) ^ 4 * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n
    rw [h34, h23, h12, h01]; ring

/-- Fourth-derivative Fourier identity $(u^{(4)})_n = n^4 u_n$ for $u \in H^4(I)$. -/
theorem intervalLpFourierCoeff_wkpDerivL_four
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4}
    (hu : u ∈ periodicH4Submodule) (n : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI 4 u) n =
      (n : ℂ) ^ 4 * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n := by
  have h4 := intervalLpFourierCoeff_wkpDerivL hu 4 n
  change intervalLpFourierCoeff (wkpDerivL openIntervalI 4 u) n =
    (Complex.I * (n : ℂ)) ^ 4 * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n at h4
  rw [h4, mul_pow, Complex.I_pow_four, one_mul]

/-- Eigenvalue symbol identity $(\mathcal{L}_{a,b} u)_n = (n^4 - a - i b n) u_n$ for
$u \in H^4(I)$. -/
theorem intervalLpFourierCoeff_biLaplacianTransportOp (a b : ℝ)
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4}
    (hu : u ∈ periodicH4Submodule) (n : ℤ) :
    intervalLpFourierCoeff (intervalBiLaplacianTransportOp a b u) n =
      intervalSymbol a b n * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n := by
  have h1 := intervalLpFourierCoeff_wkpDerivL hu 1 n
  change intervalLpFourierCoeff (wkpDerivL openIntervalI 1 u) n =
    (Complex.I * (n : ℂ)) ^ 1 * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n at h1
  rw [intervalBiLaplacianTransportOp_apply, intervalLpFourierCoeff_sub,
    intervalLpFourierCoeff_sub, intervalLpFourierCoeff_smul, intervalLpFourierCoeff_smul,
    intervalLpFourierCoeff_wkpDerivL_four hu n, h1, intervalSymbol_apply]; ring

/-- Zero-frequency Fourier coefficient formula for $f \in L^2(0, 2\pi)$. -/
theorem intervalLpFourierCoeff_zero_freq
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) :
    intervalLpFourierCoeff f 0 =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) •
        ((∫ x in (0 : ℝ)..(2 * Real.pi), f x : ℝ) : ℂ) := by
  rw [intervalLpFourierCoeff_def, intervalFourierCoeff_def]; congr 1
  simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  exact intervalIntegral.integral_ofReal

/-- Fourier characterization of $H^4_0(I)$: $u \in H^4_0(I)$ if and only if $u \in H^4(I)$ and
its zero-mode Fourier coefficient vanishes. -/
theorem mem_periodicH4ZeroMeanSubmodule_iff_fourierCoeff_zero
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} :
    u ∈ periodicH4ZeroMeanSubmodule ↔
      u ∈ periodicH4Submodule ∧ intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) 0 = 0 := by
  rw [mem_periodicH4ZeroMeanSubmodule_iff, intervalLpFourierCoeff_zero_freq, smul_eq_zero,
    or_iff_right (inv_ne_zero (Real.sqrt_pos.mpr Real.two_pi_pos).ne'), Complex.ofReal_eq_zero]

/-- For $u \in H^4(I)$, membership in $H^4_0(I)$ is equivalent to $u_0 = 0$. -/
theorem mem_periodicH4ZeroMeanSubmodule_of_periodic
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hu : u ∈ periodicH4Submodule) :
    u ∈ periodicH4ZeroMeanSubmodule ↔
      intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) 0 = 0 := by
  rw [mem_periodicH4ZeroMeanSubmodule_iff_fourierCoeff_zero, and_iff_right hu]

/-- Triviality of the kernel of $\mathcal{L}_{a,b}$ on $H^4(I)$ when $a > 0$ and $b \ne 0$. -/
theorem intervalBiLaplacianTransportOp_eq_zero_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hu : u ∈ periodicH4Submodule)
    (hL : intervalBiLaplacianTransportOp a b u = 0) : u = 0 := by
  have hcoeff : intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) =
      intervalLpFourierCoeff 0 := by
    ext n
    have hmul : intervalSymbol a b n * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n =
        0 := by
      rw [← intervalLpFourierCoeff_biLaplacianTransportOp a b hu n, hL,
        intervalLpFourierCoeff_zero]
    rw [intervalLpFourierCoeff_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (intervalSymbol_ne_zero_of_pos ha hb n)
  exact wkpDerivL_zero_injective openIntervalI
    ((intervalLpFourierCoeff_injective hcoeff).trans (map_zero _).symm)

/-- Injectivity of $\mathcal{L}_{a,b}$ on $H^4(I)$ when $a > 0$ and $b \ne 0$. -/
theorem intervalBiLaplacianTransportOp_injOn_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    Set.InjOn (intervalBiLaplacianTransportOp a b) periodicH4Submodule := fun u₁ hu₁ u₂ hu₂ h ↦
  sub_eq_zero.mp (intervalBiLaplacianTransportOp_eq_zero_of_pos ha hb
    (periodicH4Submodule.sub_mem hu₁ hu₂) (by rw [map_sub, h, sub_self]))

/-- Triviality of the kernel of $\mathcal{L}_{0,b} = \frac{d^4}{dx^4} - b \frac{d}{dx}$ on the
zero-mean periodic subspace $H^4_0(I)$ when $b \ne 0$. -/
theorem intervalBiLaplacianTransportOp_zero_eq_zero_of_zeroMean {b : ℝ} (hb : b ≠ 0)
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hu : u ∈ periodicH4ZeroMeanSubmodule)
    (hL : intervalBiLaplacianTransportOp 0 b u = 0) : u = 0 := by
  obtain ⟨hu_per, hu0_freq⟩ := mem_periodicH4ZeroMeanSubmodule_iff_fourierCoeff_zero.mp hu
  have hcoeff : intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) =
      intervalLpFourierCoeff 0 := by
    ext n; rw [intervalLpFourierCoeff_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · exact hu0_freq
    · have hmul : intervalSymbol 0 b n *
          intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n = 0 := by
        rw [← intervalLpFourierCoeff_biLaplacianTransportOp 0 b hu_per n, hL,
          intervalLpFourierCoeff_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (intervalSymbol_ne_zero_of_ne_zero 0 hb hn)
  exact wkpDerivL_zero_injective openIntervalI
    ((intervalLpFourierCoeff_injective hcoeff).trans (map_zero _).symm)

/-- Injectivity of $\mathcal{L}_{0,b}$ on the zero-mean periodic subspace $H^4_0(I)$ when
$b \ne 0$. -/
theorem intervalBiLaplacianTransportOp_zero_injOn_zeroMean {b : ℝ} (hb : b ≠ 0) :
    Set.InjOn (intervalBiLaplacianTransportOp 0 b) periodicH4ZeroMeanSubmodule :=
  fun u₁ hu₁ u₂ hu₂ h ↦ sub_eq_zero.mp (intervalBiLaplacianTransportOp_zero_eq_zero_of_zeroMean hb
    (periodicH4ZeroMeanSubmodule.sub_mem hu₁ hu₂) (by rw [map_sub, h, sub_self]))

private lemma pow_two_mul_le_one_add_pow_eight (j : Fin 5) (p : ℝ) :
    p ^ (2 * (j : ℕ)) ≤ 1 + p ^ 8 := by
  have heq : p ^ (2 * (j : ℕ)) = (p ^ 2) ^ (j : ℕ) := pow_mul p 2 (j : ℕ)
  have hp8 : (p ^ 2) ^ 4 = p ^ 8 := by ring
  rw [heq]
  by_cases h1 : p ^ 2 ≤ 1
  · have hp8_nn : 0 ≤ p ^ 8 := by rw [← hp8]; positivity
    linarith [pow_le_one₀ (n := (j : ℕ)) (sq_nonneg p) h1]
  · push Not at h1; linarith [pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp j.isLt)]

/-- Every weak derivative of order $j \in \{0, \dots, 4\}$ of $u \in H^4(I)$ is controlled in
$L^2(0, 2\pi)$ by `h4IntervalGraphNorm u`. -/
theorem norm_wkpDerivL_le_h4IntervalGraphNorm
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hu : u ∈ periodicH4Submodule) (j : Fin 5) :
    ‖wkpDerivL openIntervalI j u‖ ≤ h4IntervalGraphNorm u := by
  refine (sq_le_sq₀ (norm_nonneg _) (h4IntervalGraphNorm_nonneg u)).mp ?_
  rw [h4IntervalGraphNorm_sq]
  refine hasSum_le (fun n ↦ ?_) (sum_norm_sq_intervalLpFourierCoeff (wkpDerivL openIntervalI j u))
    ((sum_norm_sq_intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u)).add
      (sum_norm_sq_intervalLpFourierCoeff (wkpDerivL openIntervalI 4 u)))
  rw [intervalLpFourierCoeff_wkpDerivL hu j n, intervalLpFourierCoeff_wkpDerivL_four hu n,
    norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, norm_mul,
    norm_pow, Complex.norm_intCast]
  have hj_eq :
      (|(n : ℝ)| ^ (j : ℕ) * ‖intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n‖) ^ 2 =
        (n : ℝ) ^ (2 * (j : ℕ)) *
          ‖intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) 2, pow_mul, sq_abs, ← pow_mul]
  have h4_eq : (|(n : ℝ)| ^ 4 * ‖intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n‖) ^ 2 =
      (n : ℝ) ^ 8 * ‖intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, show 4 * 2 = 2 * 4 by norm_num, pow_mul, sq_abs]; ring
  rw [hj_eq, h4_eq]
  nlinarith [pow_two_mul_le_one_add_pow_eight j (n : ℝ),
    sq_nonneg ‖intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n‖]

/-- Graph-norm equivalence on $H^4(I)$: $\|u\|_{W^{4,2}(0, 2\pi)} \le 2 \|u\|_{H^4(I)}$. -/
theorem norm_le_two_mul_h4IntervalGraphNorm
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hu : u ∈ periodicH4Submodule) :
    ‖u‖ ≤ 2 * h4IntervalGraphNorm u := by
  refine (sq_le_sq₀ (norm_nonneg u)
    (mul_nonneg (by norm_num) (h4IntervalGraphNorm_nonneg u))).mp ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_wkpDerivL_le_h4IntervalGraphNorm hu 1) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_wkpDerivL_le_h4IntervalGraphNorm hu 2) 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_wkpDerivL_le_h4IntervalGraphNorm hu 3) 2
  have h04 := (h4IntervalGraphNorm_sq u).symm
  rw [norm_sq_wkp_four_eq, Fin.sum_univ_five]; linarith

/-- Convergence in $H^4(I)$ under the $W^{4,2}(0, 2\pi)$ norm is equivalent to convergence in
`h4IntervalGraphNorm`. -/
theorem tendsto_periodicH4_iff_graphNorm {ι : Type*} {l : Filter ι}
    {u_seq : ι → Wkp (volume : Measure ℝ) openIntervalI 2 4}
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4}
    (hu_seq : ∀ m, u_seq m ∈ periodicH4Submodule) (hu : u ∈ periodicH4Submodule) :
    Tendsto u_seq l (nhds u) ↔
      Tendsto (fun m ↦ h4IntervalGraphNorm (u_seq m - u)) l (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h ↦ squeeze_zero (fun _ ↦ h4IntervalGraphNorm_nonneg _)
      (fun _ ↦ h4IntervalGraphNorm_le_norm _) h, fun h ↦ ?_⟩
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_le_two_mul_h4IntervalGraphNorm (periodicH4Submodule.sub_mem (hu_seq m) hu))
    (by simpa using h.const_mul 2)

/-! #### Inverse Fourier synthesis on $H^4(I)$ -/

private def trigPartialFun (c : ℤ → ℂ) (N : ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (Complex.I * (n : ℂ)) ^ j * c n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))).re

private lemma continuous_trigPartialFun (c : ℤ → ℂ) (N : ℕ) (j : ℕ) :
    Continuous (trigPartialFun c N j) := by unfold trigPartialFun; fun_prop

private lemma hasDerivAt_trigPartialFun (c : ℤ → ℂ) (N : ℕ) (j : ℕ) (x : ℝ) :
    HasDerivAt (trigPartialFun c N j) (trigPartialFun c N (j + 1) x) x := by
  unfold trigPartialFun
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (Complex.I * (n : ℂ)) ^ j * c n * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)))
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (Complex.I * (n : ℂ)) ^ (j + 1) * c n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)))
      x := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)))
        (Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * (Complex.I * (n : ℂ))) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (n : ℂ) * (y : ℂ))
          (Complex.I * (n : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)).const_mul
          (Complex.I * (n : ℂ))
      exact hlin.cexp
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      hexp.const_mul ((Complex.I * (n : ℂ)) ^ j * c n)
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hsum).const_mul (Real.sqrt (2 * Real.pi))⁻¹

private lemma trigPartialFun_periodic_endpoints (c : ℤ → ℂ) (N : ℕ) (j : ℕ) :
    trigPartialFun c N j 0 = trigPartialFun c N j (2 * Real.pi) := by
  unfold trigPartialFun; congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp : Complex.exp (Complex.I * (n : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
    rw [show Complex.I * (n : ℂ) * (2 * (Real.pi : ℂ)) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  push_cast; rw [mul_zero, Complex.exp_zero, hexp]

private lemma memLp_of_continuous_openIntervalI {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := IntervalI) hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable M
    (ae_mem_intervalI_openIntervalI.mono fun x hx ↦ hM x hx)

private def trigPartialWkp (c : ℤ → ℂ) (N : ℕ) :
    Wkp (volume : Measure ℝ) openIntervalI 2 4 :=
  wkpFourOfChain openIntervalI
    (fun j ↦ (memLp_of_continuous_openIntervalI (continuous_trigPartialFun c N j)).toLp
      (trigPartialFun c N j))
    fun j ↦ by
      have hae0 := (memLp_of_continuous_openIntervalI
        (continuous_trigPartialFun c N j.castSucc)).coeFn_toLp
      have hae1 := (memLp_of_continuous_openIntervalI
        (continuous_trigPartialFun c N j.succ)).coeFn_toLp
      have hloc0 : LocallyIntegrableOn (trigPartialFun c N j.castSucc) openIntervalI volume :=
        (continuous_trigPartialFun c N j.castSucc).locallyIntegrable.locallyIntegrableOn _
      have hloc1 : LocallyIntegrableOn (trigPartialFun c N j.succ) openIntervalI volume :=
        (continuous_trigPartialFun c N j.succ).locallyIntegrable.locallyIntegrableOn _
      have hw : HasWeakLineDerivOn volume openIntervalI
          (trigPartialFun c N j.castSucc) (trigPartialFun c N j.succ) 1 := by
        refine hasWeakLineDerivOn_of_hasLineDerivAt hloc0 hloc1 fun x _ ↦ ?_
        have hd := (hasDerivAt_trigPartialFun c N j.castSucc x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Fin.val_succ,
          Fin.val_castSucc] using hd
      exact (hw.congr_ae hae0.symm).congr_ae_deriv hae1.symm

private lemma trigPartialWkp_mem_periodic (c : ℤ → ℂ) (N : ℕ) :
    trigPartialWkp c N ∈ periodicH4Submodule := by
  rw [mem_periodicH4Submodule_iff]; intro j
  refine ⟨trigPartialFun c N j.castSucc,
    (continuous_trigPartialFun c N j.castSucc).continuousOn, ?_,
    trigPartialFun_periodic_endpoints c N j.castSucc⟩
  rw [← coe_openIntervalI, trigPartialWkp, wkpDerivL_wkpFourOfChain]
  exact (memLp_of_continuous_openIntervalI
    (continuous_trigPartialFun c N j.castSucc)).coeFn_toLp

private lemma fourierCoeff_finset_sum_modes (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦
      ∑ n ∈ S, c n * (@fourier (2 * Real.pi) n z : ℂ)) k =
      if k ∈ S then c k else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fourierCoeff]
  | @insert m T hm ih =>
    have hf1 : Integrable (fun z : AddCircle (2 * Real.pi) ↦
        c m * (@fourier (2 * Real.pi) m z : ℂ)) AddCircle.haarAddCircle :=
      (by fun_prop : Continuous fun z : AddCircle (2 * Real.pi) ↦
        c m * (@fourier (2 * Real.pi) m z : ℂ))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hf2 : Integrable (fun z : AddCircle (2 * Real.pi) ↦
        ∑ n ∈ T, c n * (@fourier (2 * Real.pi) n z : ℂ)) AddCircle.haarAddCircle :=
      (by fun_prop : Continuous fun z : AddCircle (2 * Real.pi) ↦
        ∑ n ∈ T, c n * (@fourier (2 * Real.pi) n z : ℂ))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsplit : (fun z : AddCircle (2 * Real.pi) ↦
        ∑ n ∈ insert m T, c n * (@fourier (2 * Real.pi) n z : ℂ)) =
        (fun z ↦ c m * (@fourier (2 * Real.pi) m z : ℂ)) +
          (fun z ↦ ∑ n ∈ T, c n * (@fourier (2 * Real.pi) n z : ℂ)) := by
      ext z; simp [Finset.sum_insert hm]
    have hmode : fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦
        c m * (@fourier (2 * Real.pi) m z : ℂ)) k = if k = m then c m else 0 := by
      have hae : (fourierLp (T := 2 * Real.pi) 2 m : AddCircle (2 * Real.pi) → ℂ) =ᵐ[
          AddCircle.haarAddCircle] fun z ↦ (@fourier (2 * Real.pi) m z : ℂ) :=
        coeFn_fourierLp 2 m
      have hcm : fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦
          c m * (@fourier (2 * Real.pi) m z : ℂ)) k =
          c m * fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦
            (@fourier (2 * Real.pi) m z : ℂ)) k := by
        rw [fourierCoeff, fourierCoeff, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [smul_eq_mul]; ring
      rw [hcm, ← congr_fun (fourierCoeff_congr_ae hae) k, TauCeti.fourierCoeff_fourierLp 2 m k]
      split_ifs <;> simp
    rw [hsplit, congr_fun (fourierCoeff.add hf1 hf2) k, Pi.add_apply, hmode, ih]
    rcases eq_or_ne k m with rfl | hkm
    · simp [Finset.mem_insert, hm]
    · simp [Finset.mem_insert, hkm]

private lemma intervalLpFourierCoeff_trigPartialWkp {c : ℤ → ℂ}
    (hconj : ∀ n : ℤ, c (-n) = star (c n)) (N : ℕ) (k : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI 0 (trigPartialWkp c N)) k =
      if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then c k else 0 := by
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hcoe : (wkpDerivL openIntervalI 0 (trigPartialWkp c N) : ℝ → ℝ) =ᵐ[
      volume.restrict (openIntervalI : Set ℝ)] trigPartialFun c N 0 := by
    rw [trigPartialWkp, wkpDerivL_wkpFourOfChain]
    exact (memLp_of_continuous_openIntervalI (continuous_trigPartialFun c N 0)).coeFn_toLp
  rw [intervalLpFourierCoeff_def, intervalFourierCoeff_congr_ae hcoe k,
    intervalFourierCoeff_eq_fourierCoeff]
  have hreal_sum (x : ℝ) :
      (trigPartialFun c N 0 x : ℂ) =
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          ∑ n ∈ S, c n * (@fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi)) : ℂ) := by
    let Z : ℂ := ∑ n ∈ S, c n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))
    have hZ_conj : starRingEnd ℂ Z = Z := by
      simp only [Z, map_sum, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
        map_intCast]
      refine Finset.sum_bij (fun n _ ↦ -n)
        (fun n hn ↦ by simp only [S, Finset.mem_Icc] at hn ⊢; omega)
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun b hb ↦ ⟨-b, by simp only [S, Finset.mem_Icc] at hb ⊢; omega, neg_neg b⟩)
        fun n _ ↦ ?_
      rw [← Complex.star_def, ← hconj n, Int.cast_neg]; ring_nf
    have hZ_re : ((∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        c n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))).re : ℂ) = Z := by
      change (Z.re : ℂ) = Z
      apply Complex.ext
      · rfl
      · have him := congr_arg Complex.im hZ_conj
        simp only [Complex.conj_im] at him
        simp [show Z.im = 0 by linarith]
    have hZ_fourier : Z =
        ∑ n ∈ S, c n * (@fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi)) : ℂ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [fourier_coe_apply]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      exact congr_arg (c n * ·) (congr_arg Complex.exp (by push_cast; field_simp [hpi]))
    unfold trigPartialFun
    simp only [pow_zero, one_mul, Complex.ofReal_mul]
    rw [hZ_re, hZ_fourier]; push_cast; rfl
  have hlift_eq :
      (fun z : AddCircle (2 * Real.pi) ↦
        ((AddCircle.liftIco (2 * Real.pi) 0 (trigPartialFun c N 0) z : ℝ) : ℂ)) =
      fun z : AddCircle (2 * Real.pi) ↦
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          ∑ n ∈ S, c n * (@fourier (2 * Real.pi) n z : ℂ) := by
    ext z
    let y : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 z : ℝ)
    have hzy : (y : AddCircle (2 * Real.pi)) = z := AddCircle.coe_equivIco
    have hy_mem : y ∈ Set.Ico 0 (0 + 2 * Real.pi) := (AddCircle.equivIco (2 * Real.pi) 0 z).2
    rw [zero_add] at hy_mem
    rw [← hzy, AddCircle.liftIco_zero_coe_apply hy_mem, hreal_sum y]
  have hfc_scale :
      fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          ∑ n ∈ S, c n * (@fourier (2 * Real.pi) n z : ℂ)) k =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦
          ∑ n ∈ S, c n * (@fourier (2 * Real.pi) n z : ℂ)) k := by
    rw [fourierCoeff, fourierCoeff, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
  have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  rw [hlift_eq, hfc_scale, fourierCoeff_finset_sum_modes S c k, ← mul_assoc,
    mul_inv_cancel₀ hne, one_mul]

private lemma exists_periodicH4_limit {c : ℤ → ℂ}
    (hsumm : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 8) * ‖c n‖ ^ 2)
    (hconj : ∀ n : ℤ, c (-n) = star (c n)) :
    ∃ u : Wkp (volume : Measure ℝ) openIntervalI 2 4,
      u ∈ periodicH4Submodule ∧
      ∀ n : ℤ, intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n = c n := by
  let B : ℤ → ℝ := fun k ↦ (1 + (k : ℝ) ^ 8) * ‖c k‖ ^ 2
  have hB_nn (k : ℤ) : 0 ≤ B k := by
    have hk8 : 0 ≤ (k : ℝ) ^ 8 := by rw [show (k : ℝ) ^ 8 = ((k : ℝ) ^ 4) ^ 2 by ring]; positivity
    exact mul_nonneg (by linarith) (sq_nonneg _)
  let tail : ℕ → ℝ := fun K ↦ ∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then 0 else B k
  have htail_tendsto : Tendsto tail atTop (nhds 0) := by
    have hpt (k : ℤ) : Tendsto
        (fun K : ℕ ↦ if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℝ) else B k)
        atTop (nhds 0) := by
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [Filter.eventually_ge_atTop k.natAbs] with K hK
      have habs : |k| ≤ (K : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hK
      simp [Finset.mem_Icc, abs_le.mp habs]
    have hdom := tendsto_tsum_of_dominated_convergence hsumm hpt
      (Filter.Eventually.of_forall fun K k ↦ by
        split_ifs
        · rw [norm_zero]; exact hB_nn k
        · rw [Real.norm_of_nonneg (hB_nn k)])
    simpa only [tsum_zero] using hdom
  have hcauchy : CauchySeq (trigPartialWkp c) := by
    refine cauchySeq_of_le_tendsto_0 (fun K ↦ 2 * Real.sqrt (tail K)) (fun N M K hKN hKM ↦ ?_) ?_
    · rw [dist_eq_norm]
      have hsub_per : trigPartialWkp c N - trigPartialWkp c M ∈ periodicH4Submodule :=
        periodicH4Submodule.sub_mem (trigPartialWkp_mem_periodic c N)
          (trigPartialWkp_mem_periodic c M)
      refine (norm_le_two_mul_h4IntervalGraphNorm hsub_per).trans
        (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      rw [h4IntervalGraphNorm_def]; refine Real.sqrt_le_sqrt ?_
      have htail_sum : Summable (fun k : ℤ ↦
          if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℝ) else B k) :=
        (hsumm : Summable B).of_nonneg_of_le
          (fun k ↦ by split_ifs <;> simp [hB_nn k])
          (fun k ↦ by split_ifs <;> simp [B, hB_nn k])
      refine hasSum_le (fun k ↦ ?_)
        ((sum_norm_sq_intervalLpFourierCoeff
          (wkpDerivL openIntervalI 0 (trigPartialWkp c N - trigPartialWkp c M))).add
          (sum_norm_sq_intervalLpFourierCoeff
            (wkpDerivL openIntervalI 4 (trigPartialWkp c N - trigPartialWkp c M))))
        htail_sum.hasSum
      rw [intervalLpFourierCoeff_wkpDerivL_four hsub_per k, map_sub, intervalLpFourierCoeff_sub,
        intervalLpFourierCoeff_trigPartialWkp hconj N k,
        intervalLpFourierCoeff_trigPartialWkp hconj M k]
      set d_k : ℂ := (if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then c k else 0) -
        (if k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) then c k else 0)
      have hk4 : ‖(k : ℂ) ^ 4 * d_k‖ ^ 2 = (k : ℝ) ^ 8 * ‖d_k‖ ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_intCast, mul_pow, ← pow_mul,
          show 4 * 2 = 2 * 4 by norm_num, pow_mul, sq_abs]; ring
      rw [hk4, show ‖d_k‖ ^ 2 + (k : ℝ) ^ 8 * ‖d_k‖ ^ 2 = (1 + (k : ℝ) ^ 8) * ‖d_k‖ ^ 2 by ring]
      split_ifs with hkK
      · have hkN : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          simp only [Finset.mem_Icc] at hkK ⊢; omega
        have hkM : k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
          simp only [Finset.mem_Icc] at hkK ⊢; omega
        simp [d_k, hkN, hkM]
      · have hd_le : ‖d_k‖ ≤ ‖c k‖ := by dsimp only [d_k]; split_ifs <;> simp
        have h18_nn : 0 ≤ 1 + (k : ℝ) ^ 8 := by
          have hk8 : 0 ≤ (k : ℝ) ^ 8 := by
            rw [show (k : ℝ) ^ 8 = ((k : ℝ) ^ 4) ^ 2 by ring]; positivity
          linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd_le 2) h18_nn
    · simpa using ((Real.continuous_sqrt.tendsto 0).comp htail_tendsto).const_mul 2
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨u, isClosed_periodicH4Submodule.mem_of_tendsto hu_lim
    (Filter.Eventually.of_forall (trigPartialWkp_mem_periodic c)), fun n ↦ ?_⟩
  have hfc_lim : Tendsto
      (fun N : ℕ ↦ intervalLpFourierCoeff (wkpDerivL openIntervalI 0 (trigPartialWkp c N)) n)
      atTop (nhds (intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hu_lim)
    rw [← intervalLpFourierCoeff_sub, ← map_sub]
    exact (norm_intervalLpFourierCoeff_le _ n).trans (norm_wkpDerivL_le openIntervalI 0 _)
  have hfc_ev : Tendsto
      (fun N : ℕ ↦ intervalLpFourierCoeff (wkpDerivL openIntervalI 0 (trigPartialWkp c N)) n)
      atTop (nhds (c n)) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_ge_atTop n.natAbs] with N hN
    rw [intervalLpFourierCoeff_trigPartialWkp hconj N n]
    have habs : |n| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hN
    simp [Finset.mem_Icc, abs_le.mp habs]
  exact tendsto_nhds_unique hfc_lim hfc_ev

/-- Inverse Fourier synthesis on $H^4(I)$: given a conjugate-symmetric sequence
$c : \mathbb{Z} \to \mathbb{C}$ satisfying $\sum_{n \in \mathbb{Z}} (1 + n^8) |c_n|^2 < \infty$,
constructs the periodic Sobolev function $u \in H^4(I)$ with Fourier coefficients $u_n = c_n$. -/
def periodicH4OfCoeff (c : ℤ → ℂ)
    (hsumm : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 8) * ‖c n‖ ^ 2)
    (hconj : ∀ n : ℤ, c (-n) = star (c n)) :
    Wkp (volume : Measure ℝ) openIntervalI 2 4 :=
  (exists_periodicH4_limit hsumm hconj).choose

theorem periodicH4OfCoeff_mem {c : ℤ → ℂ}
    (hsumm : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 8) * ‖c n‖ ^ 2)
    (hconj : ∀ n : ℤ, c (-n) = star (c n)) :
    periodicH4OfCoeff c hsumm hconj ∈ periodicH4Submodule :=
  (exists_periodicH4_limit hsumm hconj).choose_spec.1

theorem intervalLpFourierCoeff_periodicH4OfCoeff {c : ℤ → ℂ}
    (hsumm : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 8) * ‖c n‖ ^ 2)
    (hconj : ∀ n : ℤ, c (-n) = star (c n)) (n : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI 0 (periodicH4OfCoeff c hsumm hconj)) n =
      c n :=
  (exists_periodicH4_limit hsumm hconj).choose_spec.2 n

/-! ### Section 3: Periodic Nonlocal Convolution Fourier Formula -/

private def circleLiftComplex (g : ℝ → ℝ) (z : AddCircle (2 * Real.pi)) : ℂ :=
  ((AddCircle.liftIco (2 * Real.pi) 0 g z : ℝ) : ℂ)

private lemma memLp_circleLiftComplex_nemytskii
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    MemLp (circleLiftComplex
      (extendZeroIntervalI fun y : IntervalI ↦ F (wkpDerivL openIntervalI 0 v y) y)) 2
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  let fR : ℝ → ℝ := extendZeroIntervalI fun y : IntervalI ↦ F (wkpDerivL openIntervalI 0 v y) y
  have hfR_mem : MemLp (fun x : ℝ ↦ (fR x : ℂ)) 2
      (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi))) := by
    rw [zero_add, ← restrict_openIntervalI_eq_Ioc]
    exact Complex.ofRealCLM.comp_memLp' (memLp_extendZeroIntervalI (memLp_intervalNemytskii hF v))
  exact (memLp_haarAddCircle_iff.mpr hfR_mem.memLp_liftIoc).ae_eq
    (liftIco_ae_eq_liftIoc (fun x : ℝ ↦ (fR x : ℂ))).symm

private lemma fourierCoeff_convolution_haarAddCircle
    {k f : AddCircle (2 * Real.pi) → ℂ} (hk : Continuous k)
    (hf : Integrable f AddCircle.haarAddCircle) (n : ℤ) :
    fourierCoeff (k ⋆[ContinuousLinearMap.lsmul ℂ ℂ, AddCircle.haarAddCircle] f) n =
      fourierCoeff k n * fourierCoeff f n := by
  have hk_int : Integrable k AddCircle.haarAddCircle :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace k)
  have hprod : Integrable
      (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ k p.2 • f (p.1 - p.2))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    hk_int.convolution_integrand (L := ContinuousLinearMap.lsmul ℂ ℂ) hf
  have hprod_fourier : Integrable
      (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        @fourier (2 * Real.pi) (-n) p.1 • (k p.2 • f (p.1 - p.2)))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    hprod.bdd_smul 1
      ((@fourier (2 * Real.pi) (-n)).continuous.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Function.comp_def]; rw [fourier_apply, Circle.norm_coe])
  have hf_add (u w : AddCircle (2 * Real.pi)) :
      (@fourier (2 * Real.pi) (-n) (u + w) : ℂ) =
        (@fourier (2 * Real.pi) (-n) u : ℂ) * (@fourier (2 * Real.pi) (-n) w : ℂ) := by
    rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, ← fourier_apply,
      ← fourier_apply]
  calc fourierCoeff (k ⋆[ContinuousLinearMap.lsmul ℂ ℂ, AddCircle.haarAddCircle] f) n
      = ∫ x, ∫ y, @fourier (2 * Real.pi) (-n) x • (k y • f (x - y))
          ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        exact (integral_smul (@fourier (2 * Real.pi) (-n) x) fun y ↦ k y • f (x - y)).symm
    _ = ∫ y, ∫ x, @fourier (2 * Real.pi) (-n) x • (k y • f (x - y))
          ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle :=
        integral_integral_swap hprod_fourier
    _ = ∫ y, ((@fourier (2 * Real.pi) (-n) y : ℂ) * k y) • fourierCoeff f n
          ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        have hshift (x : AddCircle (2 * Real.pi)) :
            @fourier (2 * Real.pi) (-n) x • (k y • f (x - y)) =
              ((@fourier (2 * Real.pi) (-n) y : ℂ) * k y) •
                (@fourier (2 * Real.pi) (-n) (x - y) • f (x - y)) := by
          have hx : (@fourier (2 * Real.pi) (-n) x : ℂ) =
              (@fourier (2 * Real.pi) (-n) y : ℂ) *
                (@fourier (2 * Real.pi) (-n) (x - y) : ℂ) := by
            simpa only [add_sub_cancel] using hf_add y (x - y)
          simp only [smul_eq_mul, hx]; ring
        simp_rw [hshift, integral_smul]
        rw [integral_sub_right_eq_self (μ := AddCircle.haarAddCircle)
          (fun z ↦ @fourier (2 * Real.pi) (-n) z • f z) y]; rfl
    _ = fourierCoeff k n * fourierCoeff f n := by
        simp_rw [← smul_eq_mul, integral_smul_const]; rfl

private lemma intervalNonlocalConv_eq_circleConv (G : C(IntervalI, ℝ)) (F : ℝ → IntervalI → ℝ)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (x : ℝ) :
    (intervalNonlocalConv G F v x : ℂ) =
      (2 * Real.pi : ℂ) *
        (circleLiftComplex (extendZeroIntervalI G) ⋆[
          ContinuousLinearMap.lsmul ℂ ℂ, AddCircle.haarAddCircle]
          circleLiftComplex
            (extendZeroIntervalI fun y : IntervalI ↦ F (wkpDerivL openIntervalI 0 v y) y))
          (x : AddCircle (2 * Real.pi)) := by
  let fI : IntervalI → ℝ := fun y ↦ F (wkpDerivL openIntervalI 0 v y) y
  rw [MeasureTheory.convolution_lsmul_swap, AddCircle.integral_haarAddCircle,
    Complex.real_smul, ← mul_assoc]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h2pi : (2 * Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ by push_cast; rfl]
    exact mul_inv_cancel₀ h2pi_ne
  rw [h2pi, one_mul, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  have hemb : MeasurableEmbedding (Subtype.val : IntervalI → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap_eq : Measure.map (Subtype.val : IntervalI → ℝ) intervalMeasure =
      (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)) := by
    rw [measurePreserving_intervalI_coe.map_eq, restrict_openIntervalI_eq_Ioc]
  have hint_sub : (∫ y : IntervalI, periodicExtend2Pi G (x - y) * fI y ∂intervalMeasure) =
      ∫ y : IntervalI, periodicExtend2Pi G (x - y) * extendZeroIntervalI fI y ∂intervalMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [extendZeroIntervalI_coe])
  rw [intervalNonlocalConv_apply, hint_sub,
    ← hemb.integral_map (g := fun y : ℝ ↦ periodicExtend2Pi G (x - y) * extendZeroIntervalI fI y),
    hmap_eq, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ 2 * Real.pi} = 0)]
    with y hy_ne hy_mem
  rw [uIoc_of_le Real.two_pi_pos.le] at hy_mem
  have hy_ico : y ∈ Set.Ico 0 (2 * Real.pi) := ⟨hy_mem.1.le, lt_of_le_of_ne hy_mem.2 hy_ne⟩
  have hsub_coe : ((x : AddCircle (2 * Real.pi)) - (y : AddCircle (2 * Real.pi))) =
      ((x - y : ℝ) : AddCircle (2 * Real.pi)) := rfl
  dsimp only [circleLiftComplex]
  rw [hsub_coe, ← periodicExtend2Pi_def G (x - y), AddCircle.liftIco_zero_coe_apply hy_ico,
    smul_eq_mul, Complex.ofReal_mul]

/-- Continuity of the periodic nonlocal convolution `intervalNonlocalConv G F v` when
$G(0) = G(2\pi)$ and $F$ satisfies `IsCaratheodoryLipschitz`. -/
theorem continuous_intervalNonlocalConv {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    Continuous (intervalNonlocalConv G F v) := by
  have hk_cont : Continuous (circleLiftComplex (extendZeroIntervalI G)) :=
    Complex.continuous_ofReal.comp (continuous_liftIco_extendZeroIntervalI hG_per)
  have hconv_cont := (HasCompactSupport.of_compactSpace
    (circleLiftComplex (extendZeroIntervalI G))).continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℂ ℂ) hk_cont
      ((memLp_circleLiftComplex_nemytskii hF v).integrable one_le_two).locallyIntegrable
  have heq : intervalNonlocalConv G F v = fun x : ℝ ↦
      ((2 * Real.pi : ℂ) *
        (circleLiftComplex (extendZeroIntervalI G) ⋆[
          ContinuousLinearMap.lsmul ℂ ℂ, AddCircle.haarAddCircle]
          circleLiftComplex
            (extendZeroIntervalI fun y : IntervalI ↦ F (wkpDerivL openIntervalI 0 v y) y))
          (x : AddCircle (2 * Real.pi))).re := by
    ext x
    simpa only [Complex.ofReal_re] using
      congr_arg Complex.re (intervalNonlocalConv_eq_circleConv G F v x)
  rw [heq]
  exact Complex.continuous_re.comp
    (continuous_const.mul (hconv_cont.comp continuous_quotient_mk'))

/-- Membership in $L^2(0, 2\pi)$ of the periodic nonlocal convolution
`intervalNonlocalConv G F v`. -/
theorem memLp_intervalNonlocalConv {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    MemLp (intervalNonlocalConv G F v) 2
      ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) :=
  memLp_of_continuous_openIntervalI (continuous_intervalNonlocalConv hG_per hF v)

/-- Bundled $L^2(0, 2\pi)$ element for `intervalNonlocalConv G F v`. -/
def intervalNonlocalConvLp {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) :=
  (memLp_intervalNonlocalConv hG_per hF v).toLp (intervalNonlocalConv G F v)

theorem coeFn_intervalNonlocalConvLp {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    (intervalNonlocalConvLp hG_per hF v : ℝ → ℝ) =ᵐ[volume.restrict (openIntervalI : Set ℝ)]
      intervalNonlocalConv G F v :=
  (memLp_intervalNonlocalConv hG_per hF v).coeFn_toLp

/-- Periodic convolution Fourier formula: the $n$-th Fourier coefficient of
$\int_0^{2\pi} G(x - y) F(v(y), y)\,dy$ equals $\sqrt{2\pi}\,G_n\,F(v(\cdot), \cdot)_n$. -/
theorem intervalFourierCoeff_intervalNonlocalConv {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (n : ℤ) :
    intervalFourierCoeff (intervalNonlocalConv G F v) n =
      (Real.sqrt (2 * Real.pi) : ℂ) * intervalContFourierCoeff G n *
        intervalLpFourierCoeff (intervalNemytskiiLp hF v) n := by
  let fR : ℝ → ℝ := extendZeroIntervalI fun y : IntervalI ↦ F (wkpDerivL openIntervalI 0 v y) y
  have hk_cont : Continuous (circleLiftComplex (extendZeroIntervalI G)) :=
    Complex.continuous_ofReal.comp (continuous_liftIco_extendZeroIntervalI hG_per)
  have hlift_eq :
      (fun z : AddCircle (2 * Real.pi) ↦
        ((AddCircle.liftIco (2 * Real.pi) 0 (intervalNonlocalConv G F v) z : ℝ) : ℂ)) =
      fun z : AddCircle (2 * Real.pi) ↦
        (2 * Real.pi : ℂ) *
          (circleLiftComplex (extendZeroIntervalI G) ⋆[
            ContinuousLinearMap.lsmul ℂ ℂ, AddCircle.haarAddCircle]
            circleLiftComplex fR) z := by
    ext z
    let y : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 z : ℝ)
    have hzy : (y : AddCircle (2 * Real.pi)) = z := AddCircle.coe_equivIco
    have hy_mem : y ∈ Set.Ico 0 (0 + 2 * Real.pi) := (AddCircle.equivIco (2 * Real.pi) 0 z).2
    rw [zero_add] at hy_mem
    rw [← hzy, AddCircle.liftIco_zero_coe_apply hy_mem,
      intervalNonlocalConv_eq_circleConv G F v y]
  have hfc_const :
      fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦
        (2 * Real.pi : ℂ) *
          (circleLiftComplex (extendZeroIntervalI G) ⋆[
            ContinuousLinearMap.lsmul ℂ ℂ, AddCircle.haarAddCircle]
            circleLiftComplex fR) z) n =
      (2 * Real.pi : ℂ) *
        fourierCoeff (circleLiftComplex (extendZeroIntervalI G) ⋆[
          ContinuousLinearMap.lsmul ℂ ℂ, AddCircle.haarAddCircle]
          circleLiftComplex fR) n := by
    rw [fourierCoeff, fourierCoeff, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
  rw [intervalFourierCoeff_eq_fourierCoeff, hlift_eq, hfc_const,
    fourierCoeff_convolution_haarAddCircle hk_cont
      ((memLp_circleLiftComplex_nemytskii hF v).integrable one_le_two) n,
    intervalContFourierCoeff_eq_fourierCoeff G n,
    intervalLpFourierCoeff_intervalNemytskiiLp hF v n, intervalFourierCoeffOnI_def,
    intervalFourierCoeff_eq_fourierCoeff fR n]
  have h2pi : (2 * Real.pi : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt Real.two_pi_pos.le).symm
  unfold circleLiftComplex; dsimp only [fR]; rw [h2pi]; ring

/-- $L^2(0, 2\pi)$ Fourier coefficient formula for `intervalNonlocalConvLp`. -/
theorem intervalLpFourierCoeff_intervalNonlocalConvLp {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (n : ℤ) :
    intervalLpFourierCoeff (intervalNonlocalConvLp hG_per hF v) n =
      (Real.sqrt (2 * Real.pi) : ℂ) * intervalContFourierCoeff G n *
        intervalLpFourierCoeff (intervalNemytskiiLp hF v) n := by
  rw [intervalLpFourierCoeff_def,
    intervalFourierCoeff_congr_ae (coeFn_intervalNonlocalConvLp hG_per hF v) n]
  exact intervalFourierCoeff_intervalNonlocalConv hG_per hF v n

/-- Fourier-space characterization of `SolvesIntervalAuxProblem` for periodic functions
$u \in H^4(I)$. -/
theorem solvesIntervalAuxProblem_iff_fourierCoeff {a b : ℝ} {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4)
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hu : u ∈ periodicH4Submodule) :
    SolvesIntervalAuxProblem a b G F v u ↔
      ∀ n : ℤ, intervalSymbol a b n * intervalLpFourierCoeff (wkpDerivL openIntervalI 0 u) n =
        (Real.sqrt (2 * Real.pi) : ℂ) * intervalContFourierCoeff G n *
          intervalLpFourierCoeff (intervalNemytskiiLp hF v) n := by
  rw [solvesIntervalAuxProblem_iff]
  constructor
  · intro hae n
    rw [← intervalLpFourierCoeff_biLaplacianTransportOp a b hu n, intervalLpFourierCoeff_def,
      intervalFourierCoeff_congr_ae hae n]
    exact intervalFourierCoeff_intervalNonlocalConv hG_per hF v n
  · intro hcoeff
    have hlp_eq : intervalBiLaplacianTransportOp a b u = intervalNonlocalConvLp hG_per hF v :=
      intervalLpFourierCoeff_injective <| funext fun n ↦ by
        rw [intervalLpFourierCoeff_biLaplacianTransportOp a b hu n, hcoeff n,
          intervalLpFourierCoeff_intervalNonlocalConvLp hG_per hF v n]
    rw [hlp_eq]; exact coeFn_intervalNonlocalConvLp hG_per hF v

end Papers.arxiv_2509_11515
