module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_10628.AssumptionsAndNemytskii
public import Papers.arxiv_2504_10628.FourierEstimates
public import Papers.arxiv_2504_10628.FunctionSpaces
public import Papers.arxiv_2504_10628.StripLifting
public import Papers.arxiv_2504_10628.StripSliceMeasurability
public import Papers.arxiv_2504_10628.WeakDerivatives1D

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linear Semigroup Multipliers, Duhamel Operator $t_{a,b}$, and PDE Equivalence

This module constructs the Fourier-space Duhamel curves
(`duhamelUHat`, `duhamelU6Hat`, `duhamelUtHat`) and the real-valued physical-space Duhamel slices
(`duhamelUSlice`, `duhamelU6Slice`, `duhamelUtSlice`) from Sections 1–2 of Efendiev–Vougalter
(`arXiv:2504.10628`) and establishes their $L^2$ and Hermitian symmetry properties.

## Main declarations

* `symbol`, `norm_exp_mul_symbol`, `norm_exp_mul_symbol_le` — the linear Fourier symbol
  $-p^6 + i b p + a$ and its semigroup amplitude bound $|e^{\tau(-p^6 + ibp + a)}| \le e^{aT}$.
* `bddMultLp`, `semigroupOp`, `kernelMultOp`, `kernelDx6MultOp`, `freqFirstOfPair` — bounded
  Fourier multiplier operators on $L^2(\mathbb{R}; \mathbb{C})$.
* `forcingFourierSlice`, `u0Hat`, `u0Dx6Hat`, `duhamelUHat`, `duhamelU6Hat`, `duhamelUtHat` —
  the Fourier-space Duhamel curves in
  $L^2(\mathbb{R}; \mathbb{C})$.
* `duhamelUSlice`, `duhamelU6Slice`, `duhamelUtSlice` — the real-valued physical-space Duhamel
  slices, lifted to
  $L^2(\mathbb{R} \times [0, T])$ in `PDEEquivalence.lean`.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Sections 1–2:
  * `\label{aux}`, `\label{duhdt}`: `duhamelUHat`, `duhamelU6Hat`, `duhamelUtHat`.
  * `\label{uxtl2}`, `\label{dudtl2}`: `duhamelUSlice`, `duhamelU6Slice`,
    `duhamelUtSlice`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace Real Topology

/-! ### 1. Linear Fourier Symbol $-p^6 + i b p + a$ and Bounded Fourier Multipliers -/

/-- The linear Fourier symbol $\lambda(p) := -p^6 + i b p + a$ of the cubed-Laplacian transport
operator $\partial_x^6 + b \partial_x + a$. -/
@[expose] def symbol (a b p : ℝ) : ℂ :=
  ((-p ^ 6 + a : ℝ) : ℂ) + ((b * p : ℝ) : ℂ) * Complex.I

/-- Definitional unfolding of `symbol`. -/
theorem symbol_def (a b p : ℝ) :
    symbol a b p = (((-p ^ 6 + a : ℝ) : ℂ) + ((b * p : ℝ) : ℂ) * Complex.I) :=
  rfl

lemma symbol_re (a b p : ℝ) : (symbol a b p).re = -p ^ 6 + a := by
  rw [symbol, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma symbol_im (a b p : ℝ) : (symbol a b p).im = b * p := by
  rw [symbol, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma symbol_neg (a b p : ℝ) : symbol a b (-p) = star (symbol a b p) := by
  apply Complex.ext
  · simp [symbol_re, show (-p) ^ 6 = p ^ 6 by ring]
  · simp [symbol_im]

/-- Exact modulus $|e^{\tau(-p^6 + i b p + a)}| = e^{-\tau p^6 + a \tau}$. -/
theorem norm_exp_mul_symbol (a b τ p : ℝ) :
    ‖Complex.exp ((τ : ℂ) * symbol a b p)‖ = Real.exp (-τ * p ^ 6 + a * τ) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [symbol, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im]
  ring

/-- Semigroup amplitude bound $|e^{\tau(-p^6 + i b p + a)}| \le e^{a T}$ for $a \ge 0$ and
$0 \le \tau \le T$. -/
theorem norm_exp_mul_symbol_le {a τ T : ℝ} (ha : 0 ≤ a) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (b p : ℝ) :
    ‖Complex.exp ((τ : ℂ) * symbol a b p)‖ ≤ Real.exp (a * T) := by
  rw [norm_exp_mul_symbol]
  refine Real.exp_le_exp.mpr ?_
  have hp6 : 0 ≤ p ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul']
    exact sq_nonneg _
  have h1 : 0 ≤ τ * p ^ 6 := mul_nonneg hτ0 hp6
  have h2 : a * τ ≤ a * T := mul_le_mul_of_nonneg_left hτT ha
  linarith

lemma memLp_bddMultLp (m : ℝ → ℂ) (hm_cont : Continuous m) (C : ℝ) (hm_le : ∀ p : ℝ, ‖m p‖ ≤ C)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun p : ℝ ↦ m p * g p) 2 volume :=
  ((Lp.memLp g).norm.const_mul C).mono'
    (hm_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (.of_forall fun p ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hm_le p) (norm_nonneg _))

/-- Bounded continuous Fourier multiplier on $L^2(\mathbb{R}; \mathbb{C})$. -/
@[expose] def bddMultLp (m : ℝ → ℂ) (hm_cont : Continuous m) (C : ℝ) (hC : 0 ≤ C)
    (hm_le : ∀ p : ℝ, ‖m p‖ ≤ C) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_bddMultLp m hm_cont C hm_le g).toLp (fun p : ℝ ↦ m p * g p)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_bddMultLp m hm_cont C hm_le (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_bddMultLp m hm_cont C hm_le g₁).toLp _)
            ((memLp_bddMultLp m hm_cont C hm_le g₂).toLp _),
          (memLp_bddMultLp m hm_cont C hm_le g₁).coeFn_toLp,
          (memLp_bddMultLp m hm_cont C hm_le g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂] with p h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_bddMultLp m hm_cont C hm_le (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_bddMultLp m hm_cont C hm_le g).toLp _),
          (memLp_bddMultLp m hm_cont C hm_le g).coeFn_toLp,
          Lp.coeFn_smul c g] with p h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
        ring }
    C
    (fun g ↦ by
      change ‖(memLp_bddMultLp m hm_cont C hm_le g).toLp (fun p : ℝ ↦ m p * g p)‖ ≤ C * ‖g‖
      rw [Lp.norm_def, Lp.norm_def]
      have h1 : eLpNorm ((memLp_bddMultLp m hm_cont C hm_le g).toLp (fun p : ℝ ↦ m p * g p))
          2 volume ≤ ENNReal.ofReal C * eLpNorm g 2 volume := by
        rw [eLpNorm_congr_ae (memLp_bddMultLp m hm_cont C hm_le g).coeFn_toLp]
        have hsmul : (fun p : ℝ ↦ C * ‖g p‖) = C • fun p : ℝ ↦ ‖g p‖ := rfl
        calc eLpNorm (fun p : ℝ ↦ m p * g p) 2 volume
            ≤ eLpNorm (fun p : ℝ ↦ C * ‖g p‖) 2 volume :=
              eLpNorm_mono (hm_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
                fun p ↦ by
                  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
                  exact mul_le_mul_of_nonneg_right (hm_le p) (norm_nonneg _)
          _ = ENNReal.ofReal C * eLpNorm g 2 volume := by
              rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hC, eLpNorm_norm]
              exact Lp.aestronglyMeasurable g
      calc (eLpNorm ((memLp_bddMultLp m hm_cont C hm_le g).toLp (fun p : ℝ ↦ m p * g p))
              2 volume).toReal
          ≤ (ENNReal.ofReal C * eLpNorm g 2 volume).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) h1
        _ = C * (eLpNorm g 2 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

theorem coeFn_bddMultLp (m : ℝ → ℂ) (hm_cont : Continuous m) (C : ℝ) (hC : 0 ≤ C)
    (hm_le : ∀ p : ℝ, ‖m p‖ ≤ C) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(bddMultLp m hm_cont C hC hm_le g) : ℝ → ℂ) =ᵐ[volume] fun p ↦ m p * g p :=
  (memLp_bddMultLp m hm_cont C hm_le g).coeFn_toLp

theorem norm_bddMultLp_le (m : ℝ → ℂ) (hm_cont : Continuous m) (C : ℝ) (hC : 0 ≤ C)
    (hm_le : ∀ p : ℝ, ‖m p‖ ≤ C) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖bddMultLp m hm_cont C hC hm_le g‖ ≤ C * ‖g‖ := by
  calc ‖bddMultLp m hm_cont C hC hm_le g‖
      ≤ ‖bddMultLp m hm_cont C hC hm_le‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ g
    _ ≤ C * ‖g‖ :=
        mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg g)

theorem isHermitianLp_bddMultLp {m : ℝ → ℂ} (hm_herm : ∀ p : ℝ, m (-p) = star (m p))
    (hm_cont : Continuous m) (C : ℝ) (hC : 0 ≤ C) (hm_le : ∀ p : ℝ, ‖m p‖ ≤ C)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : IsHermitianLp g) :
    IsHermitianLp (bddMultLp m hm_cont C hC hm_le g) := by
  rw [isHermitianLp_iff] at hg ⊢
  have h1 := coeFn_bddMultLp m hm_cont C hC hm_le g
  have h1_neg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [h1, h1_neg, hg] with p hp hp_neg hgp
  dsimp only [Function.comp_apply] at hp_neg
  rw [hp_neg, hp, hm_herm p, hgp, star_mul']

lemma continuous_exp_max_mul_symbol (a b τ : ℝ) :
    Continuous (fun p : ℝ ↦ Complex.exp ((max 0 τ : ℝ) • symbol a b p)) := by
  have hcont : Continuous (fun p : ℝ ↦ ((max 0 τ : ℝ) : ℂ) * symbol a b p) := by
    unfold symbol; fun_prop
  have heq : (fun p : ℝ ↦ Complex.exp ((max 0 τ : ℝ) • symbol a b p)) =
      Complex.exp ∘ fun p : ℝ ↦ ((max 0 τ : ℝ) : ℂ) * symbol a b p := by
    ext p; simp [Complex.real_smul]
  rw [heq]
  exact Complex.continuous_exp.comp hcont

lemma norm_exp_max_mul_symbol_le {a : ℝ} (ha : 0 ≤ a) (b τ p : ℝ) :
    ‖Complex.exp ((max 0 τ : ℝ) • symbol a b p)‖ ≤ Real.exp (a * max 0 τ) := by
  rw [Complex.real_smul]
  exact norm_exp_mul_symbol_le ha (le_max_left 0 τ) le_rfl b p

/-- Semigroup Fourier multiplier $g(p) \mapsto e^{\max(0, \tau)(-p^6 + i b p + a)} g(p)$ for
$a \ge 0$. -/
@[expose] def semigroupOp (a b τ : ℝ) (ha : 0 ≤ a) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  bddMultLp
    (fun p : ℝ ↦ Complex.exp ((max 0 τ : ℝ) • symbol a b p))
    (continuous_exp_max_mul_symbol a b τ)
    (Real.exp (a * max 0 τ))
    (Real.exp_nonneg _)
    (norm_exp_max_mul_symbol_le ha b τ)

theorem coeFn_semigroupOp (a b τ : ℝ) (ha : 0 ≤ a) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(semigroupOp a b τ ha g) : ℝ → ℂ) =ᵐ[volume]
      fun p ↦ Complex.exp ((max 0 τ : ℝ) • symbol a b p) * g p :=
  coeFn_bddMultLp _ _ _ _ _ g

theorem norm_semigroupOp_le {a τ T : ℝ} (ha : 0 ≤ a) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (b : ℝ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖semigroupOp a b τ ha g‖ ≤ Real.exp (a * T) * ‖g‖ := by
  have h1 := norm_bddMultLp_le
    (fun p : ℝ ↦ Complex.exp ((max 0 τ : ℝ) • symbol a b p))
    (continuous_exp_max_mul_symbol a b τ)
    (Real.exp (a * max 0 τ)) (Real.exp_nonneg _) (norm_exp_max_mul_symbol_le ha b τ) g
  change ‖bddMultLp _ _ (Real.exp (a * max 0 τ)) _ _ g‖ ≤ Real.exp (a * T) * ‖g‖
  refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg g))
  rw [max_eq_right hτ0]
  exact mul_le_mul_of_nonneg_left hτT ha

theorem isHermitianLp_semigroupOp (a b τ : ℝ) (ha : 0 ≤ a)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : IsHermitianLp g) :
    IsHermitianLp (semigroupOp a b τ ha g) := by
  refine isHermitianLp_bddMultLp (fun p ↦ ?_) _ _ _ _ hg
  simp only [Complex.real_smul, symbol_neg, Complex.star_def, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj]

lemma continuous_fourier1DReal_of_integrable {G : ℝ → ℝ} (hG : Integrable G volume) :
    Continuous (fourier1DReal G) := by
  have hG_cont : Continuous (𝓕 (fun x : ℝ ↦ (G x : ℂ))) := hG.ofReal.continuous_fourier
  have heq : fourier1DReal G =
      fun p : ℝ ↦ ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        𝓕 (fun x : ℝ ↦ (G x : ℂ)) ((2 * Real.pi)⁻¹ * p) := by
    ext p
    rw [fourier1DReal_def, fourier1D_def]
    have h1 := MeasureTheory.bochnerFourier_eq_smul_fourier (fun x : ℝ ↦ (G x : ℂ)) p
    rw [MeasureTheory.bochnerFourier_def, Module.finrank_self, Nat.cast_one] at h1
    have h2 : ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ x : ℝ, Complex.exp (-(x * p : ℝ) * Complex.I) • (G x : ℂ) =
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
          ∫ x : ℝ, Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (G x : ℂ) := by
      congr 2; ext x; simp [mul_comm p]
    rw [h2, h1]
    simp [smul_eq_mul]
  rw [heq]
  fun_prop

lemma norm_sqrt_two_pi_mul_fourier1DReal_le (G : ℝ → ℝ) (p : ℝ) :
    ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourier1DReal G p‖ ≤ ∫ x : ℝ, |G x| := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hle := norm_fourier1DReal_le G p
  have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  calc Real.sqrt (2 * Real.pi) * ‖fourier1DReal G p‖
      ≤ Real.sqrt (2 * Real.pi) * ((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, |G x|) := by
        gcongr
    _ = ∫ x : ℝ, |G x| := by field_simp [hpos.ne']

lemma fourier1DReal_neg (G : ℝ → ℝ) (p : ℝ) :
    fourier1DReal G (-p) = star (fourier1DReal G p) := by
  rw [fourier1DReal_def, fourier1DReal_def, fourier1D_def, fourier1D_def,
    Complex.real_smul, Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal,
    ← integral_conj]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I]

/-- Kernel Fourier multiplier $g(p) \mapsto \sqrt{2\pi}\,\widehat{G}(p)\,g(p)$ bounded by
$\|G\|_{L^1(\mathbb{R})}$. -/
@[expose] def kernelMultOp (G : ℝ → ℝ) (hG : Integrable G volume) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  bddMultLp
    (fun p : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourier1DReal G p)
    (by have := continuous_fourier1DReal_of_integrable hG; fun_prop)
    (∫ x : ℝ, |G x|)
    (integral_nonneg fun _ ↦ abs_nonneg _)
    (norm_sqrt_two_pi_mul_fourier1DReal_le G)

theorem coeFn_kernelMultOp (G : ℝ → ℝ) (hG : Integrable G volume)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(kernelMultOp G hG g) : ℝ → ℂ) =ᵐ[volume]
      fun p ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourier1DReal G p * g p :=
  coeFn_bddMultLp _ _ _ _ _ g

theorem norm_kernelMultOp_le (G : ℝ → ℝ) (hG : Integrable G volume)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖kernelMultOp G hG g‖ ≤ (∫ x : ℝ, |G x|) * ‖g‖ :=
  norm_bddMultLp_le _ _ _ _ _ g

theorem isHermitianLp_kernelMultOp (G : ℝ → ℝ) (hG : Integrable G volume)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : IsHermitianLp g) :
    IsHermitianLp (kernelMultOp G hG g) := by
  refine isHermitianLp_bddMultLp (fun p ↦ ?_) _ _ _ _ hg
  simp only [fourier1DReal_neg, Complex.star_def, map_mul, Complex.conj_ofReal]

lemma norm_sqrt_two_pi_mul_neg_pow_six_mul_fourier1DReal_le {G G6 : ℝ → ℝ}
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) (p : ℝ) :
    ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((-p ^ 6 : ℝ) : ℂ) * fourier1DReal G p‖ ≤
      ∫ x : ℝ, |G6 x| := by
  have hf6 := fourier1DReal_of_hasWeakIterDeriv1D hG_int hG6_int hG6 p
  have hnorm6 : ‖fourier1DReal G6 p‖ = |p ^ 6| * ‖fourier1DReal G p‖ := by
    rw [hf6, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, ← abs_pow]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_real, Real.norm_eq_abs, abs_neg, mul_assoc, ← hnorm6]
  have hle := norm_fourier1DReal_le G6 p
  have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  calc Real.sqrt (2 * Real.pi) * ‖fourier1DReal G6 p‖
      ≤ Real.sqrt (2 * Real.pi) * ((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, |G6 x|) := by
        gcongr
    _ = ∫ x : ℝ, |G6 x| := by field_simp [hpos.ne']

/-- Sixth-order derivative kernel Fourier multiplier
$g(p) \mapsto \sqrt{2\pi}\,(-p^6)\,\widehat{G}(p)\,g(p)$ bounded by
$\|G^{(6)}\|_{L^1(\mathbb{R})}$. -/
@[expose] def kernelDx6MultOp (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  bddMultLp
    (fun p : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((-p ^ 6 : ℝ) : ℂ) * fourier1DReal G p)
    (by have := continuous_fourier1DReal_of_integrable hG_int; fun_prop)
    (∫ x : ℝ, |G6 x|)
    (integral_nonneg fun _ ↦ abs_nonneg _)
    (norm_sqrt_two_pi_mul_neg_pow_six_mul_fourier1DReal_le hG_int hG6 hG6_int)

theorem coeFn_kernelDx6MultOp (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(kernelDx6MultOp G G6 hG_int hG6 hG6_int g) : ℝ → ℂ) =ᵐ[volume]
      fun p ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((-p ^ 6 : ℝ) : ℂ) *
        fourier1DReal G p * g p :=
  coeFn_bddMultLp _ _ _ _ _ g

theorem norm_kernelDx6MultOp_le (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖kernelDx6MultOp G G6 hG_int hG6 hG6_int g‖ ≤ (∫ x : ℝ, |G6 x|) * ‖g‖ :=
  norm_bddMultLp_le _ _ _ _ _ g

theorem isHermitianLp_kernelDx6MultOp (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : IsHermitianLp g) :
    IsHermitianLp (kernelDx6MultOp G G6 hG_int hG6 hG6_int g) := by
  refine isHermitianLp_bddMultLp (fun p ↦ ?_) _ _ _ _ hg
  simp only [show (-p) ^ 6 = p ^ 6 by ring, fourier1DReal_neg, Complex.star_def, map_mul,
    Complex.conj_ofReal]

/-- Bounded frequency multiplier symbol $p \mapsto i p / (1 + p^6)$ used in `freqFirstOfPair`. -/
def freqFirstMultSymbol (p : ℝ) : ℂ :=
  ((p : ℂ) * Complex.I) / ((1 + p ^ 6 : ℝ) : ℂ)

lemma continuous_freqFirstMultSymbol : Continuous freqFirstMultSymbol := by
  unfold freqFirstMultSymbol
  refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
  have hp6 : 0 ≤ p ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul']
    exact sq_nonneg _
  exact_mod_cast (by linarith : 1 + p ^ 6 ≠ 0)

lemma norm_freqFirstMultSymbol_le (p : ℝ) : ‖freqFirstMultSymbol p‖ ≤ 1 := by
  unfold freqFirstMultSymbol
  have hp6 : 0 ≤ p ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul']
    exact sq_nonneg _
  have hden_pos : 0 < 1 + p ^ 6 := by linarith
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hden_pos.le, div_le_one hden_pos]
  rcases le_total |p| 1 with hle | hgt
  · linarith
  · have hp_pow : |p| ≤ |p| ^ 6 := by
      calc |p| = |p| ^ 1 := (pow_one _).symm
        _ ≤ |p| ^ 6 := pow_le_pow_right₀ hgt (by decide)
    have habs6 : |p| ^ 6 = p ^ 6 := by
      rw [← abs_pow, abs_of_nonneg hp6]
    linarith

/-- First-order Fourier multiplier $g(p) \mapsto i p\,g(p)$ bounded on pairs $(g, (-p^6)g)$ via
$|p| \le 1 + p^6$. -/
@[expose] def freqFirstOfPair (g g6 : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  bddMultLp freqFirstMultSymbol continuous_freqFirstMultSymbol 1 zero_le_one
    norm_freqFirstMultSymbol_le (g - g6)

/-- Definitional unfolding of `freqFirstOfPair`. -/
theorem freqFirstOfPair_def (g g6 : Lp ℂ 2 (volume : Measure ℝ)) :
    freqFirstOfPair g g6 =
      bddMultLp freqFirstMultSymbol continuous_freqFirstMultSymbol 1 zero_le_one
        norm_freqFirstMultSymbol_le (g - g6) :=
  rfl

theorem coeFn_freqFirstOfPair (g g6 : Lp ℂ 2 (volume : Measure ℝ))
    (hg6 : (⇑g6 : ℝ → ℂ) =ᵐ[volume] fun p ↦ ((-p ^ 6 : ℝ) : ℂ) * g p) :
    (⇑(freqFirstOfPair g g6) : ℝ → ℂ) =ᵐ[volume] fun p ↦ ((p : ℂ) * Complex.I) * g p := by
  dsimp only [freqFirstOfPair]
  filter_upwards [coeFn_bddMultLp freqFirstMultSymbol continuous_freqFirstMultSymbol 1
      zero_le_one norm_freqFirstMultSymbol_le (g - g6),
    Lp.coeFn_sub g g6, hg6] with p h1 h2 h3
  rw [h1, h2, Pi.sub_apply, h3]
  have hp6 : 0 ≤ p ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul']
    exact sq_nonneg _
  have hden : ((1 + p ^ 6 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + p ^ 6 ≠ 0)
  have hsub : g p - ((-p ^ 6 : ℝ) : ℂ) * g p = ((1 + p ^ 6 : ℝ) : ℂ) * g p := by
    push_cast; ring
  rw [hsub]
  dsimp only [freqFirstMultSymbol]
  field_simp [hden]

theorem norm_freqFirstOfPair_le (g g6 : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖freqFirstOfPair g g6‖ ≤ ‖g‖ + ‖g6‖ := by
  calc ‖freqFirstOfPair g g6‖
      ≤ 1 * ‖g - g6‖ := norm_bddMultLp_le _ _ _ _ _ (g - g6)
    _ = ‖g - g6‖ := one_mul _
    _ ≤ ‖g‖ + ‖g6‖ := norm_sub_le g g6

theorem isHermitianLp_freqFirstOfPair {g g6 : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : IsHermitianLp g) (hg6 : IsHermitianLp g6) :
    IsHermitianLp (freqFirstOfPair g g6) := by
  have hsub : IsHermitianLp (g - g6) := by
    rw [isHermitianLp_iff] at hg hg6 ⊢
    have h1 := Lp.coeFn_sub g g6
    have h1_neg :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h1, h1_neg, hg, hg6] with p hp hp_neg hgp hg6p
    dsimp only [Function.comp_apply] at hp_neg
    rw [hp_neg, Pi.sub_apply, hp, Pi.sub_apply, hgp, hg6p, star_sub]
  refine isHermitianLp_bddMultLp (fun p ↦ ?_) _ _ _ _ hsub
  simp only [freqFirstMultSymbol, Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal,
    Complex.conj_I, show (-p) ^ 6 = p ^ 6 by ring, Complex.ofReal_neg]
  ring

/-! ### 2. Duhamel Fourier Curves -/

/-- Spatial Fourier transform $\widehat{f_v}(\cdot, s)$ of $x \mapsto F(v(x, s), x)$. -/
@[expose] def forcingFourierSlice {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (v : W162 T) (s : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  fourier1DRealLp (nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val v) s)))

/-- Definitional unfolding of `forcingFourierSlice`. -/
theorem forcingFourierSlice_def {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (v : W162 T) (s : ℝ) :
    forcingFourierSlice hF T v s =
      fourier1DRealLp (nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val v) s))) :=
  rfl

theorem isHermitianLp_forcingFourierSlice {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (v : W162 T) (s : ℝ) :
    IsHermitianLp (forcingFourierSlice hF T v s) :=
  isHermitianLp_fourier1DRealLp _

theorem norm_forcingFourierSlice_le {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (v : W162 T) (s : ℝ) :
    ‖forcingFourierSlice hF T v s‖ ≤
      hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖ := by
  dsimp only [forcingFourierSlice]
  rw [norm_fourier1DRealLp]
  have h1 := norm_nemytskiiSliceLp_le hF (Lp.memLp (stripSliceLp T (W162.val v) s))
  rwa [Lp.toLp_coeFn] at h1

theorem norm_forcingFourierSlice_sub_le {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (v₁ v₂ : W162 T) (s : ℝ) :
    ‖forcingFourierSlice hF T v₁ s - forcingFourierSlice hF T v₂ s‖ ≤
      hF.l * ‖stripSliceLp T (W162.val v₁) s - stripSliceLp T (W162.val v₂) s‖ := by
  dsimp only [forcingFourierSlice]
  let f₁ := nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val v₁) s))
  let f₂ := nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val v₂) s))
  have hsub_c : Complex.ofRealCLM.compLp f₁ - Complex.ofRealCLM.compLp f₂ =
      Complex.ofRealCLM.compLp (f₁ - f₂) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Complex.ofRealCLM.compLp f₁) (Complex.ofRealCLM.compLp f₂),
      Complex.ofRealCLM.coeFn_compLp f₁, Complex.ofRealCLM.coeFn_compLp f₂,
      Complex.ofRealCLM.coeFn_compLp (f₁ - f₂), Lp.coeFn_sub f₁ f₂] with x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, h5, Pi.sub_apply, Complex.ofReal_sub]
  rw [fourier1DRealLp_def, fourier1DRealLp_def, ← map_sub, hsub_c,
    LinearIsometryEquiv.norm_map]
  have hsq : ‖Complex.ofRealCLM.compLp (f₁ - f₂)‖ = ‖f₁ - f₂‖ := by
    have h2 : ‖Complex.ofRealCLM.compLp (f₁ - f₂)‖ ^ 2 = ‖f₁ - f₂‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (f₁ - f₂)] with x hx
      simp [hx]
    nlinarith [norm_nonneg (Complex.ofRealCLM.compLp (f₁ - f₂)), norm_nonneg (f₁ - f₂)]
  rw [hsq]
  have h1 := norm_nemytskiiSliceLp_sub_le hF
    (Lp.memLp (stripSliceLp T (W162.val v₁) s))
    (Lp.memLp (stripSliceLp T (W162.val v₂) s))
  rwa [Lp.toLp_coeFn, Lp.toLp_coeFn] at h1

/-! ### 3. Initial Datum Fourier Transforms and Slice Measurability -/

/-- Spatial Fourier transform $\widehat{u_0}$ of initial data $u_0 \in H^6(\mathbb{R})$. -/
@[expose] def u0Hat (u₀ : SpaceH6) : Lp ℂ 2 (volume : Measure ℝ) :=
  fourier1DRealLp (h6Value u₀)

/-- Definitional unfolding of `u0Hat`. -/
theorem u0Hat_def (u₀ : SpaceH6) :
    u0Hat u₀ = fourier1DRealLp (h6Value u₀) :=
  rfl

/-- Spatial Fourier transform $\widehat{u_0^{(6)}}$ of the sixth derivative of
$u_0 \in H^6(\mathbb{R})$. -/
@[expose] def u0Dx6Hat (u₀ : SpaceH6) : Lp ℂ 2 (volume : Measure ℝ) :=
  fourier1DRealLp (h6Deriv6 u₀)

theorem isHermitianLp_u0Hat (u₀ : SpaceH6) : IsHermitianLp (u0Hat u₀) :=
  isHermitianLp_fourier1DRealLp _

theorem isHermitianLp_u0Dx6Hat (u₀ : SpaceH6) : IsHermitianLp (u0Dx6Hat u₀) :=
  isHermitianLp_fourier1DRealLp _

private lemma two_pi_I_inv_pow_six (p : ℝ) :
    (2 * Real.pi * Complex.I * (((2 * Real.pi)⁻¹ * p : ℝ) : ℂ)) ^ 6 = ((-p ^ 6 : ℝ) : ℂ) := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hlin : (2 * Real.pi * Complex.I * (((2 * Real.pi)⁻¹ * p : ℝ) : ℂ)) =
      (p : ℂ) * Complex.I := by
    push_cast
    calc (2 * (Real.pi : ℂ)) * Complex.I * ((2 * (Real.pi : ℂ))⁻¹ * (p : ℂ))
        = ((2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹) * (p : ℂ) * Complex.I := by ring
      _ = 1 * (p : ℂ) * Complex.I := by rw [mul_inv_cancel₀ hpi]
      _ = (p : ℂ) * Complex.I := by ring
  rw [hlin, mul_pow, show (6 : ℕ) = 2 * 3 by decide, pow_mul Complex.I 2 3, Complex.I_sq]
  push_cast
  ring

private lemma dilate_fourier_ae (hc : (2 * Real.pi)⁻¹ ≠ 0) {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (⇑f : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 6 * g ξ) :
    (⇑(Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc f) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) *
        Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc g p := by
  have hf := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc f
  have hg := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc g
  have hcomp := (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) hc).ae_eq_comp h
  filter_upwards [hf, hg, hcomp] with p h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2, h3]
  simp only [smul_eq_mul, two_pi_I_inv_pow_six]
  generalize |(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) = c
  generalize g ((2 * Real.pi)⁻¹ • p) = z
  simp only [Complex.real_smul]
  ring

/-- Fourier sixth-derivative identity $\widehat{u_0^{(6)}}(p) = -p^6 \widehat{u_0}(p)$ a.e. -/
theorem coeFn_u0Dx6Hat_ae (u₀ : SpaceH6) :
    (⇑(u0Dx6Hat u₀) : ℝ → ℂ) =ᵐ[volume] fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) * u0Hat u₀ p := by
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hrew : ∀ f : Lp ℝ 2 (volume : Measure ℝ),
      fourier1DRealLp f =
        Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc
          (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f)) := by
    intro f
    rw [fourier1DRealLp_def, fourier1DLp_def, MeasureTheory.Lp.bochnerPlancherelEquivReal_def,
      MeasureTheory.Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  have h0 := TauCeti.fourier_wkpIterDeriv1D_ae 6 6 le_rfl u₀
  rw [TauCeti.wkpFourier1D_def] at h0
  have hd := dilate_fourier_ae hc h0
  have hL : u0Dx6Hat u₀ =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h6Deriv6 u₀))) :=
    hrew (h6Deriv6 u₀)
  have hR : u0Hat u₀ =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h6Value u₀))) :=
    hrew (h6Value u₀)
  rw [hL, hR]
  exact hd

private def forcingOfLp {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (g : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  fourier1DRealLp (nemytskiiSliceLp hF (Lp.memLp g))

private lemma continuous_forcingOfLp {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) :
    Continuous (forcingOfLp hF) := by
  rw [Metric.continuous_iff]
  intro g ε hε
  refine ⟨ε / (hF.l + 1), div_pos hε (by linarith [hF.l_pos]), fun g' hg' ↦ ?_⟩
  rw [dist_eq_norm] at hg' ⊢
  have hsub_c :
      Complex.ofRealCLM.compLp (nemytskiiSliceLp hF (Lp.memLp g')) -
        Complex.ofRealCLM.compLp (nemytskiiSliceLp hF (Lp.memLp g)) =
      Complex.ofRealCLM.compLp
        (nemytskiiSliceLp hF (Lp.memLp g') - nemytskiiSliceLp hF (Lp.memLp g)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub
        (Complex.ofRealCLM.compLp (nemytskiiSliceLp hF (Lp.memLp g')))
        (Complex.ofRealCLM.compLp (nemytskiiSliceLp hF (Lp.memLp g))),
      Complex.ofRealCLM.coeFn_compLp (nemytskiiSliceLp hF (Lp.memLp g')),
      Complex.ofRealCLM.coeFn_compLp (nemytskiiSliceLp hF (Lp.memLp g)),
      Complex.ofRealCLM.coeFn_compLp
        (nemytskiiSliceLp hF (Lp.memLp g') - nemytskiiSliceLp hF (Lp.memLp g)),
      Lp.coeFn_sub (nemytskiiSliceLp hF (Lp.memLp g'))
        (nemytskiiSliceLp hF (Lp.memLp g))] with x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, h5, Pi.sub_apply, Complex.ofReal_sub]
  have hsq :
      ‖Complex.ofRealCLM.compLp
          (nemytskiiSliceLp hF (Lp.memLp g') - nemytskiiSliceLp hF (Lp.memLp g))‖ =
        ‖nemytskiiSliceLp hF (Lp.memLp g') - nemytskiiSliceLp hF (Lp.memLp g)‖ := by
    have h2 :
        ‖Complex.ofRealCLM.compLp
            (nemytskiiSliceLp hF (Lp.memLp g') - nemytskiiSliceLp hF (Lp.memLp g))‖ ^ 2 =
          ‖nemytskiiSliceLp hF (Lp.memLp g') - nemytskiiSliceLp hF (Lp.memLp g)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp
        (nemytskiiSliceLp hF (Lp.memLp g') - nemytskiiSliceLp hF (Lp.memLp g))] with x hx
      simp [hx]
    nlinarith [norm_nonneg (Complex.ofRealCLM.compLp
      (nemytskiiSliceLp hF (Lp.memLp g') - nemytskiiSliceLp hF (Lp.memLp g))),
      norm_nonneg (nemytskiiSliceLp hF (Lp.memLp g') - nemytskiiSliceLp hF (Lp.memLp g))]
  have h1 := norm_nemytskiiSliceLp_sub_le hF (Lp.memLp g') (Lp.memLp g)
  rw [Lp.toLp_coeFn, Lp.toLp_coeFn] at h1
  dsimp only [forcingOfLp]
  rw [fourier1DRealLp_def, fourier1DRealLp_def, ← map_sub, hsub_c,
    LinearIsometryEquiv.norm_map, hsq]
  have hdiv : hF.l * (ε / (hF.l + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith [hF.l_pos])]
    nlinarith [hF.l_pos]
  calc ‖nemytskiiSliceLp hF (Lp.memLp g') - nemytskiiSliceLp hF (Lp.memLp g)‖
      ≤ hF.l * ‖g' - g‖ := h1
    _ ≤ hF.l * (ε / (hF.l + 1)) := mul_le_mul_of_nonneg_left hg'.le hF.l_pos.le
    _ < ε := hdiv

/-- Bochner measurability of $s \mapsto \widehat{f_v}(\cdot, s)$ on $(0, T]$. -/
theorem aestronglyMeasurable_forcingFourierSlice {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (v : W162 T) :
    AEStronglyMeasurable (fun s : ℝ ↦ forcingFourierSlice hF T v s)
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
  (continuous_forcingOfLp hF).comp_aestronglyMeasurable
    (aestronglyMeasurable_stripSliceLp T (W162.val v))

lemma continuous_semigroupOp_apply (a b : ℝ) (ha : 0 ≤ a) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun τ : ℝ ↦ semigroupOp a b τ ha g) := by
  rw [Metric.continuous_iff]
  intro τ₀ ε hε
  have hsq_tend :
      Tendsto (fun τ : ℝ ↦ ‖semigroupOp a b τ ha g - semigroupOp a b τ₀ ha g‖ ^ 2)
        (𝓝 τ₀) (𝓝 0) := by
    have heq : (fun τ : ℝ ↦ ‖semigroupOp a b τ ha g - semigroupOp a b τ₀ ha g‖ ^ 2) =
        fun τ : ℝ ↦ ∫ p : ℝ,
          ‖(Complex.exp ((max 0 τ : ℝ) • symbol a b p) -
            Complex.exp ((max 0 τ₀ : ℝ) • symbol a b p)) * g p‖ ^ 2 := by
      ext τ
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (semigroupOp a b τ ha g) (semigroupOp a b τ₀ ha g),
        coeFn_semigroupOp a b τ ha g, coeFn_semigroupOp a b τ₀ ha g] with p h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      ring_nf
    rw [heq]
    let M : ℝ := 2 * Real.exp (a * (|τ₀| + 1))
    have hdom_int : Integrable (fun p : ℝ ↦ (M * ‖g p‖) ^ 2) volume :=
      ((Lp.memLp g).norm.const_mul M).integrable_sq
    have hnhds : 𝓝 (0 : ℝ) = 𝓝 (∫ p : ℝ, (0 : ℝ)) := by simp
    rw [hnhds]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ ↦ (M * ‖g p‖) ^ 2)
      (.of_forall fun τ ↦ ?_)
      (?_)
      hdom_int
      (.of_forall fun p ↦ ?_)
    · have hcont : Continuous (fun p : ℝ ↦
          Complex.exp ((max 0 τ : ℝ) • symbol a b p) -
          Complex.exp ((max 0 τ₀ : ℝ) • symbol a b p)) :=
        (continuous_exp_max_mul_symbol a b τ).sub (continuous_exp_max_mul_symbol a b τ₀)
      exact ((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    · filter_upwards [Metric.ball_mem_nhds τ₀ zero_lt_one] with τ hτ
      rw [Metric.mem_ball, Real.dist_eq] at hτ
      have hτ_le : max 0 τ ≤ |τ₀| + 1 := by
        refine max_le (by positivity) ?_
        linarith [le_abs_self τ₀, (abs_sub_le_iff.mp hτ.le).1]
      have hτ₀_le : max 0 τ₀ ≤ |τ₀| + 1 :=
        max_le (by positivity) (by linarith [le_abs_self τ₀])
      refine .of_forall fun p ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul]
      have h1 := norm_exp_max_mul_symbol_le ha b τ p
      have h2 := norm_exp_max_mul_symbol_le ha b τ₀ p
      have h3 : Real.exp (a * max 0 τ) ≤ Real.exp (a * (|τ₀| + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ_le ha)
      have h4 : Real.exp (a * max 0 τ₀) ≤ Real.exp (a * (|τ₀| + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ₀_le ha)
      have hdiff : ‖Complex.exp ((max 0 τ : ℝ) • symbol a b p) -
          Complex.exp ((max 0 τ₀ : ℝ) • symbol a b p)‖ ≤ M := by
        calc ‖Complex.exp ((max 0 τ : ℝ) • symbol a b p) -
                Complex.exp ((max 0 τ₀ : ℝ) • symbol a b p)‖
            ≤ ‖Complex.exp ((max 0 τ : ℝ) • symbol a b p)‖ +
                ‖Complex.exp ((max 0 τ₀ : ℝ) • symbol a b p)‖ := norm_sub_le _ _
          _ ≤ Real.exp (a * max 0 τ) + Real.exp (a * max 0 τ₀) := add_le_add h1 h2
          _ ≤ M := by dsimp only [M]; linarith
      have hmul : ‖Complex.exp ((max 0 τ : ℝ) • symbol a b p) -
          Complex.exp ((max 0 τ₀ : ℝ) • symbol a b p)‖ * ‖g p‖ ≤ M * ‖g p‖ :=
        mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      have hpos1 : 0 ≤ M * ‖g p‖ := by dsimp only [M]; positivity
      have hpos2 : 0 ≤ ‖Complex.exp ((max 0 τ : ℝ) • symbol a b p) -
          Complex.exp ((max 0 τ₀ : ℝ) • symbol a b p)‖ * ‖g p‖ := by positivity
      nlinarith
    · have h1 : Continuous (fun τ : ℝ ↦ ((max 0 τ : ℝ) : ℂ) * symbol a b p) := by fun_prop
      have h2 : Continuous (fun τ : ℝ ↦ Complex.exp ((max 0 τ : ℝ) • symbol a b p)) := by
        have hcomp : (fun τ : ℝ ↦ Complex.exp ((max 0 τ : ℝ) • symbol a b p)) =
            Complex.exp ∘ fun τ : ℝ ↦ ((max 0 τ : ℝ) : ℂ) * symbol a b p := by
          ext τ; simp [Complex.real_smul]
        rw [hcomp]
        exact Complex.continuous_exp.comp h1
      have hcont_p : Continuous (fun τ : ℝ ↦
          ‖(Complex.exp ((max 0 τ : ℝ) • symbol a b p) -
            Complex.exp ((max 0 τ₀ : ℝ) • symbol a b p)) * g p‖ ^ 2) := by
        fun_prop
      simpa using hcont_p.tendsto τ₀
  rw [Metric.tendsto_nhds_nhds] at hsq_tend
  obtain ⟨δ, hδ, hball⟩ := hsq_tend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun τ hτ ↦ ?_⟩
  have h1 := hball hτ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (semigroupOp a b τ ha g - semigroupOp a b τ₀ ha g)]

lemma continuous_semigroupOp_uncurry (a b : ℝ) (ha : 0 ≤ a) :
    Continuous (fun q : ℝ × Lp ℂ 2 (volume : Measure ℝ) ↦ semigroupOp a b q.1 ha q.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨τ₀, g₀⟩ ε hε
  let C : ℝ := Real.exp (a * (|τ₀| + 1))
  have hC_pos : 0 < C := Real.exp_pos _
  have hcont₀ := Metric.continuous_iff.mp (continuous_semigroupOp_apply a b ha g₀) τ₀ (ε / 2)
    (by positivity)
  obtain ⟨δ₁, hδ₁, hτ_ball⟩ := hcont₀
  refine ⟨min (min 1 δ₁) (ε / (2 * C)), lt_min (lt_min zero_lt_one hδ₁) (by positivity), ?_⟩
  rintro ⟨τ, g⟩ hq
  rw [Prod.dist_eq] at hq
  obtain ⟨hτ_lt, hg_lt⟩ := max_lt_iff.mp hq
  have hτ_lt1 : dist τ τ₀ < 1 := lt_of_lt_of_le hτ_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hτ_lt2 : dist τ τ₀ < δ₁ := lt_of_lt_of_le hτ_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hg_lt' : dist g g₀ < ε / (2 * C) := lt_of_lt_of_le hg_lt (min_le_right _ _)
  rw [Real.dist_eq] at hτ_lt1
  have hτ_le : max 0 τ ≤ |τ₀| + 1 :=
    max_le (by positivity) (by linarith [le_abs_self τ₀, (abs_sub_le_iff.mp hτ_lt1.le).1])
  have hlin : ‖semigroupOp a b τ ha (g - g₀)‖ ≤ C * ‖g - g₀‖ := by
    have h1 := norm_bddMultLp_le
      (fun p : ℝ ↦ Complex.exp ((max 0 τ : ℝ) • symbol a b p))
      (continuous_exp_max_mul_symbol a b τ)
      (Real.exp (a * max 0 τ)) (Real.exp_nonneg _) (norm_exp_max_mul_symbol_le ha b τ) (g - g₀)
    change ‖bddMultLp _ _ (Real.exp (a * max 0 τ)) _ _ (g - g₀)‖ ≤ C * ‖g - g₀‖
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left hτ_le ha
  have h2 := hτ_ball τ hτ_lt2
  rw [dist_eq_norm] at hg_lt' h2 ⊢
  have hsplit : semigroupOp a b τ ha g - semigroupOp a b τ₀ ha g₀ =
      semigroupOp a b τ ha (g - g₀) + (semigroupOp a b τ ha g₀ - semigroupOp a b τ₀ ha g₀) := by
    rw [map_sub]; abel
  calc ‖semigroupOp a b τ ha g - semigroupOp a b τ₀ ha g₀‖
      ≤ ‖semigroupOp a b τ ha (g - g₀)‖ +
          ‖semigroupOp a b τ ha g₀ - semigroupOp a b τ₀ ha g₀‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ C * ‖g - g₀‖ + ‖semigroupOp a b τ ha g₀ - semigroupOp a b τ₀ ha g₀‖ :=
        add_le_add_left hlin _
    _ < C * (ε / (2 * C)) + ε / 2 :=
        add_lt_add (mul_lt_mul_of_pos_left hg_lt' hC_pos) h2
    _ = ε := by field_simp [hC_pos.ne']; ring

/-! ### 4. Duhamel Fourier Curves -/

/-- Duhamel integrand $s \mapsto e^{(t - s)(-p^6 + i b p + a)} \sqrt{2\pi}\,\widehat{G}(p)\,
\widehat{f_v}(p, s)$ in $L^2(\mathbb{R}; \mathbb{C})$. -/
@[expose] def duhamelIntegrandU (a b : ℝ) (ha : 0 ≤ a) (G : ℝ → ℝ) (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ) (v : W162 T) (t s : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  semigroupOp a b (t - s) ha (kernelMultOp G hG (forcingFourierSlice hF T v s))

/-- Definitional unfolding of `duhamelIntegrandU`. -/
theorem duhamelIntegrandU_def (a b : ℝ) (ha : 0 ≤ a) (G : ℝ → ℝ) (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ) (v : W162 T) (t s : ℝ) :
    duhamelIntegrandU a b ha G hG hF T v t s =
      semigroupOp a b (t - s) ha (kernelMultOp G hG (forcingFourierSlice hF T v s)) :=
  rfl

/-- Sixth-derivative Duhamel integrand
$s \mapsto e^{(t - s)(-p^6 + i b p + a)} \sqrt{2\pi}\,(-p^6)\,\widehat{G}(p)\,
\widehat{f_v}(p, s)$ in $L^2(\mathbb{R}; \mathbb{C})$. -/
@[expose] def duhamelIntegrandU6 (a b : ℝ) (ha : 0 ≤ a) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (v : W162 T) (t s : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  semigroupOp a b (t - s) ha
    (kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v s))

/-- Definitional unfolding of `duhamelIntegrandU6`. -/
theorem duhamelIntegrandU6_def (a b : ℝ) (ha : 0 ≤ a) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (v : W162 T) (t s : ℝ) :
    duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s =
      semigroupOp a b (t - s) ha
        (kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v s)) :=
  rfl

lemma norm_duhamelIntegrandU_le {a T t s : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) (b : ℝ) (G : ℝ → ℝ) (hG : Integrable G volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (v : W162 T) :
    ‖duhamelIntegrandU a b ha G hG hF T v t s‖ ≤
      Real.exp (a * T) * (∫ x : ℝ, |G x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by
  dsimp only [duhamelIntegrandU]
  have h1 := norm_semigroupOp_le ha (sub_nonneg.mpr hst) (by linarith) b
    (kernelMultOp G hG (forcingFourierSlice hF T v s))
  have h2 := norm_kernelMultOp_le G hG (forcingFourierSlice hF T v s)
  have h3 := norm_forcingFourierSlice_le hF T v s
  calc ‖semigroupOp a b (t - s) ha (kernelMultOp G hG (forcingFourierSlice hF T v s))‖
      ≤ Real.exp (a * T) * ‖kernelMultOp G hG (forcingFourierSlice hF T v s)‖ := h1
    _ ≤ Real.exp (a * T) * ((∫ x : ℝ, |G x|) * ‖forcingFourierSlice hF T v s‖) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    _ ≤ Real.exp (a * T) * ((∫ x : ℝ, |G x|) *
          (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (integral_nonneg fun _ ↦ abs_nonneg _))
          (Real.exp_nonneg _)
    _ = Real.exp (a * T) * (∫ x : ℝ, |G x|) *
          (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by ring

lemma norm_duhamelIntegrandU6_le {a T t s : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (v : W162 T) :
    ‖duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s‖ ≤
      Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by
  dsimp only [duhamelIntegrandU6]
  have h1 := norm_semigroupOp_le ha (sub_nonneg.mpr hst) (by linarith) b
    (kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v s))
  have h2 := norm_kernelDx6MultOp_le G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v s)
  have h3 := norm_forcingFourierSlice_le hF T v s
  calc ‖semigroupOp a b (t - s) ha
          (kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v s))‖
      ≤ Real.exp (a * T) *
          ‖kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v s)‖ := h1
    _ ≤ Real.exp (a * T) * ((∫ x : ℝ, |G6 x|) * ‖forcingFourierSlice hF T v s‖) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    _ ≤ Real.exp (a * T) * ((∫ x : ℝ, |G6 x|) *
          (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (integral_nonneg fun _ ↦ abs_nonneg _))
          (Real.exp_nonneg _)
    _ = Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
          (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by ring

lemma intervalIntegrable_norm_stripSliceLp {T : ℝ} (hT : 0 ≤ T) (f : Lp ℝ 2 (μStrip T)) :
    IntervalIntegrable (fun s : ℝ ↦ ‖stripSliceLp T f s‖) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hmem2 : MemLp (fun s : ℝ ↦ ‖stripSliceLp T f s‖) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_stripSliceLp T f).norm]
    have heq : (fun s : ℝ ↦ ‖‖stripSliceLp T f s‖‖ ^ 2) =ᵐ[μ]
        fun s : ℝ ↦ ∫ x : ℝ, f (x, s) ^ 2 := by
      filter_upwards [ae_coeFn_stripSliceLp T f] with s hs
      rw [Real.norm_of_nonneg (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hs] with x hx
      simp [hx, Real.norm_eq_abs, stripSlice_def]
    refine ((Lp.memLp f).integrable_sq.integral_prod_right).congr heq.symm
  exact (hmem2.integrable one_le_two)

theorem intervalIntegrable_duhamelIntegrandU {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G : ℝ → ℝ) (hG : Integrable G volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (v : W162 T) :
    IntervalIntegrable (fun s : ℝ ↦ duhamelIntegrandU a b ha G hG hF T v t s) volume 0 t := by
  have hasm : AEStronglyMeasurable (fun s : ℝ ↦ duhamelIntegrandU a b ha G hG hF T v t s)
      ((volume : Measure ℝ).restrict (Set.Ioc 0 t)) := by
    have hsub : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right htT
    have hforc : AEStronglyMeasurable
        (fun s : ℝ ↦ kernelMultOp G hG (forcingFourierSlice hF T v s))
        ((volume : Measure ℝ).restrict (Set.Ioc 0 t)) :=
      ((kernelMultOp G hG).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_forcingFourierSlice hF T v)).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hpair : AEStronglyMeasurable
        (fun s : ℝ ↦ (t - s, kernelMultOp G hG (forcingFourierSlice hF T v s)))
        ((volume : Measure ℝ).restrict (Set.Ioc 0 t)) :=
      ((continuous_const.sub continuous_id).aestronglyMeasurable).prodMk hforc
    exact (continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable hpair
  have hdom : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (a * T) * (∫ x : ℝ, |G x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)) volume 0 t :=
    (((intervalIntegrable_norm_stripSliceLp (ht0.trans htT) (W162.val v)).mono_set
      (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht0 htT))).const_mul hF.k |>.add
        intervalIntegrable_const).const_mul _
  refine hdom.mono_fun' (by rwa [Set.uIoc_of_le ht0]) ?_
  rw [Set.uIoc_of_le ht0]
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
    norm_duhamelIntegrandU_le ha hs.1.le hs.2 htT b G hG hF v

theorem intervalIntegrable_duhamelIntegrandU6 {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t)
    (htT : t ≤ T) (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (v : W162 T) :
    IntervalIntegrable (fun s : ℝ ↦ duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s)
      volume 0 t := by
  have hasm : AEStronglyMeasurable
      (fun s : ℝ ↦ duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s)
      ((volume : Measure ℝ).restrict (Set.Ioc 0 t)) := by
    have hsub : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right htT
    have hforc : AEStronglyMeasurable
        (fun s : ℝ ↦ kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v s))
        ((volume : Measure ℝ).restrict (Set.Ioc 0 t)) :=
      ((kernelDx6MultOp G G6 hG_int hG6 hG6_int).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_forcingFourierSlice hF T v)).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hpair : AEStronglyMeasurable
        (fun s : ℝ ↦
          (t - s, kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v s)))
        ((volume : Measure ℝ).restrict (Set.Ioc 0 t)) :=
      ((continuous_const.sub continuous_id).aestronglyMeasurable).prodMk hforc
    exact (continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable hpair
  have hdom : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)) volume 0 t :=
    (((intervalIntegrable_norm_stripSliceLp (ht0.trans htT) (W162.val v)).mono_set
      (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht0 htT))).const_mul hF.k |>.add
        intervalIntegrable_const).const_mul _
  refine hdom.mono_fun' (by rwa [Set.uIoc_of_le ht0]) ?_
  rw [Set.uIoc_of_le ht0]
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
    norm_duhamelIntegrandU6_le ha hs.1.le hs.2 htT b G G6 hG_int hG6 hG6_int hF v

/-- Duhamel Fourier curve $\widehat{u}(\cdot, t) \in L^2(\mathbb{R}; \mathbb{C})$. -/
@[expose] def duhamelUHat (a b : ℝ) (ha : 0 ≤ a) (G : ℝ → ℝ) (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ) (u₀ : SpaceH6) (v : W162 T) (t : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  semigroupOp a b t ha (u0Hat u₀) +
    ∫ s in (0 : ℝ)..t, duhamelIntegrandU a b ha G hG hF T v t s

/-- Definitional unfolding of `duhamelUHat`. -/
theorem duhamelUHat_def (a b : ℝ) (ha : 0 ≤ a) (G : ℝ → ℝ) (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ) (u₀ : SpaceH6) (v : W162 T) (t : ℝ) :
    duhamelUHat a b ha G hG hF T u₀ v t =
      semigroupOp a b t ha (u0Hat u₀) +
        ∫ s in (0 : ℝ)..t, duhamelIntegrandU a b ha G hG hF T v t s :=
  rfl

/-- Sixth-derivative Duhamel Fourier curve $\widehat{\partial_x^6 u}(\cdot, t) \in
L^2(\mathbb{R}; \mathbb{C})$. -/
@[expose] def duhamelU6Hat (a b : ℝ) (ha : 0 ≤ a) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (u₀ : SpaceH6) (v : W162 T) (t : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  semigroupOp a b t ha (u0Dx6Hat u₀) +
    ∫ s in (0 : ℝ)..t, duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s

/-- Definitional unfolding of `duhamelU6Hat`. -/
theorem duhamelU6Hat_def (a b : ℝ) (ha : 0 ≤ a) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (u₀ : SpaceH6) (v : W162 T) (t : ℝ) :
    duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t =
      semigroupOp a b t ha (u0Dx6Hat u₀) +
        ∫ s in (0 : ℝ)..t, duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s :=
  rfl

/-- Time-derivative Duhamel Fourier curve $\partial_t \widehat{u}(\cdot, t) \in
L^2(\mathbb{R}; \mathbb{C})$. -/
@[expose] def duhamelUtHat (a b : ℝ) (ha : 0 ≤ a) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (u₀ : SpaceH6) (v : W162 T) (t : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t +
    ((b : ℂ) • freqFirstOfPair (duhamelUHat a b ha G hG_int hF T u₀ v t)
      (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)) +
    ((a : ℂ) • duhamelUHat a b ha G hG_int hF T u₀ v t) +
    kernelMultOp G hG_int (forcingFourierSlice hF T v t)

/-- Definitional unfolding of `duhamelUtHat`. -/
theorem duhamelUtHat_def (a b : ℝ) (ha : 0 ≤ a) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (u₀ : SpaceH6) (v : W162 T) (t : ℝ) :
    duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t =
      duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t +
        ((b : ℂ) • freqFirstOfPair (duhamelUHat a b ha G hG_int hF T u₀ v t)
          (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)) +
        ((a : ℂ) • duhamelUHat a b ha G hG_int hF T u₀ v t) +
        kernelMultOp G hG_int (forcingFourierSlice hF T v t) :=
  rfl

private def cutoffTent (n : ℕ) (p : ℝ) : ℝ :=
  min 1 (max 0 ((n + 2 : ℝ) - |p|))

private lemma continuous_cutoffTent (n : ℕ) : Continuous (cutoffTent n) := by
  unfold cutoffTent; fun_prop

private lemma cutoffTent_nonneg (n : ℕ) (p : ℝ) : 0 ≤ cutoffTent n p :=
  le_min zero_le_one (le_max_left 0 _)

private lemma cutoffTent_le_one (n : ℕ) (p : ℝ) : cutoffTent n p ≤ 1 :=
  min_le_left 1 _

private lemma cutoffTent_eq_one_of_le {n : ℕ} {p : ℝ} (hp : |p| ≤ n + 1) :
    cutoffTent n p = 1 := by
  unfold cutoffTent
  exact min_eq_left (le_max_of_le_right (by linarith))

private lemma cutoffTent_eq_zero_of_ge {n : ℕ} {p : ℝ} (hp : n + 2 ≤ |p|) :
    cutoffTent n p = 0 := by
  unfold cutoffTent
  have hnonpos : (n + 2 : ℝ) - |p| ≤ 0 := by linarith
  rw [max_eq_left hnonpos, min_eq_right zero_le_one]

private def truncDx6Mult (n : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  bddMultLp
    (fun p : ℝ ↦ ((cutoffTent n p * (-p ^ 6) : ℝ) : ℂ))
    (by have := continuous_cutoffTent n; fun_prop)
    ((n + 2 : ℝ) ^ 6)
    (by positivity)
    (fun p ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (cutoffTent_nonneg n p)]
      by_cases hp : |p| ≤ n + 2
      · have hp6 : |p ^ 6| ≤ (n + 2 : ℝ) ^ 6 := by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg p) hp 6
        calc cutoffTent n p * |p ^ 6|
            ≤ 1 * |p ^ 6| := mul_le_mul_of_nonneg_right (cutoffTent_le_one n p) (abs_nonneg _)
          _ = |p ^ 6| := one_mul _
          _ ≤ (n + 2 : ℝ) ^ 6 := hp6
      · push Not at hp
        rw [cutoffTent_eq_zero_of_ge hp.le, zero_mul]
        positivity)

private def truncIdMult (n : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  bddMultLp
    (fun p : ℝ ↦ ((cutoffTent n p : ℝ) : ℂ))
    (by have := continuous_cutoffTent n; fun_prop)
    1
    zero_le_one
    (fun p ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (cutoffTent_nonneg n p)]
      exact cutoffTent_le_one n p)

/-- Spatial Fourier identity $\widehat{\partial_x^6 u}(p, t) = -p^6 \widehat{u}(p, t)$ a.e. -/
theorem coeFn_duhamelU6Hat_ae {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    (⇑(duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) * duhamelUHat a b ha G hG_int hF T u₀ v t p := by
  have htrunc_eq : ∀ n : ℕ,
      truncDx6Mult n (duhamelUHat a b ha G hG_int hF T u₀ v t) =
        truncIdMult n (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) := by
    intro n
    dsimp only [duhamelUHat, duhamelU6Hat]
    rw [map_add, map_add,
      ← (truncDx6Mult n).intervalIntegral_comp_comm
        (intervalIntegrable_duhamelIntegrandU ha ht0 htT b G hG_int hF v),
      ← (truncIdMult n).intervalIntegral_comp_comm
        (intervalIntegrable_duhamelIntegrandU6 ha ht0 htT b G G6 hG_int hG6 hG6_int hF v)]
    congr 1
    · apply Lp.ext
      have h1 : (⇑(truncDx6Mult n (semigroupOp a b t ha (u0Hat u₀))) : ℝ → ℂ) =ᵐ[volume]
          fun p ↦ ((cutoffTent n p * (-p ^ 6) : ℝ) : ℂ) * semigroupOp a b t ha (u0Hat u₀) p :=
        coeFn_bddMultLp _ _ _ _ _ _
      have h2 : (⇑(truncIdMult n (semigroupOp a b t ha (u0Dx6Hat u₀))) : ℝ → ℂ) =ᵐ[volume]
          fun p ↦ ((cutoffTent n p : ℝ) : ℂ) * semigroupOp a b t ha (u0Dx6Hat u₀) p :=
        coeFn_bddMultLp _ _ _ _ _ _
      filter_upwards [h1, h2,
        coeFn_semigroupOp a b t ha (u0Hat u₀),
        coeFn_semigroupOp a b t ha (u0Dx6Hat u₀),
        coeFn_u0Dx6Hat_ae u₀] with p hp1 hp2 h3 h4 h5
      rw [hp1, hp2, h3, h4, h5]
      push_cast
      ring
    · refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
      apply Lp.ext
      have h1 :
          (⇑(truncDx6Mult n (duhamelIntegrandU a b ha G hG_int hF T v t s)) : ℝ → ℂ) =ᵐ[volume]
            fun p ↦ ((cutoffTent n p * (-p ^ 6) : ℝ) : ℂ) *
              duhamelIntegrandU a b ha G hG_int hF T v t s p :=
        coeFn_bddMultLp _ _ _ _ _ _
      have h2 :
          (⇑(truncIdMult n (duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s)) :
              ℝ → ℂ) =ᵐ[volume]
            fun p ↦ ((cutoffTent n p : ℝ) : ℂ) *
              duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s p :=
        coeFn_bddMultLp _ _ _ _ _ _
      filter_upwards [h1, h2,
        coeFn_semigroupOp a b (t - s) ha (kernelMultOp G hG_int (forcingFourierSlice hF T v s)),
        coeFn_semigroupOp a b (t - s) ha
          (kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v s)),
        coeFn_kernelMultOp G hG_int (forcingFourierSlice hF T v s),
        coeFn_kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v s)]
        with p hp1 hp2 h3 h4 h5 h6
      rw [hp1, hp2]
      dsimp only [duhamelIntegrandU, duhamelIntegrandU6]
      rw [h3, h4, h5, h6]
      push_cast
      ring
  have hae_n : ∀ n : ℕ, ∀ᵐ p : ℝ, |p| ≤ n + 1 →
      duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t p =
        ((-p ^ 6 : ℝ) : ℂ) * duhamelUHat a b ha G hG_int hF T u₀ v t p := by
    intro n
    have h1 :
        (⇑(truncDx6Mult n (duhamelUHat a b ha G hG_int hF T u₀ v t)) : ℝ → ℂ) =ᵐ[volume]
          fun p ↦ ((cutoffTent n p * (-p ^ 6) : ℝ) : ℂ) *
            duhamelUHat a b ha G hG_int hF T u₀ v t p :=
      coeFn_bddMultLp _ _ _ _ _ _
    have h2 :
        (⇑(truncIdMult n (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)) :
            ℝ → ℂ) =ᵐ[volume]
          fun p ↦ ((cutoffTent n p : ℝ) : ℂ) *
            duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t p :=
      coeFn_bddMultLp _ _ _ _ _ _
    have heq := Lp.ext_iff.mp (htrunc_eq n)
    filter_upwards [h1, h2, heq] with p hp1 hp2 h3 hp
    rw [hp1, hp2, cutoffTent_eq_one_of_le hp] at h3
    simpa [mul_comm] using h3.symm
  filter_upwards [ae_all_iff.mpr hae_n] with p hp
  obtain ⟨N, hN⟩ := exists_nat_ge |p|
  exact hp N (by linarith)

/-- Frequency-space evolution identity:
$\partial_t \widehat{u}(p, t) = (-p^6 + i b p + a)\,\widehat{u}(p, t) +
\sqrt{2\pi}\,\widehat{G}(p)\,\widehat{f_v}(p, t)$ a.e. -/
theorem coeFn_duhamelUtHat_ae {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    (⇑(duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ symbol a b p * duhamelUHat a b ha G hG_int hF T u₀ v t p +
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourier1DReal G p *
          forcingFourierSlice hF T v t p := by
  let uH := duhamelUHat a b ha G hG_int hF T u₀ v t
  let u6H := duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t
  have hu6 := coeFn_duhamelU6Hat_ae ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v
  have h1st := coeFn_freqFirstOfPair uH u6H hu6
  have hker := coeFn_kernelMultOp G hG_int (forcingFourierSlice hF T v t)
  dsimp only [duhamelUtHat]
  filter_upwards [Lp.coeFn_add (u6H + ((b : ℂ) • freqFirstOfPair uH u6H) + ((a : ℂ) • uH))
      (kernelMultOp G hG_int (forcingFourierSlice hF T v t)),
    Lp.coeFn_add (u6H + ((b : ℂ) • freqFirstOfPair uH u6H)) ((a : ℂ) • uH),
    Lp.coeFn_add u6H ((b : ℂ) • freqFirstOfPair uH u6H),
    Lp.coeFn_smul (b : ℂ) (freqFirstOfPair uH u6H),
    Lp.coeFn_smul (a : ℂ) uH,
    hu6, h1st, hker] with p ha1 ha2 ha3 hs1 hs2 hpu6 hp1st hpker
  change (u6H + ((b : ℂ) • freqFirstOfPair uH u6H) + ((a : ℂ) • uH) +
    kernelMultOp G hG_int (forcingFourierSlice hF T v t)) p = _
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hs1, Pi.smul_apply,
    hs2, Pi.smul_apply, hpu6, hp1st, hpker]
  dsimp only [symbol, uH]
  simp only [smul_eq_mul]
  push_cast
  ring

/-! ### 5. Hermitian Symmetry and Physical-Space Duhamel Lifts (`\label{uxtl2}`–`\label{dudtl2}`) -/

private def conjNegLinearIsometry :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap :=
    { toFun := fun g ↦
        Complex.conjCLE.toContinuousLinearMap.compLp
          (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g)
      map_add' := fun g₁ g₂ ↦ by
        rw [map_add]
        let d₁ := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g₁
        let d₂ := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g₂
        apply Lp.ext
        filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (d₁ + d₂),
          Lp.coeFn_add (Complex.conjCLE.toContinuousLinearMap.compLp d₁)
            (Complex.conjCLE.toContinuousLinearMap.compLp d₂),
          Complex.conjCLE.toContinuousLinearMap.coeFn_compLp d₁,
          Complex.conjCLE.toContinuousLinearMap.coeFn_compLp d₂,
          Lp.coeFn_add d₁ d₂] with p h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply]
        have hc : c • g = (c : ℂ) • g := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_smul c g, Lp.coeFn_smul (c : ℂ) g] with p h1 h2
          rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul]
          rfl
        rw [hc, map_smul]
        let d := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g
        apply Lp.ext
        filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp ((c : ℂ) • d),
          Lp.coeFn_smul c (Complex.conjCLE.toContinuousLinearMap.compLp d),
          Complex.conjCLE.toContinuousLinearMap.coeFn_compLp d,
          Lp.coeFn_smul (c : ℂ) d] with p h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
        simp [Complex.real_smul, Complex.conj_ofReal] }
  norm_map' := fun g ↦ by
    have h1 : ‖Complex.conjCLE.toContinuousLinearMap.compLp
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g)‖ ^ 2 =
        ‖Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g)] with p hp
      simp [hp]
    have h2 : ‖Complex.conjCLE.toContinuousLinearMap.compLp
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g)‖ =
        ‖Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g‖ := by
      nlinarith [norm_nonneg (Complex.conjCLE.toContinuousLinearMap.compLp
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g)),
        norm_nonneg (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g)]
    change ‖Complex.conjCLE.toContinuousLinearMap.compLp
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g)‖ = ‖g‖
    rw [h2, LinearIsometryEquiv.norm_map]

private lemma isHermitianLp_iff_conjNeg_eq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    IsHermitianLp g ↔ conjNegLinearIsometry g = g := by
  rw [isHermitianLp_iff]
  have hdil := Lp.coeFn_dilateLinearIsometryEquiv (-1 : ℝ) (by norm_num) g
  have hcomp := Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
    (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) g)
  constructor
  · intro hg
    apply Lp.ext
    filter_upwards [hcomp, hdil, hg] with p h1 h2 h3
    dsimp only [conjNegLinearIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h1, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, h2, neg_one_smul, abs_neg,
      abs_one, Real.one_rpow, one_smul, ← Complex.star_def, h3, star_star]
  · intro heq
    have hcoe := Lp.ext_iff.mp heq
    filter_upwards [hcomp, hdil, hcoe] with p h1 h2 h3
    dsimp only [conjNegLinearIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk] at h3
    rw [h1, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, h2, neg_one_smul, abs_neg,
      abs_one, Real.one_rpow, one_smul, ← Complex.star_def] at h3
    exact (star_eq_iff_star_eq.mp h3).symm

private lemma isHermitianLp_add {g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : IsHermitianLp g₁) (h₂ : IsHermitianLp g₂) : IsHermitianLp (g₁ + g₂) := by
  rw [isHermitianLp_iff_conjNeg_eq] at h₁ h₂ ⊢
  rw [map_add, h₁, h₂]

private lemma isHermitianLp_real_smul (c : ℝ) {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : IsHermitianLp g) : IsHermitianLp ((c : ℂ) • g) := by
  rw [isHermitianLp_iff_conjNeg_eq] at hg ⊢
  have heq : ((c : ℂ) • g) = c • g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (c : ℂ) g, Lp.coeFn_smul c g] with p h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul]
    rfl
  rw [heq, map_smul, hg]

theorem isHermitianLp_duhamelUHat {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G : ℝ → ℝ) (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    IsHermitianLp (duhamelUHat a b ha G hG hF T u₀ v t) := by
  dsimp only [duhamelUHat]
  refine isHermitianLp_add (isHermitianLp_semigroupOp a b t ha (isHermitianLp_u0Hat u₀)) ?_
  rw [isHermitianLp_iff_conjNeg_eq]
  change conjNegLinearIsometry.toContinuousLinearMap
      (∫ s in (0 : ℝ)..t, duhamelIntegrandU a b ha G hG hF T v t s) =
    ∫ s in (0 : ℝ)..t, duhamelIntegrandU a b ha G hG hF T v t s
  rw [← conjNegLinearIsometry.toContinuousLinearMap.intervalIntegral_comp_comm
    (intervalIntegrable_duhamelIntegrandU ha ht0 htT b G hG hF v)]
  congr 1
  ext s
  exact Lp.ext_iff.mp ((isHermitianLp_iff_conjNeg_eq _).mp
    (isHermitianLp_semigroupOp a b (t - s) ha
      (isHermitianLp_kernelMultOp G hG (isHermitianLp_forcingFourierSlice hF T v s))))

theorem isHermitianLp_duhamelU6Hat {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) :
    IsHermitianLp (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) := by
  dsimp only [duhamelU6Hat]
  refine isHermitianLp_add (isHermitianLp_semigroupOp a b t ha (isHermitianLp_u0Dx6Hat u₀)) ?_
  rw [isHermitianLp_iff_conjNeg_eq]
  change conjNegLinearIsometry.toContinuousLinearMap
      (∫ s in (0 : ℝ)..t, duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s) =
    ∫ s in (0 : ℝ)..t, duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s
  rw [← conjNegLinearIsometry.toContinuousLinearMap.intervalIntegral_comp_comm
    (intervalIntegrable_duhamelIntegrandU6 ha ht0 htT b G G6 hG_int hG6 hG6_int hF v)]
  congr 1
  ext s
  exact Lp.ext_iff.mp ((isHermitianLp_iff_conjNeg_eq _).mp
    (isHermitianLp_semigroupOp a b (t - s) ha
      (isHermitianLp_kernelDx6MultOp G G6 hG_int hG6 hG6_int
        (isHermitianLp_forcingFourierSlice hF T v s))))

theorem isHermitianLp_duhamelUtHat {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) :
    IsHermitianLp (duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) := by
  dsimp only [duhamelUtHat]
  refine isHermitianLp_add (isHermitianLp_add (isHermitianLp_add
    (isHermitianLp_duhamelU6Hat ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v)
    (isHermitianLp_real_smul b (isHermitianLp_freqFirstOfPair
      (isHermitianLp_duhamelUHat ha ht0 htT b G hG_int hF u₀ v)
      (isHermitianLp_duhamelU6Hat ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v))))
    (isHermitianLp_real_smul a (isHermitianLp_duhamelUHat ha ht0 htT b G hG_int hF u₀ v)))
    (isHermitianLp_kernelMultOp G hG_int (isHermitianLp_forcingFourierSlice hF T v t))

/-- Real-valued physical-space Duhamel slice $\mathcal{F}^{-1}\widehat{u}(\cdot, t) \in
L^2(\mathbb{R})$. -/
@[expose] def duhamelUSlice (a b : ℝ) (ha : 0 ≤ a) (G : ℝ → ℝ) (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ) (u₀ : SpaceH6) (v : W162 T) (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  invFourierRealSlice (duhamelUHat a b ha G hG hF T u₀ v t)

theorem duhamelUSlice_def (a b : ℝ) (ha : 0 ≤ a) (G : ℝ → ℝ) (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ) (u₀ : SpaceH6) (v : W162 T) (t : ℝ) :
    duhamelUSlice a b ha G hG hF T u₀ v t =
      invFourierRealSlice (duhamelUHat a b ha G hG hF T u₀ v t) := rfl

/-- Real-valued physical-space sixth-derivative Duhamel slice
$\mathcal{F}^{-1}\widehat{\partial_x^6 u}(\cdot, t) \in L^2(\mathbb{R})$. -/
@[expose] def duhamelU6Slice (a b : ℝ) (ha : 0 ≤ a) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (u₀ : SpaceH6) (v : W162 T) (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  invFourierRealSlice (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)

theorem duhamelU6Slice_def (a b : ℝ) (ha : 0 ≤ a) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (u₀ : SpaceH6) (v : W162 T) (t : ℝ) :
    duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t =
      invFourierRealSlice (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) := rfl

/-- Real-valued physical-space time-derivative Duhamel slice
$\mathcal{F}^{-1}\partial_t \widehat{u}(\cdot, t) \in L^2(\mathbb{R})$. -/
@[expose] def duhamelUtSlice (a b : ℝ) (ha : 0 ≤ a) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (u₀ : SpaceH6) (v : W162 T) (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  invFourierRealSlice (duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)

theorem duhamelUtSlice_def (a b : ℝ) (ha : 0 ≤ a) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (T : ℝ)
    (u₀ : SpaceH6) (v : W162 T) (t : ℝ) :
    duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t =
      invFourierRealSlice (duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) := rfl

theorem fourier1DRealLp_duhamelUSlice {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G : ℝ → ℝ) (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    fourier1DRealLp (duhamelUSlice a b ha G hG hF T u₀ v t) =
      duhamelUHat a b ha G hG hF T u₀ v t :=
  fourier1DRealLp_invFourierRealSlice_of_hermitian
    (isHermitianLp_duhamelUHat ha ht0 htT b G hG hF u₀ v)

theorem norm_duhamelUSlice {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G : ℝ → ℝ) (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    ‖duhamelUSlice a b ha G hG hF T u₀ v t‖ = ‖duhamelUHat a b ha G hG hF T u₀ v t‖ :=
  norm_invFourierRealSlice_of_hermitian
    (isHermitianLp_duhamelUHat ha ht0 htT b G hG hF u₀ v)

theorem fourier1DRealLp_duhamelU6Slice {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) :
    fourier1DRealLp (duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) =
      duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t :=
  fourier1DRealLp_invFourierRealSlice_of_hermitian
    (isHermitianLp_duhamelU6Hat ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v)

theorem norm_duhamelU6Slice {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) :
    ‖duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t‖ =
      ‖duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t‖ :=
  norm_invFourierRealSlice_of_hermitian
    (isHermitianLp_duhamelU6Hat ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v)

theorem fourier1DRealLp_duhamelUtSlice {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) :
    fourier1DRealLp (duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) =
      duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t :=
  fourier1DRealLp_invFourierRealSlice_of_hermitian
    (isHermitianLp_duhamelUtHat ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v)

theorem norm_duhamelUtSlice {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ)
    (hG_int : Integrable G volume) (hG6 : HasWeakIterDeriv1D 6 G G6)
    (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) :
    ‖duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t‖ =
      ‖duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t‖ :=
  norm_invFourierRealSlice_of_hermitian
    (isHermitianLp_duhamelUtHat ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v)

end Papers.arxiv_2504_10628

end
