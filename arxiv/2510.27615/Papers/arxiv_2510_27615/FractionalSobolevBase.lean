module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
public import PaperLib.Analysis.Fourier.PeriodicSobolev.NegativeOrder
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Papers.arxiv_2510_27615.FourierTorus

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real-Order Periodic Fractional Sobolev Spaces, Hilbert Basis, and Bessel Duality

This module establishes the core $L^2(\mathbb{T}^d)$ orthonormal completeness and Parseval
identities for `realTrigProd`, the real-order periodic Sobolev Hilbert spaces
$H^\sigma(\mathbb{T}^d)$ ($\sigma \in \mathbb{R}$, retaining the zero frequency mode) on
$\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$, the Bessel potential isomorphism
$(I - \Delta)^{-s} : H^{-s} \simeq H^s$, the duality pairing $\langle \cdot, \cdot \rangle$,
the spectral partial derivatives and Laplacian, and the $H^{-s}/H^{-(s-1)}$ diffusion energy
identity from Lyu and Lei (`arXiv:2510.27615v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.27615».realTrigProdLp`, `Papers.«arxiv-2510.27615».realTrigHilbertBasis`,
  `Papers.«arxiv-2510.27615».hasSum_cubeTrigCoeff_mul`,
  `Papers.«arxiv-2510.27615».hasSum_cubeTrigCoeff_sq`, and
  `Papers.«arxiv-2510.27615».hasSum_sub_cubeProjFun_sq`: completeness of `realTrigProd` as a
  Hilbert basis of $L^2(\mathbb{T}^d)$ and Parseval identities for functions and projections.
* `Papers.«arxiv-2510.27615».torusModeWeight`,
  `Papers.«arxiv-2510.27615».summable_torusModeWeight_neg_rpow`,
  `Papers.«arxiv-2510.27615».summable_freqSq_mul_torusModeWeight_neg_rpow`,
  `Papers.«arxiv-2510.27615».TorusFracSobolev`, and
  `Papers.«arxiv-2510.27615».TorusFracSobolev.toLower`: mode weights, lattice summability,
  real-order periodic Sobolev Hilbert spaces $H^\sigma(\mathbb{T}^d)$, and continuous inclusions.
* `Papers.«arxiv-2510.27615».besselPotential`, `Papers.«arxiv-2510.27615».fracSobolevPairing`,
  `Papers.«arxiv-2510.27615».fracPartialDeriv`, and
  `Papers.«arxiv-2510.27615».fracLaplacian`: Bessel potential isometry, duality pairing, spectral
  partial derivatives and Laplacian, and the diffusion energy identity.

## Source correspondence

* Section 3 (Proposition 2 (`prop:u_K_mu`), Proposition 3 (`prop:u_u_K`), and surrounding energy
  estimates in `arXiv:2510.27615v3`).

## Formalization notes

* None in the fractional Sobolev base infrastructure; see
  `Papers/arxiv-2510.27615/README.md (## Formalization Notes)` for the regularity hypotheses
  needed on $a, r$ for the $H^{s-1}$ multiplier bounds in Section 3.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2510_27615

/-! ### 1. Orthonormal Completeness and Parseval Identities on $L^2(\mathbb{T}^d)$ -/

section TorusL2Basis

private theorem memLp_realTrigProd {d : ℕ} (k : Fin d → ℤ) :
    MemLp (realTrigProd k) 2 (torusMeasure d) :=
  MemLp.of_bound (continuous_realTrigProd k).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_realTrigProd_le_one k x)

/-- Real trigonometric basis function `realTrigProd k` viewed in `Lp ℝ 2 (torusMeasure d)`. -/
def realTrigProdLp (d : ℕ) (k : Fin d → ℤ) : Lp ℝ 2 (torusMeasure d) :=
  (memLp_realTrigProd k).toLp (realTrigProd k)

/-- Almost-everywhere equality between `realTrigProdLp d k` and `realTrigProd k`. -/
theorem coeFn_realTrigProdLp (d : ℕ) (k : Fin d → ℤ) :
    (realTrigProdLp d k : Torus2Pi d → ℝ) =ᵐ[torusMeasure d] realTrigProd k :=
  (memLp_realTrigProd k).coeFn_toLp

/-- `cubeTrigCoeff` respects almost-everywhere equality under `torusMeasure d`. -/
theorem cubeTrigCoeff_congr_ae {d : ℕ} {f g : Torus2Pi d → ℝ}
    (h : f =ᵐ[torusMeasure d] g) (k : Fin d → ℤ) :
    cubeTrigCoeff f k = cubeTrigCoeff g k := by
  rw [cubeTrigCoeff_def, cubeTrigCoeff_def]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Inner product of `realTrigProdLp d k` with `f : Lp ℝ 2 (torusMeasure d)` equals
`cubeTrigCoeff f k`. -/
theorem inner_realTrigProdLp (d : ℕ) (k : Fin d → ℤ) (f : Lp ℝ 2 (torusMeasure d)) :
    ⟪realTrigProdLp d k, f⟫_ℝ = cubeTrigCoeff (f : Torus2Pi d → ℝ) k := by
  rw [L2.inner_def, cubeTrigCoeff_def]
  refine integral_congr_ae ((coeFn_realTrigProdLp d k).mono fun x hx ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, hx]

/-- The family `realTrigProdLp d` is orthonormal in `Lp ℝ 2 (torusMeasure d)`. -/
theorem orthonormal_realTrigProdLp (d : ℕ) : Orthonormal ℝ (realTrigProdLp d) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [inner_realTrigProdLp, cubeTrigCoeff_congr_ae (coeFn_realTrigProdLp d l),
    cubeTrigCoeff_def, show (fun x : Torus2Pi d ↦ realTrigProd l x * realTrigProd k x) =
      fun x ↦ realTrigProd k x * realTrigProd l x from funext fun _ ↦ mul_comm _ _,
    integral_realTrigProd_mul]

private theorem fourier_twoPi_eq_unit {m : ℤ} (t : ℝ) :
    fourier (T := 2 * Real.pi) m ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi)) =
      fourier (T := (1 : ℝ)) m (t : UnitAddCircle) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_cast; positivity
  congr 1; push_cast; field_simp [hpi]

private theorem complex_eq_ofReal_mul_sqrt_pi {x r s : ℝ}
    (hr : r = (Real.sqrt Real.pi)⁻¹ * x) (hs : s = Real.sqrt Real.pi) : s * r = x := by
  rw [hs, hr, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne', one_mul]

private theorem fourier_twoPi_eq_linComb_realTrig1D (m : ℤ) :
    ∃ a b : ℂ, ∀ y : AddCircle (2 * Real.pi),
      fourier (T := 2 * Real.pi) m y =
        a * (realTrig1D m y : ℂ) + b * (realTrig1D (-m) y : ℂ) := by
  by_cases hm0 : m = 0
  · subst hm0; refine ⟨(Real.sqrt (2 * Real.pi) : ℂ), 0, fun y ↦ ?_⟩
    rw [fourier_zero, realTrig1D_def]
    simp only [↓reduceIte, zero_mul, add_zero]
    norm_cast; exact (mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne').symm
  · rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
    · have hnot : ¬ (0 < m) := not_lt.2 hm_neg.le
      have hnpos : 0 < -m := neg_pos.2 hm_neg
      have hnne : -m ≠ 0 := neg_ne_zero.2 hm0
      refine ⟨(Real.sqrt Real.pi : ℂ) * Complex.I, (Real.sqrt Real.pi : ℂ), fun y ↦ ?_⟩
      have hre : realTrig1D (-m) y =
          (Real.sqrt Real.pi)⁻¹ * (fourier (T := 2 * Real.pi) m y).re := by
        rw [realTrig1D_def]
        simp only [hnne, hnpos, ↓reduceIte, fourier_neg, starRingEnd_apply]; rfl
      have him : realTrig1D m y = (Real.sqrt Real.pi)⁻¹ * (fourier (T := 2 * Real.pi) m y).im :=
        by rw [realTrig1D_def]; simp only [hm0, hnot, ↓reduceIte]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, zero_add]
        linarith [complex_eq_ofReal_mul_sqrt_pi hre rfl]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        linarith [complex_eq_ofReal_mul_sqrt_pi him rfl]
    · have hnne : -m ≠ 0 := neg_ne_zero.2 hm0
      have hnnot : ¬ (0 < -m) := not_lt.2 (neg_nonpos.2 hm_pos.le)
      refine ⟨(Real.sqrt Real.pi : ℂ), -(Real.sqrt Real.pi : ℂ) * Complex.I, fun y ↦ ?_⟩
      have hre : realTrig1D m y = (Real.sqrt Real.pi)⁻¹ * (fourier (T := 2 * Real.pi) m y).re :=
        by rw [realTrig1D_def]; simp only [hm0, hm_pos, ↓reduceIte]
      have him : realTrig1D (-m) y = -(Real.sqrt Real.pi)⁻¹ * (fourier (T := 2 * Real.pi) m y).im :=
        by rw [realTrig1D_def]; simp only [hnne, hnnot, ↓reduceIte, fourier_neg, starRingEnd_apply]
           change (Real.sqrt Real.pi)⁻¹ * (-(fourier (T := 2 * Real.pi) m y).im) = _; ring
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul,
          Complex.neg_im, neg_zero, mul_one, add_zero]
        linarith [complex_eq_ofReal_mul_sqrt_pi hre rfl]
      · simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one,
          neg_mul, zero_mul]
        linarith [complex_eq_ofReal_mul_sqrt_pi
          (show (-realTrig1D (-m) y) = (Real.sqrt Real.pi)⁻¹ * (fourier m y).im by linarith) rfl]

/-- Any `f : Lp ℝ 2 (torusMeasure d)` whose `cubeTrigCoeff`s all vanish is zero. -/
theorem eq_zero_of_cubeTrigCoeff_eq_zero {d : ℕ} {f : Lp ℝ 2 (torusMeasure d)}
    (hf : ∀ k : Fin d → ℤ, cubeTrigCoeff (f : Torus2Pi d → ℝ) k = 0) : f = 0 := by
  let gFun : UnitAddTorus (Fin d) → ℝ := fun z ↦ (f : Torus2Pi d → ℝ) (unitToTorus2Pi d z)
  have hgMem : MemLp gFun 2 (UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_unitToTorus2Pi d)
  let g : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) := hgMem.toLp gFun
  have hg_ae : (g : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] gFun :=
    (UnitAddTorus.ae_periodicBoxMeasure_iff (by positivity : 0 < 2 * Real.pi)).1 hgMem.coeFn_toLp
  have hmFourier_zero : ∀ k : Fin d → ℤ,
      ∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) z * (gFun z : ℂ)
        ∂UnitAddTorus.periodicBoxMeasure d (2 * Real.pi) = 0 := by
    intro k
    have hcomp (z : UnitAddTorus (Fin d)) : UnitAddTorus.mFourier (-k) z =
        ∏ i : Fin d, fourier (T := 2 * Real.pi) (-k i) (unitToTorus2Pi d z i) := by
      choose t ht using fun i : Fin d ↦ QuotientAddGroup.mk_surjective (z i)
      rw [show z = fun i ↦ (t i : UnitAddCircle) from funext fun i ↦ (ht i).symm,
        unitToTorus2Pi_coe]
      change (∏ i : Fin d, fourier (T := (1 : ℝ)) ((-k) i) (t i : UnitAddCircle)) = _
      simp only [Pi.neg_apply]
      exact Finset.prod_congr rfl fun i _ ↦ (fourier_twoPi_eq_unit (t i)).symm
    choose a b hab using fun i : Fin d ↦ fourier_twoPi_eq_linComb_realTrig1D (-k i)
    have hprod_exp (x : Torus2Pi d) :
        (∏ i : Fin d, fourier (T := 2 * Real.pi) (-k i) (x i)) =
          ∑ ε : Fin d → Bool, (∏ i : Fin d, if ε i then a i else b i) *
            (realTrigProd (fun i ↦ if ε i then -k i else k i) x : ℂ) := by
      have hfac (i : Fin d) : fourier (T := 2 * Real.pi) (-k i) (x i) =
          ∑ s : Bool, (if s then a i else b i) * (realTrig1D (if s then -k i else k i) (x i) : ℂ) :=
        by simpa [Bool.apply_cond, neg_neg] using hab i (x i)
      simp_rw [hfac, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [realTrigProd_def, Complex.ofReal_prod, Finset.prod_mul_distrib]
    rw [show (fun z ↦ UnitAddTorus.mFourier (-k) z * (gFun z : ℂ)) = fun z ↦
        (∏ i : Fin d, fourier (T := 2 * Real.pi) (-k i) (unitToTorus2Pi d z i)) *
          ((f : Torus2Pi d → ℝ) (unitToTorus2Pi d z) : ℂ) from funext fun z ↦ by rw [hcomp z],
      ← integral_torus2Pi_eq d (fun x : Torus2Pi d ↦
        (∏ i : Fin d, fourier (T := 2 * Real.pi) (-k i) (x i)) * ((f x : ℝ) : ℂ))]
    have hf_int : Integrable (f : Torus2Pi d → ℝ) (torusMeasure d) :=
      (Lp.memLp f).integrable one_le_two
    have hint_ε : ∀ ε ∈ (Finset.univ : Finset (Fin d → Bool)), Integrable
        (fun x : Torus2Pi d ↦ (∏ i : Fin d, if ε i then a i else b i) *
          ((f x * realTrigProd (fun i ↦ if ε i then -k i else k i) x : ℝ) : ℂ))
        (torusMeasure d) := fun ε _ ↦
      (Complex.ofRealCLM.integrable_comp (integrable_mul_realTrigProd hf_int _)).const_mul _
    rw [show (fun x : Torus2Pi d ↦
          (∏ i : Fin d, fourier (T := 2 * Real.pi) (-k i) (x i)) * ((f x : ℝ) : ℂ)) =
        fun x ↦ ∑ ε : Fin d → Bool, (∏ i : Fin d, if ε i then a i else b i) *
          ((f x * realTrigProd (fun i ↦ if ε i then -k i else k i) x : ℝ) : ℂ) from by
        ext x; rw [hprod_exp x, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ε _ ↦ by push_cast; ring,
      integral_finsetSum Finset.univ hint_ε]
    refine Finset.sum_eq_zero fun ε _ ↦ ?_
    rw [integral_const_mul]
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (integrable_mul_realTrigProd hf_int (fun i ↦ if ε i then -k i else k i))
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm, ← cubeTrigCoeff_def, hf _, Complex.ofReal_zero, mul_zero]
  have hL_pos : 0 < (2 * Real.pi) ^ d := by positivity
  have hg_zero_coeff (k : Fin d → ℤ) :
      UnitAddTorus.torusCosCoeff (g : UnitAddTorus (Fin d) → ℝ) k = 0 ∧
      UnitAddTorus.torusSinCoeff (g : UnitAddTorus (Fin d) → ℝ) k = 0 := by
    have hvol : ∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) z * (gFun z : ℂ) = 0 := by
      have hm := hmFourier_zero k
      rw [UnitAddTorus.integral_periodicBoxMeasure (by positivity : 0 ≤ 2 * Real.pi)] at hm
      exact smul_eq_zero.1 hm |>.resolve_left hL_pos.ne'
    have hg_int : Integrable gFun volume := by
      have hle : (volume : Measure (UnitAddTorus (Fin d))) ≤
          ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ •
            UnitAddTorus.periodicBoxMeasure d (2 * Real.pi) := by
        rw [UnitAddTorus.periodicBoxMeasure_def, smul_smul,
          ← ENNReal.ofReal_mul (inv_pos.2 hL_pos).le, inv_mul_cancel₀ hL_pos.ne',
          ENNReal.ofReal_one, one_smul]
      exact ((hgMem.integrable one_le_two).smul_measure ENNReal.ofReal_ne_top).mono_measure hle
    have hint_c : Integrable (fun z : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-k) z * (gFun z : ℂ)) :=
      (Complex.ofRealCLM.integrable_comp hg_int).bdd_smul 1
        (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun z ↦
          ((UnitAddTorus.mFourier (-k)).norm_coe_le_norm z).trans_eq
            (UnitAddTorus.mFourier_norm (n := -k)))
    rw [UnitAddTorus.torusCosCoeff_congr_ae hg_ae, UnitAddTorus.torusSinCoeff_congr_ae hg_ae,
      UnitAddTorus.torusCosCoeff_def, UnitAddTorus.torusSinCoeff_def]
    constructor
    · have hre := Complex.reCLM.integral_comp_comm hint_c
      rw [hvol, map_zero] at hre; rw [← hre]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        simp [Complex.reCLM_apply, Complex.mul_re, smul_eq_mul])
    · have him := Complex.imCLM.integral_comp_comm hint_c
      rw [hvol, map_zero] at him; rw [← him]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        simp [Complex.imCLM_apply, Complex.mul_im, smul_eq_mul])
  have hg_eq_zero : g = 0 := UnitAddTorus.eq_of_torusCoeff_eq_periodic (by positivity)
    (fun k ↦ by rw [(hg_zero_coeff k).1, UnitAddTorus.torusCosCoeff_zero_periodic (by positivity)])
    (fun k ↦ by rw [(hg_zero_coeff k).2, UnitAddTorus.torusSinCoeff_zero_periodic (by positivity)])
  have hnorm_sq : ‖f‖ ^ 2 = 0 := by
    have hf_sq : ‖f‖ ^ 2 = ∫ x : Torus2Pi d, (f x) ^ 2 ∂torusMeasure d := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
    have hg_sq : ‖g‖ ^ 2 = ∫ z : UnitAddTorus (Fin d), gFun z ^ 2
        ∂UnitAddTorus.periodicBoxMeasure d (2 * Real.pi) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hgMem.coeFn_toLp.mono fun z hz ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hz, sq])
    rw [hf_sq, integral_torus2Pi_eq d (fun x ↦ (f x) ^ 2), ← hg_sq, hg_eq_zero, norm_zero,
      zero_pow two_ne_zero]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq)

/-- Orthonormal Hilbert basis `{realTrigProdLp d k : k ∈ Fin d → ℤ}` of
`Lp ℝ 2 (torusMeasure d)`. -/
def realTrigHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℝ (Lp ℝ 2 (torusMeasure d)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_realTrigProdLp d) (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    exact eq_zero_of_cubeTrigCoeff_eq_zero fun k ↦
      by rw [← inner_realTrigProdLp]; exact hf _ (Submodule.subset_span ⟨k, rfl⟩))

/-- Evaluation of `realTrigHilbertBasis d` at `k` gives `realTrigProdLp d k`. -/
@[simp] theorem realTrigHilbertBasis_apply (d : ℕ) (k : Fin d → ℤ) :
    realTrigHilbertBasis d k = realTrigProdLp d k := by
  simp [realTrigHilbertBasis]

/-- Representation coefficients of `f : Lp ℝ 2 (torusMeasure d)` in `realTrigHilbertBasis d`
equal `cubeTrigCoeff (f : Torus2Pi d → ℝ) k`. -/
@[simp] theorem realTrigHilbertBasis_repr_apply (d : ℕ) (f : Lp ℝ 2 (torusMeasure d))
    (k : Fin d → ℤ) :
    (realTrigHilbertBasis d).repr f k = cubeTrigCoeff (f : Torus2Pi d → ℝ) k := by
  rw [(realTrigHilbertBasis d).repr_apply_apply, realTrigHilbertBasis_apply, inner_realTrigProdLp]

/-- Parseval identity on $L^2(\mathbb{T}^d)$ for `realTrigProd`. -/
theorem hasSum_cubeTrigCoeff_mul {d : ℕ} {f g : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) (hg : MemLp g 2 (torusMeasure d)) :
    HasSum (fun k : Fin d → ℤ ↦ cubeTrigCoeff f k * cubeTrigCoeff g k)
      (∫ x : Torus2Pi d, f x * g x ∂torusMeasure d) := by
  let fLp := hf.toLp f; let gLp := hg.toLp g
  have hinner : ⟪fLp, gLp⟫_ℝ = ∫ x : Torus2Pi d, f x * g x ∂torusMeasure d := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]
  rw [← hinner]
  refine ((realTrigHilbertBasis d).hasSum_inner_mul_inner fLp gLp).congr_fun fun k ↦ ?_
  have hcomm : ⟪fLp, (realTrigHilbertBasis d) k⟫_ℝ = ⟪(realTrigHilbertBasis d) k, fLp⟫_ℝ :=
    real_inner_comm _ _
  rw [hcomm, ← (realTrigHilbertBasis d).repr_apply_apply,
    ← (realTrigHilbertBasis d).repr_apply_apply, realTrigHilbertBasis_repr_apply,
    realTrigHilbertBasis_repr_apply, cubeTrigCoeff_congr_ae hf.coeFn_toLp,
    cubeTrigCoeff_congr_ae hg.coeFn_toLp]

/-- Plancherel identity on $L^2(\mathbb{T}^d)$ for `realTrigProd`. -/
theorem hasSum_cubeTrigCoeff_sq {d : ℕ} {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) :
    HasSum (fun k : Fin d → ℤ ↦ (cubeTrigCoeff f k) ^ 2)
      (∫ x : Torus2Pi d, f x ^ 2 ∂torusMeasure d) := by
  simpa only [sq] using hasSum_cubeTrigCoeff_mul hf hf

/-- Parseval series representation of the cube Fourier projection residual error. -/
theorem hasSum_sub_cubeProjFun_sq {d : ℕ} (K : ℕ) {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) :
    HasSum (fun k : Fin d → ℤ ↦ if k ∈ cubeModes d K then 0 else (cubeTrigCoeff f k) ^ 2)
      (∫ x : Torus2Pi d, (f x - cubeProjFun K f x) ^ 2 ∂torusMeasure d) := by
  have hfin : HasSum (fun k : Fin d → ℤ ↦ if k ∈ cubeModes d K then (cubeTrigCoeff f k) ^ 2 else 0)
      (∑ k ∈ cubeModes d K, (cubeTrigCoeff f k) ^ 2) := by
    have h : HasSum (fun k : Fin d → ℤ ↦ if k ∈ cubeModes d K then (cubeTrigCoeff f k) ^ 2 else 0)
        (∑ k ∈ cubeModes d K, if k ∈ cubeModes d K then (cubeTrigCoeff f k) ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero (s := cubeModes d K) fun k hk ↦ by simp [hk]
    simpa only [Finset.sum_ite_mem, Finset.inter_self] using h
  have hdiff := (hasSum_cubeTrigCoeff_sq hf).sub hfin
  rw [← integral_cubeProjFun_sq K f, ← integral_sub_cubeProjFun_sq K hf] at hdiff
  refine hdiff.congr_fun fun k ↦ ?_
  by_cases hk : k ∈ cubeModes d K <;> simp [hk]

end TorusL2Basis

/-! ### 2. Mode Weight, Lattice Summability, and Real-Order Hilbert Sobolev Spaces -/

section TorusFracSobolevSpace

/-- Sobolev mode weight `1 + |k|^2 = 1 + ∑ j, (k j)^2` on `Fin d → ℤ`. -/
def torusModeWeight {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  1 + ∑ j : Fin d, (k j : ℝ) ^ 2

/-- Definitional unfolding of `torusModeWeight`. -/
theorem torusModeWeight_def {d : ℕ} (k : Fin d → ℤ) :
    torusModeWeight k = 1 + ∑ j : Fin d, (k j : ℝ) ^ 2 := by rfl

/-- `1 ≤ torusModeWeight k`. -/
theorem one_le_torusModeWeight {d : ℕ} (k : Fin d → ℤ) : 1 ≤ torusModeWeight k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `0 < torusModeWeight k`. -/
theorem torusModeWeight_pos {d : ℕ} (k : Fin d → ℤ) : 0 < torusModeWeight k :=
  lt_of_lt_of_le zero_lt_one (one_le_torusModeWeight k)

/-- `0 < torusModeWeight k ^ σ` for all `σ : ℝ`. -/
theorem torusModeWeight_rpow_pos {d : ℕ} (σ : ℝ) (k : Fin d → ℤ) :
    0 < torusModeWeight k ^ σ :=
  Real.rpow_pos_of_pos (torusModeWeight_pos k) σ

/-- Symmetry under sign flip: `torusModeWeight (-k) = torusModeWeight k`. -/
@[simp, grind =] theorem torusModeWeight_neg {d : ℕ} (k : Fin d → ℤ) :
    torusModeWeight (-k) = torusModeWeight k := by
  simp only [torusModeWeight_def, Pi.neg_apply, Int.cast_neg, neg_sq]

/-- Symmetry under coordinate sign flip: `torusModeWeight (Function.update k j (-k j)) =
torusModeWeight k`. -/
@[simp, grind =] theorem torusModeWeight_update_neg {d : ℕ} (k : Fin d → ℤ) (j : Fin d) :
    torusModeWeight (Function.update k j (-k j)) = torusModeWeight k := by
  rw [torusModeWeight_def, torusModeWeight_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]

/-- Bridge between `torusModeWeight` and `UnitAddTorus.periodicFreqSq (2 * π)`. -/
theorem torusModeWeight_eq_one_add_periodicFreqSq {d : ℕ} (k : Fin d → ℤ) :
    torusModeWeight k = 1 + UnitAddTorus.periodicFreqSq (2 * Real.pi) k := by
  rw [torusModeWeight_def, UnitAddTorus.periodicFreqSq_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

/-- Lattice summability of `torusModeWeight k ^ (-s)` for `s > d / 2`. -/
theorem summable_torusModeWeight_neg_rpow {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    Summable fun k : Fin d → ℤ ↦ torusModeWeight k ^ (-s) :=
  (UnitAddTorus.summable_inv_one_add_periodicFreqSq_rpow (by positivity : 0 < 2 * Real.pi) hs).congr
    fun k ↦ by rw [torusModeWeight_eq_one_add_periodicFreqSq]

/-- Gradient-weighted lattice summability `(∑ j, (k j)^2) * torusModeWeight k ^ (-s)` for
`s > d / 2 + 1`. -/
theorem summable_freqSq_mul_torusModeWeight_neg_rpow {d : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) :
    Summable fun k : Fin d → ℤ ↦ (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s) := by
  refine (UnitAddTorus.summable_periodicFreqSq_mul_inv_one_add_periodicFreqSq_rpow
    (by positivity : 0 < 2 * Real.pi) hs).congr fun k ↦ ?_
  rw [torusModeWeight_eq_one_add_periodicFreqSq, UnitAddTorus.periodicFreqSq_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

/-- **Full real-order periodic Sobolev Hilbert space** $H^\sigma(\mathbb{T}^d)$ ($\sigma \in
\mathbb{R}$, retaining the zero frequency mode `k = 0`). -/
@[ext]
structure TorusFracSobolev (d : ℕ) (σ : ℝ) where
  /-- Coefficient sequence in the real orthonormal basis `realTrigProd`. -/
  coeff : (Fin d → ℤ) → ℝ
  /-- Weighted $\ell^2$ summability of order `σ`. -/
  summable_sq : Summable fun k : Fin d → ℤ ↦ torusModeWeight k ^ σ * (coeff k) ^ 2

namespace TorusFracSobolev

variable {d : ℕ} {σ : ℝ}

instance instZero : Zero (TorusFracSobolev d σ) := ⟨⟨0, by simp⟩⟩

instance instAdd : Add (TorusFracSobolev d σ) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff, by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos σ k).le
      (sq_nonneg _)) (fun k ↦ ?_) ((u.summable_sq.add v.summable_sq).mul_left 2)
    have hw := (torusModeWeight_rpow_pos σ k).le
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (u.coeff k - v.coeff k)]⟩⟩

instance instNeg : Neg (TorusFracSobolev d σ) :=
  ⟨fun u ↦ ⟨-u.coeff, u.summable_sq.congr fun k ↦ by simp⟩⟩

instance instSub : Sub (TorusFracSobolev d σ) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff, by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos σ k).le
      (sq_nonneg _)) (fun k ↦ ?_) ((u.summable_sq.add v.summable_sq).mul_left 2)
    have hw := (torusModeWeight_rpow_pos σ k).le
    simp only [Pi.sub_apply]; nlinarith [sq_nonneg (u.coeff k + v.coeff k)]⟩⟩

instance instSMulReal : SMul ℝ (TorusFracSobolev d σ) :=
  ⟨fun c u ↦ ⟨c • u.coeff, (u.summable_sq.mul_left (c ^ 2)).congr fun k ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring⟩⟩

instance instSMulNat : SMul ℕ (TorusFracSobolev d σ) := ⟨fun n u ↦ (n : ℝ) • u⟩
instance instSMulInt : SMul ℤ (TorusFracSobolev d σ) := ⟨fun n u ↦ (n : ℝ) • u⟩

/-- Coefficients of `0` in `TorusFracSobolev d σ`. -/
@[simp, grind =] theorem zero_coeff (k : Fin d → ℤ) : (0 : TorusFracSobolev d σ).coeff k = 0 := rfl
/-- Coefficients of `u + v` in `TorusFracSobolev d σ`. -/
@[simp, grind =] theorem add_coeff (u v : TorusFracSobolev d σ) (k : Fin d → ℤ) :
    (u + v).coeff k = u.coeff k + v.coeff k := rfl
/-- Coefficients of `-u` in `TorusFracSobolev d σ`. -/
@[simp, grind =] theorem neg_coeff (u : TorusFracSobolev d σ) (k : Fin d → ℤ) :
    (-u).coeff k = -u.coeff k := rfl
/-- Coefficients of `u - v` in `TorusFracSobolev d σ`. -/
@[simp, grind =] theorem sub_coeff (u v : TorusFracSobolev d σ) (k : Fin d → ℤ) :
    (u - v).coeff k = u.coeff k - v.coeff k := rfl
/-- Coefficients of `c • u` in `TorusFracSobolev d σ`. -/
@[simp, grind =] theorem smul_coeff (c : ℝ) (u : TorusFracSobolev d σ) (k : Fin d → ℤ) :
    (c • u).coeff k = c * u.coeff k := rfl

instance instAddCommGroup : AddCommGroup (TorusFracSobolev d σ) :=
  Function.Injective.addCommGroup
    (fun u : TorusFracSobolev d σ ↦ u.coeff) (fun _ _ h ↦ TorusFracSobolev.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ funext fun k ↦ (nsmul_eq_mul n (u.coeff k)).symm)
    (fun u n ↦ funext fun k ↦ Int.cast_smul_eq_zsmul ℝ n (u.coeff k))

instance instModuleReal : Module ℝ (TorusFracSobolev d σ) :=
  Function.Injective.module ℝ ⟨⟨fun u : TorusFracSobolev d σ ↦ u.coeff, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ TorusFracSobolev.ext h) fun _ _ ↦ rfl

private theorem memℓp_weightedCoeffs (u : TorusFracSobolev d σ) :
    Memℓp (fun k : Fin d → ℤ ↦ torusModeWeight k ^ (σ / 2) * u.coeff k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine u.summable_sq.congr fun k ↦ ?_
  have hsq : ‖torusModeWeight k ^ (σ / 2) * u.coeff k‖ ^ 2 =
      torusModeWeight k ^ σ * (u.coeff k) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (torusModeWeight_pos k).le]
    congr 2; ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear isometric embedding of `TorusFracSobolev d σ` into `lp (fun _ : Fin d → ℤ ↦ ℝ) 2`. -/
def toSeq : TorusFracSobolev d σ →ₗ[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) 2 where
  toFun u := ⟨fun k ↦ torusModeWeight k ^ (σ / 2) * u.coeff k, memℓp_weightedCoeffs u⟩
  map_add' u v := by ext k; exact mul_add _ _ _
  map_smul' c u := by
    ext k; change torusModeWeight k ^ (σ / 2) * (c * u.coeff k) =
      c * (torusModeWeight k ^ (σ / 2) * u.coeff k); ring

/-- Injectivity of `toSeq`. -/
theorem toSeq_injective : Function.Injective (toSeq (d := d) (σ := σ)) := fun _ _ h ↦ by
  ext k; exact mul_left_cancel₀ (torusModeWeight_rpow_pos (σ / 2) k).ne' (congrArg (fun x ↦ x k) h)

instance instNormedAddCommGroup : NormedAddCommGroup (TorusFracSobolev d σ) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

instance instNormedSpace : NormedSpace ℝ (TorusFracSobolev d σ) :=
  fast_instance% NormedSpace.induced ℝ _ _ toSeq

instance instInnerProductSpace : InnerProductSpace ℝ (TorusFracSobolev d σ) :=
  fast_instance% InnerProductSpace.induced (toSeq (d := d) (σ := σ))

/-- Fourier Parseval formula for the inner product on `TorusFracSobolev d σ`. -/
theorem hasSum_inner (u v : TorusFracSobolev d σ) :
    HasSum (fun k : Fin d → ℤ ↦ torusModeWeight k ^ σ * (u.coeff k * v.coeff k)) ⟪u, v⟫_ℝ := by
  refine (lp.hasSum_inner (𝕜 := ℝ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_
  symm
  change ⟪torusModeWeight k ^ (σ / 2) * u.coeff k,
    torusModeWeight k ^ (σ / 2) * v.coeff k⟫_ℝ = _
  rw [RCLike.inner_apply, conj_trivial]
  calc torusModeWeight k ^ (σ / 2) * v.coeff k * (torusModeWeight k ^ (σ / 2) * u.coeff k)
      = (torusModeWeight k ^ (σ / 2) * torusModeWeight k ^ (σ / 2)) * (u.coeff k * v.coeff k) :=
        by ring
    _ = torusModeWeight k ^ σ * (u.coeff k * v.coeff k) := by
        rw [← Real.rpow_add (torusModeWeight_pos k), add_halves]

/-- Infinite series formula for the inner product on `TorusFracSobolev d σ`. -/
theorem inner_eq_tsum (u v : TorusFracSobolev d σ) :
    ⟪u, v⟫_ℝ = ∑' k : Fin d → ℤ, torusModeWeight k ^ σ * (u.coeff k * v.coeff k) :=
  (hasSum_inner u v).tsum_eq.symm

/-- Fourier Plancherel formula for `‖u‖²` on `TorusFracSobolev d σ`. -/
theorem hasSum_norm_sq (u : TorusFracSobolev d σ) :
    HasSum (fun k : Fin d → ℤ ↦ torusModeWeight k ^ σ * (u.coeff k) ^ 2) (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, sq] using hasSum_inner u u

/-- Squared-norm series formula on `TorusFracSobolev d σ`. -/
theorem norm_sq_eq_tsum (u : TorusFracSobolev d σ) :
    ‖u‖ ^ 2 = ∑' k : Fin d → ℤ, torusModeWeight k ^ σ * (u.coeff k) ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

private theorem isClosed_range_toSeq : Set.range (toSeq (d := d) (σ := σ)) = Set.univ := by
  ext y; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  have hy_sum := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.2
  refine ⟨⟨fun k ↦ torusModeWeight k ^ (-(σ / 2)) * y k, hy_sum.congr fun k ↦ ?_⟩, ?_⟩
  · have hsq : torusModeWeight k ^ σ * (torusModeWeight k ^ (-(σ / 2)) * y k) ^ 2 = (y k) ^ 2 := by
      rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast (torusModeWeight k ^ (-(σ / 2))) 2,
        ← Real.rpow_mul (torusModeWeight_pos k).le, ← Real.rpow_add (torusModeWeight_pos k),
        show σ + -(σ / 2) * (2 : ℕ) = 0 by ring, Real.rpow_zero, one_mul]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsq.symm
  · ext k
    change torusModeWeight k ^ (σ / 2) * (torusModeWeight k ^ (-(σ / 2)) * y k) = y k
    rw [← mul_assoc, ← Real.rpow_add (torusModeWeight_pos k), add_neg_cancel, Real.rpow_zero,
      one_mul]

/-- `TorusFracSobolev d σ` is a complete real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (TorusFracSobolev d σ) :=
  (completeSpace_iff_isComplete_range
    (AddMonoidHomClass.isometry_of_norm (toSeq (d := d) (σ := σ)) fun _ ↦ rfl).isUniformInducing).2
    (by rw [isClosed_range_toSeq]; exact isClosed_univ.isComplete)

/-- Modewise coefficient bound: `|u.coeff k| ≤ torusModeWeight k ^ (-σ / 2) * ‖u‖`. -/
theorem abs_coeff_le (u : TorusFracSobolev d σ) (k : Fin d → ℤ) :
    |u.coeff k| ≤ torusModeWeight k ^ (-σ / 2) * ‖u‖ := by
  have hle : torusModeWeight k ^ σ * (u.coeff k) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_tsum]; exact u.summable_sq.le_tsum k fun j _ ↦
      mul_nonneg (torusModeWeight_rpow_pos σ j).le (sq_nonneg _)
  have hsq : |u.coeff k| ^ 2 ≤ (torusModeWeight k ^ (-σ / 2) * ‖u‖) ^ 2 := by
    rw [sq_abs, mul_pow, ← Real.rpow_natCast (torusModeWeight k ^ (-σ / 2)) 2,
      ← Real.rpow_mul (torusModeWeight_pos k).le,
      show (-σ / 2 : ℝ) * (2 : ℕ) = -σ by ring, Real.rpow_neg (torusModeWeight_pos k).le]
    calc (u.coeff k) ^ 2 = (torusModeWeight k ^ σ)⁻¹ * (torusModeWeight k ^ σ * (u.coeff k) ^ 2) :=
          by rw [← mul_assoc, inv_mul_cancel₀ (torusModeWeight_rpow_pos σ k).ne', one_mul]
      _ ≤ (torusModeWeight k ^ σ)⁻¹ * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (torusModeWeight_rpow_pos σ k).le)
  nlinarith [abs_nonneg (u.coeff k),
    mul_nonneg (torusModeWeight_rpow_pos (-σ / 2) k).le (norm_nonneg u)]

private lemma summable_toLower {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) (u : TorusFracSobolev d σ₁) :
    Summable fun k : Fin d → ℤ ↦ torusModeWeight k ^ σ₂ * (u.coeff k) ^ 2 :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos σ₂ k).le (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_torusModeWeight k) h) (sq_nonneg _)) u.summable_sq

/-- Continuous linear inclusion `toLower : TorusFracSobolev d σ₁ →L[ℝ] TorusFracSobolev d σ₂`
for `σ₂ ≤ σ₁`, preserving Fourier coefficients and contracting norm. -/
def toLower {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) : TorusFracSobolev d σ₁ →L[ℝ] TorusFracSobolev d σ₂ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ⟨u.coeff, summable_toLower h u⟩, fun _ _ ↦ TorusFracSobolev.ext rfl⟩,
      fun _ _ ↦ TorusFracSobolev.ext rfl⟩
    1 fun u ↦ by
      rw [one_mul]
      let u' : TorusFracSobolev d σ₂ := ⟨u.coeff, summable_toLower h u⟩
      have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (one_le_torusModeWeight k) h) (sq_nonneg _))
        (hasSum_norm_sq u') (hasSum_norm_sq u)
      change ‖u'‖ ≤ ‖u‖; nlinarith [norm_nonneg u', norm_nonneg u]

/-- `toLower` preserves Fourier coefficients. -/
@[simp, grind =] theorem toLower_coeff {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁)
    (u : TorusFracSobolev d σ₁) (k : Fin d → ℤ) :
    (toLower h u).coeff k = u.coeff k := by rfl

/-- `toLower` is injective. -/
theorem toLower_injective {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) :
    Function.Injective (toLower (d := d) h) := fun _ _ huv ↦
  TorusFracSobolev.ext (funext fun k ↦ by
    simpa only [toLower_coeff] using congrArg (fun w ↦ w.coeff k) huv)

/-- `toLower` is contractive: `‖toLower h u‖ ≤ ‖u‖`. -/
theorem norm_toLower_le {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) (u : TorusFracSobolev d σ₁) :
    ‖toLower h u‖ ≤ ‖u‖ := by
  have hsq : ‖toLower h u‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_torusModeWeight k) h) (sq_nonneg _))
    (hasSum_norm_sq (toLower h u)) (hasSum_norm_sq u)
  nlinarith [norm_nonneg (toLower h u), norm_nonneg u]

/-- `toLower` at `le_rfl` is the identity. -/
@[simp] theorem toLower_refl (u : TorusFracSobolev d σ) : toLower le_rfl u = u := by ext k; rfl

/-- Composition of `toLower` inclusions is transitive. -/
@[simp] theorem toLower_toLower {σ₁ σ₂ σ₃ : ℝ} (h₁ : σ₂ ≤ σ₁) (h₂ : σ₃ ≤ σ₂)
    (u : TorusFracSobolev d σ₁) :
    toLower h₂ (toLower h₁ u) = toLower (h₂.trans h₁) u := by ext k; rfl

end TorusFracSobolev

end TorusFracSobolevSpace

/-! ### 3. Bessel Potential, Duality Pairing, and Spectral Differential Operators -/

section BesselAndDuality

private theorem rpow_shift_sq_rpow {d : ℕ} (σ t : ℝ) (k : Fin d → ℤ) :
    torusModeWeight k ^ (σ + 2 * t) * (torusModeWeight k ^ (-t)) ^ 2 = torusModeWeight k ^ σ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (torusModeWeight_pos k).le,
    ← Real.rpow_add (torusModeWeight_pos k)]
  congr 1; ring

private theorem rpow_neg_mul_rpow_self {d : ℕ} (t : ℝ) (k : Fin d → ℤ) :
    torusModeWeight k ^ (-t) * torusModeWeight k ^ t = 1 := by
  rw [← Real.rpow_add (torusModeWeight_pos k), neg_add_cancel, Real.rpow_zero]

private def besselScaleMap {d : ℕ} (σ₁ σ₂ t : ℝ)
    (h : ∀ k : Fin d → ℤ,
      torusModeWeight k ^ σ₂ * (torusModeWeight k ^ t) ^ 2 = torusModeWeight k ^ σ₁) :
    TorusFracSobolev d σ₁ →ₗ[ℝ] TorusFracSobolev d σ₂ where
  toFun u := ⟨fun k ↦ torusModeWeight k ^ t * u.coeff k, u.summable_sq.congr fun k ↦ by
    rw [show torusModeWeight k ^ σ₂ * (torusModeWeight k ^ t * u.coeff k) ^ 2 =
      (torusModeWeight k ^ σ₂ * (torusModeWeight k ^ t) ^ 2) * (u.coeff k) ^ 2 by ring, h k]⟩
  map_add' _ _ := TorusFracSobolev.ext (funext fun _ ↦ mul_add _ _ _)
  map_smul' c u := TorusFracSobolev.ext (funext fun k ↦ by
    change torusModeWeight k ^ t * (c * u.coeff k) = c * (torusModeWeight k ^ t * u.coeff k)
    ring)

private def mkBesselEquiv {d : ℕ} {σ₁ σ₂ : ℝ} (t : ℝ)
    (h₁ : ∀ k : Fin d → ℤ,
      torusModeWeight k ^ σ₂ * (torusModeWeight k ^ (-t)) ^ 2 = torusModeWeight k ^ σ₁)
    (h₂ : ∀ k : Fin d → ℤ,
      torusModeWeight k ^ σ₁ * (torusModeWeight k ^ t) ^ 2 = torusModeWeight k ^ σ₂) :
    TorusFracSobolev d σ₁ ≃ₗᵢ[ℝ] TorusFracSobolev d σ₂ :=
  let fwd := besselScaleMap σ₁ σ₂ (-t) h₁
  let inv := besselScaleMap σ₂ σ₁ t h₂
  { toLinearEquiv := LinearEquiv.ofLinearMap fwd inv
      (LinearMap.ext fun v ↦ TorusFracSobolev.ext (funext fun k ↦ by
        change torusModeWeight k ^ (-t) * (torusModeWeight k ^ t * v.coeff k) = v.coeff k
        rw [← mul_assoc, rpow_neg_mul_rpow_self, one_mul]))
      (LinearMap.ext fun u ↦ TorusFracSobolev.ext (funext fun k ↦ by
        change torusModeWeight k ^ t * (torusModeWeight k ^ (-t) * u.coeff k) = u.coeff k
        rw [← mul_assoc, mul_comm (torusModeWeight k ^ t), rpow_neg_mul_rpow_self, one_mul]))
    norm_map' := fun u ↦ by
      have hsq : ‖fwd u‖ ^ 2 = ‖u‖ ^ 2 := (TorusFracSobolev.hasSum_norm_sq (fwd u)).unique
        ((TorusFracSobolev.hasSum_norm_sq u).congr_fun fun k ↦ by
          change torusModeWeight k ^ σ₂ * (torusModeWeight k ^ (-t) * u.coeff k) ^ 2 = _
          rw [show torusModeWeight k ^ σ₂ * (torusModeWeight k ^ (-t) * u.coeff k) ^ 2 =
            (torusModeWeight k ^ σ₂ * (torusModeWeight k ^ (-t)) ^ 2) * (u.coeff k) ^ 2 by ring,
            h₁])
      change ‖fwd u‖ = ‖u‖
      nlinarith [norm_nonneg (fwd u), norm_nonneg u] }

/-- Shifted Bessel potential linear isometry `(I - Δ)^{-t} : H^σ ≃ₗᵢ[ℝ] H^{σ + 2t}`. -/
def besselShift (d : ℕ) (σ t : ℝ) :
    TorusFracSobolev d σ ≃ₗᵢ[ℝ] TorusFracSobolev d (σ + 2 * t) :=
  mkBesselEquiv t (rpow_shift_sq_rpow σ t) fun k ↦ by
    simpa only [show σ + 2 * t + 2 * (-t) = σ by ring, neg_neg] using
      rpow_shift_sq_rpow (σ + 2 * t) (-t) k

/-- Coefficients of `besselShift d σ t u`. -/
@[simp, grind =] theorem besselShift_coeff (d : ℕ) (σ t : ℝ) (u : TorusFracSobolev d σ)
    (k : Fin d → ℤ) :
    (besselShift d σ t u).coeff k = torusModeWeight k ^ (-t) * u.coeff k := by rfl

/-- Coefficients of `(besselShift d σ t).symm v`. -/
@[simp, grind =] theorem besselShift_symm_coeff (d : ℕ) (σ t : ℝ)
    (v : TorusFracSobolev d (σ + 2 * t)) (k : Fin d → ℤ) :
    ((besselShift d σ t).symm v).coeff k = torusModeWeight k ^ t * v.coeff k := by rfl

/-- **Bessel potential isomorphism** $(I - \Delta)^{-s} : H^{-s}(\mathbb{T}^d) \simeqₗᵢ[ℝ]
H^{s}(\mathbb{T}^d)$ multiplying mode `k` by `torusModeWeight k ^ (-s)`. -/
def besselPotential (d : ℕ) (s : ℝ) : TorusFracSobolev d (-s) ≃ₗᵢ[ℝ] TorusFracSobolev d s :=
  mkBesselEquiv s
    (fun k ↦ by simpa only [show -s + 2 * s = s by ring] using rpow_shift_sq_rpow (-s) s k)
    (fun k ↦ by
      simpa only [show s + 2 * (-s) = -s by ring, neg_neg] using rpow_shift_sq_rpow s (-s) k)

/-- Coefficients of `besselPotential d s e`. -/
@[simp, grind =] theorem besselPotential_coeff (d : ℕ) (s : ℝ) (e : TorusFracSobolev d (-s))
    (k : Fin d → ℤ) :
    (besselPotential d s e).coeff k = torusModeWeight k ^ (-s) * e.coeff k := by rfl

/-- Coefficients of `(besselPotential d s).symm φ`. -/
@[simp, grind =] theorem besselPotential_symm_coeff (d : ℕ) (s : ℝ) (φ : TorusFracSobolev d s)
    (k : Fin d → ℤ) :
    ((besselPotential d s).symm φ).coeff k = torusModeWeight k ^ s * φ.coeff k := by rfl

/-- Norm identity `‖besselPotential d s e‖ ^ 2 = ‖e‖ ^ 2`. -/
theorem norm_besselPotential_sq (d : ℕ) (s : ℝ) (e : TorusFracSobolev d (-s)) :
    ‖besselPotential d s e‖ ^ 2 = ‖e‖ ^ 2 := by rw [(besselPotential d s).norm_map]

/-- Duality pairing `⟨e, φ⟩ = ⟪besselPotential d s e, φ⟫_ℝ = ∑' k, e.coeff k * φ.coeff k`. -/
def fracSobolevPairing {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) : ℝ :=
  ⟪besselPotential d s e, φ⟫_ℝ

/-- Definitional unfolding of `fracSobolevPairing`. -/
theorem fracSobolevPairing_def {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) :
    fracSobolevPairing e φ = ⟪besselPotential d s e, φ⟫_ℝ := by rfl

/-- Unconditional Fourier series expansion of `fracSobolevPairing e φ`. -/
theorem hasSum_fracSobolevPairing {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) :
    HasSum (fun k : Fin d → ℤ ↦ e.coeff k * φ.coeff k) (fracSobolevPairing e φ) := by
  refine (TorusFracSobolev.hasSum_inner (besselPotential d s e) φ).congr_fun fun k ↦ ?_
  rw [besselPotential_coeff]
  calc e.coeff k * φ.coeff k
      = (torusModeWeight k ^ (-s) * torusModeWeight k ^ s) * (e.coeff k * φ.coeff k) := by
        rw [rpow_neg_mul_rpow_self, one_mul]
    _ = torusModeWeight k ^ s * (torusModeWeight k ^ (-s) * e.coeff k * φ.coeff k) := by ring

/-- Series formula for `fracSobolevPairing e φ`. -/
theorem fracSobolevPairing_eq_tsum {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) :
    fracSobolevPairing e φ = ∑' k : Fin d → ℤ, e.coeff k * φ.coeff k :=
  (hasSum_fracSobolevPairing e φ).tsum_eq.symm

/-- Cauchy–Schwarz bound for `fracSobolevPairing`: `|fracSobolevPairing e φ| ≤ ‖e‖ * ‖φ‖`. -/
theorem abs_fracSobolevPairing_le {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) :
    |fracSobolevPairing e φ| ≤ ‖e‖ * ‖φ‖ := by
  rw [fracSobolevPairing_def, ← Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (besselPotential d s e) φ).trans_eq
    (by rw [(besselPotential d s).norm_map])

/-- Self-duality energy identity: `fracSobolevPairing e (besselPotential d s e) = ‖e‖ ^ 2`. -/
theorem fracSobolevPairing_besselPotential_self {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-s)) :
    fracSobolevPairing e (besselPotential d s e) = ‖e‖ ^ 2 := by
  rw [fracSobolevPairing_def, real_inner_self_eq_norm_sq, norm_besselPotential_sq]

/-- Left additivity of `fracSobolevPairing`. -/
@[simp] theorem fracSobolevPairing_add_left {d : ℕ} {s : ℝ}
    (e₁ e₂ : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) :
    fracSobolevPairing (e₁ + e₂) φ = fracSobolevPairing e₁ φ + fracSobolevPairing e₂ φ := by
  simp [fracSobolevPairing_def, map_add, inner_add_left]

/-- Right additivity of `fracSobolevPairing`. -/
@[simp] theorem fracSobolevPairing_add_right {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-s)) (φ₁ φ₂ : TorusFracSobolev d s) :
    fracSobolevPairing e (φ₁ + φ₂) = fracSobolevPairing e φ₁ + fracSobolevPairing e φ₂ := by
  simp [fracSobolevPairing_def, inner_add_right]

/-- Left subtraction for `fracSobolevPairing`. -/
@[simp] theorem fracSobolevPairing_sub_left {d : ℕ} {s : ℝ}
    (e₁ e₂ : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) :
    fracSobolevPairing (e₁ - e₂) φ = fracSobolevPairing e₁ φ - fracSobolevPairing e₂ φ := by
  simp [fracSobolevPairing_def, map_sub, inner_sub_left]

/-- Right subtraction for `fracSobolevPairing`. -/
@[simp] theorem fracSobolevPairing_sub_right {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-s)) (φ₁ φ₂ : TorusFracSobolev d s) :
    fracSobolevPairing e (φ₁ - φ₂) = fracSobolevPairing e φ₁ - fracSobolevPairing e φ₂ := by
  simp [fracSobolevPairing_def, inner_sub_right]

/-- Left negation for `fracSobolevPairing`. -/
@[simp] theorem fracSobolevPairing_neg_left {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) :
    fracSobolevPairing (-e) φ = -fracSobolevPairing e φ := by
  simp [fracSobolevPairing_def, map_neg, inner_neg_left]

/-- Right negation for `fracSobolevPairing`. -/
@[simp] theorem fracSobolevPairing_neg_right {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) :
    fracSobolevPairing e (-φ) = -fracSobolevPairing e φ := by
  simp [fracSobolevPairing_def, inner_neg_right]

/-- Left scalar multiplication for `fracSobolevPairing`. -/
@[simp] theorem fracSobolevPairing_smul_left {d : ℕ} {s : ℝ} (c : ℝ)
    (e : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) :
    fracSobolevPairing (c • e) φ = c * fracSobolevPairing e φ := by
  simp [fracSobolevPairing_def, map_smul, inner_smul_left]

/-- Right scalar multiplication for `fracSobolevPairing`. -/
@[simp] theorem fracSobolevPairing_smul_right {d : ℕ} {s : ℝ} (c : ℝ)
    (e : TorusFracSobolev d (-s)) (φ : TorusFracSobolev d s) :
    fracSobolevPairing e (c • φ) = c * fracSobolevPairing e φ := by
  simp [fracSobolevPairing_def, inner_smul_right]

/-- Compatibility of `fracSobolevPairing` with `toLower` inclusions. -/
theorem fracSobolevPairing_toLower {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    (e : TorusFracSobolev d (-s₁)) (φ : TorusFracSobolev d s₂) :
    fracSobolevPairing (TorusFracSobolev.toLower (neg_le_neg h) e) φ =
      fracSobolevPairing e (TorusFracSobolev.toLower h φ) := by
  rw [fracSobolevPairing_eq_tsum, fracSobolevPairing_eq_tsum]; simp

private def updateNegEquiv {d : ℕ} (j : Fin d) : (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun k := Function.update k j (-k j)
  invFun k := Function.update k j (-k j)
  left_inv k := by ext i; by_cases hi : i = j <;> [subst hi; skip] <;> simp [*]
  right_inv k := by ext i; by_cases hi : i = j <;> [subst hi; skip] <;> simp [*]

private lemma updateNegEquiv_apply {d : ℕ} (j : Fin d) (k : Fin d → ℤ) :
    updateNegEquiv j k = Function.update k j (-k j) := rfl

private theorem summable_fracPartialDeriv {d : ℕ} {σ : ℝ} (j : Fin d)
    (φ : TorusFracSobolev d σ) :
    Summable fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (σ - 1) * (-(k j : ℝ) * φ.coeff (Function.update k j (-k j))) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos _ k).le
    (sq_nonneg _)) (fun k ↦ ?_) ((updateNegEquiv j).summable_iff.2 φ.summable_sq)
  rw [Function.comp_apply, updateNegEquiv_apply, torusModeWeight_update_neg, neg_mul, neg_sq,
    mul_pow]
  have hkj : (k j : ℝ) ^ 2 ≤ torusModeWeight k :=
    (Finset.single_le_sum (f := fun i : Fin d ↦ (k i : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  calc torusModeWeight k ^ (σ - 1) * ((k j : ℝ) ^ 2 * (φ.coeff (Function.update k j (-k j))) ^ 2)
      = (torusModeWeight k ^ (σ - 1) * (k j : ℝ) ^ 2) *
          (φ.coeff (Function.update k j (-k j))) ^ 2 := by ring
    _ ≤ (torusModeWeight k ^ (σ - 1) * torusModeWeight k) *
          (φ.coeff (Function.update k j (-k j))) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkj
          (torusModeWeight_rpow_pos _ k).le) (sq_nonneg _)
    _ = torusModeWeight k ^ σ * (φ.coeff (Function.update k j (-k j))) ^ 2 := by
        rw [← Real.rpow_add_one (torusModeWeight_pos k).ne', sub_add_cancel]

private theorem norm_sq_fracPartialDeriv_le_aux {d : ℕ} {σ : ℝ} (j : Fin d)
    (φ : TorusFracSobolev d σ) (ψ : TorusFracSobolev d (σ - 1))
    (hψ : ∀ k, ψ.coeff k = -(k j : ℝ) * φ.coeff (Function.update k j (-k j))) :
    HasSum (fun k : Fin d → ℤ ↦ torusModeWeight k ^ (σ - 1) * (k j : ℝ) ^ 2 * (φ.coeff k) ^ 2)
      (‖ψ‖ ^ 2) ∧ ‖ψ‖ ≤ ‖φ‖ := by
  have hcomp : HasSum (fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (σ - 1) * (k j : ℝ) ^ 2 * (φ.coeff (updateNegEquiv j k)) ^ 2)
      (‖ψ‖ ^ 2) := (TorusFracSobolev.hasSum_norm_sq ψ).congr_fun fun k ↦ by
    rw [hψ k, updateNegEquiv_apply]; ring
  have hreidx : HasSum (fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (σ - 1) * (k j : ℝ) ^ 2 * (φ.coeff k) ^ 2) (‖ψ‖ ^ 2) :=
    ((updateNegEquiv j).hasSum_iff.2 hcomp).congr_fun fun k ↦ by
      dsimp only [Function.comp_def]
      have hupd : updateNegEquiv j (updateNegEquiv j k) = k := (updateNegEquiv j).left_inv k
      have hkj : (updateNegEquiv j k j : ℝ) ^ 2 = (k j : ℝ) ^ 2 := by simp [updateNegEquiv_apply]
      rw [hupd, hkj, updateNegEquiv_apply, torusModeWeight_update_neg]
  have hsq : ‖ψ‖ ^ 2 ≤ ‖φ‖ ^ 2 := hasSum_le (fun k ↦ by
    have hkj : (k j : ℝ) ^ 2 ≤ torusModeWeight k :=
      (Finset.single_le_sum (f := fun i : Fin d ↦ (k i : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
    calc torusModeWeight k ^ (σ - 1) * (k j : ℝ) ^ 2 * (φ.coeff k) ^ 2
        ≤ torusModeWeight k ^ (σ - 1) * torusModeWeight k * (φ.coeff k) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkj
            (torusModeWeight_rpow_pos _ k).le) (sq_nonneg _)
      _ = torusModeWeight k ^ σ * (φ.coeff k) ^ 2 := by
          rw [← Real.rpow_add_one (torusModeWeight_pos k).ne', sub_add_cancel])
    hreidx (TorusFracSobolev.hasSum_norm_sq φ)
  exact ⟨hreidx, by nlinarith [norm_nonneg ψ, norm_nonneg φ]⟩

/-- Spectral spatial partial derivative `∂_{x_j} : H^σ(𝕋ᵈ) →L[ℝ] H^{σ-1}(𝕋ᵈ)`. -/
def fracPartialDeriv {d : ℕ} {σ : ℝ} (j : Fin d) :
    TorusFracSobolev d σ →L[ℝ] TorusFracSobolev d (σ - 1) :=
  LinearMap.mkContinuous
    ⟨⟨fun φ ↦ ⟨fun k ↦ -(k j : ℝ) * φ.coeff (Function.update k j (-k j)),
        summable_fracPartialDeriv j φ⟩,
      fun _ _ ↦ TorusFracSobolev.ext (funext fun _ ↦ by
        simp only [TorusFracSobolev.add_coeff]; ring)⟩,
      fun _ _ ↦ TorusFracSobolev.ext (funext fun _ ↦ by
        simp only [RingHom.id_apply, TorusFracSobolev.smul_coeff]; ring)⟩
    1 fun φ ↦ by
      rw [one_mul]
      exact (norm_sq_fracPartialDeriv_le_aux j φ _ fun _ ↦ rfl).2

/-- Modewise formula for `fracPartialDeriv j φ`. -/
@[simp, grind =] theorem fracPartialDeriv_coeff {d : ℕ} {σ : ℝ} (j : Fin d)
    (φ : TorusFracSobolev d σ) (k : Fin d → ℤ) :
    (fracPartialDeriv j φ).coeff k = -(k j : ℝ) * φ.coeff (Function.update k j (-k j)) := by rfl

/-- Exact gradient-plus-lower-order norm decomposition:
`‖φ‖_{H^σ}^2 = ‖φ‖_{H^{σ-1}}^2 + ∑ j, ‖∂_j φ‖_{H^{σ-1}}^2`. -/
theorem norm_sq_eq_norm_sq_toLower_add_sum_fracPartialDeriv {d : ℕ} {σ : ℝ}
    (φ : TorusFracSobolev d σ) :
    ‖φ‖ ^ 2 = ‖TorusFracSobolev.toLower (by linarith : σ - 1 ≤ σ) φ‖ ^ 2 +
      ∑ j : Fin d, ‖fracPartialDeriv j φ‖ ^ 2 := by
  have hsum_grad : HasSum (fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (σ - 1) * (∑ j : Fin d, (k j : ℝ) ^ 2) * (φ.coeff k) ^ 2)
      (∑ j : Fin d, ‖fracPartialDeriv j φ‖ ^ 2) :=
    (hasSum_sum fun j _ ↦
      (norm_sq_fracPartialDeriv_le_aux j φ (fracPartialDeriv j φ) fun k ↦
        fracPartialDeriv_coeff j φ k).1).congr_fun fun k ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
  have hlow : HasSum (fun k : Fin d → ℤ ↦ torusModeWeight k ^ (σ - 1) * (φ.coeff k) ^ 2)
      (‖TorusFracSobolev.toLower (by linarith : σ - 1 ≤ σ) φ‖ ^ 2) :=
    (TorusFracSobolev.hasSum_norm_sq
      (TorusFracSobolev.toLower (by linarith : σ - 1 ≤ σ) φ)).congr_fun fun k ↦ by
        rw [TorusFracSobolev.toLower_coeff]
  refine (TorusFracSobolev.hasSum_norm_sq φ).unique ((hlow.add hsum_grad).congr_fun fun k ↦ ?_)
  have hw : torusModeWeight k ^ σ =
      torusModeWeight k ^ (σ - 1) * (1 + ∑ j : Fin d, (k j : ℝ) ^ 2) := by
    rw [← torusModeWeight_def, ← Real.rpow_add_one (torusModeWeight_pos k).ne', sub_add_cancel]
  rw [hw]; ring

/-- Gradient norm bound in $H^{\sigma-1}$: `∑ j, ‖fracPartialDeriv j φ‖ ^ 2 ≤ ‖φ‖ ^ 2`. -/
theorem sum_norm_sq_fracPartialDeriv_le {d : ℕ} {σ : ℝ} (φ : TorusFracSobolev d σ) :
    ∑ j : Fin d, ‖fracPartialDeriv j φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  linarith [norm_sq_eq_norm_sq_toLower_add_sum_fracPartialDeriv φ,
    sq_nonneg ‖TorusFracSobolev.toLower (by linarith : σ - 1 ≤ σ) φ‖]

/-- Coordinate partial derivative contraction: `‖fracPartialDeriv j φ‖ ≤ ‖φ‖`. -/
theorem norm_fracPartialDeriv_le {d : ℕ} {σ : ℝ} (j : Fin d) (φ : TorusFracSobolev d σ) :
    ‖fracPartialDeriv j φ‖ ≤ ‖φ‖ := by
  have hsq : ‖fracPartialDeriv j φ‖ ^ 2 ≤ ‖φ‖ ^ 2 :=
    (Finset.single_le_sum (f := fun i : Fin d ↦ ‖fracPartialDeriv i φ‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (sum_norm_sq_fracPartialDeriv_le φ)
  nlinarith [norm_nonneg (fracPartialDeriv j φ), norm_nonneg φ]

private theorem fracLaplacian_mode_le {d : ℕ} {σ : ℝ} (φ : TorusFracSobolev d σ) (k : Fin d → ℤ) :
    torusModeWeight k ^ (σ - 2) * (-(∑ j : Fin d, (k j : ℝ) ^ 2) * φ.coeff k) ^ 2 ≤
      torusModeWeight k ^ σ * (φ.coeff k) ^ 2 := by
  have hk_le : ∑ j : Fin d, (k j : ℝ) ^ 2 ≤ torusModeWeight k := by
    rw [torusModeWeight_def]; linarith
  have hk2 : (∑ j : Fin d, (k j : ℝ) ^ 2) ^ 2 ≤ torusModeWeight k ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hk_le 2
  have hw : torusModeWeight k ^ (σ - 2) * torusModeWeight k ^ 2 = torusModeWeight k ^ σ := by
    rw [← Real.rpow_natCast (torusModeWeight k) 2, ← Real.rpow_add (torusModeWeight_pos k)]
    congr 1; norm_num
  calc torusModeWeight k ^ (σ - 2) * (-(∑ j : Fin d, (k j : ℝ) ^ 2) * φ.coeff k) ^ 2
      = (torusModeWeight k ^ (σ - 2) * (∑ j : Fin d, (k j : ℝ) ^ 2) ^ 2) * (φ.coeff k) ^ 2 := by
        ring
    _ ≤ (torusModeWeight k ^ (σ - 2) * torusModeWeight k ^ 2) * (φ.coeff k) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2
          (torusModeWeight_rpow_pos _ k).le) (sq_nonneg _)
    _ = torusModeWeight k ^ σ * (φ.coeff k) ^ 2 := by rw [hw]

private theorem summable_fracLaplacian {d : ℕ} {σ : ℝ} (φ : TorusFracSobolev d σ) :
    Summable fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (σ - 2) * (-(∑ j : Fin d, (k j : ℝ) ^ 2) * φ.coeff k) ^ 2 :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos _ k).le (sq_nonneg _))
    (fracLaplacian_mode_le φ) φ.summable_sq

/-- Spectral spatial Laplacian `Δ : H^σ(𝕋ᵈ) →L[ℝ] H^{σ-2}(𝕋ᵈ)`. -/
def fracLaplacian {d : ℕ} {σ : ℝ} :
    TorusFracSobolev d σ →L[ℝ] TorusFracSobolev d (σ - 2) :=
  LinearMap.mkContinuous
    ⟨⟨fun φ ↦ ⟨fun k ↦ -(∑ j : Fin d, (k j : ℝ) ^ 2) * φ.coeff k, summable_fracLaplacian φ⟩,
      fun _ _ ↦ TorusFracSobolev.ext (funext fun _ ↦ by
        simp only [TorusFracSobolev.add_coeff]; ring)⟩,
      fun _ _ ↦ TorusFracSobolev.ext (funext fun _ ↦ by
        simp only [RingHom.id_apply, TorusFracSobolev.smul_coeff]; ring)⟩
    1 fun φ ↦ by
      rw [one_mul]
      let ψ : TorusFracSobolev d (σ - 2) :=
        ⟨fun k ↦ -(∑ j : Fin d, (k j : ℝ) ^ 2) * φ.coeff k, summable_fracLaplacian φ⟩
      have hsq : ‖ψ‖ ^ 2 ≤ ‖φ‖ ^ 2 := hasSum_le (fracLaplacian_mode_le φ)
        (TorusFracSobolev.hasSum_norm_sq ψ) (TorusFracSobolev.hasSum_norm_sq φ)
      change ‖ψ‖ ≤ ‖φ‖; nlinarith [norm_nonneg ψ, norm_nonneg φ]

/-- Modewise formula for `fracLaplacian φ`. -/
@[simp, grind =] theorem fracLaplacian_coeff {d : ℕ} {σ : ℝ} (φ : TorusFracSobolev d σ)
    (k : Fin d → ℤ) :
    (fracLaplacian φ).coeff k = -(∑ j : Fin d, (k j : ℝ) ^ 2) * φ.coeff k := by rfl

/-- Norm bound `‖fracLaplacian φ‖ ≤ ‖φ‖`. -/
theorem norm_fracLaplacian_le {d : ℕ} {σ : ℝ} (φ : TorusFracSobolev d σ) :
    ‖fracLaplacian φ‖ ≤ ‖φ‖ := by
  have hsq : ‖fracLaplacian φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := hasSum_le
    (fun k ↦ by simpa only [fracLaplacian_coeff] using fracLaplacian_mode_le φ k)
    (TorusFracSobolev.hasSum_norm_sq (fracLaplacian φ)) (TorusFracSobolev.hasSum_norm_sq φ)
  nlinarith [norm_nonneg (fracLaplacian φ), norm_nonneg φ]

/-- Diffusion energy identity (Term $I_2$ in Proposition 2): for
`e : TorusFracSobolev d (-(s - 1))` and `φ := besselPotential d s (toLower _ e)`, the modewise
pairing of `Δ φ` against `e` equals `‖toLower _ e‖_{H^{-s}}^2 - ‖e‖_{H^{-(s-1)}}^2`. -/
theorem hasSum_fracLaplacian_besselPotential_mul {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-(s - 1))) :
    let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
    HasSum (fun k : Fin d → ℤ ↦ (fracLaplacian (besselPotential d s e_s)).coeff k * e.coeff k)
      (‖e_s‖ ^ 2 - ‖e‖ ^ 2) := by
  intro e_s
  refine ((TorusFracSobolev.hasSum_norm_sq e_s).sub (TorusFracSobolev.hasSum_norm_sq e)).congr_fun
    fun k ↦ ?_
  rw [fracLaplacian_coeff, besselPotential_coeff, TorusFracSobolev.toLower_coeff]
  have hw : torusModeWeight k ^ (-(s - 1)) = torusModeWeight k * torusModeWeight k ^ (-s) := by
    rw [mul_comm, ← Real.rpow_add_one (torusModeWeight_pos k).ne']; congr 1; ring
  have hsub : -(∑ j : Fin d, (k j : ℝ) ^ 2) = 1 - torusModeWeight k := by
    rw [torusModeWeight_def]; ring
  calc (-(∑ j : Fin d, (k j : ℝ) ^ 2) * (torusModeWeight k ^ (-s) * e.coeff k)) * e.coeff k
      = ((1 - torusModeWeight k) * torusModeWeight k ^ (-s) * e.coeff k) * e.coeff k := by
        rw [hsub]; ring
    _ = (torusModeWeight k ^ (-s) - torusModeWeight k * torusModeWeight k ^ (-s)) *
          (e.coeff k) ^ 2 := by ring
    _ = torusModeWeight k ^ (-s) * (e.coeff k) ^ 2 -
          torusModeWeight k ^ (-(s - 1)) * (e.coeff k) ^ 2 := by rw [hw]; ring

/-- Duality-pairing form of the diffusion energy identity (Term $I_2$ in Proposition 2). -/
theorem fracSobolevPairing_fracLaplacian_besselShift {d : ℕ} {s : ℝ}
    (e : TorusFracSobolev d (-(s - 1))) :
    let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
    let φ_high := besselShift d (-(s - 1)) s e
    let lapφ := TorusFracSobolev.toLower
      (by linarith : s - 1 ≤ -(s - 1) + 2 * s - 2) (fracLaplacian φ_high)
    fracSobolevPairing e lapφ = ‖e_s‖ ^ 2 - ‖e‖ ^ 2 := by
  intro e_s φ_high lapφ
  refine (hasSum_fracSobolevPairing e lapφ).unique ?_
  refine (hasSum_fracLaplacian_besselPotential_mul e).congr_fun fun k ↦ ?_
  simp only [lapφ, φ_high, TorusFracSobolev.toLower_coeff, fracLaplacian_coeff,
    besselShift_coeff, besselPotential_coeff]
  ring

end BesselAndDuality

end Papers.arxiv_2510_27615
