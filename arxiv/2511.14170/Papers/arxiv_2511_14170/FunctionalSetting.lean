module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manuel Sánchez-Cerritos,
   "Choreographies with Dihedral Symmetry in the Planar $n$-Body Problem", arXiv:2511.14170,
   https://arxiv.org/abs/2511.14170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.TorusSobolev.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2511_14170.Symmetry

import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
import PaperLib.Analysis.Fourier.PeriodicSobolev.NegativeOrder
import PaperLib.Analysis.TorusSobolev.Operators
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Functional Framework, Rotating Covariant Derivative, and Dihedral Subspaces

This module formalizes under standard Lean axioms the periodic Sobolev functional framework,
continuous and compact embeddings, weak time derivatives, rotating-frame linear operator $L$,
rotating covariant derivative $D_t = \partial_t + \Omega J$, and the covariant energy identity
for planar periodic trajectories.

## Main declarations

* `PlanarSobolev`, `PlanarH2Per`, `PlanarH1Per`, `PlanarL2Per`: planar $T$-periodic Sobolev and
  $L^2$ Hilbert spaces.
* `planarL2ToComplexL2LIE`, `planarSobolevToTorusLIE`: real linear isometric equivalences
  identifying planar $L^2_{\mathrm{per}}$ and $H^m_{\mathrm{per}}$ with complex
  $L^2(\mathbb{T}^1_T; \mathbb{C})$ and `UnitAddTorus.TorusSobolev 1 T m`.
* `toH1CLM`, `h1ToL2CLM`, `toL2CLM`, `isCompactOperator_toH1CLM`, `isCompactOperator_toL2CLM`:
  canonical Sobolev inclusions and Rellich--Kondrachov compactness.
* `h1ToContCLM`, `h2ToContCLM`, `isCompactOperator_h2ToContCLM`, `evalH1`, `evalH2`,
  `IsZeroMeanL2`, `IsZeroMeanH1`, `IsZeroMeanH2`: Sobolev embeddings into continuous periodic
  trajectories, real-time evaluation, and zero-mean conditions.
* `derivH1`, `derivH2`, `deriv2H2`, `planarJL2`, `planarJH1`, `planarJH2`, `linearOpL`,
  `covariantDerivH1`, `covariantDerivH2`, `linearOpL_eq_neg_covariantDeriv_sq`,
  `inner_linearOpL_self`, `corotation_deriv_eq_zero_iff`: weak derivatives, rotating-frame
  linear operator $L = -D_t^2$, co-rotation characterization, and covariant energy identity.

## Source correspondence

* Section 3.1 (`FinalMawhin.tex`, lines 471–502): `PlanarH2Per`, `PlanarH1Per`, `PlanarL2Per`,
  `toL2CLM`, `isCompactOperator_toL2CLM`, `IsZeroMeanH2`, `h2ToContCLM`,
  `isCompactOperator_h2ToContCLM`.
* Section 3.2 (`eq:L-def`, `FinalMawhin.tex`, lines 517–531): `linearOpL`,
  `mFourierCoeff_linearOpL`.
* Section 3.3 (`eq:Dt-def`, `eq:L-Dt`, `FinalMawhin.tex`, lines 558–582): `covariantDerivH1`,
  `covariantDerivH2`, `linearOpL_eq_neg_covariantDeriv_sq`.
* Section 3.4 (`FinalMawhin.tex`, lines 584–619): `corotation_deriv_eq_zero_iff`,
  `inner_linearOpL_self`.

## Formalization Notes

* **Sign in the covariant energy identity (`FinalMawhin.tex`, Section 3.4, line 604)**: In
  `arXiv:2511.14170v1` (line 604), integrating $\langle L u, u \rangle_{L^2} =
  \langle -D_t^2 u, u \rangle_{L^2}$ by parts is written as $-\|D_t u\|_{L^2}^2$ and $L$ is called
  negative-semidefinite. Because $D_t = \partial_t + \Omega J$ is skew-symmetric on
  $L^2_{\mathrm{per}}$ ($D_t^* = -D_t$), the integration-by-parts sign cancels the leading minus
  sign in $L = -D_t^2$, giving $\langle L u, u \rangle_{L^2} = +\|D_t u\|_{L^2}^2 \ge 0$
  (`inner_linearOpL_self`, matching the positive coercivity sign in Section 3.2 line 526 and
  Lemma 5.3).
-/

public section

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2511_14170

/-! ### 1. Planar periodic Hilbert spaces, complex torus bridge, and compact embeddings -/

/-- Planar $T$-periodic Sobolev space $H^m_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ of order $m$. -/
abbrev PlanarSobolev (T : ℝ) (m : ℕ) :=
  PiLp 2 (fun _ : Fin 2 ↦ UnitAddTorus.PeriodicSobolev 1 T m)

/-- Planar $T$-periodic Sobolev space $H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
abbrev PlanarH2Per (T : ℝ) := PlanarSobolev T 2

/-- Planar $T$-periodic Sobolev space $H^1_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
abbrev PlanarH1Per (T : ℝ) := PlanarSobolev T 1

/-- Planar $T$-periodic Lebesgue space $L^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
noncomputable abbrev PlanarL2Per (T : ℝ) :=
  MeasureTheory.Lp (EuclideanSpace ℝ (Fin 2)) 2 (UnitAddTorus.periodicBoxMeasure 1 T)

/-- Real linear isometric equivalence identifying `PlanarL2Per T` with complex
`Lp ℂ 2 (periodicBoxMeasure 1 T)` via `planeComplexLIE`. -/
noncomputable def planarL2ToComplexL2LIE (T : ℝ) :
    PlanarL2Per T ≃ₗᵢ[ℝ] MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) := by
  let μ := UnitAddTorus.periodicBoxMeasure 1 T
  let F := planeComplexLIE.toContinuousLinearEquiv.toContinuousLinearMap
  let G := planeComplexLIE.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hleft : ∀ f : PlanarL2Per T, G.compLp (F.compLp f) = f := fun f ↦ by
    ext1
    filter_upwards [G.coeFn_compLp (F.compLp f), F.coeFn_compLp f] with x hx1 hx2
    rw [hx1, hx2]
    exact planeComplexLIE.symm_apply_apply (f x)
  have hright : ∀ g : Lp ℂ 2 μ, F.compLp (G.compLp g) = g := fun g ↦ by
    ext1
    filter_upwards [F.coeFn_compLp (G.compLp g), G.coeFn_compLp g] with x hx1 hx2
    rw [hx1, hx2]
    exact planeComplexLIE.apply_symm_apply (g x)
  refine
    { toLinearMap := F.compLpₗ 2 μ
      invFun := G.compLpₗ 2 μ
      left_inv := hleft
      right_inv := hright
      norm_map' := fun f ↦ ?_ }
  have hF1 : LipschitzWith 1 planeComplexLIE := planeComplexLIE.isometry.lipschitzWith
  have hG1 : LipschitzWith 1 planeComplexLIE.symm := planeComplexLIE.symm.isometry.lipschitzWith
  have hle1 : ‖F.compLp f‖ ≤ ‖f‖ := by
    have h := hF1.norm_compLp_le (map_zero planeComplexLIE) f
    simpa [F, ContinuousLinearMap.compLp] using h
  have hle2 : ‖f‖ ≤ ‖F.compLp f‖ := by
    have h := hG1.norm_compLp_le (map_zero planeComplexLIE.symm) (F.compLp f)
    have h' : ‖G.compLp (F.compLp f)‖ ≤ ‖F.compLp f‖ := by
      have hh : ‖G.lipschitzWith.compLp (map_zero G) (F.compLp f)‖ ≤
          ((1 : ℝ≥0) : ℝ) * ‖F.compLp f‖ := h
      simpa [G, ContinuousLinearMap.compLp] using hh
    rwa [hleft f] at h'
  exact le_antisymm hle1 hle2

theorem coeFn_planarL2ToComplexL2LIE (T : ℝ) (f : PlanarL2Per T) :
    (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 1 T]
      fun x ↦ planeComplexLIE (f x) :=
  planeComplexLIE.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp f

theorem coeFn_planarL2ToComplexL2LIE_symm (T : ℝ)
    (g : MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) :
    ((planarL2ToComplexL2LIE T).symm g : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 1 T]
      fun x ↦ planeComplexLIE.symm (g x) :=
  planeComplexLIE.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp g

/-- `planarL2ToComplexL2LIE` intertwines the real $L^2$ inner product with the real part of the
complex $L^2$ inner product. -/
theorem inner_planarL2Per_eq_re_complex (T : ℝ) (f g : PlanarL2Per T) :
    ⟪f, g⟫_ℝ = (⟪planarL2ToComplexL2LIE T f, planarL2ToComplexL2LIE T g⟫_ℂ).re := by
  have hR := norm_add_sq_real f g
  have hC := norm_add_sq (𝕜 := ℂ) (planarL2ToComplexL2LIE T f) (planarL2ToComplexL2LIE T g)
  rw [← (planarL2ToComplexL2LIE T).map_add, (planarL2ToComplexL2LIE T).norm_map,
    (planarL2ToComplexL2LIE T).norm_map, (planarL2ToComplexL2LIE T).norm_map,
    RCLike.re_eq_complex_re] at hC
  linarith

private theorem mFourierCoeff_ofReal_periodic {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) (k : Fin 1 → ℤ) :
    mFourierCoeff (Complex.ofRealCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) f :
        UnitAddTorus (Fin 1) → ℂ) k =
      ((UnitAddTorus.torusCosCoeff (f : UnitAddTorus (Fin 1) → ℝ) k : ℝ) : ℂ) +
        ((UnitAddTorus.torusSinCoeff (f : UnitAddTorus (Fin 1) → ℝ) k : ℝ) : ℂ) * Complex.I := by
  have hae : (Complex.ofRealCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) f :
      UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) :=
    (UnitAddTorus.ae_periodicBoxMeasure_iff hT).1 (Complex.ofRealCLM.coeFn_compLpL f)
  rw [UnitAddTorus.mFourierCoeff_congr_ae hae k,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hcos : (UnitAddTorus.torusCosCoeff (E := ℝ) (f : UnitAddTorus (Fin 1) → ℝ) k : ℂ) =
      ((∫ x : UnitAddTorus (Fin 1), (mFourier (-k) x).re * f x : ℝ) : ℂ) := by
    rw [UnitAddTorus.torusCosCoeff_def]; rfl
  have hsin : (UnitAddTorus.torusSinCoeff (E := ℝ) (f : UnitAddTorus (Fin 1) → ℝ) k : ℂ) =
      ((∫ x : UnitAddTorus (Fin 1), (mFourier (-k) x).im * f x : ℝ) : ℂ) := by
    rw [UnitAddTorus.torusSinCoeff_def]; rfl
  rw [hcos, hsin]
  have hint : Integrable (f : UnitAddTorus (Fin 1) → ℝ) volume :=
    ((Lp.memLp (UnitAddTorus.periodicL2ToVolCLE 1 hT f)).integrable one_le_two).congr
      (UnitAddTorus.coeFn_periodicL2ToVolCLE hT f)
  have h1 : Integrable (fun x : UnitAddTorus (Fin 1) ↦ (mFourier (-k) x).re * f x) volume :=
    hint.bdd_mul (Complex.continuous_re.comp (mFourier (-k)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦
        (Complex.abs_re_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply _ x))
  have h2 : Integrable (fun x : UnitAddTorus (Fin 1) ↦ (mFourier (-k) x).im * f x) volume :=
    hint.bdd_mul (Complex.continuous_im.comp (mFourier (-k)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦
        (Complex.abs_im_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply _ x))
  have hfun : (fun x : UnitAddTorus (Fin 1) ↦ mFourier (-k) x • (f x : ℂ)) =
      fun x ↦ Complex.ofRealCLM ((mFourier (-k) x).re * f x) +
        Complex.ofRealCLM ((mFourier (-k) x).im * f x) * Complex.I := by
    funext x; apply Complex.ext <;> simp [smul_eq_mul]
  rw [hfun, integral_add (Complex.ofRealCLM.integrable_comp h1)
    ((Complex.ofRealCLM.integrable_comp h2).mul_const Complex.I), integral_mul_const,
    Complex.ofRealCLM.integral_comp_comm h1, Complex.ofRealCLM.integral_comp_comm h2]
  rfl

private theorem norm_sq_mFourierCoeff_pair_eq {T : ℝ} (hT : 0 < T)
    (f₀ f₁ : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) (k : Fin 1 → ℤ) :
    let z := Complex.ofRealCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) f₀ +
      Complex.I • Complex.ofRealCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) f₁
    ‖mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 +
        ‖mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) (-k)‖ ^ 2 =
      2 * ((UnitAddTorus.torusCosCoeff (f₀ : UnitAddTorus (Fin 1) → ℝ) k ^ 2 +
          UnitAddTorus.torusSinCoeff (f₀ : UnitAddTorus (Fin 1) → ℝ) k ^ 2) +
        (UnitAddTorus.torusCosCoeff (f₁ : UnitAddTorus (Fin 1) → ℝ) k ^ 2 +
          UnitAddTorus.torusSinCoeff (f₁ : UnitAddTorus (Fin 1) → ℝ) k ^ 2)) := by
  intro z
  have hz (n : Fin 1 → ℤ) :
      ‖mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) n‖ ^ 2 =
        (UnitAddTorus.torusCosCoeff (f₀ : UnitAddTorus (Fin 1) → ℝ) n -
            UnitAddTorus.torusSinCoeff (f₁ : UnitAddTorus (Fin 1) → ℝ) n) ^ 2 +
          (UnitAddTorus.torusSinCoeff (f₀ : UnitAddTorus (Fin 1) → ℝ) n +
            UnitAddTorus.torusCosCoeff (f₁ : UnitAddTorus (Fin 1) → ℝ) n) ^ 2 := by
    have hcoeff : mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) n =
        ((UnitAddTorus.torusCosCoeff (f₀ : UnitAddTorus (Fin 1) → ℝ) n -
            UnitAddTorus.torusSinCoeff (f₁ : UnitAddTorus (Fin 1) → ℝ) n : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff (f₀ : UnitAddTorus (Fin 1) → ℝ) n +
            UnitAddTorus.torusCosCoeff (f₁ : UnitAddTorus (Fin 1) → ℝ) n : ℝ) : ℂ) *
            Complex.I := by
      rw [UnitAddTorus.mFourierCoeff_add_periodic hT, UnitAddTorus.mFourierCoeff_smul_periodic hT,
        mFourierCoeff_ofReal_periodic hT f₀ n, mFourierCoeff_ofReal_periodic hT f₁ n]
      push_cast
      rw [mul_add, mul_left_comm Complex.I _, Complex.I_mul_I]
      ring
    rw [hcoeff, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
  rw [hz k, hz (-k), UnitAddTorus.torusCosCoeff_neg, UnitAddTorus.torusSinCoeff_neg,
    UnitAddTorus.torusCosCoeff_neg, UnitAddTorus.torusSinCoeff_neg]
  ring

private noncomputable def sobolevPairToComplexL2 (T : ℝ) {m : ℕ}
    (u : PlanarSobolev T m) : Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) :=
  Complex.ofRealCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) (u 0).val +
    Complex.I • Complex.ofRealCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) (u 1).val

private theorem memTorusSobolev_sobolevPairToComplexL2 (T : ℝ) [hT : Fact (0 < T)] (m : ℕ)
    (u : PlanarSobolev T m) :
    UnitAddTorus.MemTorusSobolev T m (sobolevPairToComplexL2 T u) := by
  rw [UnitAddTorus.memTorusSobolev_iff]
  have h0 := (UnitAddTorus.memPeriodicSobolev_iff T m (u 0).val).mp (u 0).mem
  have h1 := (UnitAddTorus.memPeriodicSobolev_iff T m (u 1).val).mp (u 1).mem
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos T m k).le (sq_nonneg _))
    (fun k ↦ ?_) ((h0.add h1).mul_left 2)
  have hpair := norm_sq_mFourierCoeff_pair_eq hT.out (u 0).val (u 1).val k
  have hle : ‖mFourierCoeff (sobolevPairToComplexL2 T u : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 ≤
      2 * ((UnitAddTorus.torusCosCoeff (u 0).val k ^ 2 +
          UnitAddTorus.torusSinCoeff (u 0).val k ^ 2) +
        (UnitAddTorus.torusCosCoeff (u 1).val k ^ 2 +
          UnitAddTorus.torusSinCoeff (u 1).val k ^ 2)) := by
    have hnn :
        0 ≤ ‖mFourierCoeff (sobolevPairToComplexL2 T u : UnitAddTorus (Fin 1) → ℂ) (-k)‖ ^ 2 :=
      sq_nonneg _
    have hpair' :
        ‖mFourierCoeff (sobolevPairToComplexL2 T u : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 +
          ‖mFourierCoeff (sobolevPairToComplexL2 T u : UnitAddTorus (Fin 1) → ℂ) (-k)‖ ^ 2 =
          2 * ((UnitAddTorus.torusCosCoeff (u 0).val k ^ 2 +
              UnitAddTorus.torusSinCoeff (u 0).val k ^ 2) +
            (UnitAddTorus.torusCosCoeff (u 1).val k ^ 2 +
              UnitAddTorus.torusSinCoeff (u 1).val k ^ 2)) := hpair
    linarith
  have hw : 0 ≤ (1 + UnitAddTorus.periodicFreqSq T k) ^ m :=
    (UnitAddTorus.one_add_periodicFreqSq_pow_pos T m k).le
  calc
    (1 + UnitAddTorus.periodicFreqSq T k) ^ m *
        ‖mFourierCoeff (sobolevPairToComplexL2 T u : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 ≤
      (1 + UnitAddTorus.periodicFreqSq T k) ^ m *
        (2 * ((UnitAddTorus.torusCosCoeff (u 0).val k ^ 2 +
            UnitAddTorus.torusSinCoeff (u 0).val k ^ 2) +
          (UnitAddTorus.torusCosCoeff (u 1).val k ^ 2 +
            UnitAddTorus.torusSinCoeff (u 1).val k ^ 2))) := mul_le_mul_of_nonneg_left hle hw
    _ = 2 * ((1 + UnitAddTorus.periodicFreqSq T k) ^ m *
          (UnitAddTorus.torusCosCoeff (u 0).val k ^ 2 +
            UnitAddTorus.torusSinCoeff (u 0).val k ^ 2) +
        (1 + UnitAddTorus.periodicFreqSq T k) ^ m *
          (UnitAddTorus.torusCosCoeff (u 1).val k ^ 2 +
            UnitAddTorus.torusSinCoeff (u 1).val k ^ 2)) := by ring

private theorem complexL2_eq_ofReal_re_add_im {T : ℝ}
    (z : Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) :
    let μ := UnitAddTorus.periodicBoxMeasure 1 T
    z = Complex.ofRealCLM.compLpL 2 μ (Complex.reCLM.compLpL 2 μ z) +
      Complex.I • Complex.ofRealCLM.compLpL 2 μ (Complex.imCLM.compLpL 2 μ z) := by
  intro μ
  ext1
  have hre := Complex.reCLM.coeFn_compLpL z
  have him := Complex.imCLM.coeFn_compLpL z
  have h1 := Complex.ofRealCLM.coeFn_compLpL (Complex.reCLM.compLpL 2 μ z)
  have h2 := Complex.ofRealCLM.coeFn_compLpL (Complex.imCLM.compLpL 2 μ z)
  have hsmul :=
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 μ (Complex.imCLM.compLpL 2 μ z))
  have hadd := Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 μ (Complex.reCLM.compLpL 2 μ z))
    (Complex.I • Complex.ofRealCLM.compLpL 2 μ (Complex.imCLM.compLpL 2 μ z))
  filter_upwards [hre, him, h1, h2, hsmul, hadd] with x hxre hxim hx1 hx2 hxsmul hxadd
  rw [hxadd, Pi.add_apply, hxsmul, Pi.smul_apply, hx1, hx2, hxre, hxim]
  simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    mul_comm Complex.I]
  exact (Complex.re_add_im (z x)).symm

private theorem memPeriodicSobolev_re_im_of_torusSobolev (T : ℝ) [hT : Fact (0 < T)] (m : ℕ)
    (z : UnitAddTorus.TorusSobolev 1 T m) :
    let μ := UnitAddTorus.periodicBoxMeasure 1 T
    UnitAddTorus.MemPeriodicSobolev T m (Complex.reCLM.compLpL 2 μ z.val) ∧
      UnitAddTorus.MemPeriodicSobolev T m (Complex.imCLM.compLpL 2 μ z.val) := by
  intro μ
  let f₀ := Complex.reCLM.compLpL 2 μ z.val
  let f₁ := Complex.imCLM.compLpL 2 μ z.val
  have hz_pos : Summable fun k : Fin 1 → ℤ ↦
      (1 + UnitAddTorus.periodicFreqSq T k) ^ m * ‖mFourierCoeff z.val k‖ ^ 2 :=
    (UnitAddTorus.memTorusSobolev_iff T m z.val).mp z.mem
  have hz_neg : Summable fun k : Fin 1 → ℤ ↦
      (1 + UnitAddTorus.periodicFreqSq T k) ^ m * ‖mFourierCoeff z.val (-k)‖ ^ 2 := by
    have h := (Equiv.neg (Fin 1 → ℤ)).summable_iff.mpr hz_pos
    exact h.congr fun k ↦ by simp [UnitAddTorus.periodicFreqSq_neg]
  have hdom := (hz_pos.add hz_neg).mul_left (1 / 2 : ℝ)
  have hpair (k : Fin 1 → ℤ) :
      ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 +
          ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) (-k)‖ ^ 2 =
        2 * ((UnitAddTorus.torusCosCoeff (f₀ : UnitAddTorus (Fin 1) → ℝ) k ^ 2 +
            UnitAddTorus.torusSinCoeff (f₀ : UnitAddTorus (Fin 1) → ℝ) k ^ 2) +
          (UnitAddTorus.torusCosCoeff (f₁ : UnitAddTorus (Fin 1) → ℝ) k ^ 2 +
            UnitAddTorus.torusSinCoeff (f₁ : UnitAddTorus (Fin 1) → ℝ) k ^ 2)) := by
    conv_lhs => rw [complexL2_eq_ofReal_re_add_im z.val]
    exact norm_sq_mFourierCoeff_pair_eq hT.out f₀ f₁ k
  constructor
  · rw [UnitAddTorus.memPeriodicSobolev_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos T m k).le (by positivity))
      (fun k ↦ ?_) hdom
    have hw : 0 ≤ (1 + UnitAddTorus.periodicFreqSq T k) ^ m :=
      (UnitAddTorus.one_add_periodicFreqSq_pow_pos T m k).le
    have hc1 : 0 ≤ UnitAddTorus.torusCosCoeff (f₁ : UnitAddTorus (Fin 1) → ℝ) k ^ 2 +
        UnitAddTorus.torusSinCoeff (f₁ : UnitAddTorus (Fin 1) → ℝ) k ^ 2 := by positivity
    have hp := congrArg ((1 + UnitAddTorus.periodicFreqSq T k) ^ m * ·) (hpair k)
    nlinarith
  · rw [UnitAddTorus.memPeriodicSobolev_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos T m k).le (by positivity))
      (fun k ↦ ?_) hdom
    have hw : 0 ≤ (1 + UnitAddTorus.periodicFreqSq T k) ^ m :=
      (UnitAddTorus.one_add_periodicFreqSq_pow_pos T m k).le
    have hc0 : 0 ≤ UnitAddTorus.torusCosCoeff (f₀ : UnitAddTorus (Fin 1) → ℝ) k ^ 2 +
        UnitAddTorus.torusSinCoeff (f₀ : UnitAddTorus (Fin 1) → ℝ) k ^ 2 := by positivity
    have hp := congrArg ((1 + UnitAddTorus.periodicFreqSq T k) ^ m * ·) (hpair k)
    nlinarith

/-- Real linear isometric equivalence identifying `PlanarSobolev T m` with complex
`UnitAddTorus.TorusSobolev 1 T m` via $(u_0, u_1) \mapsto u_0 + i u_1$. -/
noncomputable def planarSobolevToTorusLIE (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) :
    PlanarSobolev T m ≃ₗᵢ[ℝ] UnitAddTorus.TorusSobolev 1 T m where
  toFun u := ⟨sobolevPairToComplexL2 T u, memTorusSobolev_sobolevPairToComplexL2 T m u⟩
  invFun z := WithLp.toLp 2
    ![⟨Complex.reCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) z.val,
        (memPeriodicSobolev_re_im_of_torusSobolev T m z).1⟩,
      ⟨Complex.imCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) z.val,
        (memPeriodicSobolev_re_im_of_torusSobolev T m z).2⟩]
  map_add' u v := by
    apply UnitAddTorus.TorusSobolev.ext
    dsimp only [sobolevPairToComplexL2]
    change _ = _ + _
    simp only [PiLp.add_apply, UnitAddTorus.PeriodicSobolev.val_add, map_add, smul_add]
    abel
  map_smul' c u := by
    apply UnitAddTorus.TorusSobolev.ext
    dsimp only [sobolevPairToComplexL2, RingHom.id_apply]
    change _ = (c : ℂ) • _
    simp only [PiLp.smul_apply, UnitAddTorus.PeriodicSobolev.val_smul, map_smul, smul_add]
    rw [smul_comm Complex.I c]
    rfl
  left_inv u := by
    let μ := UnitAddTorus.periodicBoxMeasure 1 T
    ext i
    fin_cases i
    · have hu : ((Complex.reCLM.compLpL 2 μ (sobolevPairToComplexL2 T u) :
          UnitAddTorus (Fin 1) → ℝ) =ᵐ[μ] (u 0).val) := by
        filter_upwards [Complex.reCLM.coeFn_compLpL (sobolevPairToComplexL2 T u),
          Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 μ (u 0).val)
            (Complex.I • Complex.ofRealCLM.compLpL 2 μ (u 1).val),
          Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 μ (u 1).val),
          Complex.ofRealCLM.coeFn_compLpL (u 0).val,
          Complex.ofRealCLM.coeFn_compLpL (u 1).val] with x hre hadd hsmul h0 h1
        change (Complex.reCLM.compLpL 2 μ (sobolevPairToComplexL2 T u)) x = (u 0).val x
        rw [hre]
        change Complex.reCLM (sobolevPairToComplexL2 T u x) = (u 0).val x
        dsimp only [sobolevPairToComplexL2] at hadd ⊢
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, h0, h1]
        simp [Complex.reCLM_apply, Complex.ofRealCLM_apply]
      exact hu
    · have hu : ((Complex.imCLM.compLpL 2 μ (sobolevPairToComplexL2 T u) :
          UnitAddTorus (Fin 1) → ℝ) =ᵐ[μ] (u 1).val) := by
        filter_upwards [Complex.imCLM.coeFn_compLpL (sobolevPairToComplexL2 T u),
          Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 μ (u 0).val)
            (Complex.I • Complex.ofRealCLM.compLpL 2 μ (u 1).val),
          Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 μ (u 1).val),
          Complex.ofRealCLM.coeFn_compLpL (u 0).val,
          Complex.ofRealCLM.coeFn_compLpL (u 1).val] with x him hadd hsmul h0 h1
        change (Complex.imCLM.compLpL 2 μ (sobolevPairToComplexL2 T u)) x = (u 1).val x
        rw [him]
        change Complex.imCLM (sobolevPairToComplexL2 T u x) = (u 1).val x
        dsimp only [sobolevPairToComplexL2] at hadd ⊢
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, h0, h1]
        simp [Complex.imCLM_apply, Complex.ofRealCLM_apply]
      exact hu
  right_inv z := by
    apply UnitAddTorus.TorusSobolev.ext
    dsimp only [sobolevPairToComplexL2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact (complexL2_eq_ofReal_re_add_im z.val).symm
  norm_map' u := by
    let z : UnitAddTorus.TorusSobolev 1 T m :=
      ⟨sobolevPairToComplexL2 T u, memTorusSobolev_sobolevPairToComplexL2 T m u⟩
    change ‖z‖ = ‖u‖
    have hz1 := UnitAddTorus.TorusSobolev.hasSum_norm_sq z
    have hz2 : HasSum (fun k : Fin 1 → ℤ ↦
        T ^ 1 * (1 + UnitAddTorus.periodicFreqSq T k) ^ m * ‖mFourierCoeff z.val (-k)‖ ^ 2)
        (‖z‖ ^ 2) := by
      have h := (Equiv.neg (Fin 1 → ℤ)).hasSum_iff.mpr hz1
      exact h.congr_fun fun k ↦ by simp [UnitAddTorus.periodicFreqSq_neg]
    have hu0 := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq (u 0)
    have hu1 := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq (u 1)
    have h2z : ‖z‖ ^ 2 + ‖z‖ ^ 2 = 2 * (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) := by
      refine (hz1.add hz2).unique (((hu0.add hu1).mul_left 2).congr_fun fun k ↦ ?_)
      have hp := norm_sq_mFourierCoeff_pair_eq hT.out (u 0).val (u 1).val k
      dsimp only [z, sobolevPairToComplexL2] at hp ⊢
      linear_combination T ^ 1 * (1 + UnitAddTorus.periodicFreqSq T k) ^ m * hp
    have hu_sq : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hsq : ‖z‖ ^ 2 = ‖u‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg u)).mp hsq

theorem val_planarSobolevToTorusLIE (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : PlanarSobolev T m) :
    (planarSobolevToTorusLIE T m u).val =
      Complex.ofRealCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) (u 0).val +
        Complex.I • Complex.ofRealCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) (u 1).val :=
  by rfl

@[simp]
theorem val_planarSobolevToTorusLIE_symm_zero (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (z : UnitAddTorus.TorusSobolev 1 T m) :
    ((planarSobolevToTorusLIE T m).symm z 0).val =
      Complex.reCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) z.val := by rfl

@[simp]
theorem val_planarSobolevToTorusLIE_symm_one (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (z : UnitAddTorus.TorusSobolev 1 T m) :
    ((planarSobolevToTorusLIE T m).symm z 1).val =
      Complex.imCLM.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) z.val := by rfl

private noncomputable def sobolevProjCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (i : Fin 2) :
    PlanarSobolev T m →L[ℝ] UnitAddTorus.PeriodicSobolev 1 T m :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ UnitAddTorus.PeriodicSobolev 1 T m)).toContinuousLinearMap

private noncomputable def sobolevSingleCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (i : Fin 2) :
    UnitAddTorus.PeriodicSobolev 1 T m →L[ℝ] PlanarSobolev T m :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ UnitAddTorus.PeriodicSobolev 1 T m)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 2 ↦ UnitAddTorus.PeriodicSobolev 1 T m)
      i)

/-- Canonical continuous linear inclusion `PlanarH2Per T →L[ℝ] PlanarH1Per T`. -/
noncomputable def toH1CLM (T : ℝ) [Fact (0 < T)] : PlanarH2Per T →L[ℝ] PlanarH1Per T :=
  (sobolevSingleCLM T 1 0).comp
      ((UnitAddTorus.PeriodicSobolev.toLower (by decide : 1 ≤ 2)).comp (sobolevProjCLM T 2 0)) +
    (sobolevSingleCLM T 1 1).comp
      ((UnitAddTorus.PeriodicSobolev.toLower (by decide : 1 ≤ 2)).comp (sobolevProjCLM T 2 1))

theorem toH1CLM_def (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    toH1CLM T u = WithLp.toLp 2
      ![UnitAddTorus.PeriodicSobolev.toLower (by decide : 1 ≤ 2) (u 0),
        UnitAddTorus.PeriodicSobolev.toLower (by decide : 1 ≤ 2) (u 1)] := by
  ext i
  fin_cases i <;> simp [toH1CLM, sobolevSingleCLM, sobolevProjCLM]

@[simp, grind =]
theorem toH1CLM_apply (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) (i : Fin 2) :
    toH1CLM T u i = UnitAddTorus.PeriodicSobolev.toLower (by decide : 1 ≤ 2) (u i) := by
  rw [toH1CLM_def]
  fin_cases i <;> rfl

/-- Rellich--Kondrachov compactness of the canonical inclusion `toH1CLM T`. -/
theorem isCompactOperator_toH1CLM (T : ℝ) [Fact (0 < T)] : IsCompactOperator (toH1CLM T) := by
  have hlow : IsCompactOperator
      (UnitAddTorus.PeriodicSobolev.toLower (d := 1) (L := T) (by decide : 1 ≤ 2)) :=
    UnitAddTorus.PeriodicSobolev.isCompactOperator_toLower (by decide : 1 < 2)
  have h0 : IsCompactOperator
      ((sobolevSingleCLM T 1 0).comp
        ((UnitAddTorus.PeriodicSobolev.toLower (by decide : 1 ≤ 2)).comp (sobolevProjCLM T 2 0))) :=
    (hlow.comp_clm (sobolevProjCLM T 2 0)).clm_comp (sobolevSingleCLM T 1 0)
  have h1 : IsCompactOperator
      ((sobolevSingleCLM T 1 1).comp
        ((UnitAddTorus.PeriodicSobolev.toLower (by decide : 1 ≤ 2)).comp (sobolevProjCLM T 2 1))) :=
    (hlow.comp_clm (sobolevProjCLM T 2 1)).clm_comp (sobolevSingleCLM T 1 1)
  exact h0.add h1

/-- Canonical continuous linear inclusion `PlanarH1Per T →L[ℝ] PlanarL2Per T`. -/
noncomputable def h1ToL2CLM (T : ℝ) [Fact (0 < T)] : PlanarH1Per T →L[ℝ] PlanarL2Per T :=
  (planarL2ToComplexL2LIE T).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((UnitAddTorus.TorusSobolev.toL2.restrictScalars ℝ).comp
      (planarSobolevToTorusLIE T 1).toContinuousLinearEquiv.toContinuousLinearMap)

theorem h1ToL2CLM_def (T : ℝ) [Fact (0 < T)] (u : PlanarH1Per T) :
    h1ToL2CLM T u = (planarL2ToComplexL2LIE T).symm (planarSobolevToTorusLIE T 1 u).val := by
  simp [h1ToL2CLM]

@[simp]
theorem planarL2ToComplexL2LIE_h1ToL2CLM (T : ℝ) [Fact (0 < T)] (u : PlanarH1Per T) :
    planarL2ToComplexL2LIE T (h1ToL2CLM T u) =
      UnitAddTorus.TorusSobolev.toL2 (planarSobolevToTorusLIE T 1 u) :=
  (planarL2ToComplexL2LIE T).apply_symm_apply _

theorem h1ToL2CLM_injective (T : ℝ) [Fact (0 < T)] : Function.Injective (h1ToL2CLM T) := by
  intro u v huv
  apply (planarSobolevToTorusLIE T 1).injective
  apply UnitAddTorus.TorusSobolev.toL2_injective
  rw [← planarL2ToComplexL2LIE_h1ToL2CLM, ← planarL2ToComplexL2LIE_h1ToL2CLM, huv]

/-- Canonical continuous linear inclusion `PlanarH2Per T →L[ℝ] PlanarL2Per T`. -/
noncomputable def toL2CLM (T : ℝ) [Fact (0 < T)] : PlanarH2Per T →L[ℝ] PlanarL2Per T :=
  (h1ToL2CLM T).comp (toH1CLM T)

theorem toL2CLM_def (T : ℝ) [Fact (0 < T)] : toL2CLM T = (h1ToL2CLM T).comp (toH1CLM T) := by rfl

@[simp]
theorem h1ToL2CLM_toH1CLM (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    h1ToL2CLM T (toH1CLM T u) = toL2CLM T u := by rfl

@[simp]
theorem planarSobolevToTorusLIE_toH1CLM (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    planarSobolevToTorusLIE T 1 (toH1CLM T u) =
      UnitAddTorus.TorusSobolev.toLower (by decide : 1 ≤ 2) (planarSobolevToTorusLIE T 2 u) := by
  apply UnitAddTorus.TorusSobolev.ext
  rw [val_planarSobolevToTorusLIE, UnitAddTorus.TorusSobolev.val_toLower,
    val_planarSobolevToTorusLIE, toH1CLM_apply, toH1CLM_apply,
    UnitAddTorus.PeriodicSobolev.val_toLower, UnitAddTorus.PeriodicSobolev.val_toLower]

@[simp]
theorem planarL2ToComplexL2LIE_toL2CLM (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    planarL2ToComplexL2LIE T (toL2CLM T u) =
      UnitAddTorus.TorusSobolev.toL2 (planarSobolevToTorusLIE T 2 u) := by
  rw [toL2CLM_def, ContinuousLinearMap.comp_apply, planarL2ToComplexL2LIE_h1ToL2CLM,
    planarSobolevToTorusLIE_toH1CLM, UnitAddTorus.TorusSobolev.toL2_toLower]

theorem toL2CLM_injective (T : ℝ) [Fact (0 < T)] : Function.Injective (toL2CLM T) := by
  intro u v huv
  apply (planarSobolevToTorusLIE T 2).injective
  apply UnitAddTorus.TorusSobolev.toL2_injective
  rw [← planarL2ToComplexL2LIE_toL2CLM, ← planarL2ToComplexL2LIE_toL2CLM, huv]

/-- Rellich--Kondrachov compactness of the embedding `PlanarH2Per T →L[ℝ] PlanarL2Per T`. -/
theorem isCompactOperator_toL2CLM (T : ℝ) [Fact (0 < T)] : IsCompactOperator (toL2CLM T) :=
  (isCompactOperator_toH1CLM T).clm_comp (h1ToL2CLM T)

/-! ### 2. Continuous representatives, real-time evaluation, and zero-mean condition -/

private theorem summable_inv_one_add_periodicFreqSq_one {T : ℝ} (hT : 0 < T) :
    Summable fun k : Fin 1 → ℤ ↦ (1 + UnitAddTorus.periodicFreqSq T k)⁻¹ := by
  have h := UnitAddTorus.summable_inv_one_add_periodicFreqSq_rpow (d := 1) (L := T) (s := 1) hT
    (by norm_num)
  exact h.congr fun k ↦ Real.rpow_neg_one _

theorem summable_norm_mFourierCoeff_of_torusH1 {T : ℝ} [hT : Fact (0 < T)]
    (z : UnitAddTorus.TorusSobolev 1 T 1) :
    Summable (fun k : Fin 1 → ℤ ↦ ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖) ∧
      ∑' k : Fin 1 → ℤ, ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ≤
        Real.sqrt ((∑' k : Fin 1 → ℤ, (1 + UnitAddTorus.periodicFreqSq T k)⁻¹) / T) * ‖z‖ := by
  let S1 : ℝ := ∑' k : Fin 1 → ℤ, (1 + UnitAddTorus.periodicFreqSq T k)⁻¹
  have hS1_sum := summable_inv_one_add_periodicFreqSq_one hT.out
  have hS1_pos : 0 < S1 := lt_of_lt_of_le
    (by simp : (0 : ℝ) < (1 + UnitAddTorus.periodicFreqSq (d := 1) T 0)⁻¹)
    (hS1_sum.le_tsum 0 fun k _ ↦
      inv_nonneg.mpr (UnitAddTorus.one_le_one_add_periodicFreqSq T k |> le_trans zero_le_one))
  have hT_pos : 0 < T := hT.out
  have hz_sum := (UnitAddTorus.memTorusSobolev_iff T 1 z.val).mp z.mem
  have hpt (t : ℝ) (ht : 0 < t) (k : Fin 1 → ℤ) :
      ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ≤
        (t / 2) * (1 + UnitAddTorus.periodicFreqSq T k)⁻¹ +
          (2 * t)⁻¹ * ((1 + UnitAddTorus.periodicFreqSq T k) ^ 1 *
            ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2) := by
    have hw : 0 < 1 + UnitAddTorus.periodicFreqSq T k :=
      lt_of_lt_of_le zero_lt_one (UnitAddTorus.one_le_one_add_periodicFreqSq T k)
    let a := Real.sqrt (t * (1 + UnitAddTorus.periodicFreqSq T k)⁻¹)
    let b := Real.sqrt (t⁻¹ * ((1 + UnitAddTorus.periodicFreqSq T k) *
      ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2))
    have ha2 : a ^ 2 = t * (1 + UnitAddTorus.periodicFreqSq T k)⁻¹ := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = t⁻¹ * ((1 + UnitAddTorus.periodicFreqSq T k) *
        ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2) :=
      Real.sq_sqrt (by positivity)
    have hab : (a * b) ^ 2 = ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 := by
      calc
        (a * b) ^ 2 = a ^ 2 * b ^ 2 := mul_pow a b 2
        _ = (t * t⁻¹) * ((1 + UnitAddTorus.periodicFreqSq T k)⁻¹ *
              (1 + UnitAddTorus.periodicFreqSq T k)) *
              ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 := by
            rw [ha2, hb2]; ring
        _ = ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 := by
            rw [mul_inv_cancel₀ ht.ne', inv_mul_cancel₀ hw.ne']; ring
    have hle_ab : ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ≤ a * b := by
      nlinarith [norm_nonneg (mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k),
        mul_nonneg (Real.sqrt_nonneg (t * (1 + UnitAddTorus.periodicFreqSq T k)⁻¹))
          (Real.sqrt_nonneg (t⁻¹ * ((1 + UnitAddTorus.periodicFreqSq T k) *
            ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2)))]
    rw [pow_one]
    have h2inv : (2 * t)⁻¹ = t⁻¹ / 2 := by field_simp [ht.ne']
    rw [h2inv]
    nlinarith [sq_nonneg (a - b), ha2, hb2]
  have hsum : Summable fun k : Fin 1 → ℤ ↦ ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hpt 1 zero_lt_one)
      ((hS1_sum.mul_left (1 / 2)).add (hz_sum.mul_left (2 * 1)⁻¹))
  refine ⟨hsum, ?_⟩
  by_cases hz0 : ‖z‖ = 0
  · obtain rfl : z = 0 := norm_eq_zero.mp hz0
    have hzero : (fun k : Fin 1 → ℤ ↦
          ‖mFourierCoeff ((0 : UnitAddTorus.TorusSobolev 1 T 1).val :
            UnitAddTorus (Fin 1) → ℂ) k‖) = fun _ ↦ 0 := funext fun k ↦ by
      rw [UnitAddTorus.TorusSobolev.val_zero, UnitAddTorus.mFourierCoeff_zero_periodic hT_pos,
        norm_zero]
    rw [hzero, tsum_zero, hz0, mul_zero]
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
    have hE : ∑' k : Fin 1 → ℤ,
        (1 + UnitAddTorus.periodicFreqSq T k) ^ 1 *
          ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 = ‖z‖ ^ 2 / T := by
      have hts := UnitAddTorus.TorusSobolev.norm_sq_eq_tsum z
      rw [pow_one] at hts
      rw [eq_div_iff hT_pos.ne', mul_comm, ← hts]
    let t := Real.sqrt (‖z‖ ^ 2 / (T * S1))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have htsum_le : ∑' k : Fin 1 → ℤ, ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ≤
        (t / 2) * S1 + (2 * t)⁻¹ * (‖z‖ ^ 2 / T) := by
      calc
        ∑' k : Fin 1 → ℤ, ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ≤
            ∑' k : Fin 1 → ℤ, ((t / 2) * (1 + UnitAddTorus.periodicFreqSq T k)⁻¹ +
              (2 * t)⁻¹ * ((1 + UnitAddTorus.periodicFreqSq T k) ^ 1 *
                ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2)) :=
          hsum.tsum_le_tsum (hpt t ht_pos)
            ((hS1_sum.mul_left (t / 2)).add (hz_sum.mul_left (2 * t)⁻¹))
        _ = (t / 2) * S1 + (2 * t)⁻¹ * (‖z‖ ^ 2 / T) := by
          rw [(hS1_sum.mul_left (t / 2)).tsum_add (hz_sum.mul_left (2 * t)⁻¹),
            tsum_mul_left, tsum_mul_left, hE]
    have hsimp : (t / 2) * S1 + (2 * t)⁻¹ * (‖z‖ ^ 2 / T) = Real.sqrt (S1 / T) * ‖z‖ := by
      have ht2 : t ^ 2 = ‖z‖ ^ 2 / (T * S1) := Real.sq_sqrt (by positivity)
      have hsq : ((t / 2) * S1 + (2 * t)⁻¹ * (‖z‖ ^ 2 / T)) ^ 2 =
          (Real.sqrt (S1 / T) * ‖z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hstep : ((t / 2) * S1 + (2 * t)⁻¹ * (‖z‖ ^ 2 / T)) ^ 2 =
            t ^ 2 * S1 ^ 2 / 4 + S1 * (‖z‖ ^ 2 / T) / 2 +
              (4 * t ^ 2)⁻¹ * (‖z‖ ^ 2 / T) ^ 2 := by field_simp [ht_pos.ne']; ring
        rw [hstep, ht2]; field_simp [hT_pos.ne', hS1_pos.ne', hz_pos.ne']; ring
      nlinarith [show 0 ≤ (t / 2) * S1 + (2 * t)⁻¹ * (‖z‖ ^ 2 / T) by positivity,
        show 0 ≤ Real.sqrt (S1 / T) * ‖z‖ by positivity]
    exact htsum_le.trans_eq hsimp

private noncomputable def torusH1ToContCLM (T : ℝ) [hT : Fact (0 < T)] :
    UnitAddTorus.TorusSobolev 1 T 1 →L[ℂ] C(UnitAddTorus (Fin 1), ℂ) := by
  let S1 : ℝ := ∑' k : Fin 1 → ℤ, (1 + UnitAddTorus.periodicFreqSq T k)⁻¹
  let C : ℝ := Real.sqrt (S1 / T)
  have hterm_sum (z : UnitAddTorus.TorusSobolev 1 T 1) :
      Summable fun k : Fin 1 → ℤ ↦
        mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k • mFourier k :=
    Summable.of_norm_bounded (summable_norm_mFourierCoeff_of_torusH1 z).1 fun k ↦ by
      rw [norm_smul, mFourier_norm, mul_one]
  refine LinearMap.mkContinuous
    { toFun := fun z ↦ ∑' k : Fin 1 → ℤ,
        mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k • mFourier k
      map_add' := fun z₁ z₂ ↦ by
        rw [← (hterm_sum z₁).tsum_add (hterm_sum z₂)]
        refine tsum_congr fun k ↦ ?_
        rw [UnitAddTorus.TorusSobolev.val_add, UnitAddTorus.mFourierCoeff_add_periodic hT.out,
          add_smul]
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, UnitAddTorus.TorusSobolev.val_smul,
          UnitAddTorus.mFourierCoeff_smul_periodic hT.out, ← smul_smul]
        exact (hterm_sum z).hasSum.const_smul c |>.tsum_eq }
    C fun z ↦ ?_
  exact (tsum_of_norm_bounded (summable_norm_mFourierCoeff_of_torusH1 z).1.hasSum fun k ↦ by
    rw [norm_smul, mFourier_norm, mul_one]).trans (summable_norm_mFourierCoeff_of_torusH1 z).2

private theorem torusH1ToContCLM_apply_eq_tsum (T : ℝ) [Fact (0 < T)]
    (z : UnitAddTorus.TorusSobolev 1 T 1) (x : UnitAddTorus (Fin 1)) :
    torusH1ToContCLM T z x =
      ∑' k : Fin 1 → ℤ, mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k * mFourier k x := by
  have hsum : Summable fun k : Fin 1 → ℤ ↦
      mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k • mFourier k :=
    Summable.of_norm_bounded (summable_norm_mFourierCoeff_of_torusH1 z).1 fun k ↦ by
      rw [norm_smul, mFourier_norm, mul_one]
  change (∑' k : Fin 1 → ℤ, mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k • mFourier k) x = _
  rw [← ContinuousMap.tsum_apply hsum]
  exact tsum_congr fun k ↦ rfl

private theorem coeFn_torusH1ToContCLM_ae (T : ℝ) [hT : Fact (0 < T)]
    (z : UnitAddTorus.TorusSobolev 1 T 1) :
    (z.val : UnitAddTorus (Fin 1) → ℂ) =ᵐ[UnitAddTorus.periodicBoxMeasure 1 T]
      torusH1ToContCLM T z := by
  let gLp := ContinuousMap.toLp (E := ℂ) 2 (UnitAddTorus.periodicBoxMeasure 1 T) ℂ
    (torusH1ToContCLM T z)
  have hg_ae : (gLp : UnitAddTorus (Fin 1) → ℂ) =ᵐ[UnitAddTorus.periodicBoxMeasure 1 T]
      torusH1ToContCLM T z :=
    ContinuousMap.coeFn_toLp (UnitAddTorus.periodicBoxMeasure 1 T) (torusH1ToContCLM T z)
  have heq : z.val = gLp := by
    refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun n ↦ ?_
    have hcongr :=
      UnitAddTorus.mFourierCoeff_congr_ae ((UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp hg_ae)
        n
    rw [hcongr]
    let φ : C(UnitAddTorus (Fin 1), ℂ) →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ mFourierCoeff (f : UnitAddTorus (Fin 1) → ℂ) n
          map_add' := fun f₁ f₂ ↦ by
            simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
              ContinuousMap.coe_add, Pi.add_apply, smul_add]
            exact integral_add
              (((mFourier (-n)).continuous.smul f₁.continuous).integrable_of_hasCompactSupport
                (.of_compactSpace _))
              (((mFourier (-n)).continuous.smul f₂.continuous).integrable_of_hasCompactSupport
                (.of_compactSpace _))
          map_smul' := fun c f ↦ by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
              TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
            simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
            simp_rw [mul_left_comm _ c]
            exact integral_const_mul c _ }
        1 fun f ↦ by
          rw [one_mul]
          change ‖mFourierCoeff (f : UnitAddTorus (Fin 1) → ℂ) n‖ ≤ ‖f‖
          rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
          calc
            ‖∫ x : UnitAddTorus (Fin 1), mFourier (-n) x • f x‖ ≤
                ∫ x : UnitAddTorus (Fin 1), ‖mFourier (-n) x • f x‖ :=
              norm_integral_le_integral_norm _
            _ ≤ ∫ _x : UnitAddTorus (Fin 1), ‖f‖ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (Eventually.of_forall fun x ↦ by
                  dsimp only
                  rw [norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul]
                  exact ContinuousMap.norm_coe_le_norm f x)
            _ = ‖f‖ := by simp
    have hsum : Summable fun k : Fin 1 → ℤ ↦
        mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k • mFourier k :=
      Summable.of_norm_bounded (summable_norm_mFourierCoeff_of_torusH1 z).1 fun k ↦ by
        rw [norm_smul, mFourier_norm, mul_one]
    have hmap : φ (torusH1ToContCLM T z) =
        ∑' k : Fin 1 → ℤ, φ (mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k • mFourier k) :=
      φ.map_tsum hsum
    symm
    refine hmap.trans ?_
    rw [tsum_eq_single n]
    · rw [φ.map_smul, smul_eq_mul]
      have hmn : φ (mFourier n) = 1 := by
        change mFourierCoeff (mFourier n) n = 1
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        simp_rw [smul_eq_mul, ← mFourier_add, neg_add_cancel]
        simp [TauCeti.UnitAddTorus.integral_mFourier]
      rw [hmn, mul_one]
    · intro k hkn
      rw [φ.map_smul, smul_eq_mul]
      have hmk : φ (mFourier k) = 0 := by
        change mFourierCoeff (mFourier k) n = 0
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        simp_rw [smul_eq_mul, ← mFourier_add]
        have hne : -n + k ≠ 0 :=
          fun h ↦ hkn (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h))
        simp [TauCeti.UnitAddTorus.integral_mFourier, hne]
      rw [hmk, mul_zero]
  rw [heq]; exact hg_ae

private noncomputable def contComplexToPlaneCLE :
    C(UnitAddTorus (Fin 1), ℂ) ≃L[ℝ] C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun x ↦ planeComplexLIE.symm (f x),
          planeComplexLIE.symm.continuous.comp f.continuous⟩
        map_add' := fun f g ↦ by ext x i; simp [map_add]
        map_smul' := fun c f ↦ by
          ext x i
          fin_cases i <;> simp [smul_eq_mul] }
      1 fun f ↦ by
        rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
        intro x
        change ‖planeComplexLIE.symm (f x)‖ ≤ ‖f‖
        rw [planeComplexLIE.symm.norm_map]
        exact ContinuousMap.norm_coe_le_norm f x)
    (LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨fun x ↦ planeComplexLIE (g x),
          planeComplexLIE.continuous.comp g.continuous⟩
        map_add' := fun f g ↦ by ext x; exact map_add planeComplexLIE (f x) (g x)
        map_smul' := fun c f ↦ by ext x; exact map_smul planeComplexLIE c (f x) }
      1 fun g ↦ by
        rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
        intro x
        change ‖planeComplexLIE (g x)‖ ≤ ‖g‖
        rw [planeComplexLIE.norm_map]
        exact ContinuousMap.norm_coe_le_norm g x)
    (fun f ↦ by ext x; exact planeComplexLIE.apply_symm_apply (f x))
    (fun g ↦ by
      ext x i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
        (planeComplexLIE.symm_apply_apply (g x)))

/-- Continuous linear Sobolev embedding
`PlanarH1Per T →L[ℝ] C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def h1ToContCLM (T : ℝ) [Fact (0 < T)] :
    PlanarH1Per T →L[ℝ] C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
  contComplexToPlaneCLE.toContinuousLinearMap.comp
    (((torusH1ToContCLM T).restrictScalars ℝ).comp
      (planarSobolevToTorusLIE T 1).toContinuousLinearEquiv.toContinuousLinearMap)

theorem h1ToContCLM_apply_planeComplexLIE (T : ℝ) [Fact (0 < T)] (u : PlanarH1Per T)
    (x : UnitAddTorus (Fin 1)) :
    planeComplexLIE (h1ToContCLM T u x) =
      ∑' k : Fin 1 → ℤ,
        mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val : UnitAddTorus (Fin 1) → ℂ) k *
          mFourier k x := by
  change planeComplexLIE
    (planeComplexLIE.symm (torusH1ToContCLM T (planarSobolevToTorusLIE T 1 u) x)) = _
  rw [planeComplexLIE.apply_symm_apply, torusH1ToContCLM_apply_eq_tsum]

/-- `h1ToL2CLM T u` agrees almost everywhere on `periodicBoxMeasure 1 T` with its continuous
representative `h1ToContCLM T u`. -/
theorem coeFn_h1ToL2CLM_ae_eq_h1ToContCLM (T : ℝ) [Fact (0 < T)] (u : PlanarH1Per T) :
    (h1ToL2CLM T u : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 1 T]
      h1ToContCLM T u := by
  have h1 := coeFn_planarL2ToComplexL2LIE_symm T (planarSobolevToTorusLIE T 1 u).val
  have h2 := coeFn_torusH1ToContCLM_ae T (planarSobolevToTorusLIE T 1 u)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [h1ToL2CLM_def, hx1, hx2]
  rfl

/-- Compact Sobolev embedding
`PlanarH2Per T →L[ℝ] C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def h2ToContCLM (T : ℝ) [Fact (0 < T)] :
    PlanarH2Per T →L[ℝ] C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
  (h1ToContCLM T).comp (toH1CLM T)

theorem h2ToContCLM_def (T : ℝ) [Fact (0 < T)] :
    h2ToContCLM T = (h1ToContCLM T).comp (toH1CLM T) := by rfl

@[simp]
theorem h1ToContCLM_toH1CLM (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    h1ToContCLM T (toH1CLM T u) = h2ToContCLM T u := by rfl

/-- Compactness of the Sobolev embedding `h2ToContCLM T : PlanarH2Per T →L[ℝ] C^0`. -/
theorem isCompactOperator_h2ToContCLM (T : ℝ) [Fact (0 < T)] :
    IsCompactOperator (h2ToContCLM T) :=
  (isCompactOperator_toH1CLM T).clm_comp (h1ToContCLM T)

theorem coeFn_toL2CLM_ae_eq_h2ToContCLM (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    (toL2CLM T u : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 1 T]
      h2ToContCLM T u :=
  coeFn_h1ToL2CLM_ae_eq_h1ToContCLM T (toH1CLM T u)

theorem h2ToContCLM_injective (T : ℝ) [Fact (0 < T)] : Function.Injective (h2ToContCLM T) := by
  intro u v huv
  apply toL2CLM_injective T
  apply Lp.ext
  filter_upwards [coeFn_toL2CLM_ae_eq_h2ToContCLM T u,
    coeFn_toL2CLM_ae_eq_h2ToContCLM T v] with x hxu hxv
  rw [hxu, hxv, huv]

/-- Canonical embedding $t \mapsto t / T \bmod 1$ of $\mathbb{R}$ into `UnitAddTorus (Fin 1)`. -/
noncomputable def torusTimePoint (T t : ℝ) : UnitAddTorus (Fin 1) :=
  fun _ ↦ ((t / T : ℝ) : UnitAddCircle)

theorem continuous_torusTimePoint (T : ℝ) : Continuous (torusTimePoint T) :=
  continuous_pi fun _ ↦ continuous_quotient_mk'.comp (continuous_id.div_const T)

theorem torusTimePoint_add (T t s : ℝ) :
    torusTimePoint T (t + s) = torusTimePoint T t + torusTimePoint T s := by
  ext i
  change (((t + s) / T : ℝ) : UnitAddCircle) =
    ((t / T : ℝ) : UnitAddCircle) + ((s / T : ℝ) : UnitAddCircle)
  rw [add_div, AddCircle.coe_add]

theorem torusTimePoint_neg (T t : ℝ) :
    torusTimePoint T (-t) = -torusTimePoint T t := by
  ext i
  change ((-t / T : ℝ) : UnitAddCircle) = -((t / T : ℝ) : UnitAddCircle)
  rw [neg_div, AddCircle.coe_neg]

theorem torusTimePoint_add_period {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    torusTimePoint T (t + T) = torusTimePoint T t := by
  ext i
  change (((t + T) / T : ℝ) : UnitAddCircle) = ((t / T : ℝ) : UnitAddCircle)
  rw [show (t + T) / T = t / T + (1 : ℝ) by field_simp [hT], AddCircle.coe_add,
    AddCircle.coe_period, add_zero]

theorem torusTimePoint_surjective {T : ℝ} (hT : T ≠ 0) :
    Function.Surjective (torusTimePoint T) := by
  intro x
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x 0)
  refine ⟨r * T, ?_⟩
  ext i
  rw [Subsingleton.elim i 0]
  change ((r * T / T : ℝ) : UnitAddCircle) = x 0
  rwa [mul_div_cancel_right₀ r hT]

/-- Real-time evaluation $t \mapsto u(t)$ of $u \in H^1_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ via
its continuous representative at `t / T mod 1`. -/
noncomputable def evalH1 {T : ℝ} [Fact (0 < T)] (u : PlanarH1Per T) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  h1ToContCLM T u (torusTimePoint T t)

theorem evalH1_def {T : ℝ} [Fact (0 < T)] (u : PlanarH1Per T) (t : ℝ) :
    evalH1 u t = h1ToContCLM T u (fun _ ↦ ((t / T : ℝ) : UnitAddCircle)) := by rfl

/-- Real-time evaluation $t \mapsto u(t)$ of $u \in H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ via
its continuous representative at `t / T mod 1`. -/
noncomputable def evalH2 {T : ℝ} [Fact (0 < T)] (u : PlanarH2Per T) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  h2ToContCLM T u (torusTimePoint T t)

theorem evalH2_def {T : ℝ} [Fact (0 < T)] (u : PlanarH2Per T) (t : ℝ) :
    evalH2 u t = h2ToContCLM T u (fun _ ↦ ((t / T : ℝ) : UnitAddCircle)) := by rfl

@[simp]
theorem evalH2_eq_evalH1_toH1CLM {T : ℝ} [Fact (0 < T)] (u : PlanarH2Per T) (t : ℝ) :
    evalH2 u t = evalH1 (toH1CLM T u) t := by rfl

theorem continuous_evalH1 {T : ℝ} [Fact (0 < T)] (u : PlanarH1Per T) : Continuous (evalH1 u) :=
  (h1ToContCLM T u).continuous.comp (continuous_torusTimePoint T)

theorem continuous_evalH2 {T : ℝ} [Fact (0 < T)] (u : PlanarH2Per T) : Continuous (evalH2 u) :=
  (h2ToContCLM T u).continuous.comp (continuous_torusTimePoint T)

theorem periodic_evalH1 {T : ℝ} [hT : Fact (0 < T)] (u : PlanarH1Per T) :
    Function.Periodic (evalH1 u) T := fun t ↦ by
  change h1ToContCLM T u (torusTimePoint T (t + T)) = h1ToContCLM T u (torusTimePoint T t)
  rw [torusTimePoint_add_period hT.out.ne' t]

theorem periodic_evalH2 {T : ℝ} [Fact (0 < T)] (u : PlanarH2Per T) :
    Function.Periodic (evalH2 u) T :=
  periodic_evalH1 (toH1CLM T u)

theorem norm_evalH1_le {T : ℝ} [Fact (0 < T)] (u : PlanarH1Per T) (t : ℝ) :
    ‖evalH1 u t‖ ≤ ‖h1ToContCLM T‖ * ‖u‖ :=
  (ContinuousMap.norm_coe_le_norm (h1ToContCLM T u) _).trans ((h1ToContCLM T).le_opNorm u)

theorem norm_evalH2_le {T : ℝ} [Fact (0 < T)] (u : PlanarH2Per T) (t : ℝ) :
    ‖evalH2 u t‖ ≤ ‖h2ToContCLM T‖ * ‖u‖ :=
  (ContinuousMap.norm_coe_le_norm (h2ToContCLM T u) _).trans ((h2ToContCLM T).le_opNorm u)

theorem forall_h2ToContCLM_ne_zero_iff {T : ℝ} [hT : Fact (0 < T)] (u : PlanarH2Per T) :
    (∀ x : UnitAddTorus (Fin 1), h2ToContCLM T u x ≠ 0) ↔ ∀ t : ℝ, evalH2 u t ≠ 0 :=
  ⟨fun h t ↦ h (torusTimePoint T t), fun h x ↦ by
    obtain ⟨t, rfl⟩ := torusTimePoint_surjective hT.out.ne' x
    exact h t⟩

/-- Zero-mean predicate $\int_0^T f(t)\,dt = 0$ on `PlanarL2Per T`. -/
def IsZeroMeanL2 {T : ℝ} (f : PlanarL2Per T) : Prop :=
  ∫ x, f x ∂(UnitAddTorus.periodicBoxMeasure 1 T) = 0

theorem isZeroMeanL2_def {T : ℝ} (f : PlanarL2Per T) :
    IsZeroMeanL2 f ↔ ∫ x, f x ∂(UnitAddTorus.periodicBoxMeasure 1 T) = 0 := by rfl

/-- Zero-mean predicate on `PlanarH1Per T`. -/
def IsZeroMeanH1 {T : ℝ} [Fact (0 < T)] (u : PlanarH1Per T) : Prop :=
  IsZeroMeanL2 (h1ToL2CLM T u)

theorem isZeroMeanH1_def {T : ℝ} [Fact (0 < T)] (u : PlanarH1Per T) :
    IsZeroMeanH1 u = IsZeroMeanL2 (h1ToL2CLM T u) := by rfl

@[simp, grind =]
theorem isZeroMeanH1_iff {T : ℝ} [Fact (0 < T)] {u : PlanarH1Per T} :
    IsZeroMeanH1 u ↔ IsZeroMeanL2 (h1ToL2CLM T u) := by rfl

/-- Zero-mean predicate on `PlanarH2Per T`. -/
def IsZeroMeanH2 {T : ℝ} [Fact (0 < T)] (u : PlanarH2Per T) : Prop :=
  IsZeroMeanL2 (toL2CLM T u)

theorem isZeroMeanH2_def {T : ℝ} [Fact (0 < T)] (u : PlanarH2Per T) :
    IsZeroMeanH2 u = IsZeroMeanL2 (toL2CLM T u) := by rfl

@[simp, grind =]
theorem isZeroMeanH2_iff {T : ℝ} [Fact (0 < T)] {u : PlanarH2Per T} :
    IsZeroMeanH2 u ↔ IsZeroMeanL2 (toL2CLM T u) := by rfl

/-- Equivalence between `IsZeroMeanL2 f` and vanishing of the complex Fourier mode `0`. -/
theorem isZeroMeanL2_iff_mFourierCoeff_zero {T : ℝ} [hT : Fact (0 < T)] (f : PlanarL2Per T) :
    IsZeroMeanL2 f ↔
      mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) 0 = 0 := by
  have hae : (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume]
      fun x ↦ planeComplexLIE (f x) :=
    (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp (coeFn_planarL2ToComplexL2LIE T f)
  have hint_box : Integrable (f : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (UnitAddTorus.periodicBoxMeasure 1 T) := (Lp.memLp f).integrable one_le_two
  have hne : ENNReal.ofReal (T ^ 1) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr (pow_pos hT.out 1)
  have hint_vol : Integrable (f : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) volume :=
    (integrable_smul_measure hne ENNReal.ofReal_ne_top).mp
      (by simpa only [UnitAddTorus.periodicBoxMeasure_def] using hint_box)
  have hm0 : mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) 0 =
      planeComplexLIE (∫ x : UnitAddTorus (Fin 1), f x) := by
    rw [UnitAddTorus.mFourierCoeff_congr_ae hae 0,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp only [neg_zero, mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, one_smul]
    exact planeComplexLIE.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint_vol
  rw [isZeroMeanL2_def, UnitAddTorus.integral_periodicBoxMeasure hT.out.le f, pow_one, hm0,
    smul_eq_zero_iff_right hT.out.ne',
    map_eq_zero_iff planeComplexLIE planeComplexLIE.injective]

/-! ### 3. Weak Time Derivatives, Rotating Operator $L$, and Covariant Derivative $D_t$ -/

private noncomputable def torusDerivComplexCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    UnitAddTorus.TorusSobolev 1 T (m + 1) →L[ℂ] UnitAddTorus.TorusSobolev 1 T m :=
  UnitAddTorus.partialDerivL 1 T m 0

private noncomputable def torusDerivL2ComplexCLM (T : ℝ) [Fact (0 < T)] :
    UnitAddTorus.TorusSobolev 1 T 1 →L[ℂ]
      MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) :=
  UnitAddTorus.TorusSobolev.toL2.comp (torusDerivComplexCLM T 0)

/-- Weak time derivative $\partial_t : H^1_{\mathrm{per}}([0, T]; \mathbb{R}^2) \to
L^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
noncomputable def derivH1 (T : ℝ) [Fact (0 < T)] : PlanarH1Per T →L[ℝ] PlanarL2Per T :=
  (planarL2ToComplexL2LIE T).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((torusDerivL2ComplexCLM T).restrictScalars ℝ).comp
      (planarSobolevToTorusLIE T 1).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Weak time derivative $\partial_t : H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2) \to
H^1_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
noncomputable def derivH2 (T : ℝ) [Fact (0 < T)] : PlanarH2Per T →L[ℝ] PlanarH1Per T :=
  (planarSobolevToTorusLIE T 1).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((torusDerivComplexCLM T 1).restrictScalars ℝ).comp
      (planarSobolevToTorusLIE T 2).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Second weak time derivative $\partial_t^2 : H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2) \to
L^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
noncomputable def deriv2H2 (T : ℝ) [Fact (0 < T)] : PlanarH2Per T →L[ℝ] PlanarL2Per T :=
  (derivH1 T).comp (derivH2 T)

theorem derivH1_toH1CLM (T : ℝ) [hT : Fact (0 < T)] (u : PlanarH2Per T) :
    derivH1 T (toH1CLM T u) = h1ToL2CLM T (derivH2 T u) := by
  apply (planarL2ToComplexL2LIE T).injective
  rw [derivH1, derivH2, h1ToL2CLM]
  change (planarL2ToComplexL2LIE T) ((planarL2ToComplexL2LIE T).symm
      (torusDerivL2ComplexCLM T (planarSobolevToTorusLIE T 1 (toH1CLM T u)))) =
    (planarL2ToComplexL2LIE T) ((planarL2ToComplexL2LIE T).symm
      (UnitAddTorus.TorusSobolev.toL2 (planarSobolevToTorusLIE T 1
        ((planarSobolevToTorusLIE T 1).symm
          (torusDerivComplexCLM T 1 (planarSobolevToTorusLIE T 2 u))))))
  rw [(planarL2ToComplexL2LIE T).apply_symm_apply, (planarL2ToComplexL2LIE T).apply_symm_apply,
    (planarSobolevToTorusLIE T 1).apply_symm_apply, planarSobolevToTorusLIE_toH1CLM]
  change UnitAddTorus.TorusSobolev.toL2
      (UnitAddTorus.partialDerivL 1 T 0 0
        (UnitAddTorus.TorusSobolev.toLower (by decide : 1 ≤ 2) (planarSobolevToTorusLIE T 2 u))) =
    UnitAddTorus.TorusSobolev.toL2
      (UnitAddTorus.partialDerivL 1 T 1 0 (planarSobolevToTorusLIE T 2 u))
  simp only [UnitAddTorus.TorusSobolev.toL2_apply]
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  simp only [UnitAddTorus.mFourierCoeff_partialDerivL, UnitAddTorus.TorusSobolev.val_toLower]

theorem deriv2H2_def (T : ℝ) [Fact (0 < T)] : deriv2H2 T = (derivH1 T).comp (derivH2 T) := by
  rfl

@[simp]
theorem mFourierCoeff_derivH1 (T : ℝ) [Fact (0 < T)] (u : PlanarH1Per T) (k : Fin 1 → ℤ) :
    mFourierCoeff (planarL2ToComplexL2LIE T (derivH1 T u) : UnitAddTorus (Fin 1) → ℂ) k =
      (2 * Real.pi * Complex.I * (k 0 : ℂ) / (T : ℂ)) *
        mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val : UnitAddTorus (Fin 1) → ℂ) k := by
  change mFourierCoeff ((planarL2ToComplexL2LIE T ((planarL2ToComplexL2LIE T).symm
      (torusDerivL2ComplexCLM T (planarSobolevToTorusLIE T 1 u))) :
        UnitAddTorus (Fin 1) → ℂ)) k = _
  rw [(planarL2ToComplexL2LIE T).apply_symm_apply]
  change mFourierCoeff (UnitAddTorus.TorusSobolev.toL2
      (UnitAddTorus.partialDerivL 1 T 0 0 (planarSobolevToTorusLIE T 1 u)) :
        UnitAddTorus (Fin 1) → ℂ) k = _
  rw [UnitAddTorus.TorusSobolev.toL2_apply, UnitAddTorus.mFourierCoeff_partialDerivL,
    UnitAddTorus.modeFreqL_def]

@[simp]
theorem mFourierCoeff_derivH2 (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) (k : Fin 1 → ℤ) :
    mFourierCoeff ((planarSobolevToTorusLIE T 1 (derivH2 T u)).val :
        UnitAddTorus (Fin 1) → ℂ) k =
      (2 * Real.pi * Complex.I * (k 0 : ℂ) / (T : ℂ)) *
        mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val : UnitAddTorus (Fin 1) → ℂ) k := by
  change mFourierCoeff (((planarSobolevToTorusLIE T 1 ((planarSobolevToTorusLIE T 1).symm
      (torusDerivComplexCLM T 1 (planarSobolevToTorusLIE T 2 u)))).val :
        UnitAddTorus (Fin 1) → ℂ)) k = _
  rw [(planarSobolevToTorusLIE T 1).apply_symm_apply]
  change mFourierCoeff
      ((UnitAddTorus.partialDerivL 1 T 1 0 (planarSobolevToTorusLIE T 2 u)).val :
        UnitAddTorus (Fin 1) → ℂ) k = _
  rw [UnitAddTorus.mFourierCoeff_partialDerivL, UnitAddTorus.modeFreqL_def]

@[simp]
theorem mFourierCoeff_deriv2H2 (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) (k : Fin 1 → ℤ) :
    mFourierCoeff (planarL2ToComplexL2LIE T (deriv2H2 T u) : UnitAddTorus (Fin 1) → ℂ) k =
      -(((2 * Real.pi * (k 0 : ℝ) / T) ^ 2 : ℝ) : ℂ) *
        mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val : UnitAddTorus (Fin 1) → ℂ) k := by
  rw [deriv2H2_def, ContinuousLinearMap.comp_apply, mFourierCoeff_derivH1, mFourierCoeff_derivH2,
    ← mul_assoc, ← sq]
  congr 1
  simpa only [UnitAddTorus.modeFreqL_def] using UnitAddTorus.modeFreqL_sq 1 T 0 k

/-- Integration by parts for `derivH1` on $H^1_{\mathrm{per}}([0, T]; \mathbb{R}^2)$:
$\langle \dot u, v \rangle_{L^2} = -\langle u, \dot v \rangle_{L^2}$. -/
theorem inner_derivH1_eq_neg (T : ℝ) [Fact (0 < T)] (u v : PlanarH1Per T) :
    ⟪derivH1 T u, h1ToL2CLM T v⟫_ℝ = -⟪h1ToL2CLM T u, derivH1 T v⟫_ℝ := by
  rw [inner_planarL2Per_eq_re_complex, inner_planarL2Per_eq_re_complex, ← Complex.neg_re]
  congr 1
  have hd (w : PlanarH1Per T) : planarL2ToComplexL2LIE T (derivH1 T w) =
      UnitAddTorus.TorusSobolev.toL2
        (UnitAddTorus.partialDerivL 1 T 0 0 (planarSobolevToTorusLIE T 1 w)) := by
    change planarL2ToComplexL2LIE T ((planarL2ToComplexL2LIE T).symm
        (torusDerivL2ComplexCLM T (planarSobolevToTorusLIE T 1 w))) = _
    rw [(planarL2ToComplexL2LIE T).apply_symm_apply]
    rfl
  rw [hd u, hd v, planarL2ToComplexL2LIE_h1ToL2CLM, planarL2ToComplexL2LIE_h1ToL2CLM]
  exact UnitAddTorus.inner_toL2_partialDerivL_eq 0 (planarSobolevToTorusLIE T 1 u)
    (planarSobolevToTorusLIE T 1 v)

/-- Post-composition with `planarJ` as a continuous linear operator on `PlanarL2Per T`. -/
noncomputable def planarJL2 (T : ℝ) : PlanarL2Per T →L[ℝ] PlanarL2Per T :=
  planarJ.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T)

/-- Post-composition with `planarJ` on `PlanarH1Per T` (via complex multiplication by $i$). -/
noncomputable def planarJH1 (T : ℝ) [Fact (0 < T)] : PlanarH1Per T →L[ℝ] PlanarH1Per T :=
  (planarSobolevToTorusLIE T 1).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((((Complex.I • ContinuousLinearMap.id ℂ (UnitAddTorus.TorusSobolev 1 T 1))).restrictScalars
        ℝ).comp
      (planarSobolevToTorusLIE T 1).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Post-composition with `planarJ` on `PlanarH2Per T` (via complex multiplication by $i$). -/
noncomputable def planarJH2 (T : ℝ) [Fact (0 < T)] : PlanarH2Per T →L[ℝ] PlanarH2Per T :=
  (planarSobolevToTorusLIE T 2).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((((Complex.I • ContinuousLinearMap.id ℂ (UnitAddTorus.TorusSobolev 1 T 2))).restrictScalars
        ℝ).comp
      (planarSobolevToTorusLIE T 2).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem mFourierCoeff_planarJL2 (T : ℝ) [hT : Fact (0 < T)] (f : PlanarL2Per T) (k : Fin 1 → ℤ) :
    mFourierCoeff (planarL2ToComplexL2LIE T (planarJL2 T f) : UnitAddTorus (Fin 1) → ℂ) k =
      Complex.I * mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k := by
  have hae : (planarL2ToComplexL2LIE T (planarJL2 T f) : UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume]
      (Complex.I • planarL2ToComplexL2LIE T f : Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) := by
    have h1 := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (coeFn_planarL2ToComplexL2LIE T (planarJL2 T f))
    have h2 := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (coeFn_planarL2ToComplexL2LIE T f)
    have h3 := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (planarJ.coeFn_compLpL (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T) f)
    have h4 := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (Lp.coeFn_smul Complex.I (planarL2ToComplexL2LIE T f))
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1]
    change planeComplexLIE ((planarJ.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) f) x) = _
    rw [hx3, planeComplexLIE_planarJ, ← hx2, hx4, Pi.smul_apply, smul_eq_mul]
  rw [UnitAddTorus.mFourierCoeff_congr_ae hae k,
    UnitAddTorus.mFourierCoeff_smul_periodic hT.out]

@[simp]
theorem mFourierCoeff_planarJH1 (T : ℝ) [hT : Fact (0 < T)] (u : PlanarH1Per T) (k : Fin 1 → ℤ) :
    mFourierCoeff ((planarSobolevToTorusLIE T 1 (planarJH1 T u)).val :
        UnitAddTorus (Fin 1) → ℂ) k =
      Complex.I * mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val :
        UnitAddTorus (Fin 1) → ℂ) k := by
  change mFourierCoeff ((planarSobolevToTorusLIE T 1 ((planarSobolevToTorusLIE T 1).symm
      (Complex.I • (planarSobolevToTorusLIE T 1 u)))).val : UnitAddTorus (Fin 1) → ℂ) k = _
  rw [(planarSobolevToTorusLIE T 1).apply_symm_apply, UnitAddTorus.TorusSobolev.val_smul,
    UnitAddTorus.mFourierCoeff_smul_periodic hT.out]

@[simp]
theorem mFourierCoeff_planarJH2 (T : ℝ) [hT : Fact (0 < T)] (u : PlanarH2Per T) (k : Fin 1 → ℤ) :
    mFourierCoeff ((planarSobolevToTorusLIE T 2 (planarJH2 T u)).val :
        UnitAddTorus (Fin 1) → ℂ) k =
      Complex.I * mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val :
        UnitAddTorus (Fin 1) → ℂ) k := by
  change mFourierCoeff ((planarSobolevToTorusLIE T 2 ((planarSobolevToTorusLIE T 2).symm
      (Complex.I • (planarSobolevToTorusLIE T 2 u)))).val : UnitAddTorus (Fin 1) → ℂ) k = _
  rw [(planarSobolevToTorusLIE T 2).apply_symm_apply, UnitAddTorus.TorusSobolev.val_smul,
    UnitAddTorus.mFourierCoeff_smul_periodic hT.out]

theorem h1ToL2CLM_planarJH1 (T : ℝ) [hT : Fact (0 < T)] (u : PlanarH1Per T) :
    h1ToL2CLM T (planarJH1 T u) = planarJL2 T (h1ToL2CLM T u) := by
  apply (planarL2ToComplexL2LIE T).injective
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [planarL2ToComplexL2LIE_h1ToL2CLM, mFourierCoeff_planarJL2,
    planarL2ToComplexL2LIE_h1ToL2CLM, UnitAddTorus.TorusSobolev.toL2_apply,
    UnitAddTorus.TorusSobolev.toL2_apply, mFourierCoeff_planarJH1]

theorem toH1CLM_planarJH2 (T : ℝ) [hT : Fact (0 < T)] (u : PlanarH2Per T) :
    toH1CLM T (planarJH2 T u) = planarJH1 T (toH1CLM T u) := by
  apply (planarSobolevToTorusLIE T 1).injective
  apply UnitAddTorus.TorusSobolev.ext
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [planarSobolevToTorusLIE_toH1CLM, UnitAddTorus.TorusSobolev.val_toLower,
    mFourierCoeff_planarJH2, mFourierCoeff_planarJH1, planarSobolevToTorusLIE_toH1CLM,
    UnitAddTorus.TorusSobolev.val_toLower]

theorem derivH1_planarJH1 (T : ℝ) [hT : Fact (0 < T)] (u : PlanarH1Per T) :
    derivH1 T (planarJH1 T u) = planarJL2 T (derivH1 T u) := by
  apply (planarL2ToComplexL2LIE T).injective
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [mFourierCoeff_derivH1, mFourierCoeff_planarJL2, mFourierCoeff_derivH1,
    mFourierCoeff_planarJH1]
  ring

theorem derivH2_planarJH2 (T : ℝ) [hT : Fact (0 < T)] (u : PlanarH2Per T) :
    derivH2 T (planarJH2 T u) = planarJH1 T (derivH2 T u) := by
  apply (planarSobolevToTorusLIE T 1).injective
  apply UnitAddTorus.TorusSobolev.ext
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [mFourierCoeff_derivH2, mFourierCoeff_planarJH1, mFourierCoeff_derivH2,
    mFourierCoeff_planarJH2]
  ring

theorem planarJL2_planarJL2 (T : ℝ) (f : PlanarL2Per T) :
    planarJL2 T (planarJL2 T f) = -f := by
  ext1
  filter_upwards [planarJ.coeFn_compLpL (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T)
      (planarJL2 T f),
    planarJ.coeFn_compLpL (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T) f,
    Lp.coeFn_neg f] with x hx1 hx2 hx3
  change (planarJ.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) (planarJL2 T f)) x = (-f) x
  rw [hx1]
  change planarJ ((planarJ.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) f) x) = (-f) x
  rw [hx2, planarJ_apply_planarJ, hx3, Pi.neg_apply]

private theorem mFourierCoeff_real_smul_periodic {T : ℝ} (hT : 0 < T) (c : ℝ)
    (z : MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) (k : Fin 1 → ℤ) :
    mFourierCoeff ((c • z : MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) :
        UnitAddTorus (Fin 1) → ℂ) k =
      (c : ℂ) * mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k := by
  have heq : c • z = (c : ℂ) • z := rfl
  rw [heq, UnitAddTorus.mFourierCoeff_smul_periodic hT]

/-- Rotating-frame second-order linear operator
$L u = -\ddot u - 2\Omega J \dot u + \Omega^2 u$. -/
noncomputable def linearOpL (T Ω : ℝ) [Fact (0 < T)] : PlanarH2Per T →L[ℝ] PlanarL2Per T :=
  -(deriv2H2 T) - (2 * Ω) • (planarJL2 T).comp ((derivH1 T).comp (toH1CLM T)) +
    (Ω ^ 2) • toL2CLM T

theorem linearOpL_def (T Ω : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    linearOpL T Ω u =
      -(deriv2H2 T u) - (2 * Ω) • planarJL2 T (derivH1 T (toH1CLM T u)) +
        (Ω ^ 2) • toL2CLM T u := by rfl

/-- Modewise Fourier multiplier formula $\widehat{(L u)}_k = (\omega k + \Omega)^2 \hat u_k$. -/
@[simp]
theorem mFourierCoeff_linearOpL (T Ω : ℝ) [hT : Fact (0 < T)] (u : PlanarH2Per T)
    (k : Fin 1 → ℤ) :
    mFourierCoeff (planarL2ToComplexL2LIE T (linearOpL T Ω u) : UnitAddTorus (Fin 1) → ℂ) k =
      ((2 * Real.pi * (k 0 : ℝ) / T + Ω : ℝ) : ℂ) ^ 2 *
        mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val : UnitAddTorus (Fin 1) → ℂ) k := by
  rw [linearOpL_def, map_add, map_sub, map_neg, map_smul, map_smul,
    UnitAddTorus.mFourierCoeff_add_periodic hT.out,
    UnitAddTorus.mFourierCoeff_sub_periodic hT.out,
    UnitAddTorus.mFourierCoeff_neg_periodic hT.out,
    mFourierCoeff_real_smul_periodic hT.out,
    mFourierCoeff_real_smul_periodic hT.out,
    mFourierCoeff_deriv2H2, mFourierCoeff_planarJL2, mFourierCoeff_derivH1,
    planarSobolevToTorusLIE_toH1CLM, UnitAddTorus.TorusSobolev.val_toLower,
    planarL2ToComplexL2LIE_toL2CLM, UnitAddTorus.TorusSobolev.toL2_apply]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    (-(2 * (Ω : ℂ) * (2 * ↑Real.pi * (k 0 : ℂ) / (T : ℂ)) *
      mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val : UnitAddTorus (Fin 1) → ℂ) k)) * hI

/-- Rotating covariant derivative $D_t = \partial_t + \Omega J$ from $H^1_{\mathrm{per}}$ to
$L^2_{\mathrm{per}}$. -/
noncomputable def covariantDerivH1 (T Ω : ℝ) [Fact (0 < T)] : PlanarH1Per T →L[ℝ] PlanarL2Per T :=
  derivH1 T + Ω • (planarJL2 T).comp (h1ToL2CLM T)

/-- Rotating covariant derivative $D_t = \partial_t + \Omega J$ from $H^2_{\mathrm{per}}$ to
$H^1_{\mathrm{per}}$. -/
noncomputable def covariantDerivH2 (T Ω : ℝ) [Fact (0 < T)] : PlanarH2Per T →L[ℝ] PlanarH1Per T :=
  derivH2 T + Ω • (toH1CLM T).comp (planarJH2 T)

theorem covariantDerivH1_def (T Ω : ℝ) [Fact (0 < T)] (u : PlanarH1Per T) :
    covariantDerivH1 T Ω u = derivH1 T u + Ω • planarJL2 T (h1ToL2CLM T u) := by rfl

theorem covariantDerivH2_def (T Ω : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    covariantDerivH2 T Ω u = derivH2 T u + Ω • toH1CLM T (planarJH2 T u) := by rfl

theorem h1ToL2CLM_covariantDerivH2 (T Ω : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    h1ToL2CLM T (covariantDerivH2 T Ω u) = covariantDerivH1 T Ω (toH1CLM T u) := by
  rw [covariantDerivH2_def, covariantDerivH1_def, map_add, map_smul, derivH1_toH1CLM,
    toH1CLM_planarJH2, h1ToL2CLM_planarJH1]

/-- Operator factorization $L u = -D_t^2 u$ on $H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
theorem linearOpL_eq_neg_covariantDeriv_sq (T Ω : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    linearOpL T Ω u = -covariantDerivH1 T Ω (covariantDerivH2 T Ω u) := by
  rw [linearOpL_def, covariantDerivH1_def, covariantDerivH2_def, map_add, map_add, map_smul,
    map_smul, derivH1_toH1CLM, toH1CLM_planarJH2, h1ToL2CLM_planarJH1,
    ← derivH1_toH1CLM, derivH1_planarJH1, map_add, map_smul, planarJL2_planarJL2,
    h1ToL2CLM_toH1CLM, deriv2H2_def, ContinuousLinearMap.comp_apply, smul_neg, smul_add,
    smul_neg, smul_smul]
  module

/-- Skew-symmetry of $D_t$ on $H^1_{\mathrm{per}}([0, T]; \mathbb{R}^2)$:
$\langle D_t u, v \rangle_{L^2} = -\langle u, D_t v \rangle_{L^2}$. -/
theorem inner_covariantDerivH1_eq_neg (T Ω : ℝ) [Fact (0 < T)] (u v : PlanarH1Per T) :
    ⟪covariantDerivH1 T Ω u, h1ToL2CLM T v⟫_ℝ = -⟪h1ToL2CLM T u, covariantDerivH1 T Ω v⟫_ℝ := by
  rw [covariantDerivH1_def, covariantDerivH1_def, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_derivH1_eq_neg]
  have hJ : ⟪planarJL2 T (h1ToL2CLM T u), h1ToL2CLM T v⟫_ℝ =
      -⟪h1ToL2CLM T u, planarJL2 T (h1ToL2CLM T v)⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [planarJ.coeFn_compLpL (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T)
        (h1ToL2CLM T u),
      planarJ.coeFn_compLpL (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T)
        (h1ToL2CLM T v)] with x hu hv
    change ⟪(planarJ.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) (h1ToL2CLM T u)) x,
        (h1ToL2CLM T v) x⟫_ℝ =
      -⟪(h1ToL2CLM T u) x,
        (planarJ.compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) (h1ToL2CLM T v)) x⟫_ℝ
    rw [hu, hv, real_inner_comm (planarJ _) _, inner_planarJ_left,
      real_inner_comm (h1ToL2CLM T u x) _]
  rw [hJ, conj_trivial]
  ring

/-- **Repaired covariant energy identity**:
$\langle L u, u \rangle_{L^2} = +\|D_t u\|_{L^2}^2 \ge 0$ for all $u \in H^2_{\mathrm{per}}$. -/
theorem inner_linearOpL_self (T Ω : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    ⟪linearOpL T Ω u, toL2CLM T u⟫_ℝ = ‖covariantDerivH1 T Ω (toH1CLM T u)‖ ^ 2 := by
  rw [linearOpL_eq_neg_covariantDeriv_sq, inner_neg_left, ← h1ToL2CLM_toH1CLM,
    inner_covariantDerivH1_eq_neg, neg_neg, h1ToL2CLM_covariantDerivH2, real_inner_self_eq_norm_sq]

/-- Co-rotation characterization: $D_t u = 0$ iff $t \mapsto R_{\Omega t} u(t)$ is constant. -/
theorem corotation_deriv_eq_zero_iff (T Ω : ℝ) [hT : Fact (0 < T)] (u : PlanarH1Per T) :
    covariantDerivH1 T Ω u = 0 ↔
      ∀ t : ℝ, planarRot (Ω * t) (evalH1 u t) = evalH1 u 0 := by
  have hfreq_iff : covariantDerivH1 T Ω u = 0 ↔
      ∀ k : Fin 1 → ℤ, ((2 * Real.pi * (k 0 : ℝ) / T + Ω : ℝ) : ℂ) *
        mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val : UnitAddTorus (Fin 1) → ℂ) k = 0 := by
    constructor
    · intro h k
      have h0 : mFourierCoeff (planarL2ToComplexL2LIE T (covariantDerivH1 T Ω u) :
          UnitAddTorus (Fin 1) → ℂ) k = 0 := by
        rw [h, map_zero, UnitAddTorus.mFourierCoeff_zero_periodic hT.out]
      rw [covariantDerivH1_def, map_add, map_smul,
        UnitAddTorus.mFourierCoeff_add_periodic hT.out,
        mFourierCoeff_real_smul_periodic hT.out, mFourierCoeff_derivH1,
        mFourierCoeff_planarJL2, planarL2ToComplexL2LIE_h1ToL2CLM,
        UnitAddTorus.TorusSobolev.toL2_apply] at h0
      have hfac : (2 * Real.pi * Complex.I * (k 0 : ℂ) / (T : ℂ) + (Ω : ℂ) * Complex.I) =
          Complex.I * ((2 * Real.pi * (k 0 : ℝ) / T + Ω : ℝ) : ℂ) := by push_cast; ring
      have h0' : (2 * Real.pi * Complex.I * (k 0 : ℂ) / (T : ℂ) + (Ω : ℂ) * Complex.I) *
          mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val : UnitAddTorus (Fin 1) → ℂ) k = 0 := by
        linear_combination h0
      rw [hfac, mul_assoc] at h0'
      exact mul_eq_zero.mp h0' |>.resolve_left Complex.I_ne_zero
    · intro hk
      apply (planarL2ToComplexL2LIE T).injective
      refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
      rw [covariantDerivH1_def, map_add, map_smul, map_zero,
        UnitAddTorus.mFourierCoeff_add_periodic hT.out,
        mFourierCoeff_real_smul_periodic hT.out,
        mFourierCoeff_derivH1, mFourierCoeff_planarJL2, planarL2ToComplexL2LIE_h1ToL2CLM,
        UnitAddTorus.TorusSobolev.toL2_apply, UnitAddTorus.mFourierCoeff_zero_periodic hT.out]
      have hfac : 2 * Real.pi * Complex.I * (k 0 : ℂ) / (T : ℂ) + (Ω : ℂ) * Complex.I =
          Complex.I * ((2 * Real.pi * (k 0 : ℝ) / T + Ω : ℝ) : ℂ) := by push_cast; ring
      have hsum : 2 * Real.pi * Complex.I * (k 0 : ℂ) / (T : ℂ) *
            mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val : UnitAddTorus (Fin 1) → ℂ) k +
          (Ω : ℂ) * (Complex.I * mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val :
            UnitAddTorus (Fin 1) → ℂ) k) =
          Complex.I * (((2 * Real.pi * (k 0 : ℝ) / T + Ω : ℝ) : ℂ) *
            mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val :
              UnitAddTorus (Fin 1) → ℂ) k) := by linear_combination hfac * mFourierCoeff _ k
      rw [hsum, hk k, mul_zero]
  have hrot (t : ℝ) :
      planeComplexLIE (planarRot (Ω * t) (evalH1 u t)) =
        ∑' k : Fin 1 → ℤ,
          mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val : UnitAddTorus (Fin 1) → ℂ) k *
            Complex.exp (((2 * Real.pi * (k 0 : ℝ) / T + Ω) * t : ℝ) * Complex.I) := by
    rw [planeComplexLIE_planarRot, evalH1_def, h1ToContCLM_apply_planeComplexLIE, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hm : mFourier k (fun _ : Fin 1 ↦ ((t / T : ℝ) : UnitAddCircle)) =
        Complex.exp ((2 * Real.pi * (k 0 : ℝ) / T * t : ℝ) * Complex.I) := by
      rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one]; congr 1; push_cast; ring
    rw [hm, mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 3; push_cast; ring
  rw [hfreq_iff]; constructor
  · intro hk t; apply planeComplexLIE.injective; rw [hrot t]
    have h0' : planeComplexLIE (evalH1 u 0) = planeComplexLIE (planarRot (Ω * 0) (evalH1 u 0)) :=
      by simp
    rw [h0', hrot 0]; refine tsum_congr fun k ↦ ?_
    by_cases h0 : 2 * Real.pi * (k 0 : ℝ) / T + Ω = 0
    · simp [h0]
    · simp [(mul_eq_zero.mp (hk k)).resolve_left (Complex.ofReal_ne_zero.mpr h0)]
  · intro hconst k; by_cases h0 : 2 * Real.pi * (k 0 : ℝ) / T + Ω = 0
    · simp [h0]
    · set c : ℂ := mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val :
          UnitAddTorus (Fin 1) → ℂ) k
      have hphase : ∀ t : ℝ,
          Complex.exp (((2 * Real.pi * (k 0 : ℝ) / T + Ω) * t : ℝ) * Complex.I) * c = c := by
        intro t
        have hae : (h1ToContCLM T u : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume]
            h1ToL2CLM T u :=
          (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
            (coeFn_h1ToL2CLM_ae_eq_h1ToContCLM T u).symm
        have hae_C : (fun x : UnitAddTorus (Fin 1) ↦ planeComplexLIE (h1ToContCLM T u x)) =ᵐ[volume]
            ((planarSobolevToTorusLIE T 1 u).val : UnitAddTorus (Fin 1) → ℂ) := by
          have hL2 := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
            (coeFn_planarL2ToComplexL2LIE T (h1ToL2CLM T u))
          filter_upwards [hae, hL2] with x hx1 hx2
          rw [hx1, ← hx2, planarL2ToComplexL2LIE_h1ToL2CLM, UnitAddTorus.TorusSobolev.toL2_apply]
        have hrot_torus (x : UnitAddTorus (Fin 1)) :
            Complex.exp ((Ω * t : ℝ) * Complex.I) *
                planeComplexLIE (h1ToContCLM T u (x + torusTimePoint T t)) =
              planeComplexLIE (h1ToContCLM T u x) := by
          obtain ⟨s, rfl⟩ := torusTimePoint_surjective hT.out.ne' x; rw [← torusTimePoint_add]
          change Complex.exp ((Ω * t : ℝ) * Complex.I) * planeComplexLIE (evalH1 u (s + t)) =
            planeComplexLIE (evalH1 u s)
          have hst := (congrArg planeComplexLIE (hconst (s + t))).trans
            (congrArg planeComplexLIE (hconst s)).symm
          rw [planeComplexLIE_planarRot, planeComplexLIE_planarRot, show Ω * (s + t) =
            Ω * s + Ω * t by ring, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc] at hst
          exact mul_left_cancel₀ (Complex.exp_ne_zero _) hst
        have hm_left : mFourierCoeff (fun x : UnitAddTorus (Fin 1) ↦
              Complex.exp ((Ω * t : ℝ) * Complex.I) *
                planeComplexLIE (h1ToContCLM T u (x + torusTimePoint T t))) k =
            Complex.exp (((2 * Real.pi * (k 0 : ℝ) / T + Ω) * t : ℝ) * Complex.I) * c := by
          change mFourierCoeff (Complex.exp ((Ω * t : ℝ) * Complex.I) •
              fun x ↦ planeComplexLIE (h1ToContCLM T u (x + torusTimePoint T t))) k = _
          rw [UnitAddTorus.mFourierCoeff_smul, smul_eq_mul, UnitAddTorus.mFourierCoeff_comp_add
            (fun x : UnitAddTorus (Fin 1) ↦ planeComplexLIE (h1ToContCLM T u x))
            (torusTimePoint T t) k, smul_eq_mul, UnitAddTorus.mFourierCoeff_congr_ae hae_C k]
          have hm : mFourier k (torusTimePoint T t) =
              Complex.exp ((2 * Real.pi * (k 0 : ℝ) / T * t : ℝ) * Complex.I) := by
            change mFourier k (fun i : Fin 1 ↦ (((fun _ ↦ t / T) i : ℝ) : UnitAddCircle)) = _
            rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one]; congr 1; push_cast; ring
          rw [hm, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have heq_m := congrArg (fun f ↦ mFourierCoeff f k) (funext hrot_torus)
        rw [hm_left, UnitAddTorus.mFourierCoeff_congr_ae hae_C k] at heq_m
        exact heq_m
      set t₀ : ℝ := Real.pi / (2 * Real.pi * (k 0 : ℝ) / T + Ω)
      have ht0 : Complex.exp (((2 * Real.pi * (k 0 : ℝ) / T + Ω) * t₀ : ℝ) * Complex.I) = -1 := by
        rw [show (2 * Real.pi * (k 0 : ℝ) / T + Ω) * t₀ = Real.pi by dsimp [t₀]; field_simp [h0],
          Complex.exp_pi_mul_I]
      have hneg : -c = c := by have hp := hphase t₀; rwa [ht0, neg_one_mul] at hp
      have hc0 : c = 0 := (mul_eq_zero.mp (show (2 : ℂ) * c = 0 by
        calc (2 : ℂ) * c = c + c := by ring
          _ = -c + c := by rw [hneg]
          _ = 0 := neg_add_cancel c)).resolve_left two_ne_zero
      simp [c, hc0]

end Papers.arxiv_2511_14170
