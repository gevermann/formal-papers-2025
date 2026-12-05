module

/- Source paper attribution (adapted work):
   Adapted from Hailong Guo, Haibo Li (https://arxiv.org/abs/2504.01289v1); copyright (c) 2025 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2504_01289/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hailong Guo and Haibo Li,
"Derivative estimation by RKHS regularization for learning dynamics from time-series data",
arXiv:2504.01289 (v1), https://arxiv.org/abs/2504.01289v1. Original paper copyright (c) 2025
Hailong Guo and Haibo Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2504_01289/README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Analysis.SpecialFunctions.MaternKernel
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Separable Vector-Valued RKHSs, Integrated Gram Matrices, and Gaussian / Matérn Kernels

Formalization of Section 4.1 (Choice of kernels) of Hailong Guo and Haibo Li,
*Derivative estimation by RKHS regularization for learning dynamics from time-series data*
(`arXiv:2504.01289v1`, lines 359–532).

## Main declarations

* `RKHS.ScalarDirectSum`, `RKHS.instRKHSScalarDirectSum`, `RKHS.inner_scalarDirectSum`,
  `RKHS.isScalarIdKernel_scalarDirectSum`, `RKHS.scalarDirectSumEquiv`,
  `RKHS.exists_linearIsometryEquiv_scalarDirectSum`,
  `RKHS.exists_scalarDirectSum_rbfGaussianKernel1D`,
  `RKHS.exists_scalarDirectSum_maternScalarKernel1D`:
  `d`-fold `ℓ²` direct sum of a scalar RKHS and Moore–Aronszajn identification.
* `RKHS.scalarIntegralGram`, `RKHS.scalarRealIntegralGram`,
  `RKHS.scalarIntegralGram_eq_scalarRealIntegralGram`, `RKHS.isSymm_kronecker_one_iff`,
  `RKHS.posSemidef_kronecker_one_iff`, `RKHS.posDef_kronecker_one_iff`:
  integrated scalar Gram matrices on `[0, T]` and `ℝ` and Kronecker equivalences for `G₁ ⊗ₖ 1_d`.
* `RKHS.etaExp`, `RKHS.normSqEtaExp`, `RKHS.meanZeroExpKernel`,
  `RKHS.continuous_meanZeroExpKernel`, `RKHS.isStrictlyPosDef_meanZeroExpKernel`,
  `RKHS.scalarIntegralGram_meanZeroExpKernel_eq_zero`, `RKHS.not_posDef_meanZeroExpKernel_gram`,
  `RKHS.posDef_scalarIntegralGram_iff_linearIndependent`,
  `RKHS.posDef_scalarIntegralGram_kronecker_one_iff`,
  `RKHS.posDef_scalarRealIntegralGram_of_fourierAtom_open_pos`,
  `RKHS.posDef_scalarRealIntegralGram_kronecker_one_of_fourierAtom_open_pos`:
  Theorem 4.2 counterexample and sharp repaired criteria.
* `RKHS.rbfGaussianKernel`, `RKHS.rbfGaussianKernel1D`, `RKHS.isStrictlyPosDef_rbfGaussianKernel`,
  `RKHS.isStrictlyPosDef_rbfGaussianKernel1D`,
  `RKHS.posDef_scalarRealIntegralGram_rbfGaussianKernel1D`,
  `RKHS.intervalIntegral_rbfGaussianKernel1D`, `RKHS.erfAntideriv`,
  `RKHS.hasDerivAt_erfAntideriv`, `RKHS.erfAntideriv_neg`,
  `RKHS.doubleIntervalIntegral_rbfGaussianKernel1D`:
  Gaussian RBF kernel, integrated Gram positivity, and exact `erf` / `erfAntideriv` formulas.
* `RKHS.maternScalarKernel`, `RKHS.maternScalarKernel1D`, `RKHS.maternScalarKernel1D_of_ne`,
  `RKHS.isStrictlyPosDef_maternScalarKernel`, `RKHS.isStrictlyPosDef_maternScalarKernel1D`,
  `RKHS.posDef_scalarRealIntegralGram_maternScalarKernel1D`,
  `RKHS.exists_polynomial_maternScalarKernel1D_halfInt`:
  Matérn kernel, Bessel representation, integrated Gram positivity, and half-integer polynomials.

## Source correspondence (`rkhs4dd.tex`, Sec. 4.1, lines 359–532)

* `\label{prop:sepa_kernel}`: `RKHS.ScalarDirectSum`, `RKHS.instRKHSScalarDirectSum`,
  `RKHS.isScalarIdKernel_scalarDirectSum`, `RKHS.scalarDirectSumEquiv`,
  `RKHS.exists_linearIsometryEquiv_scalarDirectSum`,
  `RKHS.exists_scalarDirectSum_rbfGaussianKernel1D`,
  `RKHS.exists_scalarDirectSum_maternScalarKernel1D`.
* `\label{mat_G1}` (Eq. 4.4): `RKHS.scalarIntegralGram`, `RKHS.scalarRealIntegralGram`,
  `RKHS.scalarIntegralGram_eq_scalarRealIntegralGram`, `RKHS.posDef_kronecker_one_iff`.
* `\label{thm:spd}`: `RKHS.meanZeroExpKernel`, `RKHS.isStrictlyPosDef_meanZeroExpKernel`,
  `RKHS.not_posDef_meanZeroExpKernel_gram`, `RKHS.posDef_scalarIntegralGram_iff_linearIndependent`,
  `RKHS.posDef_scalarRealIntegralGram_of_fourierAtom_open_pos`.
* Gaussian (lines 500–517) & Matérn (lines 519–531, Eq. 4.9): `RKHS.rbfGaussianKernel1D`,
  `RKHS.posDef_scalarRealIntegralGram_rbfGaussianKernel1D`,
  `RKHS.intervalIntegral_rbfGaussianKernel1D`, `RKHS.doubleIntervalIntegral_rbfGaussianKernel1D`,
  `RKHS.maternScalarKernel1D`, `RKHS.posDef_scalarRealIntegralGram_maternScalarKernel1D`,
  `RKHS.exists_polynomial_maternScalarKernel1D_halfInt`.

## Formalization Notes

* Theorem 4.2 in `arXiv:2504.01289v1` claims any continuous strictly
  positive-definite scalar kernel `k` on `[0, T]` gives a positive-definite `G = G₁ ⊗ I_d`; its
  proof (line 415) uses the scalar Mean Value Theorem assuming a point `ξ_j` independent of the
  second variable. `RKHS.meanZeroExpKernel` refutes this on `[0, 1]` at `t = ![1]`; repaired
  criteria are `RKHS.posDef_scalarIntegralGram_iff_linearIndependent` and
  `RKHS.posDef_scalarRealIntegralGram_of_fourierAtom_open_pos`. -/

@[expose] public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory Polynomial Set _root_.RKHS
open scoped BigOperators Kronecker _root_.Matrix MatrixOrder Polynomial RealInnerProductSpace

namespace Papers.arxiv_2504_01289

namespace RKHS

/-! ### 1. Separable Scalar-Times-Identity RKHS (`prop:sepa_kernel`) -/

section ScalarDirectSum

/-- The `d`-fold `ℓ²` direct sum of a real Hilbert space `Hk`, carrying the separable
scalar-times-identity RKHS structure on `X → EuclideanSpace ℝ (Fin d)`. -/
@[ext] structure ScalarDirectSum (d : ℕ) (Hk : Type*) where
  /-- Constructor wrapping a `PiLp 2` tuple of `d` elements of `Hk`. -/
  ofPiLp ::
  /-- Underlying `PiLp 2` tuple of coordinates in `Hk`. -/
  toPiLp : PiLp 2 (fun _ : Fin d ↦ Hk)

/-- The `r`-th coordinate projection of `g : ScalarDirectSum d Hk`. -/
def ScalarDirectSum.coord {d : ℕ} {Hk : Type*} (g : ScalarDirectSum d Hk) (r : Fin d) : Hk :=
  g.toPiLp r
theorem ScalarDirectSum.coord_def {d : ℕ} {Hk : Type*} (g : ScalarDirectSum d Hk) (r : Fin d) :
    g.coord r = g.toPiLp r := rfl
@[simp, grind =] theorem ScalarDirectSum.coord_ofPiLp {d : ℕ} {Hk : Type*}
    (x : PiLp 2 (fun _ : Fin d ↦ Hk)) (r : Fin d) :
    (ScalarDirectSum.ofPiLp x).coord r = x r := rfl
@[ext] theorem ScalarDirectSum.ext_coord {d : ℕ} {Hk : Type*} {g g' : ScalarDirectSum d Hk}
    (h : ∀ r : Fin d, g.coord r = g'.coord r) : g = g' := by ext r; exact h r

/-- Equivalence between `ScalarDirectSum d Hk` and `PiLp 2 (fun _ : Fin d ↦ Hk)`. -/
def ScalarDirectSum.toPiLpEquiv (d : ℕ) (Hk : Type*) :
    ScalarDirectSum d Hk ≃ PiLp 2 (fun _ : Fin d ↦ Hk) :=
  ⟨ScalarDirectSum.toPiLp, ScalarDirectSum.ofPiLp, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem ScalarDirectSum.toPiLpEquiv_apply {d : ℕ} {Hk : Type*} (g : ScalarDirectSum d Hk) :
    ScalarDirectSum.toPiLpEquiv d Hk g = g.toPiLp := rfl
@[simp] theorem ScalarDirectSum.toPiLpEquiv_symm_apply {d : ℕ} {Hk : Type*}
    (x : PiLp 2 (fun _ : Fin d ↦ Hk)) :
    (ScalarDirectSum.toPiLpEquiv d Hk).symm x = ScalarDirectSum.ofPiLp x := rfl
instance ScalarDirectSum.instAddCommGroup {d : ℕ} {Hk : Type*} [AddCommGroup Hk] :
    AddCommGroup (ScalarDirectSum d Hk) := (ScalarDirectSum.toPiLpEquiv d Hk).addCommGroup
instance ScalarDirectSum.instSMul {d : ℕ} {Hk : Type*} [SMul ℝ Hk] :
    SMul ℝ (ScalarDirectSum d Hk) := (ScalarDirectSum.toPiLpEquiv d Hk).smul ℝ
/-- Additive equivalence between `ScalarDirectSum d Hk` and `PiLp 2 (fun _ : Fin d ↦ Hk)`. -/
def ScalarDirectSum.toPiLpAddEquiv (d : ℕ) (Hk : Type*) [AddCommGroup Hk] :
    ScalarDirectSum d Hk ≃+ PiLp 2 (fun _ : Fin d ↦ Hk) :=
  { ScalarDirectSum.toPiLpEquiv d Hk with map_add' := fun _ _ ↦ rfl }
instance ScalarDirectSum.instModule {d : ℕ} {Hk : Type*} [AddCommGroup Hk] [Module ℝ Hk] :
    Module ℝ (ScalarDirectSum d Hk) := (ScalarDirectSum.toPiLpAddEquiv d Hk).module ℝ
instance ScalarDirectSum.instNormedAddCommGroup {d : ℕ} {Hk : Type*} [NormedAddCommGroup Hk] :
    NormedAddCommGroup (ScalarDirectSum d Hk) :=
  NormedAddCommGroup.induced (ScalarDirectSum d Hk) (PiLp 2 (fun _ : Fin d ↦ Hk))
    (ScalarDirectSum.toPiLpAddEquiv d Hk) (AddEquiv.injective _)
instance ScalarDirectSum.instCompleteSpace {d : ℕ} {Hk : Type*} [NormedAddCommGroup Hk]
    [CompleteSpace Hk] : CompleteSpace (ScalarDirectSum d Hk) :=
  completeSpace_congr ({ ScalarDirectSum.toPiLpAddEquiv d Hk with
    uniformContinuous_invFun := uniformContinuous_comap' uniformContinuous_id
    uniformContinuous_toFun := uniformContinuous_iff_le_comap.mpr le_rfl } :
    ScalarDirectSum d Hk ≃ᵤ PiLp 2 (fun _ : Fin d ↦ Hk)).isUniformEmbedding |>.mpr inferInstance
instance ScalarDirectSum.instInnerProductSpace {d : ℕ} {Hk : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] : InnerProductSpace ℝ (ScalarDirectSum d Hk) where
  norm_smul_le c g := by change ‖c • g.toPiLp‖ ≤ ‖c‖ * ‖g.toPiLp‖; exact norm_smul_le c g.toPiLp
  inner g g' := ⟪g.toPiLp, g'.toPiLp⟫_ℝ
  norm_sq_eq_re_inner g := by
    change ‖g.toPiLp‖ ^ 2 = RCLike.re ⟪g.toPiLp, g.toPiLp⟫_ℝ
    exact InnerProductSpace.norm_sq_eq_re_inner g.toPiLp
  conj_inner_symm g g' := inner_conj_symm g.toPiLp g'.toPiLp
  add_left g₁ g₂ g₃ := inner_add_left g₁.toPiLp g₂.toPiLp g₃.toPiLp
  smul_left g₁ g₂ c := inner_smul_left g₁.toPiLp g₂.toPiLp c
@[simp, grind =] theorem ScalarDirectSum.coord_zero {d : ℕ} {Hk : Type*} [AddCommGroup Hk]
    (r : Fin d) : (0 : ScalarDirectSum d Hk).coord r = 0 := rfl
@[simp, grind =] theorem ScalarDirectSum.coord_add {d : ℕ} {Hk : Type*} [AddCommGroup Hk]
    (g g' : ScalarDirectSum d Hk) (r : Fin d) : (g + g').coord r = g.coord r + g'.coord r := rfl
@[simp, grind =] theorem ScalarDirectSum.coord_sub {d : ℕ} {Hk : Type*} [AddCommGroup Hk]
    (g g' : ScalarDirectSum d Hk) (r : Fin d) : (g - g').coord r = g.coord r - g'.coord r := rfl
@[simp, grind =] theorem ScalarDirectSum.coord_neg {d : ℕ} {Hk : Type*} [AddCommGroup Hk]
    (g : ScalarDirectSum d Hk) (r : Fin d) : (-g).coord r = -(g.coord r) := rfl
@[simp, grind =] theorem ScalarDirectSum.coord_smul {d : ℕ} {Hk : Type*} [AddCommGroup Hk]
    [Module ℝ Hk] (c : ℝ) (g : ScalarDirectSum d Hk) (r : Fin d) :
    (c • g).coord r = c • g.coord r := rfl
theorem inner_scalarDirectSum {d : ℕ} {Hk : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] (g g' : ScalarDirectSum d Hk) :
    ⟪g, g'⟫_ℝ = ∑ r : Fin d, ⟪g.coord r, g'.coord r⟫_ℝ := PiLp.inner_apply g.toPiLp g'.toPiLp
/-- Linear isometric equivalence between `ScalarDirectSum d Hk` and `PiLp 2 (fun _ : Fin d ↦ Hk)`.
-/
def ScalarDirectSum.toPiLpLIE (d : ℕ) (Hk : Type*) [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] : ScalarDirectSum d Hk ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin d ↦ Hk) :=
  { ScalarDirectSum.toPiLpAddEquiv d Hk with map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
@[simp] theorem ScalarDirectSum.toPiLpLIE_apply {d : ℕ} {Hk : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] (g : ScalarDirectSum d Hk) :
    ScalarDirectSum.toPiLpLIE d Hk g = g.toPiLp := rfl
@[simp] theorem ScalarDirectSum.toPiLpLIE_symm_apply {d : ℕ} {Hk : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] (x : PiLp 2 (fun _ : Fin d ↦ Hk)) :
    (ScalarDirectSum.toPiLpLIE d Hk).symm x = ScalarDirectSum.ofPiLp x := rfl
/-- Continuous linear coordinate projection `ScalarDirectSum d Hk →L[ℝ] Hk`. -/
def ScalarDirectSum.coordCLM (d : ℕ) (Hk : Type*) [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] (r : Fin d) : ScalarDirectSum d Hk →L[ℝ] Hk :=
  (PiLp.proj 2 (fun _ : Fin d ↦ Hk) r).comp
    (ScalarDirectSum.toPiLpLIE d Hk).toContinuousLinearEquiv.toContinuousLinearMap
@[simp] theorem ScalarDirectSum.coordCLM_apply {d : ℕ} {Hk : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] (r : Fin d) (g : ScalarDirectSum d Hk) :
    ScalarDirectSum.coordCLM d Hk r g = g.coord r := rfl
/-- Reproducing kernel Hilbert space structure on `ScalarDirectSum d Hk` over
`X → EuclideanSpace ℝ (Fin d)`. -/
instance instRKHSScalarDirectSum {d : ℕ} {X Hk : Type*}
    [NormedAddCommGroup Hk] [InnerProductSpace ℝ Hk] [RKHS ℝ Hk X ℝ] :
    RKHS ℝ (ScalarDirectSum d Hk) X (EuclideanSpace ℝ (Fin d)) where
  coeCLM := ContinuousLinearMap.pi fun x ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun r : Fin d ↦ (eval Hk x).comp (ScalarDirectSum.coordCLM d Hk r))
  coeCLM_injective := (injective_iff_map_eq_zero _).mpr fun g hg ↦ ScalarDirectSum.ext_coord
    fun r ↦ RKHS.ext fun x ↦ by
      simpa using congrArg (fun f : X → EuclideanSpace ℝ (Fin d) ↦ f x r) hg
@[simp, grind =] theorem scalarDirectSum_apply {d : ℕ} {X Hk : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] [RKHS ℝ Hk X ℝ] (g : ScalarDirectSum d Hk) (x : X) (r : Fin d) :
    g x r = g.coord r x := by change eval Hk x (g.coord r) = g.coord r x; simp
@[simp] theorem kerFun_scalarDirectSum {d : ℕ} {X Hk : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] [CompleteSpace Hk] [RKHS ℝ Hk X ℝ]
    (t : X) (v : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (kerFun (ScalarDirectSum d Hk) t v).coord r = v r • kerFun Hk t 1 := by
  have hw : kerFun (ScalarDirectSum d Hk) t v =
      ScalarDirectSum.ofPiLp (WithLp.toLp 2 fun j : Fin d ↦ v j • kerFun Hk t 1) := by
    refine ext_inner_right ℝ fun g ↦ ?_; rw [kerFun_inner, inner_scalarDirectSum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ScalarDirectSum.coord_ofPiLp, PiLp.toLp_apply, real_inner_smul_left, kerFun_inner,
      RCLike.inner_apply, RCLike.inner_apply]; simp [mul_comm]
  rw [hw]; rfl
theorem kernel_scalarDirectSum {d : ℕ} {X Hk : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] [CompleteSpace Hk] [RKHS ℝ Hk X ℝ] (t t' : X) :
    kernel (ScalarDirectSum d Hk) t t' =
      kernel Hk t t' 1 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext v r; rw [← kerFun_apply, scalarDirectSum_apply, kerFun_scalarDirectSum]
  simp only [coe_smul, Pi.smul_apply, kerFun_apply, smul_eq_mul, smul_apply, id_apply]
  exact mul_comm _ _
theorem isScalarIdKernel_scalarDirectSum {d : ℕ} {X Hk : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℝ Hk] [CompleteSpace Hk] [RKHS ℝ Hk X ℝ] :
    IsScalarIdKernel (ScalarDirectSum d Hk) (fun t t' ↦ kernel Hk t t' 1) :=
  (isScalarIdKernel_iff _ _).mpr kernel_scalarDirectSum
/-- Moore–Aronszajn identification of any complete `EuclideanSpace ℝ (Fin d)`-valued RKHS `H` with
separable kernel `k` matching `Hk` as `H ≃ₗᵢ[ℝ] ScalarDirectSum d Hk`. -/
def scalarDirectSumEquiv {d : ℕ} {X H Hk : Type*}
    [NormedAddCommGroup Hk] [InnerProductSpace ℝ Hk] [CompleteSpace Hk] [RKHS ℝ Hk X ℝ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]
    {k : X → X → ℝ} (hH : IsScalarIdKernel H k) (hHk : ∀ t t' : X, kernel Hk t t' 1 = k t t') :
    H ≃ₗᵢ[ℝ] ScalarDirectSum d Hk :=
  equiv (by ext t t'; rw [(isScalarIdKernel_iff H k).mp hH t t', kernel_scalarDirectSum, hHk t t'])
@[simp] theorem scalarDirectSumEquiv_apply_apply {d : ℕ} {X H Hk : Type*}
    [NormedAddCommGroup Hk] [InnerProductSpace ℝ Hk] [CompleteSpace Hk] [RKHS ℝ Hk X ℝ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]
    {k : X → X → ℝ} (hH : IsScalarIdKernel H k) (hHk : ∀ t t' : X, kernel Hk t t' 1 = k t t')
    (f : H) (x : X) : scalarDirectSumEquiv hH hHk f x = f x := congrFun (coe_equiv _ f) x
/-- Existence of a function-preserving linear isometry equivalence
`H ≃ₗᵢ[ℝ] ScalarDirectSum d Hk` for any complete separable `EuclideanSpace ℝ (Fin d)` RKHS `H`. -/
theorem exists_linearIsometryEquiv_scalarDirectSum {d : ℕ} {X H Hk : Type*}
    [NormedAddCommGroup Hk] [InnerProductSpace ℝ Hk] [CompleteSpace Hk] [RKHS ℝ Hk X ℝ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]
    {k : X → X → ℝ} (hH : IsScalarIdKernel H k) (hHk : ∀ t t' : X, kernel Hk t t' 1 = k t t') :
    ∃ U : H ≃ₗᵢ[ℝ] ScalarDirectSum d Hk, ∀ (f : H) (x : X), U f x = f x :=
  ⟨scalarDirectSumEquiv hH hHk, scalarDirectSumEquiv_apply_apply hH hHk⟩
end ScalarDirectSum

/-! ### 2. Integrated Scalar Gram Matrices and Kronecker Equivalence (`mat_G1`) -/

section IntegratedGram

/-- The scalar integrated Gram matrix `(G₁)_{i,j} = ∫₀^{t_i} ∫₀^{t_j} k(s, u) du ds` on `[0, T]`,
using `Set.projIcc 0 T hT` to keep arguments inside `[0, T]`. -/
def scalarIntegralGram {T : ℝ} (k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ) (hT : 0 ≤ T)
    {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..(t i : ℝ), ∫ u in (0 : ℝ)..(t j : ℝ),
    k (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT u)
theorem scalarIntegralGram_def {T : ℝ} (k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ)
    (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) :
    scalarIntegralGram k hT t = Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..(t i : ℝ),
      ∫ u in (0 : ℝ)..(t j : ℝ), k (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT u) := rfl
@[simp, grind =] theorem scalarIntegralGram_apply {T : ℝ}
    (k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ) (hT : 0 ≤ T) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (i j : Fin n) :
    scalarIntegralGram k hT t i j = ∫ s in (0 : ℝ)..(t i : ℝ), ∫ u in (0 : ℝ)..(t j : ℝ),
      k (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT u) := rfl
/-- The scalar integrated Gram matrix `(G₁)_{i,j} = ∫₀^{t_i} ∫₀^{t_j} k(s, u) du ds` on `ℝ`. -/
def scalarRealIntegralGram (k : ℝ → ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t i, ∫ u in (0 : ℝ)..t j, k s u
theorem scalarRealIntegralGram_def (k : ℝ → ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ) :
    scalarRealIntegralGram k t =
      Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t i, ∫ u in (0 : ℝ)..t j, k s u := rfl
@[simp, grind =] theorem scalarRealIntegralGram_apply (k : ℝ → ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ)
    (i j : Fin n) :
    scalarRealIntegralGram k t i j = ∫ s in (0 : ℝ)..t i, ∫ u in (0 : ℝ)..t j, k s u := rfl
/-- Restriction compatibility between `scalarIntegralGram` and `scalarRealIntegralGram`. -/
theorem scalarIntegralGram_eq_scalarRealIntegralGram {T : ℝ}
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} {kR : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hk : ∀ x y : Set.Icc (0 : ℝ) T, k x y = kR x y) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) :
    scalarIntegralGram k hT t = scalarRealIntegralGram kR (fun i ↦ (t i : ℝ)) := by
  ext i j; simp only [scalarIntegralGram_apply, scalarRealIntegralGram_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le (t i).2.1] at hs; rw [Set.uIcc_of_le (t j).2.1] at hu
  rw [hk, Set.projIcc_of_mem hT ⟨hs.1, hs.2.trans (t i).2.2⟩,
    Set.projIcc_of_mem hT ⟨hu.1, hu.2.trans (t j).2.2⟩]
private lemma isFiniteMeasure_restrict_uIoc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
private lemma isHermitian_scalarRealIntegralGram {k : ℝ → ℝ → ℝ}
    (hk_cont : Continuous (fun p : ℝ × ℝ ↦ k p.1 p.2)) (hk_symm : ∀ s u, k s u = k u s)
    {n : ℕ} (t : Fin n → ℝ) : (scalarRealIntegralGram k t).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, scalarRealIntegralGram_apply]
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((hk_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))]
  exact intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun u _ ↦
    hk_symm u s
private lemma integral_finset_sum_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {f : ι → ι → ℝ → E} (hf : ∀ i j, Integrable (f i j) μ) :
    (∑ i : ι, ∑ j : ι, ∫ a : ℝ, f i j a ∂μ) = ∫ a : ℝ, ∑ i : ι, ∑ j : ι, f i j a ∂μ := by
  have hinner (i : ι) : (∑ j : ι, ∫ a : ℝ, f i j a ∂μ) = ∫ a : ℝ, ∑ j : ι, f i j a ∂μ :=
    (integral_finsetSum Finset.univ fun j _ ↦ hf i j).symm
  simp_rw [hinner, ← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hf i j]
private lemma star_dotProduct_kronecker_one_mulVec {d n : ℕ} (G₁ : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n × Fin d → ℝ) :
    star x ⬝ᵥ ((G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) =
      ∑ r : Fin d, star (fun i ↦ x (i, r)) ⬝ᵥ (G₁ *ᵥ fun i ↦ x (i, r)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [hr'.symm]) (by simp)]; simp
private lemma kronecker_one_submatrix_zero {d n : ℕ} (hd : 0 < d) (G₁ : Matrix (Fin n) (Fin n) ℝ) :
    (G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).submatrix (fun i : Fin n ↦ (i, (⟨0, hd⟩ : Fin d)))
      (fun i : Fin n ↦ (i, (⟨0, hd⟩ : Fin d))) = G₁ := by ext i j; simp
private lemma isHermitian_kronecker_one {d n : ℕ} {G₁ : Matrix (Fin n) (Fin n) ℝ}
    (h : G₁.IsHermitian) : (G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (h.isSymm.kronecker Matrix.isSymm_one).eq
/-- For `0 < d`, `G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)` is symmetric iff `G₁` is symmetric. -/
theorem isSymm_kronecker_one_iff {d n : ℕ} (hd : 0 < d) {G₁ : Matrix (Fin n) (Fin n) ℝ} :
    (G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm ↔ G₁.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.kronecker Matrix.isSymm_one⟩; ext i j
  simpa [Matrix.kroneckerMap_apply] using congrArg
    (fun M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ ↦ M (i, ⟨0, hd⟩) (j, ⟨0, hd⟩)) h.eq
/-- For `0 < d`, `G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)` is PSD iff `G₁` is PSD. -/
theorem posSemidef_kronecker_one_iff {d n : ℕ} (hd : 0 < d) {G₁ : Matrix (Fin n) (Fin n) ℝ} :
    (G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ↔ G₁.PosSemidef :=
  ⟨fun h ↦ kronecker_one_submatrix_zero hd G₁ ▸ h.submatrix _,
   fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_kronecker_one h.isHermitian)
    fun x ↦ by rw [star_dotProduct_kronecker_one_mulVec]; exact Finset.sum_nonneg fun r _ ↦
      h.dotProduct_mulVec_nonneg (fun i ↦ x (i, r))⟩
/-- For `0 < d`, `G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)` is PD iff `G₁` is PD. -/
theorem posDef_kronecker_one_iff {d n : ℕ} (hd : 0 < d) {G₁ : Matrix (Fin n) (Fin n) ℝ} :
    (G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ↔ G₁.PosDef := by
  refine ⟨fun h ↦ kronecker_one_submatrix_zero hd G₁ ▸
      h.submatrix (fun i j hij ↦ (Prod.ext_iff.mp hij).1), fun h ↦ ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_kronecker_one h.isHermitian)
    fun x hx ↦ ?_
  rw [star_dotProduct_kronecker_one_mulVec]
  obtain ⟨⟨i₀, r₀⟩, hir⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun r _ ↦ h.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (i, r)))
    ⟨r₀, Finset.mem_univ r₀, h.dotProduct_mulVec_pos fun h0 ↦ hir (congrFun h0 i₀)⟩
end IntegratedGram

/-! ### 3. Counterexample and Sharp Repaired Criteria for Integrated Gram Positivity (`thm:spd`) -/

section MeanZeroExpCounterexample

/-- Auxiliary exponential integral `etaExp t = ∫ s in (0 : ℝ)..1, exp (s * t)`. -/
def etaExp (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.exp (s * t)
theorem etaExp_def (t : ℝ) : etaExp t = ∫ s in (0 : ℝ)..1, Real.exp (s * t) := rfl
@[fun_prop] theorem continuous_etaExp : Continuous etaExp :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s : ℝ ↦ Real.exp (s * t)) (by fun_prop) 0 1
/-- Normalization constant `normSqEtaExp = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, exp (s * t)`. -/
def normSqEtaExp : ℝ := ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.exp (s * t)
theorem normSqEtaExp_def :
    normSqEtaExp = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.exp (s * t) := rfl
theorem normSqEtaExp_pos : 0 < normSqEtaExp :=
  intervalIntegral.intervalIntegral_pos_of_pos (continuous_etaExp.intervalIntegrable 0 1)
    (fun t ↦ intervalIntegral.intervalIntegral_pos_of_pos
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s * t)).intervalIntegrable 0 1)
      (fun s ↦ Real.exp_pos _) zero_lt_one) zero_lt_one
/-- Mean-zero projected exponential kernel on `[0, 1]`. -/
def meanZeroExpKernel (s t : Set.Icc (0 : ℝ) 1) : ℝ :=
  Real.exp ((s : ℝ) * (t : ℝ)) - etaExp (s : ℝ) * etaExp (t : ℝ) / normSqEtaExp
theorem meanZeroExpKernel_def (s t : Set.Icc (0 : ℝ) 1) :
    meanZeroExpKernel s t =
      Real.exp ((s : ℝ) * (t : ℝ)) - etaExp (s : ℝ) * etaExp (t : ℝ) / normSqEtaExp := rfl
@[simp, grind =] theorem meanZeroExpKernel_apply (s t : Set.Icc (0 : ℝ) 1) :
    meanZeroExpKernel s t =
      Real.exp ((s : ℝ) * (t : ℝ)) - etaExp (s : ℝ) * etaExp (t : ℝ) / normSqEtaExp := rfl
theorem continuous_meanZeroExpKernel :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ meanZeroExpKernel p.1 p.2) := by
  simp only [meanZeroExpKernel_def]; fun_prop
private def expFeatureSeq (x : ℝ) (m : ℕ) : ℝ := x ^ m / Real.sqrt (m.factorial : ℝ)
private lemma memℓp_expFeatureSeq (x : ℝ) : Memℓp (expFeatureSeq x) 2 := by
  refine memℓp_gen ?_
  rw [show (fun m : ℕ ↦ ‖expFeatureSeq x m‖ ^ ENNReal.toReal 2) =
      fun m : ℕ ↦ (x ^ 2) ^ m / (m.factorial : ℝ) from funext fun m ↦ by
    simp only [expFeatureSeq, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs,
      div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm m 2]]
  exact Real.summable_pow_div_factorial (x ^ 2)
private def expFeature (x : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨expFeatureSeq x, memℓp_expFeatureSeq x⟩
private def etaSeq (m : ℕ) : ℝ := 1 / (((m : ℝ) + 1) * Real.sqrt (m.factorial : ℝ))
private lemma memℓp_etaSeq : Memℓp etaSeq 2 := by
  refine memℓp_gen ?_
  rw [show (fun m : ℕ ↦ ‖etaSeq m‖ ^ ENNReal.toReal 2) =
      fun m : ℕ ↦ 1 / (((m : ℝ) + 1) ^ 2 * (m.factorial : ℝ)) from funext fun m ↦ by
    simp only [etaSeq, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs, div_pow,
      one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]
  refine (Real.summable_pow_div_factorial 1).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  rw [one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
private def etaVec : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨etaSeq, memℓp_etaSeq⟩
private lemma inner_expFeature (s t : ℝ) : ⟪expFeature s, expFeature t⟫_ℝ = Real.exp (s * t) := by
  rw [lp.inner_eq_tsum, show (fun m : ℕ ↦ ⟪expFeature s m, expFeature t m⟫_ℝ) =
      fun m : ℕ ↦ (s * t) ^ m / (m.factorial : ℝ) from funext fun m ↦ by
    simp only [expFeature, expFeatureSeq, RCLike.inner_apply, conj_trivial]
    have hsqrt : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne'
    field_simp [hsqrt]; rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow]; ring, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (s * t)).tsum_eq
private lemma inner_expFeature_etaVec_term (t : ℝ) (m : ℕ) :
    ⟪expFeature t m, etaVec m⟫_ℝ = t ^ m / (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
  simp only [expFeature, expFeatureSeq, etaVec, etaSeq, RCLike.inner_apply, conj_trivial]
  have hsqrt : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne'
  field_simp [hsqrt, (by positivity : (m : ℝ) + 1 ≠ 0)]; rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
private lemma intervalIntegral_const_mul_pow_zero_one (a : ℝ) (m : ℕ) :
    ∫ s in (0 : ℝ)..1, a * s ^ m = a / ((m : ℝ) + 1) := by
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m),
    sub_zero]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]

private lemma inner_expFeature_etaVec (t : ℝ) : ⟪expFeature t, etaVec⟫_ℝ = etaExp t := by
  rw [lp.inner_eq_tsum, show (fun m : ℕ ↦ ⟪expFeature t m, etaVec m⟫_ℝ) =
      fun m : ℕ ↦ t ^ m / (((m : ℝ) + 1) * (m.factorial : ℝ)) from
    funext (inner_expFeature_etaVec_term t), etaExp_def]
  have hsum : HasSum (fun m : ℕ ↦ ∫ s in (0 : ℝ)..1, (s * t) ^ m / (m.factorial : ℝ))
      (∫ s in (0 : ℝ)..1, Real.exp (s * t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ |t| ^ m / (m.factorial : ℝ))
      (fun _ ↦ (by fun_prop : Continuous fun s : ℝ ↦ (s * t) ^ _ / _).aestronglyMeasurable)
      (fun m ↦ ae_of_all _ fun s hs ↦ ?_)
      (ae_of_all _ fun _ _ ↦ Real.summable_pow_div_factorial |t|) intervalIntegrable_const
      (ae_of_all _ fun s _ ↦ by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (s * t))
    have hfac : |(m.factorial : ℝ)| = m.factorial := abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_div, hfac, abs_pow, abs_mul,
      Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at *
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (abs_nonneg s) (abs_nonneg t))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)) m)
      (Nat.cast_nonneg _)
  have hint (m : ℕ) : ∫ s in (0 : ℝ)..1, (s * t) ^ m / (m.factorial : ℝ) =
      t ^ m / (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
    rw [show (fun s : ℝ ↦ (s * t) ^ m / (m.factorial : ℝ)) =
        fun s : ℝ ↦ (t ^ m / (m.factorial : ℝ)) * s ^ m from by ext s; rw [mul_pow]; ring,
      intervalIntegral_const_mul_pow_zero_one]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), (by positivity : (m : ℝ) + 1 ≠ 0)]
  simp_rw [hint] at hsum; exact hsum.tsum_eq

private lemma norm_sq_etaVec : ‖etaVec‖ ^ 2 = normSqEtaExp := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, show (fun m : ℕ ↦ ⟪etaVec m, etaVec m⟫_ℝ) =
      fun m : ℕ ↦ 1 / (((m : ℝ) + 1) ^ 2 * (m.factorial : ℝ)) from funext fun m ↦ by
    simp only [etaVec, etaSeq, RCLike.inner_apply, conj_trivial]
    have hsqrt : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne'
    field_simp [hsqrt, (by positivity : (m : ℝ) + 1 ≠ 0)]; rw [Real.sq_sqrt (Nat.cast_nonneg _)],
    normSqEtaExp_def]
  have hsum : HasSum (fun m : ℕ ↦ ∫ t in (0 : ℝ)..1, t ^ m / (((m : ℝ) + 1) * (m.factorial : ℝ)))
      (∫ t in (0 : ℝ)..1, etaExp t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ (1 : ℝ) / (m.factorial : ℝ))
      (fun _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ t ^ _ / _).aestronglyMeasurable)
      (fun m ↦ ae_of_all _ fun t ht ↦ ?_)
      (ae_of_all _ fun _ _ ↦ by simpa using Real.summable_pow_div_factorial 1)
      intervalIntegrable_const (ae_of_all _ fun t _ ↦ ?_)
    · have hden : |((m : ℝ) + 1) * (m.factorial : ℝ)| = ((m : ℝ) + 1) * (m.factorial : ℝ) :=
        abs_of_nonneg (by positivity)
      rw [Real.norm_eq_abs, abs_div, abs_pow, hden, Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at *
      exact div_le_div₀ zero_le_one
        (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
        (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    · have hinner := inner_expFeature_etaVec t; rw [lp.inner_eq_tsum] at hinner
      rw [← show (fun m : ℕ ↦ ⟪expFeature t m, etaVec m⟫_ℝ) =
          fun m : ℕ ↦ t ^ m / (((m : ℝ) + 1) * (m.factorial : ℝ)) from
        funext (inner_expFeature_etaVec_term t), ← hinner]
      exact (lp.summable_inner (expFeature t) etaVec).hasSum
  have hint (m : ℕ) : ∫ t in (0 : ℝ)..1, t ^ m / (((m : ℝ) + 1) * (m.factorial : ℝ)) =
      1 / (((m : ℝ) + 1) ^ 2 * (m.factorial : ℝ)) := by
    rw [show (fun t : ℝ ↦ t ^ m / (((m : ℝ) + 1) * (m.factorial : ℝ))) =
        fun t : ℝ ↦ (1 / (((m : ℝ) + 1) * (m.factorial : ℝ))) * t ^ m from by ext t; ring,
      intervalIntegral_const_mul_pow_zero_one]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), (by positivity : (m : ℝ) + 1 ≠ 0)]
  simp_rw [hint] at hsum; exact hsum.tsum_eq

private def projExpFeature (s : Set.Icc (0 : ℝ) 1) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  expFeature (s : ℝ) - (⟪expFeature (s : ℝ), etaVec⟫_ℝ / ‖etaVec‖ ^ 2) • etaVec

private lemma inner_projExpFeature (s t : Set.Icc (0 : ℝ) 1) :
    ⟪projExpFeature s, projExpFeature t⟫_ℝ = meanZeroExpKernel s t := by
  have hcomm : ⟪etaVec, expFeature (t : ℝ)⟫_ℝ = etaExp (t : ℝ) := by
    rw [real_inner_comm, inner_expFeature_etaVec]
  simp only [projExpFeature, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, inner_expFeature, inner_expFeature_etaVec,
    hcomm, norm_sq_etaVec, meanZeroExpKernel_def]
  field_simp [normSqEtaExp_pos.ne']; ring

/-- `RKHS.meanZeroExpKernel` is strictly positive definite on `[0, 1]`. -/
theorem isStrictlyPosDef_meanZeroExpKernel : Matrix.IsStrictlyPosDef meanZeroExpKernel := by
  refine Matrix.isStrictlyPosDef_iff_sum_pos.mpr ⟨fun s t ↦ by simp [mul_comm],
    fun n ξ hξ α hα ↦ ?_⟩
  have hquad : ∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℝ) (α i) *
      meanZeroExpKernel (ξ i) (ξ j) * α j = ‖∑ i : Fin n, α i • projExpFeature (ξ i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_projExpFeature,
      conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; refine sq_pos_of_ne_zero fun hzero ↦ hα (funext ?_)
  let c : ℝ := ∑ i : Fin n, α i * (⟪expFeature (ξ i : ℝ), etaVec⟫_ℝ / ‖etaVec‖ ^ 2)
  have hexp : ∑ i : Fin n, α i • expFeature (ξ i : ℝ) = c • etaVec := by
    have hsplit : ∑ i : Fin n, α i • projExpFeature (ξ i) =
        (∑ i : Fin n, α i • expFeature (ξ i : ℝ)) - c • etaVec := by
      simp only [projExpFeature, smul_sub, Finset.sum_sub_distrib, smul_smul, c, Finset.sum_smul]
    rw [norm_eq_zero] at hzero; rwa [hsplit, sub_eq_zero] at hzero
  have hmom (m : ℕ) : ∑ i : Fin n, α i * (ξ i : ℝ) ^ m = c / ((m : ℝ) + 1) := by
    have hm := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f m) hexp
    simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      expFeature, expFeatureSeq, etaVec, etaSeq] at hm
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (m.factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hmul := congrArg (· * Real.sqrt (m.factorial : ℝ)) hm
    simp only [Finset.sum_mul, mul_assoc, div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    convert hmul using 1; field_simp [hsqrt_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
  have hpoly (Q : ℝ[X]) :
      ∑ i : Fin n, α i * Q.eval (ξ i : ℝ) = c * ∫ x in (0 : ℝ)..1, Q.eval x := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, hq]
      rw [intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _)]; ring
    | monomial m a =>
      simp only [Polynomial.eval_monomial]; rw [intervalIntegral_const_mul_pow_zero_one]
      rw [show ∑ i : Fin n, α i * (a * (ξ i : ℝ) ^ m) = a * ∑ i : Fin n, α i * (ξ i : ℝ) ^ m from
        by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hmom m]; ring
  let P : ℝ[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (ξ i : ℝ))
  have hP0 : ∑ i : Fin n, α i * (P ^ 2).eval (ξ i : ℝ) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have hi : P.eval (ξ i : ℝ) = 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (ξ i : ℝ))
    rw [Polynomial.eval_pow, hi, zero_pow two_ne_zero, mul_zero]
  have hPint := hpoly (P ^ 2); rw [hP0] at hPint
  have hPne : P ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  obtain ⟨x₀, hx₀, hx₀_root⟩ := ((Set.Ioo_infinite zero_lt_one).sdiff
    (P.roots.toFinset.finite_toSet)).nonempty
  have hP_pos : 0 < ∫ x in (0 : ℝ)..1, (P ^ 2).eval x :=
    intervalIntegral.integral_pos zero_lt_one (P ^ 2).continuous.continuousOn
      (fun x _ ↦ by simp only [Polynomial.eval_pow]; exact sq_nonneg _)
      ⟨x₀, Set.Ioo_subset_Icc_self hx₀, by
        simpa only [Polynomial.eval_pow] using sq_pos_of_ne_zero fun h0 ↦
          hx₀_root (by simp [Polynomial.mem_roots hPne, h0])⟩
  have hc0 : c = 0 := (mul_eq_zero.mp hPint.symm).resolve_right hP_pos.ne'
  exact congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (Subtype.coe_injective.comp hξ)
    fun m ↦ by simpa only [Function.comp_apply] using (hmom m).trans (by rw [hc0, zero_div]))

/-- At `n = 1` and `t = ![⟨1, ...⟩]`, the integrated Gram matrix of `RKHS.meanZeroExpKernel`
vanishes identically. -/
theorem scalarIntegralGram_meanZeroExpKernel_eq_zero :
    let t : Fin 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
    scalarIntegralGram meanZeroExpKernel zero_le_one t = 0 := by
  intro t; ext i j; fin_cases i; fin_cases j
  simp only [scalarIntegralGram_apply, Matrix.zero_apply, t]
  have hinner : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∫ u in (0 : ℝ)..1,
      meanZeroExpKernel (Set.projIcc 0 1 zero_le_one s) (Set.projIcc 0 1 zero_le_one u) = 0 := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        meanZeroExpKernel (Set.projIcc 0 1 zero_le_one s) (Set.projIcc 0 1 zero_le_one u) =
          Real.exp (u * s) - (etaExp s / normSqEtaExp) * etaExp u := fun u hu ↦ by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
      rw [Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one hu,
        meanZeroExpKernel_def]; dsimp only; rw [mul_comm s u]; ring
    have hnorm_eq : (∫ u in (0 : ℝ)..1, etaExp u) = normSqEtaExp := rfl
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (u * s)).intervalIntegrable 0 1)
        ((continuous_etaExp.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, ← etaExp_def, hnorm_eq,
      div_mul_cancel₀ _ normSqEtaExp_pos.ne', sub_self]
  rw [intervalIntegral.integral_congr fun s hs ↦
      hinner s (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs), intervalIntegral.integral_zero]

/-- At `d = 1`, `n = 1`, and `t = ![⟨1, ...⟩]`, the Kronecker-integrated Gram matrix of
`RKHS.meanZeroExpKernel` fails to be positive definite. -/
theorem not_posDef_meanZeroExpKernel_gram :
    let t : Fin 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
    ¬ (scalarIntegralGram meanZeroExpKernel zero_le_one t ⊗ₖ
        (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
  intro t hpos
  have h1 : (scalarIntegralGram meanZeroExpKernel zero_le_one t).PosDef :=
    (posDef_kronecker_one_iff zero_lt_one).mp hpos
  rw [scalarIntegralGram_meanZeroExpKernel_eq_zero] at h1
  exact lt_irrefl (0 : ℝ) (h1.diag_pos (i := 0))

end MeanZeroExpCounterexample

section RepairedGramChar

/-- Sharp linear-independence characterization for integrated Gram positivity. -/
theorem posDef_scalarIntegralGram_iff_linearIndependent {T : ℝ} (hT : 0 ≤ T)
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ k p.1 p.2))
    (hK_psd : (Matrix.of k).PosSemidef) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) :
    (scalarIntegralGram k hT t).PosDef ↔
      LinearIndependent ℝ (fun i : Fin n ↦
        (fun u : Set.Icc (0 : ℝ) T ↦ ∫ s in (0 : ℝ)..(t i : ℝ), k (Set.projIcc 0 T hT s) u)) := by
  have hpsd : Matrix.PosSemidef k := hK_psd
  let : RKHS ℝ hpsd.KolmogorovSpace (Set.Icc (0 : ℝ) T) ℝ := hpsd.rkhs
  let Φ : ℝ → hpsd.KolmogorovSpace := fun s ↦ hpsd.kolmogorovFeature (Set.projIcc 0 T hT s)
  have hΦ_cont : Continuous Φ := (hpsd.continuous_kolmogorovFeature hK_cont).comp continuous_projIcc
  let ψ : Fin n → hpsd.KolmogorovSpace := fun i ↦ ∫ s in (0 : ℝ)..(t i : ℝ), Φ s
  have hψ_eval (i : Fin n) (u : Set.Icc (0 : ℝ) T) :
      (ψ i) u = ∫ s in (0 : ℝ)..(t i : ℝ), k (Set.projIcc 0 T hT s) u := by
    rw [hpsd.rkhs_apply]
    have hcomm := (innerSL ℝ (hpsd.kolmogorovFeature u)).intervalIntegral_comp_comm
      (hΦ_cont.intervalIntegrable (μ := volume) 0 (t i : ℝ))
    rw [innerSL_apply_apply] at hcomm
    rw [← hcomm]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [innerSL_apply_apply, real_inner_comm, hpsd.inner_kolmogorovFeature]
  have hgram : scalarIntegralGram k hT t = Matrix.gram ℝ ψ := by
    ext i j; rw [scalarIntegralGram_apply, Matrix.gram_apply,
      show ⟪ψ i, ψ j⟫_ℝ = ⟪ψ j, ψ i⟫_ℝ from real_inner_comm _ _]
    have hcomm_i := (innerSL ℝ (ψ j)).intervalIntegral_comp_comm
      (hΦ_cont.intervalIntegrable (μ := volume) 0 (t i : ℝ))
    rw [innerSL_apply_apply] at hcomm_i
    rw [← hcomm_i]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [innerSL_apply_apply, real_inner_comm, ← hpsd.rkhs_apply, hψ_eval j (Set.projIcc 0 T hT s)]
    exact intervalIntegral.integral_congr fun u _ ↦
      (hpsd.isHermitian.apply (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT u)).symm
  rw [hgram, Matrix.posDef_gram_iff_linearIndependent, show (fun i : Fin n ↦
      (fun u : Set.Icc (0 : ℝ) T ↦ ∫ s in (0 : ℝ)..(t i : ℝ), k (Set.projIcc 0 T hT s) u)) =
      (coeCLM ℝ (H := hpsd.KolmogorovSpace) :
        hpsd.KolmogorovSpace →ₗ[ℝ] (Set.Icc (0 : ℝ) T → ℝ)) ∘ ψ from
      funext fun i ↦ funext fun u ↦ (hψ_eval i u).symm]
  exact (LinearMap.linearIndependent_iff (coeCLM ℝ (H := hpsd.KolmogorovSpace) :
    hpsd.KolmogorovSpace →ₗ[ℝ] (Set.Icc (0 : ℝ) T → ℝ))
    (LinearMap.ker_eq_bot.mpr coeCLM_injective)).symm

theorem posDef_scalarIntegralGram_kronecker_one_iff {d : ℕ} (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T)
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ k p.1 p.2))
    (hK_psd : (Matrix.of k).PosSemidef) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) :
    (scalarIntegralGram k hT t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ↔
      LinearIndependent ℝ (fun i : Fin n ↦
        (fun u : Set.Icc (0 : ℝ) T ↦ ∫ s in (0 : ℝ)..(t i : ℝ), k (Set.projIcc 0 T hT s) u)) :=
  (posDef_kronecker_one_iff hd).trans
    (posDef_scalarIntegralGram_iff_linearIndependent hT hK_cont hK_psd t)

private lemma continuous_fourierAtom_uncurry :
    Continuous (fun p : ℝ × ℝ ↦ TauCeti.fourierAtom p.1 p.2) :=
  (TauCeti.contDiff_uncurry_fourierAtom (W := ℝ) (n := 1)).continuous
private lemma continuous_integral_fourierAtom_sub (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (fun p : ℝ × ℝ ↦ ∫ ω : ℝ, TauCeti.fourierAtom (p.1 - p.2) ω ∂μ) :=
  MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun p ↦ (TauCeti.integrable_fourierAtom μ (p.1 - p.2)).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun ω ↦ (TauCeti.norm_fourierAtom (p.1 - p.2) ω).le)
    (integrable_const 1) (ae_of_all _ fun _ ↦ continuous_fourierAtom_uncurry.comp
      ((continuous_fst.sub continuous_snd).prodMk continuous_const))
private lemma fourierAtom_sub_eq_mul_star (s u ω : ℝ) :
    TauCeti.fourierAtom (s - u) ω = TauCeti.fourierAtom s ω * star (TauCeti.fourierAtom u ω) := by
  simp only [TauCeti.fourierAtom_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
    RCLike.inner_apply, conj_trivial, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]; congr 1; push_cast; ring
private lemma intervalIntegral_fourierAtom_mul_ne_zero (t ω : ℝ) (hω : ω ≠ 0) :
    (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) *
        (∫ s in (0 : ℝ)..t, TauCeti.fourierAtom s ω) = TauCeti.fourierAtom t ω - 1 := by
  let α : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)
  have hα : α ≠ 0 := by
    simp only [α, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, false_or, Complex.I_ne_zero, or_self]; exact hω
  have hfun : (fun s : ℝ ↦ TauCeti.fourierAtom s ω) = fun s : ℝ ↦ Complex.exp (α * (s : ℂ)) := by
    ext s; simp only [TauCeti.fourierAtom_apply, RCLike.inner_apply, conj_trivial, α]
    congr 1; push_cast; ring
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (α * (x : ℂ)) / α) (TauCeti.fourierAtom s ω) s :=
    fun s _ ↦ by
      have h2 := ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul α :
        HasDerivAt (fun x : ℝ ↦ α * (x : ℂ)) α s).cexp.div_const α)
      rw [mul_div_cancel_right₀ _ hα] at h2; exact h2.congr_deriv (congrFun hfun s).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by rw [hfun]; exact
    (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (α * (s : ℂ))).intervalIntegrable 0 t),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← sub_div, mul_div_cancel₀ _ hα,
    congrFun hfun t]

/-- **Stationary Bochner open-support sufficiency**: if a finite Borel measure `μ` on `ℝ` charges
every nonempty open subset of some nonempty open set `U ⊆ ℝ`, then for any injective strictly
positive node family `t : Fin n → ℝ`, the integrated Gram matrix of
`k(s, u) = Re ∫ ω, fourierAtom (s - u) ω dμ` is positive definite. -/
theorem posDef_scalarRealIntegralGram_of_fourierAtom_open_pos
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hopen_pos : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
      ∀ W : Set ℝ, IsOpen W → W.Nonempty → W ⊆ U → μ W ≠ 0)
    {n : ℕ} {t : Fin n → ℝ} (ht_inj : Function.Injective t) (ht_pos : ∀ i, 0 < t i) :
    (scalarRealIntegralGram
      (fun s u : ℝ ↦ RCLike.re (∫ ω : ℝ, TauCeti.fourierAtom (s - u) ω ∂μ)) t).PosDef := by
  let k : ℝ → ℝ → ℝ := fun s u ↦ RCLike.re (∫ ω : ℝ, TauCeti.fourierAtom (s - u) ω ∂μ)
  have hk_symm (s u : ℝ) : k s u = k u s := by
    have hconj : (∫ ω : ℝ, TauCeti.fourierAtom (u - s) ω ∂μ) =
        starRingEnd ℂ (∫ ω : ℝ, TauCeti.fourierAtom (s - u) ω ∂μ) := by
      rw [← integral_conj]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        simp only [TauCeti.fourierAtom_apply, ← Complex.exp_conj, map_mul, map_neg, map_ofNat,
          Complex.conj_ofReal, Complex.conj_I, RCLike.inner_apply, conj_trivial]
        congr 1; push_cast; ring)
    simp only [k, hconj, RCLike.re_to_complex, Complex.conj_re]
  have hsym := isHermitian_scalarRealIntegralGram
    (RCLike.continuous_re.comp (continuous_integral_fourierAtom_sub μ)) hk_symm t
  let F : Fin n → ℝ → ℂ := fun i ω ↦ ∫ s in (0 : ℝ)..t i, TauCeti.fourierAtom s ω
  have hF_cont (i : Fin n) : Continuous (F i) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ω s ↦ TauCeti.fourierAtom s ω)
      (continuous_fourierAtom_uncurry.comp (continuous_snd.prodMk continuous_fst)) 0 (t i)
  have hF_bound (i : Fin n) (ω : ℝ) : ‖F i ω‖ ≤ t i := by
    calc ‖∫ s in (0 : ℝ)..t i, TauCeti.fourierAtom s ω‖
        ≤ ∫ s in (0 : ℝ)..t i, ‖TauCeti.fourierAtom s ω‖ :=
          intervalIntegral.norm_integral_le_integral_norm (ht_pos i).le
      _ = t i := by
          rw [show (fun s : ℝ ↦ ‖TauCeti.fourierAtom s ω‖) = fun _ ↦ (1 : ℝ) from
            funext fun s ↦ TauCeti.norm_fourierAtom s ω]; simp
  have hG_entry (i j : Fin n) :
      scalarRealIntegralGram k t i j = RCLike.re (∫ ω : ℝ, F i ω * star (F j ω) ∂μ) := by
    rw [scalarRealIntegralGram_apply]
    have hre1 (s : ℝ) : (∫ u in (0 : ℝ)..t j, k s u) =
        RCLike.re (∫ u in (0 : ℝ)..t j, ∫ ω : ℝ, TauCeti.fourierAtom (s - u) ω ∂μ) :=
      RCLike.reCLM.intervalIntegral_comp_comm (((continuous_integral_fourierAtom_sub μ).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (t j))
    have hre2 : (∫ s in (0 : ℝ)..t i,
          RCLike.re (∫ u in (0 : ℝ)..t j, ∫ ω : ℝ, TauCeti.fourierAtom (s - u) ω ∂μ)) =
        RCLike.re (∫ s in (0 : ℝ)..t i, ∫ u in (0 : ℝ)..t j,
          ∫ ω : ℝ, TauCeti.fourierAtom (s - u) ω ∂μ) :=
      RCLike.reCLM.intervalIntegral_comp_comm
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s u ↦ ∫ ω : ℝ, TauCeti.fourierAtom (s - u) ω ∂μ)
          (continuous_integral_fourierAtom_sub μ) 0 (t j)).intervalIntegrable 0 (t i))
    rw [intervalIntegral.integral_congr (fun s _ ↦ hre1 s), hre2]; congr 1
    have hfin_j := isFiniteMeasure_restrict_uIoc 0 (t j)
    have hfin_i := isFiniteMeasure_restrict_uIoc 0 (t i)
    have hswap1 (s : ℝ) : (∫ u in (0 : ℝ)..t j, ∫ ω : ℝ, TauCeti.fourierAtom (s - u) ω ∂μ) =
        ∫ ω : ℝ, TauCeti.fourierAtom s ω * star (F j ω) ∂μ := by
      have hint_prod : Integrable (Function.uncurry fun u ω : ℝ ↦ TauCeti.fourierAtom (s - u) ω)
          ((volume.restrict (Set.uIoc 0 (t j))).prod μ) :=
        (integrable_const (1 : ℝ)).mono' ((continuous_fourierAtom_uncurry.comp
            ((continuous_const.sub continuous_fst).prodMk continuous_snd)).aestronglyMeasurable)
          (ae_of_all _ fun ⟨u, ω⟩ ↦ (TauCeti.norm_fourierAtom (s - u) ω).le)
      rw [MeasureTheory.intervalIntegral_integral_swap hint_prod]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
      rw [intervalIntegral.integral_congr fun u _ ↦ fourierAtom_sub_eq_mul_star s u ω,
        intervalIntegral.integral_const_mul]; congr 1
      have hint_u : IntervalIntegrable (fun u : ℝ ↦ TauCeti.fourierAtom u ω) volume 0 (t j) :=
        (continuous_fourierAtom_uncurry.comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 (t j)
      simpa only [Complex.conjCLE_apply, ContinuousLinearEquiv.coe_coe, Complex.star_def] using
        (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_u :
          (∫ x in (0 : ℝ)..t j, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (TauCeti.fourierAtom x ω)) =
            (Complex.conjCLE : ℂ →L[ℝ] ℂ) (F j ω))
    rw [intervalIntegral.integral_congr (fun s _ ↦ hswap1 s)]
    have hint_prod2 : Integrable (Function.uncurry fun s ω : ℝ ↦
          TauCeti.fourierAtom s ω * star (F j ω)) ((volume.restrict (Set.uIoc 0 (t i))).prod μ) :=
      (integrable_const (t j)).mono' ((continuous_fourierAtom_uncurry.mul
          (continuous_star.comp ((hF_cont j).comp continuous_snd))).aestronglyMeasurable)
        (ae_of_all _ fun ⟨s, ω⟩ ↦ by
          simp only [Function.uncurry_apply_pair, norm_mul, TauCeti.norm_fourierAtom, one_mul,
            norm_star]; exact hF_bound j ω)
    rw [MeasureTheory.intervalIntegral_integral_swap hint_prod2]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [intervalIntegral.integral_mul_const])
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun c hc ↦ ?_
  let Φ : ℝ → ℂ := fun ω ↦ ∑ i : Fin n, (c i : ℂ) * F i ω
  have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hF_cont i)
  have hΨ_int : Integrable (fun ω : ℝ ↦ ‖Φ ω‖ ^ 2) μ :=
    (integrable_const ((∑ i : Fin n, |c i| * t i) ^ 2)).mono'
      ((continuous_norm.comp hΦ_cont).pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)) 2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hF_bound i ω) (abs_nonneg _))
  have hint_prod (i j : Fin n) :
      Integrable (fun ω : ℝ ↦ (c i : ℂ) * F i ω * star ((c j : ℂ) * F j ω)) μ :=
    (integrable_const (|c i| * t i * (|c j| * t j))).mono' (((continuous_const.mul (hF_cont i)).mul
      (continuous_star.comp (continuous_const.mul (hF_cont j)))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hF_bound i ω) (abs_nonneg (c i)))
          (mul_le_mul_of_nonneg_left (hF_bound j ω) (abs_nonneg (c j)))
          (by positivity) (mul_nonneg (abs_nonneg (c i)) (ht_pos i).le))
  have hquad : star c ⬝ᵥ (scalarRealIntegralGram k t) *ᵥ c = ∫ ω : ℝ, ‖Φ ω‖ ^ 2 ∂μ := by
    have hsum_c : (star c ⬝ᵥ (scalarRealIntegralGram k t) *ᵥ c) = ∑ i : Fin n, ∑ j : Fin n,
          RCLike.re (∫ ω : ℝ, ((c i : ℂ) * F i ω) * star ((c j : ℂ) * F j ω) ∂μ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hG_entry i j, show (∫ ω : ℝ, ((c i : ℂ) * F i ω) * star ((c j : ℂ) * F j ω) ∂μ) =
          ((c i * c j : ℝ) : ℂ) * ∫ ω : ℝ, F i ω * star (F j ω) ∂μ from by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring)]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]; ring
    have hpoint (ω : ℝ) : ((‖Φ ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, ((c i : ℂ) * F i ω) * star ((c j : ℂ) * F j ω) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]; rfl
    rw [hsum_c, show (∑ i : Fin n, ∑ j : Fin n,
          RCLike.re (∫ ω : ℝ, ((c i : ℂ) * F i ω) * star ((c j : ℂ) * F j ω) ∂μ)) =
        RCLike.re (∫ ω : ℝ, ∑ i : Fin n, ∑ j : Fin n,
          ((c i : ℂ) * F i ω) * star ((c j : ℂ) * F j ω) ∂μ) from by
      simp_rw [← map_sum, integral_finset_sum_sum hint_prod]]
    simp_rw [← hpoint, integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  rw [hquad]
  obtain ⟨U, hU_open, ⟨q₀, hq₀⟩, hU_pos⟩ := hopen_pos
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU_open q₀ hq₀
  obtain ⟨q₁, hq₁U, hq₁_ne⟩ : ∃ q₁ ∈ U, q₁ ≠ 0 := by
    by_cases hq : q₀ = 0
    · exact ⟨r₀ / 2, hball₀ (by rw [hq, Metric.mem_ball, dist_zero_right,
        Real.norm_of_nonneg (half_pos hr₀).le]; linarith), (half_pos hr₀).ne'⟩
    · exact ⟨q₀, hq₀, hq⟩
  obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp (hU_open.sdiff isClosed_singleton) q₁
    ⟨hq₁U, hq₁_ne⟩
  have hnot_vanish : ∃ ω₀ ∈ Metric.ball q₁ r, Φ ω₀ ≠ 0 := by
    by_contra! hall
    let t' : Option (Fin n) → ℝ := Option.elim' 0 t
    have ht'_inj : Function.Injective t' := fun a b hab ↦ by
      cases a <;> cases b <;> simp only [t', Option.elim'_none, Option.elim'_some] at hab
      · rfl
      · exact absurd hab.symm (ht_pos _).ne'
      · exact absurd hab (ht_pos _).ne'
      · exact congrArg some (ht_inj hab)
    let d : Option (Fin n) → ℂ := Option.elim' (-(∑ i : Fin n, (c i : ℂ))) (fun i ↦ (c i : ℂ))
    have hd_sum : ∀ ω ∈ Metric.ball q₁ r,
        ∑ x : Option (Fin n), d x * TauCeti.fourierAtom (t' x) ω = 0 := fun ω hω ↦ by
      have hmul0 := congrArg ((-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * ·) (hall ω hω)
      rw [mul_zero, Finset.mul_sum, show ∑ i : Fin n, (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) *
          ((c i : ℂ) * F i ω) = ∑ i : Fin n, (c i : ℂ) * (TauCeti.fourierAtom (t i) ω - 1) from
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← mul_assoc, mul_comm (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) (c i : ℂ),
            mul_assoc, intervalIntegral_fourierAtom_mul_ne_zero (t i) ω (hball_r hω).2]] at hmul0
      simp only [Fintype.sum_option, d, t', Option.elim'_none, Option.elim'_some,
        TauCeti.fourierAtom_zero_left, mul_one]
      rwa [← show ∑ i : Fin n, (c i : ℂ) * (TauCeti.fourierAtom (t i) ω - 1) =
          -(∑ i : Fin n, (c i : ℂ)) + ∑ i : Fin n, (c i : ℂ) * TauCeti.fourierAtom (t i) ω from
        by simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; ring]
    exact hc (funext fun i ↦ Complex.ofReal_injective
      (TauCeti.eq_zero_of_sum_fourierAtom_eq_zero_on_ball ht'_inj hr hd_sum (some i)))
  obtain ⟨ω₀, hω₀_ball, hω₀_ne⟩ := hnot_vanish
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hΨ_int]
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (hU_pos (U ∩ {ω : ℝ | Φ ω ≠ 0})
    (hU_open.inter (isOpen_ne_fun hΦ_cont continuous_const))
    ⟨ω₀, (hball_r hω₀_ball).1, hω₀_ne⟩ Set.inter_subset_left))
    (measure_mono fun ω hω ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hω.2))

/-- Kronecker-product version of `RKHS.posDef_scalarRealIntegralGram_of_fourierAtom_open_pos`. -/
theorem posDef_scalarRealIntegralGram_kronecker_one_of_fourierAtom_open_pos {d : ℕ} (hd : 0 < d)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hopen_pos : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
      ∀ W : Set ℝ, IsOpen W → W.Nonempty → W ⊆ U → μ W ≠ 0)
    {n : ℕ} {t : Fin n → ℝ} (ht_inj : Function.Injective t) (ht_pos : ∀ i, 0 < t i) :
    ((scalarRealIntegralGram
        (fun s u : ℝ ↦ RCLike.re (∫ ω : ℝ, TauCeti.fourierAtom (s - u) ω ∂μ)) t) ⊗ₖ
      (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  (posDef_kronecker_one_iff hd).mpr
    (posDef_scalarRealIntegralGram_of_fourierAtom_open_pos μ hopen_pos ht_inj ht_pos)

end RepairedGramChar

/-! ### 4. Gaussian Kernel and Exact Error-Function Integrals -/

section GaussianKernel

/-- Gaussian radial basis function kernel `k(x, y) = exp (-‖x - y‖² / (2 l²))` on `E`. -/
def rbfGaussianKernel {E : Type*} [SeminormedAddCommGroup E] (l : ℝ) (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2))
theorem rbfGaussianKernel_def {E : Type*} [SeminormedAddCommGroup E] (l : ℝ) (x y : E) :
    rbfGaussianKernel l x y = Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2)) := rfl
@[simp, grind =] theorem rbfGaussianKernel_apply {E : Type*} [SeminormedAddCommGroup E] (l : ℝ)
    (x y : E) : rbfGaussianKernel l x y = Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2)) := rfl
/-- One-dimensional Gaussian RBF kernel `k(s, t) = exp (-(s - t)² / (2 l²))` on `ℝ`. -/
def rbfGaussianKernel1D (l s t : ℝ) : ℝ := Real.exp (-(s - t) ^ 2 / (2 * l ^ 2))
theorem rbfGaussianKernel1D_def (l s t : ℝ) :
    rbfGaussianKernel1D l s t = Real.exp (-(s - t) ^ 2 / (2 * l ^ 2)) := rfl
@[simp, grind =] theorem rbfGaussianKernel1D_apply (l s t : ℝ) :
    rbfGaussianKernel1D l s t = Real.exp (-(s - t) ^ 2 / (2 * l ^ 2)) := rfl
theorem rbfGaussianKernel1D_eq_rbfGaussianKernel (l s t : ℝ) :
    rbfGaussianKernel1D l s t = rbfGaussianKernel (E := ℝ) l s t := by
  simp [Real.norm_eq_abs, sq_abs]
@[fun_prop] theorem continuous_rbfGaussianKernel {E : Type*} [SeminormedAddCommGroup E] (l : ℝ) :
    Continuous (fun p : E × E ↦ rbfGaussianKernel l p.1 p.2) := by
  simp only [rbfGaussianKernel_def]; fun_prop
@[fun_prop] theorem continuous_rbfGaussianKernel1D (l : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ rbfGaussianKernel1D l p.1 p.2) := by
  simp only [rbfGaussianKernel1D_def]; fun_prop

/-- For `0 < l`, `RKHS.rbfGaussianKernel l` is strictly positive definite on any finite-dimensional
real inner product space `E`. -/
theorem isStrictlyPosDef_rbfGaussianKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {l : ℝ} (hl : 0 < l) :
    Matrix.IsStrictlyPosDef (rbfGaussianKernel (E := E) l) := by
  have hcpd := RadialBasis.isStrictlyCPD_bot_gaussianKernel (V := E)
    (show (0 : ℝ) < 1 / (2 * l ^ 2) by positivity)
  rw [show rbfGaussianKernel (E := E) l = RadialBasis.gaussianKernel (1 / (2 * l ^ 2)) from by
    ext x y; simp only [rbfGaussianKernel_def, RadialBasis.gaussianKernel_def]; congr 1; ring]
  refine Matrix.isStrictlyPosDef_iff_sum_pos.mpr ⟨fun x y ↦ hcpd.symm x y, fun n x hx c hc ↦ ?_⟩
  cases n with
  | zero => exact (hc (funext fun i ↦ Fin.elim0 i)).elim
  | succ m =>
    have hpos := (Matrix.isStrictlyCPD_iff.mp hcpd).2 m x hx c hc (by simp)
    refine hpos.trans_eq ?_; simp only [conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
theorem isStrictlyPosDef_rbfGaussianKernel1D {l : ℝ} (hl : 0 < l) :
    Matrix.IsStrictlyPosDef (rbfGaussianKernel1D l) := by
  rw [show rbfGaussianKernel1D l = rbfGaussianKernel (E := ℝ) l from
    funext₂ (rbfGaussianKernel1D_eq_rbfGaussianKernel l)]
  exact isStrictlyPosDef_rbfGaussianKernel (E := ℝ) hl

/-- For `0 < l`, any injective strictly positive node family `t : Fin n → ℝ` yields a positive
definite integrated Gaussian Gram matrix `scalarRealIntegralGram (rbfGaussianKernel1D l) t`. -/
theorem posDef_scalarRealIntegralGram_rbfGaussianKernel1D {l : ℝ} (hl : 0 < l) {n : ℕ}
    {t : Fin n → ℝ} (ht_inj : Function.Injective t) (ht_pos : ∀ i, 0 < t i) :
    (scalarRealIntegralGram (rbfGaussianKernel1D l) t).PosDef := by
  let b : ℝ := 2 * Real.pi ^ 2 * l ^ 2; have hb : 0 < b := by positivity
  let ρ : ℝ → ℝ := fun ω ↦ Real.sqrt (2 * Real.pi) * l * Real.exp (-b * ω ^ 2)
  have hρ_cont : Continuous ρ := by fun_prop
  have hρ_pos : ∀ ω : ℝ, 0 < ρ ω := fun ω ↦ by positivity
  let μ : Measure ℝ := volume.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω))
  have hμ_fin : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity_ofReal ((integrable_exp_neg_mul_sq hb).const_mul _).2
  have hopen_pos : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
      ∀ W : Set ℝ, IsOpen W → W.Nonempty → W ⊆ U → μ W ≠ 0 :=
    ⟨Set.univ, isOpen_univ, ⟨0, Set.mem_univ 0⟩, fun W hW hW_ne _ ↦ by
      rw [withDensity_apply _ hW.measurableSet, ← pos_iff_ne_zero,
        setLIntegral_pos_iff hρ_cont.measurable.ennreal_ofReal,
        show Function.support (fun ω ↦ ENNReal.ofReal (ρ ω)) = Set.univ from
          Set.eq_univ_iff_forall.mpr fun ω ↦ (ENNReal.ofReal_pos.mpr (hρ_pos ω)).ne',
        Set.univ_inter]
      exact hW.measure_pos volume hW_ne⟩
  have hk_eq : rbfGaussianKernel1D l =
      fun s u : ℝ ↦ RCLike.re (∫ ω : ℝ, TauCeti.fourierAtom (s - u) ω ∂μ) := by
    ext s u
    rw [integral_withDensity_eq_integral_toReal_smul
      hρ_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsub : (∫ ω : ℝ, (ENNReal.ofReal (ρ ω)).toReal • TauCeti.fourierAtom (s - u) ω) =
        ((Real.sqrt (2 * Real.pi) * l : ℝ) : ℂ) *
          ∫ ω : ℝ, Complex.exp (Complex.I * ((-2 * Real.pi * (s - u) : ℝ) : ℂ) * (ω : ℂ)) *
            Complex.exp (-(b : ℂ) * (ω : ℂ) ^ 2) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      change (ENNReal.ofReal (ρ ω)).toReal • TauCeti.fourierAtom (s - u) ω = _
      rw [ENNReal.toReal_ofReal (hρ_pos ω).le, Complex.real_smul, TauCeti.fourierAtom_apply,
        RCLike.inner_apply, conj_trivial]
      simp only [ρ, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
      push_cast; ring_nf
    rw [hsub, fourierIntegral_gaussian (show 0 < (b : ℂ).re from hb)]
    have hpre : ((Real.sqrt (2 * Real.pi) * l : ℝ) : ℂ) *
        ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
      have hdiv : Real.pi / b = (Real.sqrt (2 * Real.pi) * l)⁻¹ ^ 2 := by
        rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity)]; dsimp [b]
        field_simp [Real.pi_ne_zero, hl.ne']
      rw [show ((Real.pi : ℂ) / (b : ℂ)) = (((Real.sqrt (2 * Real.pi) * l)⁻¹ ^ 2 : ℝ) : ℂ) by
          rw [← Complex.ofReal_div, hdiv], show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity),
        ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
    have hexp : Complex.exp (-(((-2 * Real.pi * (s - u) : ℝ) : ℂ) ^ 2) / (4 * (b : ℂ))) =
        ((rbfGaussianKernel1D l s u : ℝ) : ℂ) := by
      rw [rbfGaussianKernel1D_def, Complex.ofReal_exp]; congr 1; dsimp [b]
      push_cast; field_simp [Real.pi_ne_zero, hl.ne']; ring
    rw [← mul_assoc, hpre, one_mul, hexp, RCLike.re_to_complex, Complex.ofReal_re]
  rw [hk_eq]
  exact posDef_scalarRealIntegralGram_of_fourierAtom_open_pos μ hopen_pos ht_inj ht_pos

theorem posDef_scalarRealIntegralGram_kronecker_one_rbfGaussianKernel1D {d : ℕ} (hd : 0 < d)
    {l : ℝ} (hl : 0 < l) {n : ℕ} {t : Fin n → ℝ}
    (ht_inj : Function.Injective t) (ht_pos : ∀ i, 0 < t i) :
    ((scalarRealIntegralGram (rbfGaussianKernel1D l) t) ⊗ₖ
      (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  (posDef_kronecker_one_iff hd).mpr
    (posDef_scalarRealIntegralGram_rbfGaussianKernel1D hl ht_inj ht_pos)

/-- Exact single interval-integral formula for `RKHS.rbfGaussianKernel1D` via `TauCeti.Real.erf`.
-/
theorem intervalIntegral_rbfGaussianKernel1D {l : ℝ} (hl : 0 < l) (tj t : ℝ) :
    ∫ s in (0 : ℝ)..tj, rbfGaussianKernel1D l s t = Real.sqrt (2 * Real.pi) * l / 2 *
      (TauCeti.Real.erf ((tj - t) / (Real.sqrt 2 * l)) +
        TauCeti.Real.erf (t / (Real.sqrt 2 * l))) := by
  let c : ℝ := Real.sqrt (2 * Real.pi) * l / 2; let a : ℝ := Real.sqrt 2 * l
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) tj, HasDerivAt
      (fun x : ℝ ↦ c * TauCeti.Real.erf ((x - t) / a)) (rbfGaussianKernel1D l s t) s := fun s _ ↦ by
    refine ((TauCeti.Real.hasDerivAt_erf ((s - t) / a)).comp s
      (((hasDerivAt_id s).sub_const t).div_const a) |>.const_mul c).congr_deriv ?_
    rw [rbfGaussianKernel1D_def]
    have hpref : c * (2 / Real.sqrt Real.pi * (1 / a)) = 1 := by
      dsimp [c, a]; rw [Real.sqrt_mul zero_le_two Real.pi]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hl.ne']
    have hexp : -((s - t) / a) ^ 2 = -(s - t) ^ 2 / (2 * l ^ 2) := by
      dsimp [a]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
    rw [show c * (2 / Real.sqrt Real.pi * Real.exp (-((s - t) / a) ^ 2) * (1 / a)) =
      (c * (2 / Real.sqrt Real.pi * (1 / a))) * Real.exp (-((s - t) / a) ^ 2) by ring,
      hpref, one_mul, hexp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_rbfGaussianKernel1D l).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 tj)]
  dsimp [c, a]; rw [zero_sub, neg_div, TauCeti.Real.erf_neg]; ring

/-- Antiderivative of `TauCeti.Real.erf`, given by `x * erf x + exp (-x²) / √π`. -/
def erfAntideriv (x : ℝ) : ℝ := x * TauCeti.Real.erf x + Real.exp (-x ^ 2) / Real.sqrt Real.pi
theorem erfAntideriv_def (x : ℝ) :
    erfAntideriv x = x * TauCeti.Real.erf x + Real.exp (-x ^ 2) / Real.sqrt Real.pi := rfl
@[simp, grind =] theorem erfAntideriv_apply (x : ℝ) :
    erfAntideriv x = x * TauCeti.Real.erf x + Real.exp (-x ^ 2) / Real.sqrt Real.pi := rfl
theorem erfAntideriv_neg (x : ℝ) : erfAntideriv (-x) = erfAntideriv x := by
  simp [TauCeti.Real.erf_neg]

/-- Derivative of `RKHS.erfAntideriv` is `TauCeti.Real.erf`. -/
theorem hasDerivAt_erfAntideriv (x : ℝ) : HasDerivAt erfAntideriv (TauCeti.Real.erf x) x := by
  have h1 := (hasDerivAt_id x).mul (TauCeti.Real.hasDerivAt_erf x)
  have h2 := ((hasDerivAt_pow 2 x).neg.exp).div_const (Real.sqrt Real.pi)
  refine (h1.add h2).congr_deriv ?_; simp only [id_eq, Pi.neg_apply]; ring

/-- Exact double interval-integral formula for `RKHS.rbfGaussianKernel1D` via `RKHS.erfAntideriv`.
-/
theorem doubleIntervalIntegral_rbfGaussianKernel1D {l : ℝ} (hl : 0 < l) (ti tj : ℝ) :
    ∫ t in (0 : ℝ)..ti, ∫ s in (0 : ℝ)..tj, rbfGaussianKernel1D l s t =
      Real.sqrt Real.pi * l ^ 2 *
        (erfAntideriv (ti / (Real.sqrt 2 * l)) + erfAntideriv (tj / (Real.sqrt 2 * l)) -
          erfAntideriv ((ti - tj) / (Real.sqrt 2 * l)) - erfAntideriv 0) := by
  simp_rw [intervalIntegral_rbfGaussianKernel1D hl tj, intervalIntegral.integral_const_mul]
  let a : ℝ := Real.sqrt 2 * l
  let G : ℝ → ℝ := fun t ↦ -a * erfAntideriv ((tj - t) / a) + a * erfAntideriv (t / a)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) ti,
      HasDerivAt G (TauCeti.Real.erf ((tj - t) / a) + TauCeti.Real.erf (t / a)) t := by
    intro t _; have ha : a ≠ 0 := by positivity
    have hsub : HasDerivAt (fun y : ℝ ↦ (tj - y) / a) (-1 / a) t := by
      simpa [neg_div] using ((hasDerivAt_id t).const_sub tj).div_const a
    have hG1 := ((hasDerivAt_erfAntideriv _).comp t hsub).const_mul (-a)
    have hG2 := ((hasDerivAt_erfAntideriv _).comp t
      (by simpa using (hasDerivAt_id t).div_const a)).const_mul a
    refine (hG1.add hG2).congr_deriv ?_; field_simp [ha]
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ TauCeti.Real.erf ((tj - t) / a) + TauCeti.Real.erf (t / a)) volume 0 ti :=
    ((TauCeti.Real.continuous_erf.comp (by fun_prop)).add
      (TauCeti.Real.continuous_erf.comp (by fun_prop))).intervalIntegrable 0 ti
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have heven : erfAntideriv ((tj - ti) / a) = erfAntideriv ((ti - tj) / a) := by
    rw [← erfAntideriv_neg]; congr 1; ring
  have hpref : Real.sqrt (2 * Real.pi) * l / 2 * a = Real.sqrt Real.pi * l ^ 2 := by
    dsimp [a]; rw [Real.sqrt_mul zero_le_two Real.pi]
    calc Real.sqrt 2 * Real.sqrt Real.pi * l / 2 * (Real.sqrt 2 * l)
        = (Real.sqrt 2 * Real.sqrt 2) / 2 * Real.sqrt Real.pi * l ^ 2 := by ring
      _ = Real.sqrt Real.pi * l ^ 2 := by rw [Real.mul_self_sqrt zero_le_two]; ring
  change Real.sqrt (2 * Real.pi) * l / 2 *
      ((-a * erfAntideriv ((tj - ti) / a) + a * erfAntideriv (ti / a)) -
        (-a * erfAntideriv ((tj - 0) / a) + a * erfAntideriv (0 / a))) = _
  rw [sub_zero, zero_div, heven, ← hpref]; ring
end GaussianKernel

/-! ### 5. Matérn Kernel, Integrated Gram Positivity, and Half-Integer Polynomial Form -/
section MaternKernel
/-- Scalar Matérn kernel `k(x, y) = Real.maternProfile ν (‖x - y‖ / l)` on `E`. -/
def maternScalarKernel {E : Type*} [SeminormedAddCommGroup E] (ν l : ℝ) (x y : E) : ℝ :=
  Real.maternProfile ν (‖x - y‖ / l)
theorem maternScalarKernel_def {E : Type*} [SeminormedAddCommGroup E] (ν l : ℝ) (x y : E) :
    maternScalarKernel ν l x y = Real.maternProfile ν (‖x - y‖ / l) := rfl
@[simp, grind =] theorem maternScalarKernel_apply {E : Type*} [SeminormedAddCommGroup E]
    (ν l : ℝ) (x y : E) : maternScalarKernel ν l x y = Real.maternProfile ν (‖x - y‖ / l) := rfl
/-- One-dimensional Matérn kernel `k(s, t) = Real.maternProfile ν (|s - t| / l)` on `ℝ`. -/
def maternScalarKernel1D (ν l s t : ℝ) : ℝ := Real.maternProfile ν (|s - t| / l)
theorem maternScalarKernel1D_def (ν l s t : ℝ) :
    maternScalarKernel1D ν l s t = Real.maternProfile ν (|s - t| / l) := rfl
@[simp, grind =] theorem maternScalarKernel1D_apply (ν l s t : ℝ) :
    maternScalarKernel1D ν l s t = Real.maternProfile ν (|s - t| / l) := rfl
theorem maternScalarKernel1D_eq_maternScalarKernel (ν l s t : ℝ) :
    maternScalarKernel1D ν l s t = maternScalarKernel (E := ℝ) ν l s t := by
  simp [Real.norm_eq_abs]
/-- Modified Bessel representation of `RKHS.maternScalarKernel1D` for `0 < l` and `s ≠ t`. -/
theorem maternScalarKernel1D_of_ne (ν : ℝ) {l : ℝ} (hl : 0 < l) {s t : ℝ} (hst : s ≠ t) :
    maternScalarKernel1D ν l s t =
      2 ^ (1 - ν) / Real.Gamma ν * (Real.sqrt (2 * ν) * |s - t| / l) ^ ν *
        Real.besselK ν (Real.sqrt (2 * ν) * |s - t| / l) := by
  have hne : |s - t| / l ≠ 0 := div_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hst)) hl.ne'
  rw [maternScalarKernel1D_def, Real.maternProfile_of_ne_zero ν hne,
    abs_of_nonneg (div_nonneg (abs_nonneg _) hl.le), mul_div_assoc']
@[fun_prop] theorem continuous_maternScalarKernel {E : Type*} [SeminormedAddCommGroup E] {ν : ℝ}
    (hν : 0 < ν) (l : ℝ) : Continuous (fun p : E × E ↦ maternScalarKernel ν l p.1 p.2) := by
  simp only [maternScalarKernel_def]
  exact (Real.continuous_maternProfile hν).comp
    (((continuous_fst.sub continuous_snd).norm).div_const l)
@[fun_prop] theorem continuous_maternScalarKernel1D {ν : ℝ} (hν : 0 < ν) (l : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ maternScalarKernel1D ν l p.1 p.2) := by
  simp only [maternScalarKernel1D_def]
  exact (Real.continuous_maternProfile hν).comp
    (((continuous_fst.sub continuous_snd).abs).div_const l)
theorem intervalIntegrable_maternScalarKernel1D_left {ν : ℝ} (hν : 0 < ν) (l a b t : ℝ) :
    IntervalIntegrable (fun s ↦ maternScalarKernel1D ν l s t) volume a b :=
  ((continuous_maternScalarKernel1D hν l).comp
    (continuous_id.prodMk continuous_const)).intervalIntegrable a b
theorem intervalIntegrable_maternScalarKernel1D_right {ν : ℝ} (hν : 0 < ν) (l s a b : ℝ) :
    IntervalIntegrable (fun t ↦ maternScalarKernel1D ν l s t) volume a b :=
  ((continuous_maternScalarKernel1D hν l).comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable a b

private lemma exp_neg_mul_div_sq_eq {l r a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    Real.exp (-a * (r / l) ^ 2) = Real.exp (-r ^ 2 / (2 * (l / Real.sqrt (2 * a)) ^ 2)) := by
  congr 1; rw [div_pow l, Real.sq_sqrt (by positivity)]; field_simp [hl.ne', ha.ne']
private lemma abs_integral_exp_neg_mul_le {a l s b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |∫ u in (0 : ℝ)..b, Real.exp (-a * (|s - u| / l) ^ 2)| ≤ b :=
  (intervalIntegral.abs_integral_le_integral_abs hb).trans
    ((intervalIntegral.integral_mono_on hb ((by fun_prop : Continuous fun u : ℝ ↦
      |Real.exp (-a * (|s - u| / l) ^ 2)|).intervalIntegrable 0 b) intervalIntegrable_const
      fun u _ ↦ by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)).trans_eq
      (by simp))

/-- For `0 < ν` and `0 < l`, `RKHS.maternScalarKernel ν l` is strictly positive definite on any
finite-dimensional real inner product space `E`. -/
theorem isStrictlyPosDef_maternScalarKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ν l : ℝ} (hν : 0 < ν) (hl : 0 < l) :
    Matrix.IsStrictlyPosDef (maternScalarKernel (E := E) ν l) := by
  refine Matrix.isStrictlyPosDef_iff_sum_pos.mpr ⟨fun x y ↦ by simp [norm_sub_rev],
    fun n x hx c hc ↦ ?_⟩
  have hrep (i j : Fin n) : maternScalarKernel (E := E) ν l (x i) (x j) =
      ∫ a in Set.Ioi (0 : ℝ), rbfGaussianKernel (E := E) (l / Real.sqrt (2 * a)) (x i) (x j) *
        Real.maternMixingDensity ν a := by
    rw [maternScalarKernel_def, Real.maternProfile_eq_integral_exp_mul_maternMixingDensity hν]
    exact setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ by
      rw [rbfGaussianKernel_def, exp_neg_mul_div_sq_eq hl ha]
  have hint_term (i j : Fin n) : IntegrableOn (fun a : ℝ ↦ (c i * c j) *
      (rbfGaussianKernel (E := E) (l / Real.sqrt (2 * a)) (x i) (x j) *
        Real.maternMixingDensity ν a)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((Real.integrableOn_exp_neg_mul_maternMixingDensity_Ioi ν (‖x i - x j‖ / l)).const_mul
        (c i * c j))
      (fun a (ha : 0 < a) ↦ by rw [rbfGaussianKernel_def, exp_neg_mul_div_sq_eq hl ha])
      measurableSet_Ioi
  have hsum_int :
      (∑ i : Fin n, ∑ j : Fin n,
          (starRingEnd ℝ) (c i) * maternScalarKernel (E := E) ν l (x i) (x j) * c j) =
        ∫ a in Set.Ioi (0 : ℝ), (∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℝ) (c i) *
            rbfGaussianKernel (E := E) (l / Real.sqrt (2 * a)) (x i) (x j) * c j) *
              Real.maternMixingDensity ν a := by
    calc (∑ i : Fin n, ∑ j : Fin n,
            (starRingEnd ℝ) (c i) * maternScalarKernel (E := E) ν l (x i) (x j) * c j)
        = ∑ i : Fin n, ∑ j : Fin n, ∫ a in Set.Ioi (0 : ℝ), (c i * c j) *
            (rbfGaussianKernel (E := E) (l / Real.sqrt (2 * a)) (x i) (x j) *
              Real.maternMixingDensity ν a) := Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hrep i j, conj_trivial, show c i * (∫ a in Set.Ioi (0 : ℝ),
                rbfGaussianKernel (E := E) (l / Real.sqrt (2 * a)) (x i) (x j) *
                  Real.maternMixingDensity ν a) * c j = (c i * c j) * ∫ a in Set.Ioi (0 : ℝ),
                rbfGaussianKernel (E := E) (l / Real.sqrt (2 * a)) (x i) (x j) *
                  Real.maternMixingDensity ν a by ring, ← integral_const_mul]
      _ = ∫ a in Set.Ioi (0 : ℝ), ∑ i : Fin n, ∑ j : Fin n, (c i * c j) *
            (rbfGaussianKernel (E := E) (l / Real.sqrt (2 * a)) (x i) (x j) *
              Real.maternMixingDensity ν a) := integral_finset_sum_sum hint_term
      _ = ∫ a in Set.Ioi (0 : ℝ), (∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℝ) (c i) *
            rbfGaussianKernel (E := E) (l / Real.sqrt (2 * a)) (x i) (x j) * c j) *
              Real.maternMixingDensity ν a := setIntegral_congr_fun measurableSet_Ioi fun a _ ↦
          by simp only [Finset.sum_mul, conj_trivial]; exact Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_int]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun a (ha : 0 < a) ↦ mul_nonneg
      ((Matrix.isStrictlyPosDef_iff_sum_pos.mp (isStrictlyPosDef_rbfGaussianKernel (E := E)
        (div_pos hl (Real.sqrt_pos.mpr (by positivity))))).2 n x hx c hc).le
      (Real.maternMixingDensity_pos hν ha).le
  · refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j).congr (ae_of_all _ fun a ↦ ?_)
    simp only [Finset.sum_mul, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · exact (MeasureTheory.Measure.measure_Ioi_pos volume (0 : ℝ)).trans_le (measure_mono fun a
      (ha : 0 < a) ↦ ⟨(mul_pos ((Matrix.isStrictlyPosDef_iff_sum_pos.mp
        (isStrictlyPosDef_rbfGaussianKernel (E := E)
          (div_pos hl (Real.sqrt_pos.mpr (by positivity))))).2 n x hx c hc)
      (Real.maternMixingDensity_pos hν ha)).ne', ha⟩)

theorem isStrictlyPosDef_maternScalarKernel1D {ν l : ℝ} (hν : 0 < ν) (hl : 0 < l) :
    Matrix.IsStrictlyPosDef (maternScalarKernel1D ν l) := by
  rw [show maternScalarKernel1D ν l = maternScalarKernel (E := ℝ) ν l from
    funext₂ (maternScalarKernel1D_eq_maternScalarKernel ν l)]
  exact isStrictlyPosDef_maternScalarKernel (E := ℝ) hν hl

private lemma maternGram_entry_eq {ν : ℝ} (hν : 0 < ν) (l : ℝ) {n : ℕ} (t : Fin n → ℝ)
    (ht_pos : ∀ i, 0 < t i) (i j : Fin n) :
    scalarRealIntegralGram (maternScalarKernel1D ν l) t i j =
      ∫ a : ℝ, scalarRealIntegralGram (fun s u : ℝ ↦ Real.exp (-a * (|s - u| / l) ^ 2)) t i j *
        Real.maternMixingDensity ν a ∂(volume.restrict (Set.Ioi (0 : ℝ))) := by
  let μa : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hmix_int : Integrable (Real.maternMixingDensity ν) μa :=
    Real.integrableOn_maternMixingDensity_Ioi ν
  rw [scalarRealIntegralGram_apply]
  have hfin_j := isFiniteMeasure_restrict_uIoc 0 (t j)
  have hfin_i := isFiniteMeasure_restrict_uIoc 0 (t i)
  simp_rw [show ∀ s u : ℝ, maternScalarKernel1D ν l s u =
      ∫ a : ℝ, Real.exp (-a * (|s - u| / l) ^ 2) * Real.maternMixingDensity ν a ∂μa from
    fun s u ↦ Real.maternProfile_eq_integral_exp_mul_maternMixingDensity hν (|s - u| / l)]
  have hswap1 (s : ℝ) : (∫ u in (0 : ℝ)..t j, ∫ a : ℝ, Real.exp (-a * (|s - u| / l) ^ 2) *
        Real.maternMixingDensity ν a ∂μa) = ∫ a : ℝ,
      (∫ u in (0 : ℝ)..t j, Real.exp (-a * (|s - u| / l) ^ 2)) *
        Real.maternMixingDensity ν a ∂μa := by
    have hint_prod : Integrable (Function.uncurry fun u a : ℝ ↦
          Real.exp (-a * (|s - u| / l) ^ 2) * Real.maternMixingDensity ν a)
        ((volume.restrict (Set.uIoc 0 (t j))).prod μa) := by
      refine ((integrable_const (1 : ℝ)).mul_prod hmix_int).mono'
        ((by fun_prop : Continuous (Function.uncurry fun u a : ℝ ↦
          Real.exp (-a * (|s - u| / l) ^ 2))).aestronglyMeasurable.mul
          hmix_int.aestronglyMeasurable.comp_snd) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Ioi : ∀ᵐ a ∂μa, a ∈ Set.Ioi (0 : ℝ))] with ⟨u, a⟩ ha
      have hd_pos : 0 ≤ Real.maternMixingDensity ν a := (Real.maternMixingDensity_pos hν ha).le
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, one_mul]
      rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg hd_pos]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (le_of_lt ha)) (sq_nonneg _))) hd_pos).trans_eq (one_mul _)
    rw [MeasureTheory.intervalIntegral_integral_swap hint_prod]
    exact integral_congr_ae (ae_of_all _ fun a ↦ by
      dsimp only; rw [intervalIntegral.integral_mul_const])
  rw [intervalIntegral.integral_congr (fun s _ ↦ hswap1 s)]
  have hint_prod2 : Integrable (Function.uncurry fun s a : ℝ ↦
        (∫ u in (0 : ℝ)..t j, Real.exp (-a * (|s - u| / l) ^ 2)) *
          Real.maternMixingDensity ν a) ((volume.restrict (Set.uIoc 0 (t i))).prod μa) := by
    refine ((integrable_const (t j)).mul_prod hmix_int).mono'
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun p : ℝ × ℝ ↦ fun u ↦ Real.exp (-p.2 * (|p.1 - u| / l) ^ 2))
        (by fun_prop) 0 (t j)).aestronglyMeasurable.mul hmix_int.aestronglyMeasurable.comp_snd) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioi : ∀ᵐ a ∂μa, a ∈ Set.Ioi (0 : ℝ))] with ⟨s, a⟩ ha
    have hd_pos : 0 ≤ Real.maternMixingDensity ν a := (Real.maternMixingDensity_pos hν ha).le
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_pos]
    exact mul_le_mul_of_nonneg_right
      (abs_integral_exp_neg_mul_le (le_of_lt ha) (ht_pos j).le) hd_pos
  rw [MeasureTheory.intervalIntegral_integral_swap hint_prod2]
  exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by
    rw [intervalIntegral.integral_mul_const]; rfl

/-- For `0 < ν` and `0 < l`, any injective strictly positive node family `t : Fin n → ℝ` yields a
positive definite integrated Matérn Gram matrix
`scalarRealIntegralGram (maternScalarKernel1D ν l) t`. -/
theorem posDef_scalarRealIntegralGram_maternScalarKernel1D {ν l : ℝ} (hν : 0 < ν) (hl : 0 < l)
    {n : ℕ} {t : Fin n → ℝ} (ht_inj : Function.Injective t) (ht_pos : ∀ i, 0 < t i) :
    (scalarRealIntegralGram (maternScalarKernel1D ν l) t).PosDef := by
  have hsym := isHermitian_scalarRealIntegralGram (continuous_maternScalarKernel1D hν l)
    (fun s u ↦ by simp [abs_sub_comm]) t
  let μa : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hmix_int : Integrable (Real.maternMixingDensity ν) μa :=
    Real.integrableOn_maternMixingDensity_Ioi ν
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun a ↦
    scalarRealIntegralGram (fun s u : ℝ ↦ Real.exp (-a * (|s - u| / l) ^ 2)) t
  have hM_eq {a : ℝ} (ha : 0 < a) :
      M a = scalarRealIntegralGram (rbfGaussianKernel1D (l / Real.sqrt (2 * a))) t := by
    ext i j; simp only [M, scalarRealIntegralGram_apply]
    exact intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun u _ ↦ by
      rw [rbfGaussianKernel1D_def, ← sq_abs (s - u), exp_neg_mul_div_sq_eq hl ha]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun c hc ↦ ?_
  have hM_cont (i j : Fin n) : Continuous (fun a : ℝ ↦ M a i j) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun a s ↦ ∫ u in (0 : ℝ)..t j, Real.exp (-a * (|s - u| / l) ^ 2))
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun p : ℝ × ℝ ↦ fun u : ℝ ↦ Real.exp (-p.1 * (|p.2 - u| / l) ^ 2))
        (by fun_prop) 0 (t j)) 0 (t i)
  have hM_bound (i j : Fin n) {a : ℝ} (ha : 0 < a) : |M a i j| ≤ t i * t j :=
    (intervalIntegral.abs_integral_le_integral_abs (ht_pos i).le).trans
      ((intervalIntegral.integral_mono_on (ht_pos i).le ((continuous_abs.comp
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s u : ℝ ↦ Real.exp (-a * (|s - u| / l) ^ 2)) (by fun_prop)
          0 (t j))).intervalIntegrable 0 (t i))
        intervalIntegrable_const fun s _ ↦ abs_integral_exp_neg_mul_le ha.le (ht_pos j).le).trans_eq
        (by simp))
  have hint_c (i j : Fin n) :
      Integrable (fun a : ℝ ↦ (c i * c j) * (M a i j * Real.maternMixingDensity ν a)) μa := by
    refine (hmix_int.const_mul (|c i * c j| * (t i * t j))).mono'
      (((continuous_const.mul (hM_cont i j)).aestronglyMeasurable.mul
        hmix_int.aestronglyMeasurable).congr (ae_of_all _ fun a ↦
          mul_assoc (c i * c j) (M a i j) (Real.maternMixingDensity ν a))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
    have hd_pos : 0 ≤ Real.maternMixingDensity ν a := (Real.maternMixingDensity_pos hν ha).le
    rw [Real.norm_eq_abs, abs_mul (c i * c j), abs_mul (M a i j), abs_of_nonneg hd_pos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM_bound i j ha) hd_pos)
      (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  have hquad : (star c ⬝ᵥ (scalarRealIntegralGram (maternScalarKernel1D ν l) t) *ᵥ c) =
      ∫ a : ℝ, (star c ⬝ᵥ (M a) *ᵥ c) * Real.maternMixingDensity ν a ∂μa := by
    calc star c ⬝ᵥ (scalarRealIntegralGram (maternScalarKernel1D ν l) t) *ᵥ c
        = ∑ i : Fin n, ∑ j : Fin n,
            ∫ a : ℝ, (c i * c j) * (M a i j * Real.maternMixingDensity ν a) ∂μa := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [maternGram_entry_eq hν l t ht_pos i j,
            show c i * ((∫ a : ℝ, M a i j * Real.maternMixingDensity ν a ∂μa) * c j) =
              (c i * c j) * ∫ a : ℝ, M a i j * Real.maternMixingDensity ν a ∂μa by ring,
            ← integral_const_mul]
      _ = ∫ a : ℝ, ∑ i : Fin n, ∑ j : Fin n,
            (c i * c j) * (M a i j * Real.maternMixingDensity ν a) ∂μa :=
          integral_finset_sum_sum hint_c
      _ = ∫ a : ℝ, (star c ⬝ᵥ (M a) *ᵥ c) * Real.maternMixingDensity ν a ∂μa :=
          integral_congr_ae (ae_of_all _ fun a ↦ by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
              Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              by ring)
  rw [hquad]
  have hint_q : Integrable (fun a : ℝ ↦ (star c ⬝ᵥ (M a) *ᵥ c) *
      Real.maternMixingDensity ν a) μa := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_c i j).congr (ae_of_all _ fun a ↦ ?_)
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_q).mpr ?_
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun a (ha : 0 < a) ↦ mul_nonneg
      ((hM_eq ha ▸ posDef_scalarRealIntegralGram_rbfGaussianKernel1D
        (div_pos hl (Real.sqrt_pos.mpr (by positivity))) ht_inj ht_pos).dotProduct_mulVec_pos hc).le
      (Real.maternMixingDensity_pos hν ha).le
  · exact (MeasureTheory.Measure.measure_Ioi_pos volume (0 : ℝ)).trans_le (measure_mono fun a
      (ha : 0 < a) ↦ ⟨(mul_pos ((hM_eq ha ▸ posDef_scalarRealIntegralGram_rbfGaussianKernel1D
        (div_pos hl (Real.sqrt_pos.mpr (by positivity))) ht_inj ht_pos).dotProduct_mulVec_pos hc)
      (Real.maternMixingDensity_pos hν ha)).ne', ha⟩)

theorem posDef_scalarRealIntegralGram_kronecker_one_maternScalarKernel1D {d : ℕ} (hd : 0 < d)
    {ν l : ℝ} (hν : 0 < ν) (hl : 0 < l) {n : ℕ} {t : Fin n → ℝ}
    (ht_inj : Function.Injective t) (ht_pos : ∀ i, 0 < t i) :
    ((scalarRealIntegralGram (maternScalarKernel1D ν l) t) ⊗ₖ
      (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  (posDef_kronecker_one_iff hd).mpr
    (posDef_scalarRealIntegralGram_maternScalarKernel1D hν hl ht_inj ht_pos)

private def halfIntBesselPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X + 1
  | m + 2 => Polynomial.C (2 * ((m : ℝ) + 1) + 1) * halfIntBesselPoly (m + 1) +
      Polynomial.X ^ 2 * halfIntBesselPoly m
private lemma halfIntBesselPoly_monic_and_deg (m : ℕ) :
    (halfIntBesselPoly m).Monic ∧ (halfIntBesselPoly m).natDegree = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih => match m with
    | 0 => simp [halfIntBesselPoly]
    | 1 => exact ⟨by simpa [halfIntBesselPoly] using Polynomial.monic_X_add_C (1 : ℝ),
        by simp [halfIntBesselPoly]⟩
    | k + 2 =>
      obtain ⟨_, hd1⟩ := ih (k + 1) (by omega); obtain ⟨hm0, hd0⟩ := ih k (by omega)
      have hdeg2 : (Polynomial.X ^ 2 * halfIntBesselPoly k).natDegree = k + 2 := by
        rw [(Polynomial.monic_X_pow 2).natDegree_mul' hm0.ne_zero, Polynomial.natDegree_X_pow, hd0]
        omega
      have hnat : (Polynomial.C (2 * ((k : ℝ) + 1) + 1) * halfIntBesselPoly (k + 1)).natDegree <
          (Polynomial.X ^ 2 * halfIntBesselPoly k).natDegree :=
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_le (a := 2 * ((k : ℝ) + 1) + 1)
          (f := halfIntBesselPoly (k + 1))) (by omega)
      rw [halfIntBesselPoly]
      exact ⟨((Polynomial.monic_X_pow 2).mul hm0).add_of_right (Polynomial.degree_lt_degree hnat),
        by rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hnat, hdeg2]⟩
private lemma halfIntBesselPoly_eval_zero (m : ℕ) :
    (halfIntBesselPoly (m + 1)).eval 0 = (2 * (m : ℝ) + 1) * (halfIntBesselPoly m).eval 0 := by
  cases m <;> simp [halfIntBesselPoly]
private lemma halfIntBessel_prefactor_mul_eval_zero (m : ℕ) :
    2 ^ (1 - ((m : ℝ) + 1 / 2)) / Real.Gamma ((m : ℝ) + 1 / 2) *
        Real.sqrt (Real.pi / 2) * (halfIntBesselPoly m).eval 0 = 1 := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_add, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      Real.Gamma_one_half_eq, Real.sqrt_div Real.pi_nonneg]
    simp only [halfIntBesselPoly, Polynomial.eval_one, mul_one]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  | succ k ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    have hgamma_ne : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
    have hpow : (2 : ℝ) ^ (1 - (((k + 1 : ℕ) : ℝ) + 1 / 2)) =
        (1 / 2 : ℝ) * 2 ^ (1 - ((k : ℝ) + 1 / 2)) := by
      rw [Nat.cast_succ, show 1 - ((k : ℝ) + 1 + 1 / 2) = (1 - ((k : ℝ) + 1 / 2)) - 1 by ring,
        Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
    have hgamma : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) =
        ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by
      rw [Nat.cast_succ, show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one hk_pos.ne']
    rw [hpow, hgamma, halfIntBesselPoly_eval_zero]
    calc (1 / 2 * 2 ^ (1 - ((k : ℝ) + 1 / 2))) / (((k : ℝ) + 1 / 2) *
            Real.Gamma ((k : ℝ) + 1 / 2)) * Real.sqrt (Real.pi / 2) *
            ((2 * (k : ℝ) + 1) * (halfIntBesselPoly k).eval 0)
        = (2 ^ (1 - ((k : ℝ) + 1 / 2)) / Real.Gamma ((k : ℝ) + 1 / 2) * Real.sqrt (Real.pi / 2) *
            (halfIntBesselPoly k).eval 0) * ((1 / 2) * (2 * (k : ℝ) + 1) / ((k : ℝ) + 1 / 2)) := by
          field_simp [hk_pos.ne', hgamma_ne]
      _ = 1 := by rw [ih]; field_simp [hk_pos.ne']
private lemma halfIntBessel_eq (m : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ ((m : ℝ) + 1 / 2) * Real.besselK ((m : ℝ) + 1 / 2) x =
      Real.sqrt (Real.pi / 2) * Real.exp (-x) * (halfIntBesselPoly m).eval x := by
  induction m using Nat.strong_induction_on with
  | ind m ih => match m with
    | 0 =>
      rw [Nat.cast_zero, zero_add, ← Real.sqrt_eq_rpow, Real.besselK_one_half hx,
        Real.sqrt_div Real.pi_nonneg, Real.sqrt_div Real.pi_nonneg, Real.sqrt_mul zero_le_two x]
      simp only [halfIntBesselPoly, Polynomial.eval_one, mul_one]
      field_simp [(Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    | 1 =>
      rw [Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by ring, Real.besselK_three_halves hx,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow,
        Real.sqrt_div Real.pi_nonneg, Real.sqrt_div Real.pi_nonneg, Real.sqrt_mul zero_le_two x]
      simp only [halfIntBesselPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    | k + 2 =>
      have hrec := Real.besselK_add_one_sub_besselK_sub_one ((k : ℝ) + 3 / 2) hx
      rw [show ((k : ℝ) + 3 / 2) + 1 = ((k + 2 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
        show ((k : ℝ) + 3 / 2) - 1 = (k : ℝ) + 1 / 2 by ring,
        show (k : ℝ) + 3 / 2 = ((k + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring] at hrec
      have hbessel : Real.besselK (((k + 2 : ℕ) : ℝ) + 1 / 2) x = (2 * (((k + 1 : ℕ) : ℝ) + 1 / 2)
          / x) * Real.besselK (((k + 1 : ℕ) : ℝ) + 1 / 2) x + Real.besselK ((k : ℝ) + 1 / 2) x := by
        linarith
      have hx1 : x ^ (((k + 2 : ℕ) : ℝ) + 1 / 2) = x * x ^ (((k + 1 : ℕ) : ℝ) + 1 / 2) := by
        push_cast; rw [show (k : ℝ) + 2 + 1 / 2 = 1 + ((k : ℝ) + 1 + 1 / 2) by ring,
          Real.rpow_add hx, Real.rpow_one]
      have hx2 : x ^ (((k + 2 : ℕ) : ℝ) + 1 / 2) = x ^ 2 * x ^ ((k : ℝ) + 1 / 2) := by
        push_cast; rw [show (k : ℝ) + 2 + 1 / 2 = 2 + ((k : ℝ) + 1 / 2) by ring,
          Real.rpow_add hx, Real.rpow_two]
      rw [hbessel, mul_add]
      calc x ^ (((k + 2 : ℕ) : ℝ) + 1 / 2) * (2 * (((k + 1 : ℕ) : ℝ) + 1 / 2) / x *
              Real.besselK (((k + 1 : ℕ) : ℝ) + 1 / 2) x) +
            x ^ (((k + 2 : ℕ) : ℝ) + 1 / 2) * Real.besselK ((k : ℝ) + 1 / 2) x
          = (2 * (((k + 1 : ℕ) : ℝ) + 1 / 2)) * (x ^ (((k + 1 : ℕ) : ℝ) + 1 / 2) *
              Real.besselK (((k + 1 : ℕ) : ℝ) + 1 / 2) x) +
            x ^ 2 * (x ^ ((k : ℝ) + 1 / 2) * Real.besselK ((k : ℝ) + 1 / 2) x) := by
            conv_lhs => lhs; rw [hx1]
            conv_lhs => rhs; rw [hx2]
            field_simp [hx.ne']
        _ = (2 * (((k + 1 : ℕ) : ℝ) + 1 / 2)) * (Real.sqrt (Real.pi / 2) * Real.exp (-x) *
              (halfIntBesselPoly (k + 1)).eval x) + x ^ 2 * (Real.sqrt (Real.pi / 2) *
              Real.exp (-x) * (halfIntBesselPoly k).eval x) := by
            rw [ih (k + 1) (by omega), ih k (by omega)]
        _ = Real.sqrt (Real.pi / 2) * Real.exp (-x) * (halfIntBesselPoly (k + 2)).eval x := by
            simp only [halfIntBesselPoly, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; push_cast; ring

/-- Half-integer Matérn polynomial-exponential representation (`Eq. 4.9`, lines 526–530). -/
theorem exists_polynomial_maternScalarKernel1D_halfInt {τ : ℕ} (hτ : 1 ≤ τ) {l : ℝ} (hl : 0 < l) :
    ∃ p : ℝ[X], p.natDegree = τ - 1 ∧
      ∀ s t : ℝ, maternScalarKernel1D ((τ : ℝ) - 1 / 2) l s t =
        Real.exp (-Real.sqrt (2 * ((τ : ℝ) - 1 / 2)) * |s - t| / l) * p.eval (|s - t| / l) := by
  let m : ℕ := τ - 1; have hτ' : τ = m + 1 := by omega
  have hm_eq : (τ : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 := by rw [hτ']; push_cast; ring
  let ν : ℝ := (m : ℝ) + 1 / 2; have hν_pos : 0 < ν := by positivity
  let c : ℝ := 2 ^ (1 - ν) / Real.Gamma ν * Real.sqrt (Real.pi / 2)
  have hc_ne : c ≠ 0 := mul_ne_zero (div_ne_zero (Real.rpow_pos_of_pos zero_lt_two _).ne'
    (Real.Gamma_pos_of_pos hν_pos).ne') (Real.sqrt_pos.mpr (by positivity)).ne'
  let a : ℝ := Real.sqrt (2 * ν); have ha_ne : a ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let p : ℝ[X] := (Polynomial.C c * halfIntBesselPoly m).comp (Polynomial.C a * Polynomial.X)
  refine ⟨p, ?_, fun s t ↦ ?_⟩
  · have hp_def : p = (Polynomial.C c * halfIntBesselPoly m).comp (Polynomial.C a * Polynomial.X) :=
      rfl
    rw [hp_def, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul hc_ne,
      (halfIntBesselPoly_monic_and_deg m).2, Polynomial.natDegree_C_mul ha_ne,
      Polynomial.natDegree_X, mul_one]
  · rw [hm_eq]; by_cases hst : s = t
    · subst hst; simp only [sub_self, abs_zero, zero_div, mul_zero, Real.exp_zero, one_mul,
        maternScalarKernel1D_def, Real.maternProfile_zero, p, Polynomial.eval_comp,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact (halfIntBessel_prefactor_mul_eval_zero m).symm
    · have hx_pos : 0 < a * (|s - t| / l) :=
        mul_pos (Real.sqrt_pos.mpr (by positivity)) (div_pos (abs_sub_pos.mpr hst) hl)
      rw [maternScalarKernel1D_of_ne ν hl hst,
        show Real.sqrt (2 * ν) * |s - t| / l = a * (|s - t| / l) by dsimp [a]; ring,
        show -Real.sqrt (2 * ν) * |s - t| / l = -(a * (|s - t| / l)) by dsimp [a]; ring]
      simp only [p, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_assoc (2 ^ (1 - ν) / Real.Gamma ν), halfIntBessel_eq m hx_pos]; dsimp [c]; ring
end MaternKernel

/-! ### 6. Concrete Instantiations of `RKHS.ScalarDirectSum` -/
section ConcreteWitnesses
/-- Concrete instantiation of `RKHS.ScalarDirectSum` on the Kolmogorov RKHS of
`rbfGaussianKernel1D l`. -/
theorem exists_scalarDirectSum_rbfGaussianKernel1D (d : ℕ) {l : ℝ} (hl : 0 < l) :
    ∃ (Hk : Type) (_ : NormedAddCommGroup Hk) (_ : InnerProductSpace ℝ Hk) (_ : CompleteSpace Hk)
      (_ : RKHS ℝ Hk ℝ ℝ), IsScalarIdKernel (ScalarDirectSum d Hk) (rbfGaussianKernel1D l) := by
  have hk : (Matrix.of (rbfGaussianKernel1D l)).PosSemidef :=
    (isStrictlyPosDef_rbfGaussianKernel1D hl).posSemidef
  let : RKHS ℝ hk.KolmogorovSpace ℝ ℝ := hk.rkhs
  refine ⟨hk.KolmogorovSpace, inferInstance, inferInstance, inferInstance, hk.rkhs, ?_⟩
  exact (isScalarIdKernel_iff _ _).mpr fun s t ↦ by
    rw [kernel_scalarDirectSum]; simp [hk.rkhs_kernel_one]

/-- Concrete instantiation of `RKHS.ScalarDirectSum` on the Kolmogorov RKHS of
`maternScalarKernel1D ν l`. -/
theorem exists_scalarDirectSum_maternScalarKernel1D (d : ℕ) {ν l : ℝ} (hν : 0 < ν) (hl : 0 < l) :
    ∃ (Hk : Type) (_ : NormedAddCommGroup Hk) (_ : InnerProductSpace ℝ Hk) (_ : CompleteSpace Hk)
      (_ : RKHS ℝ Hk ℝ ℝ), IsScalarIdKernel (ScalarDirectSum d Hk) (maternScalarKernel1D ν l) := by
  have hk : (Matrix.of (maternScalarKernel1D ν l)).PosSemidef :=
    (isStrictlyPosDef_maternScalarKernel1D hν hl).posSemidef
  let : RKHS ℝ hk.KolmogorovSpace ℝ ℝ := hk.rkhs
  refine ⟨hk.KolmogorovSpace, inferInstance, inferInstance, inferInstance, hk.rkhs, ?_⟩
  exact (isScalarIdKernel_iff _ _).mpr fun s t ↦ by
    rw [kernel_scalarDirectSum]; simp [hk.rkhs_kernel_one]
end ConcreteWitnesses
end RKHS

end Papers.arxiv_2504_01289
