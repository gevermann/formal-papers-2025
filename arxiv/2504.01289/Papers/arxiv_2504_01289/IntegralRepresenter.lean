module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailong Guo, Haibo Li, "Derivative
   estimation by RKHS regularization for learning dynamics from time-series data",
   arXiv:2504.01289, https://arxiv.org/abs/2504.01289v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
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

public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral-Form Representer Theorem for Vector-Valued RKHS Derivative Estimation

Formalization of Section 3 of Hailong Guo and Haibo Li,
*Derivative estimation by RKHS regularization for learning dynamics from time-series data*
(`arXiv:2504.01289v1`), on the compact domain $[0, T]$ (`Set.Icc (0 : ℝ) T`, `hT : 0 ≤ T`) and
codomain $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`).

Given a vector-valued reproducing kernel Hilbert space `H` with continuous kernel `kernel H`,
point evaluation `RKHS.eval H` varies continuously on `[0, T]` and yields the bounded linear
interval-integral evaluation operator `RKHS.integralEvalCLM H hT t` (`\label{int_op}`, Eq. (3.2)),
whose Hilbert-space adjoint `RKHS.integratedKerFun H hT t` equals the Bochner interval integral of
the kernel functions (`\label{lem:functional_reproducing}`, Eq. (3.4)). Using Hilbert-space
Tikhonov regularization (`ContinuousLinearMap.tikhonovMinimizer`), we establish existence, strict
uniqueness, normal equations, and the integral-form representer theorem (`\label{repre_new}`,
Eqs. (3.5)–(3.6)), followed by the finite-dimensional block Gram reduction (`\label{ls_1}`, Eqs.
(3.7)–(3.8)), showing that every finite-dimensional minimizer—even when
the block Gram matrix is rank-deficient—induces the identical unique RKHS minimizer and differs
from any other finite-dimensional minimizer only by an element of the Gram nullspace.

## Main declarations

- **Integral evaluation operator & FTC trajectory recovery**:
  `RKHS.integralEvalCLM`, `RKHS.integralEvalCLM_def`, `RKHS.integralEvalCLM_apply`,
  `RKHS.integralEvalCLM_ofLp`, `RKHS.add_integralEvalCLM_eq_of_hasDerivWithinAt`.
- **Integrated kernel feature map & reproducing identity**:
  `RKHS.integratedKerFun`, `RKHS.integratedKerFun_def`, `RKHS.inner_integralEvalCLM_eq`,
  `RKHS.integratedKerFun_eq_intervalIntegral`, `RKHS.integratedKerFun_apply_eval`.
- **Integral-form Tikhonov regularization & representer theorem**:
  `RKHS.integralRegObjective`, `RKHS.derivEstObjective`,
  `RKHS.derivEstObjective_eq_integralRegObjective`, `RKHS.integralRegMinimizer`,
  `RKHS.derivEstMinimizer`, `RKHS.isLeast_integralRegObjective`,
  `RKHS.isLeast_derivEstObjective`, `RKHS.eq_integralRegMinimizer_of_isMinOn`,
  `RKHS.eq_derivEstMinimizer_of_isMinOn`, `RKHS.integralRegMinimizer_normal_eq`,
  `RKHS.derivEstMinimizer_normal_eq`, `RKHS.exists_and_representer_integralRegObjective`.
- **Finite-dimensional block Gram reduction**:
  `RKHS.integralBlockGram`, `RKHS.shiftedObsVec`, `RKHS.blockSlice`, `RKHS.finiteDimRegLoss`,
  `RKHS.integralEvalCLM_sum_integratedKerFun_ofLp`, `RKHS.norm_sq_sum_integratedKerFun`,
  `RKHS.posSemidef_integralBlockGram`, `RKHS.derivEstObjective_sum_integratedKerFun`,
  `RKHS.existsUnique_derivEstObjective_and_eq_of_finiteDimRegLoss`,
  `RKHS.mulVec_sub_eq_zero_of_isMinOn_finiteDimRegLoss`.

## Source correspondence

From `rkhs4dd.tex`:
- Eq. (3.1): `RKHS.derivEstObjective`,
  `RKHS.add_integralEvalCLM_eq_of_hasDerivWithinAt`.
- Eq. (3.2): `RKHS.integralEvalCLM`, `RKHS.integralEvalCLM_apply`,
  `RKHS.integralEvalCLM_ofLp`.
- Lemma 3.1 (`\label{lem:functional_reproducing}`, Eq. (3.4) `\label{L_func}`):
  `RKHS.integratedKerFun`, `RKHS.inner_integralEvalCLM_eq`,
  `RKHS.integratedKerFun_eq_intervalIntegral`, `RKHS.integratedKerFun_apply_eval`.
- Theorem 3.2 (`\label{repre_new}`, Eqs. (3.5)–(3.6) `\label{vrkhs_regu}`):
  `RKHS.integralRegObjective`, `RKHS.integralRegMinimizer`, `RKHS.isLeast_integralRegObjective`,
  `RKHS.eq_integralRegMinimizer_of_isMinOn`, `RKHS.integralRegMinimizer_normal_eq`,
  `RKHS.exists_and_representer_integralRegObjective`.
- Corollary 3.3 (Eqs. (3.7)–(3.8) `\label{ls_1}`):
  `RKHS.integralBlockGram`, `RKHS.shiftedObsVec`, `RKHS.blockSlice`, `RKHS.finiteDimRegLoss`,
  `RKHS.integralEvalCLM_sum_integratedKerFun_ofLp`, `RKHS.norm_sq_sum_integratedKerFun`,
  `RKHS.posSemidef_integralBlockGram`, `RKHS.derivEstObjective_sum_integratedKerFun`,
  `RKHS.existsUnique_derivEstObjective_and_eq_of_finiteDimRegLoss`,
  `RKHS.mulVec_sub_eq_zero_of_isMinOn_finiteDimRegLoss`.

## Formalization Notes

Formalization notes on `rkhs4dd.tex` (`arXiv:2504.01289v1`):
- In the proof of Lemma 3.1 (line 224), the kernel evaluation order is written as $K(s, t) v$
  rather than $K(t, s) v = K(s, t)^{\top} v$ (`kernel H u s v` for feature map
  $\Phi(s, v) = K(\cdot, s) v$).
- In Theorem 3.2 (lines 256, 269, 290), $N$ occasionally appears for the sample count $n$;
  the formalization uses `n : ℕ` uniformly.
- In Corollary 3.3's proof (line 328), `\cref{mat_G1}` is a typographical reference to
  `\cref{mat_vec}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter _root_.RKHS
open scoped InnerProductSpace _root_.Matrix

namespace Papers.arxiv_2504_01289

namespace RKHS

/-! ### 1. Continuous interval-integral evaluation operator -/

section IntegralEval

variable {d : ℕ} {T : ℝ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))]

/-- Bounded linear interval-integral evaluation operator
`\phi \mapsto \int_0^t \phi(s)\,\mathrm{d}s` on a vector-valued RKHS over `[0, T]`, defined by
integrating the point evaluation operator `RKHS.eval H` along `Set.projIcc 0 T hT`. -/
def integralEvalCLM (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) : H →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∫ s in (0 : ℝ)..(t : ℝ), eval H (Set.projIcc 0 T hT s)

/-- Definitional formula for `RKHS.integralEvalCLM`. -/
theorem integralEvalCLM_def (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) :
    integralEvalCLM H hT t = ∫ s in (0 : ℝ)..(t : ℝ), eval H (Set.projIcc 0 T hT s) := rfl

/-- Bundled `L²` forward operator `H →L[ℝ] PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))`
stacking `integralEvalCLM H hT (t i)` over `i : Fin n`. -/
def integralEvalProdCLM (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) :
    H →L[ℝ] PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ integralEvalCLM H hT (t i))

/-- Definitional formula for `RKHS.integralEvalProdCLM`. -/
theorem integralEvalProdCLM_def (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) :
    integralEvalProdCLM H hT t =
      (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ integralEvalCLM H hT (t i)) := rfl

@[simp, grind =]
theorem integralEvalProdCLM_apply (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (φ : H) (i : Fin n) :
    integralEvalProdCLM H hT t φ i = integralEvalCLM H hT (t i) φ := rfl

/-- Integral-form Tikhonov regularization objective with shifted targets `yTilde`:
`φ ↦ (∑ i : Fin n, ‖integralEvalCLM H hT (t i) φ - yTilde i‖ ^ 2) + lam * ‖φ‖ ^ 2`. -/
def integralRegObjective (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (yTilde : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (φ : H) : ℝ :=
  (∑ i : Fin n, ‖integralEvalCLM H hT (t i) φ - yTilde i‖ ^ 2) + lam * ‖φ‖ ^ 2

/-- Definitional formula for `RKHS.integralRegObjective`. -/
theorem integralRegObjective_def (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (yTilde : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (φ : H) :
    integralRegObjective H hT t yTilde lam φ =
      (∑ i : Fin n, ‖integralEvalCLM H hT (t i) φ - yTilde i‖ ^ 2) + lam * ‖φ‖ ^ 2 := rfl

/-- Derivative estimation Tikhonov regularization objective with initial state `x₀` and
observations `y`:
`φ ↦ (∑ i : Fin n, ‖x₀ + integralEvalCLM H hT (t i) φ - y i‖ ^ 2) + lam * ‖φ‖ ^ 2`. -/
def derivEstObjective (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (φ : H) : ℝ :=
  (∑ i : Fin n, ‖x₀ + integralEvalCLM H hT (t i) φ - y i‖ ^ 2) + lam * ‖φ‖ ^ 2

/-- Definitional formula for `RKHS.derivEstObjective`. -/
theorem derivEstObjective_def (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (φ : H) :
    derivEstObjective H hT x₀ t y lam φ =
      (∑ i : Fin n, ‖x₀ + integralEvalCLM H hT (t i) φ - y i‖ ^ 2) + lam * ‖φ‖ ^ 2 := rfl

private lemma integralEvalProdCLM_tikhonovFunctional_eq (hT : 0 ≤ T) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (yTilde : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (φ : H) :
    (integralEvalProdCLM H hT t).tikhonovFunctional (WithLp.toLp 2 yTilde) 0 lam φ =
      integralRegObjective H hT t yTilde lam φ := by
  rw [ContinuousLinearMap.tikhonovFunctional_def, integralRegObjective_def, sub_zero,
    PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, integralEvalProdCLM_apply]

variable {H} in
/-- Shifting the observations by `x₀` identifies `RKHS.derivEstObjective` with
`RKHS.integralRegObjective`. -/
theorem derivEstObjective_eq_integralRegObjective
    (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (φ : H) :
    derivEstObjective H hT x₀ t y lam φ =
      integralRegObjective H hT t (fun i ↦ y i - x₀) lam φ := by
  rw [derivEstObjective_def, integralRegObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show x₀ + integralEvalCLM H hT (t i) φ - y i =
    integralEvalCLM H hT (t i) φ - (y i - x₀) by abel]

end IntegralEval

section IntegralEvalContinuous

variable {d : ℕ} {T : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))]

private lemma continuous_eval_projIcc
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) :
    Continuous (fun s : ℝ ↦ eval H (Set.projIcc 0 T hT s)) :=
  ((continuous_kernel_iff_continuous_eval H).mp hK).comp continuous_projIcc

private lemma intervalIntegrable_eval_projIcc
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ eval H (Set.projIcc 0 T hT s)) volume a b :=
  (continuous_eval_projIcc hK hT).intervalIntegrable a b

private lemma intervalIntegrable_iccExtend
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (φ : H) (a b : ℝ) :
    IntervalIntegrable (Set.IccExtend hT φ) volume a b :=
  ((continuous_of_continuous_kernel hK φ).Icc_extend').intervalIntegrable a b

/-- Applying `RKHS.integralEvalCLM H hT t` to `φ : H` yields the Bochner interval integral
`∫ s in (0 : ℝ)..(t : ℝ), Set.IccExtend hT φ s` when `kernel H` is continuous. -/
theorem integralEvalCLM_apply
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) (φ : H) :
    integralEvalCLM H hT t φ = ∫ s in (0 : ℝ)..(t : ℝ), Set.IccExtend hT φ s := by
  rw [integralEvalCLM_def,
    ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_eval_projIcc hK hT 0 (t : ℝ)) φ]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [eval_apply]
  rfl

/-- Componentwise coordinate representation of `RKHS.integralEvalCLM`: for every coordinate
`r : Fin d`, `(integralEvalCLM H hT t φ).ofLp r` equals the scalar interval integral of
`(Set.IccExtend hT φ s).ofLp r`. -/
theorem integralEvalCLM_ofLp
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) (φ : H) (r : Fin d) :
    (integralEvalCLM H hT t φ).ofLp r =
      ∫ s in (0 : ℝ)..(t : ℝ), (Set.IccExtend hT φ s).ofLp r := by
  rw [integralEvalCLM_apply hK hT t φ]
  have hcomm := (EuclideanSpace.proj (ι := Fin d) (𝕜 := ℝ) r).intervalIntegral_comp_comm
    (intervalIntegrable_iccExtend hK hT φ 0 (t : ℝ))
  exact hcomm.symm

/-- Fundamental theorem of calculus trajectory recovery: if `x : ℝ → EuclideanSpace ℝ (Fin d)`
satisfies `x 0 = x₀` and has derivative `φ s` within `Set.Icc 0 T` at every `s : Set.Icc 0 T`,
then `x₀ + integralEvalCLM H hT t φ = x (t : ℝ)`. -/
theorem add_integralEvalCLM_eq_of_hasDerivWithinAt
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) (φ : H)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x 0 = x₀)
    (hxderiv : ∀ s : Set.Icc (0 : ℝ) T, HasDerivWithinAt x (φ s) (Set.Icc (0 : ℝ) T) (s : ℝ)) :
    x₀ + integralEvalCLM H hT t φ = x (t : ℝ) := by
  have hcont_Icc : ContinuousOn x (Set.Icc 0 T) := fun s hs ↦
    (hxderiv ⟨s, hs⟩).continuousWithinAt
  have hcont : ContinuousOn x (Set.Icc 0 (t : ℝ)) :=
    hcont_Icc.mono (Set.Icc_subset_Icc_right t.2.2)
  have hderiv : ∀ s ∈ Set.Ioo 0 (t : ℝ),
      HasDerivWithinAt x (Set.IccExtend hT φ s) (Set.Ioi s) s := by
    intro s hs
    have hs_IooT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le t.2.2⟩
    have hs_IccT : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs_IooT
    have hnhds : Set.Icc 0 T ∈ nhds s :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs_IooT) Set.Ioo_subset_Icc_self
    have hd : HasDerivAt x (φ ⟨s, hs_IccT⟩) s :=
      (hxderiv ⟨s, hs_IccT⟩).hasDerivAt hnhds
    rw [Set.IccExtend_of_mem hT φ hs_IccT]
    exact hd.hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2.1 hcont hderiv
    (intervalIntegrable_iccExtend hK hT φ 0 (t : ℝ))
  rw [integralEvalCLM_apply hK hT t φ, hftc, hx₀, add_sub_cancel]

end IntegralEvalContinuous

/-! ### 2. Integrated kernel feature map and functional reproducing property -/

section IntegratedKerFun

variable {d : ℕ} {T : ℝ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))]

/-- Integrated kernel feature map `EuclideanSpace ℝ (Fin d) →L[ℝ] H`, defined as the
Hilbert-space adjoint of `RKHS.integralEvalCLM H hT t`. -/
def integratedKerFun (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) : EuclideanSpace ℝ (Fin d) →L[ℝ] H :=
  (integralEvalCLM H hT t).adjoint

/-- Definitional formula for `RKHS.integratedKerFun`. -/
theorem integratedKerFun_def (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) :
    integratedKerFun H hT t = (integralEvalCLM H hT t).adjoint := rfl

variable {H}

/-- Right adjoint reproducing identity:
`⟪φ, integratedKerFun H hT t v⟫_ℝ = ⟪integralEvalCLM H hT t φ, v⟫_ℝ`. -/
@[simp, grind =]
theorem inner_integratedKerFun_right (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T)
    (φ : H) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪φ, integratedKerFun H hT t v⟫_ℝ = ⟪integralEvalCLM H hT t φ, v⟫_ℝ := by
  rw [integratedKerFun_def, ContinuousLinearMap.adjoint_inner_right]

/-- Left adjoint reproducing identity:
`⟪integratedKerFun H hT t v, φ⟫_ℝ = ⟪v, integralEvalCLM H hT t φ⟫_ℝ`. -/
@[simp, grind =]
theorem inner_integratedKerFun_left (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T)
    (v : EuclideanSpace ℝ (Fin d)) (φ : H) :
    ⟪integratedKerFun H hT t v, φ⟫_ℝ = ⟪v, integralEvalCLM H hT t φ⟫_ℝ := by
  rw [integratedKerFun_def, ContinuousLinearMap.adjoint_inner_left]

/-- Functional reproducing identity:
`⟪integralEvalCLM H hT t φ, v⟫_ℝ = ⟪φ, integratedKerFun H hT t v⟫_ℝ`. -/
theorem inner_integralEvalCLM_eq (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T)
    (φ : H) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪integralEvalCLM H hT t φ, v⟫_ℝ = ⟪φ, integratedKerFun H hT t v⟫_ℝ :=
  (inner_integratedKerFun_right hT t φ v).symm

private lemma continuous_kerFun_projIcc
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s : ℝ ↦ kerFun H (Set.projIcc 0 T hT s) v) :=
  (((continuous_kernel_iff_continuous_kerFun H).mp hK).comp continuous_projIcc).clm_apply
    continuous_const

private lemma intervalIntegrable_kerFun_projIcc
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (v : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ kerFun H (Set.projIcc 0 T hT s) v) volume a b :=
  (continuous_kerFun_projIcc hK hT v).intervalIntegrable a b

/-- Bochner integral representation in `H`: when `kernel H` is continuous,
`integratedKerFun H hT t v` equals the interval integral of `kerFun H (Set.projIcc 0 T hT s) v`. -/
theorem integratedKerFun_eq_intervalIntegral
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) (v : EuclideanSpace ℝ (Fin d)) :
    integratedKerFun H hT t v =
      ∫ s in (0 : ℝ)..(t : ℝ), kerFun H (Set.projIcc 0 T hT s) v := by
  refine ext_inner_left ℝ fun φ ↦ ?_
  rw [inner_integratedKerFun_right, integralEvalCLM_apply hK hT t φ, real_inner_comm]
  have h1 := (innerSL ℝ v).intervalIntegral_comp_comm
    (intervalIntegrable_iccExtend hK hT φ 0 (t : ℝ))
  have h2 := (innerSL ℝ φ).intervalIntegral_comp_comm
    (intervalIntegrable_kerFun_projIcc hK hT v 0 (t : ℝ))
  simp only [innerSL_apply_apply] at h1 h2
  rw [← h1, ← h2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [inner_kerFun, real_inner_comm]
  rfl

/-- Pointwise evaluation formula for `RKHS.integratedKerFun`: for every `u : Set.Icc 0 T`,
`(integratedKerFun H hT t v) u = ∫ s in (0 : ℝ)..(t : ℝ), kernel H u (Set.projIcc 0 T hT s) v`. -/
theorem integratedKerFun_apply_eval
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) (v : EuclideanSpace ℝ (Fin d)) (u : Set.Icc (0 : ℝ) T) :
    (integratedKerFun H hT t v) u =
      ∫ s in (0 : ℝ)..(t : ℝ), kernel H u (Set.projIcc 0 T hT s) v := by
  rw [integratedKerFun_eq_intervalIntegral hK hT t v, ← eval_apply (H := H) u]
  have hcomm := (eval H u).intervalIntegral_comp_comm
    (intervalIntegrable_kerFun_projIcc hK hT v 0 (t : ℝ))
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [eval_apply, kerFun_apply]

end IntegratedKerFun

/-! ### 3. Integral-form Tikhonov regularization and representer theorem -/

section Representer

variable {d : ℕ} {T : ℝ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))]

private lemma integralEvalProdCLM_adjoint_apply (hT : 0 ≤ T) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T)
    (z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))) :
    (integralEvalProdCLM H hT t).adjoint z = ∑ i : Fin n, integratedKerFun H hT (t i) (z i) := by
  refine ext_inner_left ℝ fun φ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integralEvalProdCLM_apply, inner_integralEvalCLM_eq]

/-- Unique global minimizer of `RKHS.integralRegObjective H hT t yTilde lam` for `0 < lam`,
constructed via `ContinuousLinearMap.tikhonovMinimizer`. -/
def integralRegMinimizer (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (yTilde : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) : H :=
  (integralEvalProdCLM H hT t).tikhonovMinimizer hlam (WithLp.toLp 2 yTilde) 0

/-- Definitional formula for `RKHS.integralRegMinimizer`. -/
theorem integralRegMinimizer_def (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (yTilde : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    integralRegMinimizer H hT t yTilde hlam =
      (integralEvalProdCLM H hT t).tikhonovMinimizer hlam (WithLp.toLp 2 yTilde) 0 := rfl

/-- Unique global minimizer of `RKHS.derivEstObjective H hT x₀ t y lam` for `0 < lam`. -/
def derivEstMinimizer (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) : H :=
  integralRegMinimizer H hT t (fun i ↦ y i - x₀) hlam

/-- Definitional formula for `RKHS.derivEstMinimizer`. -/
theorem derivEstMinimizer_def (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    derivEstMinimizer H hT x₀ t y hlam =
      integralRegMinimizer H hT t (fun i ↦ y i - x₀) hlam := rfl

/-- `RKHS.integralRegMinimizer` achieves the global minimum (`IsLeast`) of
`RKHS.integralRegObjective H hT t yTilde lam` for `0 < lam`. -/
theorem isLeast_integralRegObjective (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (yTilde : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (integralRegObjective H hT t yTilde lam))
      (integralRegObjective H hT t yTilde lam (integralRegMinimizer H hT t yTilde hlam)) := by
  have hleast := (integralEvalProdCLM H hT t).isLeast_tikhonovFunctional hlam
    (WithLp.toLp 2 yTilde) 0
  have hfun : (integralEvalProdCLM H hT t).tikhonovFunctional (WithLp.toLp 2 yTilde) 0 lam =
      integralRegObjective H hT t yTilde lam :=
    funext (integralEvalProdCLM_tikhonovFunctional_eq H hT t yTilde lam)
  rw [hfun] at hleast
  exact hleast

/-- `RKHS.derivEstMinimizer` achieves the global minimum (`IsLeast`) of
`RKHS.derivEstObjective H hT x₀ t y lam` for `0 < lam`. -/
theorem isLeast_derivEstObjective (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (derivEstObjective H hT x₀ t y lam))
      (derivEstObjective H hT x₀ t y lam (derivEstMinimizer H hT x₀ t y hlam)) := by
  have hfun : derivEstObjective H hT x₀ t y lam =
      integralRegObjective H hT t (fun i ↦ y i - x₀) lam :=
    funext (derivEstObjective_eq_integralRegObjective hT x₀ t y lam)
  rw [hfun, derivEstMinimizer_def]
  exact isLeast_integralRegObjective H hT t (fun i ↦ y i - x₀) hlam

variable {H} in
/-- Strict optimality of `RKHS.integralRegMinimizer`: any `φ` different from the minimizer
strictly increases `RKHS.integralRegObjective`. -/
theorem integralRegObjective_lt_of_ne_integralRegMinimizer
    (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (yTilde : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) {φ : H}
    (hφ : φ ≠ integralRegMinimizer H hT t yTilde hlam) :
    integralRegObjective H hT t yTilde lam (integralRegMinimizer H hT t yTilde hlam) <
      integralRegObjective H hT t yTilde lam φ := by
  have hlt := (integralEvalProdCLM H hT t).tikhonovFunctional_lt_of_ne_tikhonovMinimizer hlam
    (WithLp.toLp 2 yTilde) 0 hφ
  rwa [integralEvalProdCLM_tikhonovFunctional_eq, integralEvalProdCLM_tikhonovFunctional_eq] at hlt

variable {H} in
/-- Strict optimality of `RKHS.derivEstMinimizer`: any `φ` different from the minimizer
strictly increases `RKHS.derivEstObjective`. -/
theorem derivEstObjective_lt_of_ne_derivEstMinimizer
    (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) {φ : H}
    (hφ : φ ≠ derivEstMinimizer H hT x₀ t y hlam) :
    derivEstObjective H hT x₀ t y lam (derivEstMinimizer H hT x₀ t y hlam) <
      derivEstObjective H hT x₀ t y lam φ := by
  rw [derivEstObjective_eq_integralRegObjective, derivEstObjective_eq_integralRegObjective,
    derivEstMinimizer_def]
  exact integralRegObjective_lt_of_ne_integralRegMinimizer hT t (fun i ↦ y i - x₀) hlam hφ

variable {H} in
/-- Uniqueness of minimizers of `RKHS.integralRegObjective` on `Set.univ` for `0 < lam`. -/
theorem eq_integralRegMinimizer_of_isMinOn
    (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (yTilde : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) {φ : H}
    (hmin : IsMinOn (integralRegObjective H hT t yTilde lam) Set.univ φ) :
    φ = integralRegMinimizer H hT t yTilde hlam := by
  by_contra hne
  have hlt := integralRegObjective_lt_of_ne_integralRegMinimizer hT t yTilde hlam hne
  have hle : integralRegObjective H hT t yTilde lam φ ≤
      integralRegObjective H hT t yTilde lam (integralRegMinimizer H hT t yTilde hlam) :=
    hmin (Set.mem_univ _)
  exact not_lt_of_ge hle hlt

variable {H} in
/-- Uniqueness of minimizers of `RKHS.derivEstObjective` on `Set.univ` for `0 < lam`. -/
theorem eq_derivEstMinimizer_of_isMinOn
    (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) {φ : H}
    (hmin : IsMinOn (derivEstObjective H hT x₀ t y lam) Set.univ φ) :
    φ = derivEstMinimizer H hT x₀ t y hlam := by
  rw [derivEstMinimizer_def]
  refine eq_integralRegMinimizer_of_isMinOn hT t (fun i ↦ y i - x₀) hlam ?_
  intro ψ hψ
  simpa only [← derivEstObjective_eq_integralRegObjective] using hmin hψ

/-- Existence and uniqueness of the minimizer of `RKHS.integralRegObjective` on `Set.univ`
for `0 < lam`. -/
theorem existsUnique_isMinOn_integralRegObjective (hT : 0 ≤ T) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (yTilde : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! φStar : H, IsMinOn (integralRegObjective H hT t yTilde lam) Set.univ φStar := by
  refine ⟨integralRegMinimizer H hT t yTilde hlam, fun φ _ ↦ ?_,
    fun φ hmin ↦ eq_integralRegMinimizer_of_isMinOn hT t yTilde hlam hmin⟩
  exact (isLeast_integralRegObjective H hT t yTilde hlam).2 ⟨φ, rfl⟩

/-- Existence and uniqueness of the minimizer of `RKHS.derivEstObjective` on `Set.univ`
for `0 < lam`. -/
theorem existsUnique_isMinOn_derivEstObjective (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! φStar : H, IsMinOn (derivEstObjective H hT x₀ t y lam) Set.univ φStar := by
  refine ⟨derivEstMinimizer H hT x₀ t y hlam, fun φ _ ↦ ?_,
    fun φ hmin ↦ eq_derivEstMinimizer_of_isMinOn hT x₀ t y hlam hmin⟩
  exact (isLeast_derivEstObjective H hT x₀ t y hlam).2 ⟨φ, rfl⟩

/-- Hilbert-space normal equation for `RKHS.integralRegMinimizer`:
`(∑ i : Fin n, integratedKerFun H hT (t i) (integralEvalCLM H hT (t i) φStar)) + lam • φStar =
  ∑ i : Fin n, integratedKerFun H hT (t i) (yTilde i)`. -/
theorem integralRegMinimizer_normal_eq (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (yTilde : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    (∑ i : Fin n, integratedKerFun H hT (t i)
        (integralEvalCLM H hT (t i) (integralRegMinimizer H hT t yTilde hlam))) +
        lam • integralRegMinimizer H hT t yTilde hlam =
      ∑ i : Fin n, integratedKerFun H hT (t i) (yTilde i) := by
  have hnorm := (integralEvalProdCLM H hT t).tikhonovMinimizer_normal_eq hlam
    (WithLp.toLp 2 yTilde) 0
  rw [smul_zero, add_zero, integralEvalProdCLM_adjoint_apply, integralEvalProdCLM_adjoint_apply]
    at hnorm
  simpa only [integralRegMinimizer_def, integralEvalProdCLM_apply, PiLp.toLp_apply] using hnorm

/-- Hilbert-space normal equation for `RKHS.derivEstMinimizer`:
`(∑ i : Fin n, integratedKerFun H hT (t i) (integralEvalCLM H hT (t i) φStar)) + lam • φStar =
  ∑ i : Fin n, integratedKerFun H hT (t i) (y i - x₀)`. -/
theorem derivEstMinimizer_normal_eq (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    (∑ i : Fin n, integratedKerFun H hT (t i)
        (integralEvalCLM H hT (t i) (derivEstMinimizer H hT x₀ t y hlam))) +
        lam • derivEstMinimizer H hT x₀ t y hlam =
      ∑ i : Fin n, integratedKerFun H hT (t i) (y i - x₀) :=
  integralRegMinimizer_normal_eq H hT t (fun i ↦ y i - x₀) hlam

/-- Explicit representer expansion of `RKHS.integralRegMinimizer` with residual coefficients
`v i = lam⁻¹ • (yTilde i - integralEvalCLM H hT (t i) φStar)`. -/
theorem eq_sum_integratedKerFun_integralRegMinimizer (hT : 0 ≤ T) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (yTilde : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    integralRegMinimizer H hT t yTilde hlam =
      ∑ i : Fin n, integratedKerFun H hT (t i)
        (lam⁻¹ • (yTilde i - integralEvalCLM H hT (t i)
          (integralRegMinimizer H hT t yTilde hlam))) := by
  set φStar := integralRegMinimizer H hT t yTilde hlam
  have hnorm := integralRegMinimizer_normal_eq H hT t yTilde hlam
  have hsmul : lam • φStar =
      ∑ i : Fin n, integratedKerFun H hT (t i) (yTilde i - integralEvalCLM H hT (t i) φStar) := by
    have hsub := eq_sub_of_add_eq' hnorm
    rw [hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_sub]
  calc
    φStar = lam⁻¹ • (lam • φStar) := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    _ = lam⁻¹ • ∑ i : Fin n,
          integratedKerFun H hT (t i) (yTilde i - integralEvalCLM H hT (t i) φStar) := by
        rw [hsmul]
    _ = ∑ i : Fin n, integratedKerFun H hT (t i)
          (lam⁻¹ • (yTilde i - integralEvalCLM H hT (t i) φStar)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← map_smul]

/-- Explicit representer expansion of `RKHS.derivEstMinimizer` with residual coefficients
`v i = lam⁻¹ • (y i - x₀ - integralEvalCLM H hT (t i) φStar)`. -/
theorem eq_sum_integratedKerFun_derivEstMinimizer (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    derivEstMinimizer H hT x₀ t y hlam =
      ∑ i : Fin n, integratedKerFun H hT (t i)
        (lam⁻¹ • (y i - x₀ - integralEvalCLM H hT (t i)
          (derivEstMinimizer H hT x₀ t y hlam))) :=
  eq_sum_integratedKerFun_integralRegMinimizer H hT t (fun i ↦ y i - x₀) hlam

variable {H} in
/-- Integral-kernel representer expansion: under kernel continuity `hK`, any minimizer `φStar` of
`RKHS.integralRegObjective` expands as a finite sum of interval integrals of `kerFun`. -/
theorem eq_sum_intervalIntegral_kerFun_of_isMinOn
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (yTilde : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) {φStar : H}
    (hmin : IsMinOn (integralRegObjective H hT t yTilde lam) Set.univ φStar) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin d),
      φStar = ∑ i : Fin n, ∫ s in (0 : ℝ)..(t i : ℝ), kerFun H (Set.projIcc 0 T hT s) (v i) := by
  have heq : φStar = integralRegMinimizer H hT t yTilde hlam :=
    eq_integralRegMinimizer_of_isMinOn hT t yTilde hlam hmin
  refine ⟨fun i ↦ lam⁻¹ • (yTilde i - integralEvalCLM H hT (t i)
    (integralRegMinimizer H hT t yTilde hlam)), ?_⟩
  conv_lhs => rw [heq, eq_sum_integratedKerFun_integralRegMinimizer H hT t yTilde hlam]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integratedKerFun_eq_intervalIntegral hK hT (t i)]

variable {H} in
/-- **Integral-form representer theorem**: for a continuous reproducing kernel `kernel H` and
`0 < lam`, `RKHS.integralRegObjective H hT t yTilde lam` admits a global minimizer on `Set.univ`,
and every global minimizer `φStar` has the finite expansion
`φStar = ∑ i : Fin n, integratedKerFun H hT (t i) (v i)` for some coefficient vectors
`v : Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem exists_and_representer_integralRegObjective
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (yTilde : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    (∃ φStar : H, IsMinOn (integralRegObjective H hT t yTilde lam) Set.univ φStar) ∧
      ∀ φStar : H, IsMinOn (integralRegObjective H hT t yTilde lam) Set.univ φStar →
        ∃ v : Fin n → EuclideanSpace ℝ (Fin d),
          φStar = ∑ i : Fin n, integratedKerFun H hT (t i) (v i) := by
  refine ⟨?_, fun φStar hmin ↦ ?_⟩
  · obtain ⟨φStar, hmin, _⟩ := existsUnique_isMinOn_integralRegObjective H hT t yTilde hlam
    exact ⟨φStar, hmin⟩
  · obtain ⟨v, hv⟩ := eq_sum_intervalIntegral_kerFun_of_isMinOn hK hT t yTilde hlam hmin
    refine ⟨v, hv.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
    exact (integratedKerFun_eq_intervalIntegral hK hT (t i) (v i)).symm

end Representer

/-! ### 4. Finite-dimensional block Gram reduction and rank-deficient uniqueness -/

section FiniteDimReduction

variable {d : ℕ} {T : ℝ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))]

/-- Block Gram matrix `G : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ` with `(p, q)` entry
`∫ s in 0..(t p.1), ∫ u in 0..(t q.1), (kernel H (projIcc s) (projIcc u) e_{q.2}).ofLp p.2`. -/
def integralBlockGram (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun p q ↦
    ∫ s in (0 : ℝ)..(t p.1 : ℝ), ∫ u in (0 : ℝ)..(t q.1 : ℝ),
      (kernel H (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT u)
        (EuclideanSpace.single q.2 1)).ofLp p.2

/-- Definitional formula for `RKHS.integralBlockGram`. -/
theorem integralBlockGram_def (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) :
    integralBlockGram H hT t =
      Matrix.of fun p q ↦
        ∫ s in (0 : ℝ)..(t p.1 : ℝ), ∫ u in (0 : ℝ)..(t q.1 : ℝ),
          (kernel H (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT u)
            (EuclideanSpace.single q.2 1)).ofLp p.2 := rfl

@[simp, grind =]
theorem integralBlockGram_apply (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T)
    (p q : Fin n × Fin d) :
    integralBlockGram H hT t p q =
      ∫ s in (0 : ℝ)..(t p.1 : ℝ), ∫ u in (0 : ℝ)..(t q.1 : ℝ),
        (kernel H (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT u)
          (EuclideanSpace.single q.2 1)).ofLp p.2 := rfl

end FiniteDimReduction

section BlockHelpers

/-- Flattened shifted observation vector `(y i - x₀)_{i}` indexed by `Fin n × Fin d`. -/
def shiftedObsVec {d n : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n × Fin d → ℝ :=
  fun p ↦ (y p.1 - x₀).ofLp p.2

/-- Definitional formula for `RKHS.shiftedObsVec`. -/
theorem shiftedObsVec_def {d n : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    shiftedObsVec x₀ y = fun p ↦ (y p.1 - x₀).ofLp p.2 := rfl

@[simp, grind =]
theorem shiftedObsVec_apply {d n : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (p : Fin n × Fin d) :
    shiftedObsVec x₀ y p = (y p.1 - x₀).ofLp p.2 := rfl

/-- Extract the `i`-th `ℝ^d` block `WithLp.toLp 2 (fun r ↦ v (i, r))` from a flattened
coefficient vector `v : Fin n × Fin d → ℝ`. -/
def blockSlice {d n : ℕ} (v : Fin n × Fin d → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r ↦ v (i, r)

/-- Definitional formula for `RKHS.blockSlice`. -/
theorem blockSlice_def {d n : ℕ} (v : Fin n × Fin d → ℝ) (i : Fin n) :
    blockSlice v i = WithLp.toLp 2 fun r ↦ v (i, r) := rfl

@[simp, grind =]
theorem blockSlice_apply {d n : ℕ} (v : Fin n × Fin d → ℝ) (i : Fin n) (r : Fin d) :
    (blockSlice v i).ofLp r = v (i, r) := rfl

private lemma blockSlice_eq_sum {d n : ℕ} (v : Fin n × Fin d → ℝ) (j : Fin n) :
    blockSlice v j = ∑ k : Fin d, v (j, k) • EuclideanSpace.single k (1 : ℝ) := by
  ext r
  change (EuclideanSpace.proj (ι := Fin d) (𝕜 := ℝ) r) (blockSlice v j) =
    (EuclideanSpace.proj (ι := Fin d) (𝕜 := ℝ) r)
      (∑ k : Fin d, v (j, k) • EuclideanSpace.single k (1 : ℝ))
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, EuclideanSpace.coe_proj, PiLp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

/-- Finite-dimensional regularized least-squares objective
`v ↦ ‖WithLp.toLp 2 (G *ᵥ v - b)‖ ^ 2 + lam * (v ⬝ᵥ (G *ᵥ v))`. -/
def finiteDimRegLoss {m : Type*} [Fintype m] (G : Matrix m m ℝ) (b : m → ℝ)
    (lam : ℝ) (v : m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (G *ᵥ v - b)‖ ^ 2 + lam * (v ⬝ᵥ (G *ᵥ v))

/-- Definitional formula for `RKHS.finiteDimRegLoss`. -/
theorem finiteDimRegLoss_def {m : Type*} [Fintype m] (G : Matrix m m ℝ) (b : m → ℝ)
    (lam : ℝ) (v : m → ℝ) :
    finiteDimRegLoss G b lam v = ‖WithLp.toLp 2 (G *ᵥ v - b)‖ ^ 2 + lam * (v ⬝ᵥ (G *ᵥ v)) := rfl

@[simp, grind =]
theorem finiteDimRegLoss_zero_param {m : Type*} [Fintype m] (G : Matrix m m ℝ) (b : m → ℝ)
    (v : m → ℝ) :
    finiteDimRegLoss G b 0 v = ‖WithLp.toLp 2 (G *ᵥ v - b)‖ ^ 2 := by
  simp [finiteDimRegLoss_def]

end BlockHelpers

section CorollaryReduction

variable {d : ℕ} {T : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))]

private lemma integralEvalCLM_integratedKerFun_ofLp
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (x₁ x₂ : Set.Icc (0 : ℝ) T) (w : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (integralEvalCLM H hT x₁ (integratedKerFun H hT x₂ w)).ofLp r =
      ∫ s in (0 : ℝ)..(x₁ : ℝ), ∫ u in (0 : ℝ)..(x₂ : ℝ),
        (kernel H (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT u) w).ofLp r := by
  rw [integralEvalCLM_ofLp hK hT x₁ (integratedKerFun H hT x₂ w) r]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change ((integratedKerFun H hT x₂ w) (Set.projIcc 0 T hT s)).ofLp r = _
  rw [integratedKerFun_apply_eval hK hT x₂ w (Set.projIcc 0 T hT s)]
  have hcont : Continuous (fun u : ℝ ↦
      kernel H (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT u) w) :=
    (hK.comp (continuous_const.prodMk (continuous_projIcc (h := hT)))).clm_apply continuous_const
  have hint : IntervalIntegrable (fun u : ℝ ↦
      kernel H (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT u) w) volume 0 (x₂ : ℝ) :=
    hcont.intervalIntegrable 0 (x₂ : ℝ)
  have hcomm := (EuclideanSpace.proj (ι := Fin d) (𝕜 := ℝ) r).intervalIntegral_comp_comm hint
  exact hcomm.symm

private lemma integralBlockGram_apply_eq_inner
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) (p q : Fin n × Fin d) :
    integralBlockGram H hT t p q =
      ⟪integratedKerFun H hT (t q.1) (EuclideanSpace.single q.2 1),
        integratedKerFun H hT (t p.1) (EuclideanSpace.single p.2 1)⟫_ℝ := by
  rw [integralBlockGram_apply, ← integralEvalCLM_integratedKerFun_ofLp hK hT (t p.1) (t q.1),
    ← inner_integralEvalCLM_eq, EuclideanSpace.inner_single_right]
  simp only [one_mul, RCLike.conj_to_real]

/-- Applying the integral evaluation operator to a finite synthesis
`∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j)` yields the matrix-vector product
`(integralBlockGram H hT t *ᵥ v)` componentwise. -/
theorem integralEvalCLM_sum_integratedKerFun_ofLp
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) (v : Fin n × Fin d → ℝ)
    (i : Fin n) (r : Fin d) :
    (integralEvalCLM H hT (t i)
        (∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j))).ofLp r =
      (integralBlockGram H hT t *ᵥ v) (i, r) := by
  have hlin :
      integralEvalCLM H hT (t i)
          (∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j)) =
        ∑ j : Fin n, ∑ k : Fin d,
          v (j, k) • integralEvalCLM H hT (t i)
            (integratedKerFun H hT (t j) (EuclideanSpace.single k 1)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockSlice_eq_sum v j, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul]
  rw [hlin]
  change (EuclideanSpace.proj (ι := Fin d) (𝕜 := ℝ) r)
      (∑ j : Fin n, ∑ k : Fin d,
        v (j, k) • integralEvalCLM H hT (t i)
          (integratedKerFun H hT (t j) (EuclideanSpace.single k 1))) =
    (integralBlockGram H hT t *ᵥ v) (i, r)
  simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.coe_proj]
  change ∑ j : Fin n, ∑ k : Fin d, v (j, k) *
      (integralEvalCLM H hT (t i)
        (integratedKerFun H hT (t j) (EuclideanSpace.single k 1))).ofLp r =
    (integralBlockGram H hT t *ᵥ v) (i, r)
  simp_rw [integralEvalCLM_integratedKerFun_ofLp hK hT (t i) (t _) (EuclideanSpace.single _ 1) r,
    ← integralBlockGram_apply H hT t (i, r) (_, _), mul_comm (v _)]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Quadratic norm identity for the synthesized RKHS vector:
`‖∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j)‖ ^ 2 =
  v ⬝ᵥ (integralBlockGram H hT t *ᵥ v)`. -/
theorem norm_sq_sum_integratedKerFun
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) (v : Fin n × Fin d → ℝ) :
    ‖∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j)‖ ^ 2 =
      v ⬝ᵥ (integralBlockGram H hT t *ᵥ v) := by
  set φ : H := ∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j)
  rw [← real_inner_self_eq_norm_sq φ]
  change ⟪∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j), φ⟫_ℝ =
    v ⬝ᵥ (integralBlockGram H hT t *ᵥ v)
  rw [sum_inner]
  have hterm : ∀ j : Fin n,
      ⟪integratedKerFun H hT (t j) (blockSlice v j), φ⟫_ℝ =
        ∑ r : Fin d, v (j, r) * (integralBlockGram H hT t *ᵥ v) (j, r) := fun j ↦ by
    rw [inner_integratedKerFun_left, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm, blockSlice_apply]
    have heval := integralEvalCLM_sum_integratedKerFun_ofLp hK hT t v j r
    exact congrArg (v (j, r) * ·) heval
  simp_rw [hterm]
  rw [dotProduct, Fintype.sum_prod_type]

/-- The block Gram matrix `RKHS.integralBlockGram H hT t` is symmetric positive semidefinite
when `kernel H` is continuous. -/
theorem posSemidef_integralBlockGram
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) :
    (integralBlockGram H hT t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial,
      integralBlockGram_apply_eq_inner hK hT t]
    exact real_inner_comm _ _
  · simp only [star_trivial, ← norm_sq_sum_integratedKerFun hK hT t v]
    exact sq_nonneg _

/-- Exact identification of `RKHS.derivEstObjective` on synthesized RKHS elements with the
finite-dimensional regularized least-squares loss `RKHS.finiteDimRegLoss`. -/
theorem derivEstObjective_sum_integratedKerFun
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (v : Fin n × Fin d → ℝ) :
    derivEstObjective H hT x₀ t y lam
        (∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j)) =
      finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam v := by
  rw [derivEstObjective_eq_integralRegObjective, integralRegObjective_def, finiteDimRegLoss_def,
    norm_sq_sum_integratedKerFun hK hT t v, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change ((integralEvalCLM H hT (t i)
      (∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j))).ofLp r -
    (y i - x₀).ofLp r) ^ 2 =
    ((integralBlockGram H hT t *ᵥ v) (i, r) - shiftedObsVec x₀ y (i, r)) ^ 2
  rw [integralEvalCLM_sum_integratedKerFun_ofLp hK hT t v i r, shiftedObsVec_apply]

/-- **Finite-dimensional reduction and rank-deficient uniqueness**: for `0 < lam` and a
continuous kernel `kernel H`:
1. `RKHS.derivEstObjective` admits a unique global minimizer `φStar` (`RKHS.derivEstMinimizer`);
2. `RKHS.finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam` admits at least
   one global minimizer `v : Fin n × Fin d → ℝ`;
3. Every global minimizer `v` of `RKHS.finiteDimRegLoss` synthesizes the identical unique RKHS
   minimizer `derivEstMinimizer H hT x₀ t y hlam`. -/
theorem existsUnique_derivEstObjective_and_eq_of_finiteDimRegLoss
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    (∃! φStar : H, IsMinOn (derivEstObjective H hT x₀ t y lam) Set.univ φStar) ∧
    (∃ v : Fin n × Fin d → ℝ,
      IsMinOn (finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam)
        Set.univ v) ∧
    (∀ v : Fin n × Fin d → ℝ,
      IsMinOn (finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam)
        Set.univ v →
      ∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j) =
        derivEstMinimizer H hT x₀ t y hlam) := by
  set φStar := derivEstMinimizer H hT x₀ t y hlam
  let u : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ lam⁻¹ • (y i - x₀ - integralEvalCLM H hT (t i) φStar)
  let v₀ : Fin n × Fin d → ℝ := fun p ↦ (u p.1).ofLp p.2
  have hv₀_slice : ∀ j : Fin n, blockSlice v₀ j = u j := fun j ↦ by
    ext r
    rfl
  have hv₀_synth : ∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v₀ j) = φStar := by
    simp_rw [hv₀_slice]
    exact (eq_sum_integratedKerFun_derivEstMinimizer H hT x₀ t y hlam).symm
  have hφ_least : ∀ ψ : H, derivEstObjective H hT x₀ t y lam φStar ≤
      derivEstObjective H hT x₀ t y lam ψ := fun ψ ↦
    (isLeast_derivEstObjective H hT x₀ t y hlam).2 ⟨ψ, rfl⟩
  have hv₀_min : IsMinOn (finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam)
      Set.univ v₀ := by
    rw [isMinOn_univ_iff]
    intro v
    rw [← derivEstObjective_sum_integratedKerFun hK hT x₀ t y lam v₀,
      ← derivEstObjective_sum_integratedKerFun hK hT x₀ t y lam v, hv₀_synth]
    exact hφ_least _
  refine ⟨existsUnique_isMinOn_derivEstObjective H hT x₀ t y hlam, ⟨v₀, hv₀_min⟩,
    fun v hv ↦ ?_⟩
  refine eq_derivEstMinimizer_of_isMinOn hT x₀ t y hlam fun ψ _ ↦ ?_
  calc
    derivEstObjective H hT x₀ t y lam
        (∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j))
      = finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam v :=
          derivEstObjective_sum_integratedKerFun hK hT x₀ t y lam v
    _ ≤ finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam v₀ :=
          hv (Set.mem_univ v₀)
    _ = derivEstObjective H hT x₀ t y lam φStar := by
          rw [← derivEstObjective_sum_integratedKerFun hK hT x₀ t y lam v₀, hv₀_synth]
    _ ≤ derivEstObjective H hT x₀ t y lam ψ := hφ_least ψ

/-- Any two minimizers `v, v'` of the finite-dimensional problem `RKHS.finiteDimRegLoss` satisfy
`integralBlockGram H hT t *ᵥ (v - v') = 0` (i.e. `v - v'` lies in the nullspace of the block
Gram matrix) and induce the identical RKHS vector. -/
theorem mulVec_sub_eq_zero_of_isMinOn_finiteDimRegLoss
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) {v v' : Fin n × Fin d → ℝ}
    (hv : IsMinOn (finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam)
      Set.univ v)
    (hv' : IsMinOn (finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam)
      Set.univ v') :
    integralBlockGram H hT t *ᵥ (v - v') = 0 ∧
      ∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j) =
        ∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v' j) := by
  have hmain := (existsUnique_derivEstObjective_and_eq_of_finiteDimRegLoss hK hT x₀ t y hlam).2.2
  have heq : ∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v j) =
      ∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice v' j) :=
    (hmain v hv).trans (hmain v' hv').symm
  refine ⟨?_, heq⟩
  have hslice_sub : ∀ j : Fin n, blockSlice (v - v') j = blockSlice v j - blockSlice v' j :=
    fun j ↦ by ext r; rfl
  have hzero_synth : ∑ j : Fin n, integratedKerFun H hT (t j) (blockSlice (v - v') j) = 0 := by
    simp_rw [hslice_sub, map_sub, Finset.sum_sub_distrib, heq, sub_self]
  ext ⟨i, r⟩
  rw [← integralEvalCLM_sum_integratedKerFun_ofLp hK hT t (v - v') i r, hzero_synth, map_zero]
  rfl

end CorollaryReduction

end RKHS

end Papers.arxiv_2504_01289
