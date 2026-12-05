module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "New
   duality in choices of feature spaces via kernel analysis", arXiv:2501.11206,
   https://arxiv.org/abs/2501.11206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2501_11206.Preliminaries

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Kernel Duality via Dirac Completions, Loewner Orders, and Analytic Power Kernels

Duality theory for positive-definite kernels from the first half of `\label{sec:G}` of
`arXiv:2501.11206`, proved under standard Lean axioms:

1. The Dirac-mass Hilbert completion `\tilde{\mathscr{H}}_K` of formal finite linear combinations
   of point masses and its isometric duality with `\mathscr{H}_K` and its continuous dual
   `\mathscr{H}_K'`, including both the
   conjugate-linear identification for general complex kernels and the complex-linear
   identification when `K` is real-valued.
2. Loewner-order dual equivalences between `K ≤ L`, contractive inclusion of `\mathscr{H}_K` in
   `\mathscr{H}_L`, and contractive Dirac mappings `\tilde{\mathscr{H}}_L → \tilde{\mathscr{H}}_K`,
   together with unconditional density of the Dirac map, equivalence between reproducing-kernel
   density and Dirac-map injectivity, and the shifted Szegő counterexample on `unitDisk`.
3. Negative-binomial power kernels `K^n(x, y) = (1 - x y)^{-n}` on `(-1, 1)`, their weighted
`ℓ²` Taylor expansions, real-analytic extensions, normalized
   derivative functionals at the origin, and the expansion of point evaluation in `StrongDual` norm.

## Main declarations

* `Papers.arxiv_2501_11206.DiracPreHilbert`, `Papers.arxiv_2501_11206.DiracCompletion`,
  `Papers.arxiv_2501_11206.diracVec`, `Papers.arxiv_2501_11206.dense_span_diracVec`,
  `Papers.arxiv_2501_11206.norm_sum_smul_diracVec_sq_eq_scalarKerFun`,
  `Papers.arxiv_2501_11206.diracCompletionEquivRKHS`,
  `Papers.arxiv_2501_11206.diracCompletionEquivDual`, `Papers.arxiv_2501_11206.dense_span_eval`,
  `Papers.arxiv_2501_11206.diracCompletionLinearEquivDual`.
* `Papers.arxiv_2501_11206.loewner_rkhs_dirac_tfae`, `Papers.arxiv_2501_11206.rkhsInclusion`,
  `Papers.arxiv_2501_11206.diracMap`, `Papers.arxiv_2501_11206.denseRange_diracMap`,
  `Papers.arxiv_2501_11206.denseRange_rkhsInclusion_iff_injective_diracMap`,
  `Papers.arxiv_2501_11206.shiftedSzegoKernel`,
  `Papers.arxiv_2501_11206.not_denseRange_rkhsInclusion_shiftedSzegoKernel`,
  `Papers.arxiv_2501_11206.exists_loewnerLe_not_dense_rkhs_and_not_injective_diracMap`.
* `Papers.arxiv_2501_11206.negBinomCoeff`, `Papers.arxiv_2501_11206.intervalPowerKernel`,
  `Papers.arxiv_2501_11206.hasSum_intervalPowerKernel`,
  `Papers.arxiv_2501_11206.intervalPowerRKHSEquivLp`,
  `Papers.arxiv_2501_11206.intervalPowerTaylorCoeff`,
  `Papers.arxiv_2501_11206.intervalPowerExt`, `Papers.arxiv_2501_11206.taylorDerivFunctional`,
  `Papers.arxiv_2501_11206.intervalPowerDualEquivLp`,
  `Papers.arxiv_2501_11206.intervalPowerDiracBasis`,
  `Papers.arxiv_2501_11206.hasSum_dirac_taylorDerivFunctional`.

## Source correspondence

* `\label{sec:G}`: `\label{thm:7-1}`, unlabelled Loewner
  duality corollary following `\label{thm:7-1}`, and `\label{cor:g3}`.

## Formalization Notes

* Under `\label{def:b1}`, `\tilde{\mathscr{H}}_K ≃ \mathscr{H}_K'` sending `\delta_x ↦
  \mathrm{eval}_x` is conjugate-linear (`diracCompletionEquivDual`) and becomes
  complex-linear when `K` is real-valued (`diracCompletionLinearEquivDual`).
* Under `K ≤ L`, `\pi : \tilde{\mathscr{H}}_L → \tilde{\mathscr{H}}_K` always has dense range
  (`denseRange_diracMap`), while density of `\mathscr{H}_K` in `\mathscr{H}_L` is equivalent to
  injectivity of `\pi` (`denseRange_rkhsInclusion_iff_injective_diracMap`); witnessed on `unitDisk`
  by `exists_loewnerLe_not_dense_rkhs_and_not_injective_diracMap`.
-/

public noncomputable section

open Filter Set
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace NNReal Topology lp

namespace Papers.arxiv_2501_11206

/-! ### 1. Dirac-mass Hilbert completion and duality with the reproducing kernel Hilbert space -/

section DiracCompletion

/-- Formal finite complex linear combinations of point masses on `X` under the form of `K`. -/
@[ext]
structure DiracPreHilbert {X : Type*} (K : X → X → ℂ) (_hK : IsPosDefKernel K) where
  /-- Underlying finitely supported coefficient function `X →₀ ℂ`. -/
  coeffs : X →₀ ℂ

namespace DiracPreHilbert

variable {X : Type*} {K : X → X → ℂ} {hK : IsPosDefKernel K}

instance : Zero (DiracPreHilbert K hK) := ⟨⟨0⟩⟩
instance : Add (DiracPreHilbert K hK) := ⟨fun a b ↦ ⟨a.coeffs + b.coeffs⟩⟩
instance : Neg (DiracPreHilbert K hK) := ⟨fun a ↦ ⟨-a.coeffs⟩⟩
instance : Sub (DiracPreHilbert K hK) := ⟨fun a b ↦ ⟨a.coeffs - b.coeffs⟩⟩
instance {R : Type*} [SMul R (X →₀ ℂ)] : SMul R (DiracPreHilbert K hK) :=
  ⟨fun r a ↦ ⟨r • a.coeffs⟩⟩

instance : AddCommGroup (DiracPreHilbert K hK) :=
  Function.Injective.addCommGroup coeffs (fun _ _ ↦ DiracPreHilbert.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (DiracPreHilbert K hK) :=
  Function.Injective.module ℂ ⟨⟨coeffs, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ DiracPreHilbert.ext)
    (fun _ _ ↦ rfl)

instance : PreInnerProductSpace.Core ℂ (DiracPreHilbert K hK) where
  inner c d := c.coeffs.sum fun x a ↦ d.coeffs.sum fun y b ↦ conj a * b * K x y
  conj_inner_symm c d := by
    rw [Finsupp.sum_comm, map_finsuppSum]
    refine Finsupp.sum_congr fun x a ↦ ?_
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun y b ↦ by
      simp only [map_mul, Complex.conj_conj, hK.conj_eq y x]; ring
  add_left c₁ c₂ d := by
    change (c₁.coeffs + c₂.coeffs).sum _ = _
    rw [Finsupp.sum_add_index'] <;> simp [add_mul, ← Finsupp.sum_add]
  smul_left c d r := by
    change (r • c.coeffs).sum _ = _
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, mul_assoc]
  re_inner_nonneg c :=
    ((RCLike.nonneg_iff.mp ((isPosDefKernel_iff.mp hK).2 c.coeffs)).1).trans_eq
      (congrArg RCLike.re (Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_congr fun _ _ ↦ by
        rw [RCLike.star_def]; ring))

@[reducible]
instance : SeminormedAddCommGroup (DiracPreHilbert K hK) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (DiracPreHilbert K hK) := InnerProductSpace.ofCore _

end DiracPreHilbert

/-- Dirac-mass Hilbert completion `\tilde{\mathscr{H}}_K` of formal finite linear combinations of
point masses on `X` under the quadratic form induced by `K`. -/
abbrev DiracCompletion {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) : Type _ :=
  UniformSpace.Completion (DiracPreHilbert K hK)

/-- Canonical Dirac point-mass generator `\delta_x` in `DiracCompletion K hK`. -/
@[expose]
def diracVec {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) (x : X) :
    DiracCompletion K hK :=
  UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (⟨Finsupp.single x 1⟩ : DiracPreHilbert K hK)

/-- Definitional unfolding of `diracVec`. -/
theorem diracVec_def {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) (x : X) :
    diracVec K hK x =
      UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (⟨Finsupp.single x 1⟩ : DiracPreHilbert K hK) :=
  rfl

/-- Inner product of Dirac generators recovers `K x y`. -/
@[simp, grind =]
theorem inner_diracVec {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) (x y : X) :
    ⟪diracVec K hK x, diracVec K hK y⟫_ℂ = K x y :=
  (UniformSpace.Completion.inner_coe (𝕜 := ℂ)
    (⟨Finsupp.single x 1⟩ : DiracPreHilbert K hK) ⟨Finsupp.single y 1⟩).trans (by
      change (Finsupp.single x (1 : ℂ)).sum (fun a u ↦
        (Finsupp.single y (1 : ℂ)).sum fun b v ↦ conj u * v * K a b) = K x y
      simp)

/-- Squared norm of a Dirac generator equals `(K x x).re`. -/
theorem norm_diracVec_sq {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) (x : X) :
    ‖diracVec K hK x‖ ^ 2 = (K x x).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_diracVec, RCLike.re_to_complex]

private lemma toCompl_eq_finsuppSum_diracVec {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (c : DiracPreHilbert K hK) :
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) c : DiracCompletion K hK) =
      c.coeffs.sum fun x a ↦ a • diracVec K hK x := by
  have hc : c = c.coeffs.sum fun x a ↦ a • (⟨Finsupp.single x 1⟩ : DiracPreHilbert K hK) := by
    ext z
    have hsum : (c.coeffs.sum fun x a ↦ a • (⟨Finsupp.single x 1⟩ : DiracPreHilbert K hK)).coeffs =
        c.coeffs.sum fun x a ↦ a • Finsupp.single x (1 : ℂ) := by
      simp only [Finsupp.sum]
      exact map_sum (⟨⟨DiracPreHilbert.coeffs, rfl⟩, fun _ _ ↦ rfl⟩ :
        DiracPreHilbert K hK →+ (X →₀ ℂ)) _ _
    rw [hsum]; conv_lhs => rw [← Finsupp.sum_single c.coeffs]
    simp
  conv_lhs => rw [hc]
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun x a ↦ by rw [LinearIsometry.map_smul]; rfl

/-- The linear span of `{diracVec K hK x | x : X}` is dense in `DiracCompletion K hK`. -/
theorem dense_span_diracVec {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) :
    (Submodule.span ℂ (Set.range (diracVec K hK))).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  refine UniformSpace.Completion.denseRange_coe.mono ?_
  rintro _ ⟨c, rfl⟩
  change UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) c ∈
    (Submodule.span ℂ (Set.range (diracVec K hK)) : Set (DiracCompletion K hK))
  rw [toCompl_eq_finsuppSum_diracVec K hK c, Finsupp.sum]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

private theorem denseRange_linearCombination_diracVec {X : Type*} (K : X → X → ℂ)
    (hK : IsPosDefKernel K) : DenseRange (Finsupp.linearCombination ℂ (diracVec K hK)) := by
  change Dense ((Finsupp.linearCombination ℂ (diracVec K hK)).range : Set (DiracCompletion K hK))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Finsupp.range_linearCombination]
  exact dense_span_diracVec K hK

/-- Squared norm of a finite linear combination of Dirac generators over a `Finset`, valued in
`ℂ`. -/
theorem norm_finset_sum_smul_diracVec_sq {X ι : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (s : Finset ι) (c : ι → ℂ) (x : ι → X) :
    ((‖∑ i ∈ s, c i • diracVec K hK (x i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * K (x i) (x j) := by
  have hinner : ⟪∑ i ∈ s, c i • diracVec K hK (x i), ∑ j ∈ s, c j • diracVec K hK (x j)⟫_ℂ =
      ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * K (x i) (x j) := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, inner_smul_right, inner_diracVec, mul_assoc]
  rw [← hinner, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

/-- Squared norm of a `Finsupp` linear combination of Dirac generators. -/
theorem norm_finsupp_sum_smul_diracVec_sq {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (c : X →₀ ℂ) :
    ((‖c.sum fun x a ↦ a • diracVec K hK x‖ ^ 2 : ℝ) : ℂ) =
      c.sum fun x a ↦ c.sum fun y b ↦ conj a * b * K x y := by
  simpa only [Finsupp.sum, id_eq] using norm_finset_sum_smul_diracVec_sq K hK c.support c id

section WithRKHS

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H X ℂ]

/-- Exact finite-combination squared-norm identity matching Dirac generators and reproducing kernel
vectors: `‖∑ i, c i • diracVec K hK (x i)‖ ^ 2 = ‖∑ i, c i • scalarKerFun H (x i)‖ ^ 2` and both
equal `RCLike.re (∑ i, ∑ j, conj (c i) * c j * K (x i) (x j))`. -/
theorem norm_sum_smul_diracVec_sq_eq_scalarKerFun {ι : Type*} [Fintype ι]
    (K : X → X → ℂ) (hK : IsPosDefKernel K) (hker : ∀ a b, scalarKernel H a b = K a b)
    (c : ι → ℂ) (x : ι → X) :
    ‖∑ i, c i • diracVec K hK (x i)‖ ^ 2 = ‖∑ i, c i • scalarKerFun H (x i)‖ ^ 2 ∧
      ‖∑ i, c i • diracVec K hK (x i)‖ ^ 2 =
        RCLike.re (∑ i, ∑ j, conj (c i) * c j * K (x i) (x j)) := by
  have hd := congrArg RCLike.re (norm_finset_sum_smul_diracVec_sq K hK Finset.univ c x)
  have hk := congrArg RCLike.re (norm_sum_smul_scalarKerFun_sq (H := H) Finset.univ c x)
  simp only [RCLike.re_to_complex, Complex.ofReal_re, hker] at hd hk
  exact ⟨hd.trans hk.symm, hd⟩

/-- Canonical complex-linear isometric equivalence `DiracCompletion K hK ≃ₗᵢ[ℂ] H` sending
`diracVec K hK x` to `scalarKerFun H x`. -/
@[expose]
def diracCompletionEquivRKHS (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (hker : ∀ x y, scalarKernel H x y = K x y) : DiracCompletion K hK ≃ₗᵢ[ℂ] H :=
  let hKp := isPosDefKernel_iff.mp hK
  (hKp.kolmogorovEquiv (diracVec K hK) (inner_diracVec K hK) (dense_span_diracVec K hK)).symm.trans
    (hKp.kolmogorovEquiv (scalarKerFun H)
      (fun x y ↦ (inner_scalarKerFun_scalarKerFun x y).trans (hker x y))
      (dense_span_scalarKerFun H))

/-- Definitional unfolding of `diracCompletionEquivRKHS`. -/
theorem diracCompletionEquivRKHS_def (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (hker : ∀ x y, scalarKernel H x y = K x y) :
    diracCompletionEquivRKHS K hK hker =
      ((isPosDefKernel_iff.mp hK).kolmogorovEquiv (diracVec K hK) (inner_diracVec K hK)
        (dense_span_diracVec K hK)).symm.trans
        ((isPosDefKernel_iff.mp hK).kolmogorovEquiv (scalarKerFun H)
          (fun x y ↦ (inner_scalarKerFun_scalarKerFun x y).trans (hker x y))
          (dense_span_scalarKerFun H)) := rfl

@[simp, grind =]
theorem diracCompletionEquivRKHS_diracVec (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (hker : ∀ x y, scalarKernel H x y = K x y) (x : X) :
    diracCompletionEquivRKHS K hK hker (diracVec K hK x) = scalarKerFun H x := by
  let hKp := isPosDefKernel_iff.mp hK
  let e₁ := hKp.kolmogorovEquiv (diracVec K hK) (inner_diracVec K hK) (dense_span_diracVec K hK)
  let e₂ := hKp.kolmogorovEquiv (scalarKerFun H)
    (fun a b ↦ (inner_scalarKerFun_scalarKerFun a b).trans (hker a b)) (dense_span_scalarKerFun H)
  change e₂ (e₁.symm (diracVec K hK x)) = scalarKerFun H x
  rw [← hKp.kolmogorovEquiv_apply (diracVec K hK) (inner_diracVec K hK)
    (dense_span_diracVec K hK) x, e₁.symm_apply_apply]
  exact hKp.kolmogorovEquiv_apply _ _ _ x

@[simp, grind =]
theorem diracCompletionEquivRKHS_symm_scalarKerFun (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (hker : ∀ x y, scalarKernel H x y = K x y) (x : X) :
    (diracCompletionEquivRKHS K hK hker).symm (scalarKerFun H x) = diracVec K hK x := by
  rw [← diracCompletionEquivRKHS_diracVec K hK hker x, LinearIsometryEquiv.symm_apply_apply]

/-- **Dirac-mass duality** (conjugate-linear isometric form): `DiracCompletion K hK` is canonically
conjugate-linearly isometrically isomorphic to `StrongDual ℂ H`, sending `diracVec K hK x` to
`RKHS.eval H x`. -/
@[expose]
def diracCompletionEquivDual (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (hker : ∀ x y, scalarKernel H x y = K x y) : DiracCompletion K hK ≃ₗᵢ⋆[ℂ] StrongDual ℂ H :=
  (diracCompletionEquivRKHS K hK hker).trans (InnerProductSpace.toDual ℂ H)

/-- Definitional unfolding of `diracCompletionEquivDual`. -/
theorem diracCompletionEquivDual_def (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (hker : ∀ x y, scalarKernel H x y = K x y) :
    diracCompletionEquivDual K hK hker =
      (diracCompletionEquivRKHS K hK hker).trans (InnerProductSpace.toDual ℂ H) := rfl

@[simp, grind =]
theorem diracCompletionEquivDual_diracVec (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (hker : ∀ x y, scalarKernel H x y = K x y) (x : X) :
    diracCompletionEquivDual K hK hker (diracVec K hK x) = RKHS.eval H x := by
  ext h
  change InnerProductSpace.toDual ℂ H (diracCompletionEquivRKHS K hK hker (diracVec K hK x)) h = _
  rw [diracCompletionEquivRKHS_diracVec, InnerProductSpace.toDual_apply_apply,
    inner_scalarKerFun, RKHS.eval_apply]

/-- Action of `diracCompletionEquivDual` on finite linear combinations of Dirac generators. -/
theorem diracCompletionEquivDual_sum_smul {ι : Type*} [Fintype ι] (K : X → X → ℂ)
    (hK : IsPosDefKernel K) (hker : ∀ x y, scalarKernel H x y = K x y)
    (c : ι → ℂ) (x : ι → X) :
    diracCompletionEquivDual K hK hker (∑ i, c i • diracVec K hK (x i)) =
        InnerProductSpace.toDual ℂ H (∑ i, c i • scalarKerFun H (x i)) ∧
      ∀ h : H, diracCompletionEquivDual K hK hker (∑ i, c i • diracVec K hK (x i)) h =
        ∑ i, conj (c i) * h (x i) := by
  have heq : diracCompletionEquivDual K hK hker (∑ i, c i • diracVec K hK (x i)) =
      InnerProductSpace.toDual ℂ H (∑ i, c i • scalarKerFun H (x i)) := by
    change InnerProductSpace.toDual ℂ H
      (diracCompletionEquivRKHS K hK hker (∑ i, c i • diracVec K hK (x i))) = _
    congr 1; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, diracCompletionEquivRKHS_diracVec]
  refine ⟨heq, fun h ↦ ?_⟩
  rw [heq, InnerProductSpace.toDual_apply_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, inner_scalarKerFun]

private def diracConjCLM {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) :
    DiracCompletion K hK →L⋆[ℂ] DiracCompletion K hK :=
  ({ toFun := fun c : X →₀ ℂ ↦ c.sum fun x a ↦ conj a • diracVec K hK x
     map_add' := fun c d ↦ by rw [Finsupp.sum_add_index'] <;> simp [add_smul]
     map_smul' := fun r c ↦ by
       rw [Finsupp.sum_smul_index] <;> simp [Finsupp.smul_sum, mul_smul] } :
    (X →₀ ℂ) →ₗ⋆[ℂ] DiracCompletion K hK).extendOfNorm
      (Finsupp.linearCombination ℂ (diracVec K hK))

private lemma diracConjCLM_norm_and_diracVec {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (him : ∀ x y, (K x y).im = 0) :
    (∀ u, ‖diracConjCLM K hK u‖ = ‖u‖) ∧
      ∀ x, diracConjCLM K hK (diracVec K hK x) = diracVec K hK x := by
  let J₀ : (X →₀ ℂ) →ₗ⋆[ℂ] DiracCompletion K hK :=
    { toFun := fun c ↦ c.sum fun x a ↦ conj a • diracVec K hK x
      map_add' := fun c d ↦ by rw [Finsupp.sum_add_index'] <;> simp [add_smul]
      map_smul' := fun r c ↦ by rw [Finsupp.sum_smul_index] <;> simp [Finsupp.smul_sum, mul_smul] }
  let E₀ := Finsupp.linearCombination ℂ (diracVec K hK)
  have hnorm : ∀ c : X →₀ ℂ, ‖J₀ c‖ = ‖E₀ c‖ := fun c ↦ by
    have hKreal : ∀ x y, K y x = K x y := fun x y ↦
      (hK.conj_eq x y).symm.trans (Complex.conj_eq_iff_im.mpr (him x y))
    have hsq : ((‖J₀ c‖ ^ 2 : ℝ) : ℂ) = ((‖E₀ c‖ ^ 2 : ℝ) : ℂ) := by
      change ((‖∑ x ∈ c.support, conj (c x) • diracVec K hK x‖ ^ 2 : ℝ) : ℂ) =
        ((‖∑ x ∈ c.support, c x • diracVec K hK x‖ ^ 2 : ℝ) : ℂ)
      rw [norm_finset_sum_smul_diracVec_sq, norm_finset_sum_smul_diracVec_sq, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        rw [Complex.conj_conj, hKreal y x]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hsq)
  have hdense := denseRange_linearCombination_diracVec K hK
  have hbound : ∃ C : ℝ, ∀ c : X →₀ ℂ, ‖J₀ c‖ ≤ C * ‖E₀ c‖ := ⟨1, fun c ↦ by simp [hnorm c]⟩
  exact ⟨fun u ↦ hdense.induction_on u
      (isClosed_eq (diracConjCLM K hK).continuous.norm continuous_norm) fun c ↦
        (congrArg norm (LinearMap.extendOfNorm_eq hdense hbound c)).trans (hnorm c),
    fun x ↦ by simpa [diracConjCLM, J₀, E₀] using
      LinearMap.extendOfNorm_eq hdense hbound (Finsupp.single x 1)⟩

/-- When `K` is real-valued (`∀ x y, (K x y).im = 0`), `DiracCompletion K hK` is canonically
**complex-linearly** isometrically isomorphic to `StrongDual ℂ H` via `diracVec K hK x ↦
RKHS.eval H x`. -/
def diracCompletionLinearEquivDual (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (hker : ∀ x y, scalarKernel H x y = K x y) (him : ∀ x y, (K x y).im = 0) :
    DiracCompletion K hK ≃ₗᵢ[ℂ] StrongDual ℂ H :=
  let J := diracConjCLM K hK
  have hJ := diracConjCLM_norm_and_diracVec K hK him
  have hJJ : ∀ u, J (J u) = u := fun u ↦ DFunLike.congr_fun
    (ContinuousLinearMap.ext_on (f := J.comp J) (g := .id ℂ _)
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (dense_span_diracVec K hK))
      fun _ ⟨x, hx⟩ ↦ by subst hx; simp [J, hJ.2 x]) u
  ({ toFun := J, invFun := J, map_add' := J.map_add, map_smul' := J.map_smulₛₗ,
     left_inv := hJJ, right_inv := hJJ, norm_map' := hJ.1 } :
    DiracCompletion K hK ≃ₗᵢ⋆[ℂ] DiracCompletion K hK).trans (diracCompletionEquivDual K hK hker)

@[simp, grind =]
theorem diracCompletionLinearEquivDual_diracVec (K : X → X → ℂ) (hK : IsPosDefKernel K)
    (hker : ∀ x y, scalarKernel H x y = K x y) (him : ∀ x y, (K x y).im = 0) (x : X) :
    diracCompletionLinearEquivDual K hK hker him (diracVec K hK x) = RKHS.eval H x := by
  change diracCompletionEquivDual K hK hker (diracConjCLM K hK (diracVec K hK x)) = RKHS.eval H x
  rw [(diracConjCLM_norm_and_diracVec K hK him).2 x, diracCompletionEquivDual_diracVec]

end WithRKHS

/-- The complex linear span of `{RKHS.eval H x | x : X}` is norm-dense in `StrongDual ℂ H`. -/
theorem dense_span_eval {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] :
    (Submodule.span ℂ (Set.range (RKHS.eval H))).topologicalClosure = ⊤ := by
  let hK := isPosDefKernel_scalarKernel H
  let e := diracCompletionEquivDual (scalarKernel H) hK (fun _ _ ↦ rfl)
  let S := Submodule.span ℂ (Set.range (diracVec (scalarKernel H) hK))
  have hmap : ∀ u ∈ S, e u ∈ Submodule.span ℂ (Set.range (RKHS.eval H)) := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨x, rfl⟩ := hw
      rw [diracCompletionEquivDual_diracVec]
      exact Submodule.subset_span ⟨x, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul r _ _ hw => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hw
  rw [eq_top_iff]; intro ℓ _
  have hmem : e.symm ℓ ∈ closure (S : Set _) := by
    change e.symm ℓ ∈ S.topologicalClosure; rw [dense_span_diracVec]; trivial
  exact closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact hmap u hu)
    (image_closure_subset_closure_image e.continuous ⟨e.symm ℓ, hmem, e.apply_symm_apply ℓ⟩)

end DiracCompletion

/-! ### 2. Loewner-order dual equivalences and the shifted Szegő counterexample -/

section LoewnerDuality

private lemma norm_finsupp_diracVec_le_of_loewnerLe {X : Type*} {K L : X → X → ℂ}
    (hK : IsPosDefKernel K) (hL : IsPosDefKernel L) (hKL : KernelLoewnerLe K L) (c : X →₀ ℂ) :
    ‖c.sum fun x a ↦ a • diracVec K hK x‖ ≤ ‖c.sum fun x a ↦ a • diracVec L hL x‖ := by
  have hpos := (RCLike.nonneg_iff.mp ((isPosDefKernel_iff.mp (kernelLoewnerLe_iff.mp hKL)).2 c)).1
  have hL_sq := congrArg Complex.re (norm_finsupp_sum_smul_diracVec_sq L hL c)
  have hK_sq := congrArg Complex.re (norm_finsupp_sum_smul_diracVec_sq K hK c)
  simp only [Complex.ofReal_re] at hL_sq hK_sq
  have hdiff : ‖c.sum fun x a ↦ a • diracVec L hL x‖ ^ 2 -
      ‖c.sum fun x a ↦ a • diracVec K hK x‖ ^ 2 =
      RCLike.re (c.sum fun x a ↦ c.sum fun y b ↦ star a * (L - K) x y * b) := by
    rw [hL_sq, hK_sq, RCLike.re_to_complex, ← Complex.sub_re]; congr 1
    simp only [Finsupp.sum, ← Finset.sum_sub_distrib, Pi.sub_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma loewnerLe_of_forall_norm_finsupp_diracVec_le {X : Type*} {K L : X → X → ℂ}
    (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : ∀ c : X →₀ ℂ,
      ‖c.sum fun x a ↦ a • diracVec K hK x‖ ≤ ‖c.sum fun x a ↦ a • diracVec L hL x‖) :
    KernelLoewnerLe K L := by
  rw [kernelLoewnerLe_iff, isPosDefKernel_iff_forall_fin_sum_nonneg]
  intro n x c; classical
  let d : X →₀ ℂ := ∑ i : Fin n, Finsupp.single (x i) (c i)
  have hd_sum : ∀ (M : X → X → ℂ) (hM : IsPosDefKernel M),
      (d.sum fun a u ↦ u • diracVec M hM a) = ∑ i : Fin n, c i • diracVec M hM (x i) :=
    fun M hM ↦ by change Finsupp.linearCombination ℂ (diracVec M hM) d = _; simp [d, map_sum]
  have hnorm := hle d; rw [hd_sum K hK, hd_sum L hL] at hnorm
  have hsq : ‖∑ i : Fin n, c i • diracVec K hK (x i)‖ ^ 2 ≤
      ‖∑ i : Fin n, c i • diracVec L hL (x i)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdiff : ∑ i : Fin n, ∑ j : Fin n, conj (c i) * c j * (L - K) (x i) (x j) =
      (((‖∑ i : Fin n, c i • diracVec L hL (x i)‖ ^ 2 -
        ‖∑ i : Fin n, c i • diracVec K hK (x i)‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sub, norm_finset_sum_smul_diracVec_sq L hL Finset.univ c x,
      norm_finset_sum_smul_diracVec_sq K hK Finset.univ c x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.sub_apply]; ring
  rw [hdiff, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sub_nonneg.mpr hsq, rfl⟩

private def diracMapPre {X : Type*} {K L : X → X → ℂ} (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hKL : KernelLoewnerLe K L) :
    DiracPreHilbert L hL →L[ℂ] DiracCompletion K hK :=
  ({ toFun := fun c : DiracPreHilbert L hL ↦ c.coeffs.sum fun x a ↦ a • diracVec K hK x
     map_add' := fun c d ↦ by
       change (c.coeffs + d.coeffs).sum _ = _; rw [Finsupp.sum_add_index'] <;> simp [add_smul]
     map_smul' := fun r c ↦ by
       change (r • c.coeffs).sum _ = _
       rw [Finsupp.sum_smul_index] <;> simp [Finsupp.smul_sum, mul_smul] } :
    DiracPreHilbert L hL →ₗ[ℂ] DiracCompletion K hK).mkContinuous 1 fun c ↦ by
      rw [one_mul, ← UniformSpace.Completion.norm_coe c]
      change ‖c.coeffs.sum fun x a ↦ a • diracVec K hK x‖ ≤
        ‖UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) c‖
      rw [toCompl_eq_finsuppSum_diracVec L hL c]
      exact norm_finsupp_diracVec_le_of_loewnerLe hK hL hKL c.coeffs

/-- Canonical contractive linear map `\pi : DiracCompletion L hL →L[ℂ] DiracCompletion K hK`
associated to `K ≤ L` in the Loewner order, sending `diracVec L hL x` to `diracVec K hK x`. -/
def diracMap {X : Type*} {K L : X → X → ℂ} (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hKL : KernelLoewnerLe K L) : DiracCompletion L hL →L[ℂ] DiracCompletion K hK :=
  (diracMapPre hK hL hKL).extend (UniformSpace.Completion.toComplL :
    DiracPreHilbert L hL →L[ℂ] DiracCompletion L hL)

@[simp, grind =]
theorem diracMap_diracVec {X : Type*} {K L : X → X → ℂ} (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hKL : KernelLoewnerLe K L) (x : X) :
    diracMap hK hL hKL (diracVec L hL x) = diracVec K hK x := by
  let e : DiracPreHilbert L hL →L[ℂ] DiracCompletion L hL := UniformSpace.Completion.toComplL
  have hd : DenseRange e := by
    have hcoe : (⇑e : DiracPreHilbert L hL → DiracCompletion L hL) =
        UniformSpace.Completion.coe' := funext fun c ↦ rfl
    rw [hcoe]; exact UniformSpace.Completion.denseRange_coe
  have hi : IsUniformInducing e := by
    have hcoe : (⇑e : DiracPreHilbert L hL → DiracCompletion L hL) =
        UniformSpace.Completion.coe' := funext fun c ↦ rfl
    rw [hcoe]; exact UniformSpace.Completion.isUniformInducing_coe _
  have hext := (diracMapPre hK hL hKL).extend_eq hd hi
    (⟨Finsupp.single x 1⟩ : DiracPreHilbert L hL)
  change (diracMapPre hK hL hKL).extend e (e ⟨Finsupp.single x 1⟩) = diracVec K hK x
  rw [hext]; simp [diracMapPre]

/-- `diracMap` has operator norm at most `1`. -/
theorem norm_diracMap_le_one {X : Type*} {K L : X → X → ℂ} (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hKL : KernelLoewnerLe K L) : ‖diracMap hK hL hKL‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  refine (denseRange_linearCombination_diracVec L hL).induction_on u
    (isClosed_le (diracMap hK hL hKL).continuous.norm (continuous_const.mul continuous_norm))
    fun c ↦ ?_
  have hmap : diracMap hK hL hKL (Finsupp.linearCombination ℂ (diracVec L hL) c) =
      c.sum fun x a ↦ a • diracVec K hK x := by
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun x a ↦ by rw [map_smul, diracMap_diracVec]
  rw [hmap, one_mul, Finsupp.linearCombination_apply]
  exact norm_finsupp_diracVec_le_of_loewnerLe hK hL hKL c

/-- Uniqueness of continuous linear maps sending `diracVec L hL x` to `diracVec K hK x`. -/
theorem diracMap_unique {X : Type*} {K L : X → X → ℂ} {hK : IsPosDefKernel K}
    {hL : IsPosDefKernel L} {π₁ π₂ : DiracCompletion L hL →L[ℂ] DiracCompletion K hK}
    (h₁ : ∀ x, π₁ (diracVec L hL x) = diracVec K hK x)
    (h₂ : ∀ x, π₂ (diracVec L hL x) = diracVec K hK x) : π₁ = π₂ :=
  ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (dense_span_diracVec L hL))
    fun _ ⟨x, hx⟩ ↦ by subst hx; rw [h₁ x, h₂ x]

section WithPairRKHS

variable {X H_K H_L : Type*}
  [NormedAddCommGroup H_K] [InnerProductSpace ℂ H_K] [CompleteSpace H_K] [RKHS ℂ H_K X ℂ]
  [NormedAddCommGroup H_L] [InnerProductSpace ℂ H_L] [CompleteSpace H_L] [RKHS ℂ H_L X ℂ]

/-- Canonical contractive inclusion `j : H_K →L[ℂ] H_L` associated to `K ≤ L`. -/
@[expose]
def rkhsInclusion {K L : X → X → ℂ} (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hkerK : ∀ x y, scalarKernel H_K x y = K x y) (hkerL : ∀ x y, scalarKernel H_L x y = L x y)
    (hKL : KernelLoewnerLe K L) : H_K →L[ℂ] H_L :=
  ((diracCompletionEquivRKHS K hK hkerK).toLinearIsometry.toContinuousLinearMap.comp
    ((diracMap hK hL hKL).comp
      (diracCompletionEquivRKHS L hL hkerL).symm.toLinearIsometry.toContinuousLinearMap)).adjoint

/-- Definitional unfolding of `rkhsInclusion`. -/
theorem rkhsInclusion_def {K L : X → X → ℂ} (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hkerK : ∀ x y, scalarKernel H_K x y = K x y) (hkerL : ∀ x y, scalarKernel H_L x y = L x y)
    (hKL : KernelLoewnerLe K L) :
    rkhsInclusion hK hL hkerK hkerL hKL =
      ((diracCompletionEquivRKHS K hK hkerK).toLinearIsometry.toContinuousLinearMap.comp
        ((diracMap hK hL hKL).comp
          (diracCompletionEquivRKHS L hL hkerL).symm.toLinearIsometry.toContinuousLinearMap)
        ).adjoint := rfl

@[simp, grind =]
theorem rkhsInclusion_apply_eval {K L : X → X → ℂ} (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hkerK : ∀ x y, scalarKernel H_K x y = K x y) (hkerL : ∀ x y, scalarKernel H_L x y = L x y)
    (hKL : KernelLoewnerLe K L) (f : H_K) (x : X) :
    rkhsInclusion hK hL hkerK hkerL hKL f x = f x := by
  rw [← inner_scalarKerFun x, rkhsInclusion_def, ContinuousLinearMap.adjoint_inner_right]
  simp [LinearIsometryEquiv.coe_toLinearIsometry]

@[simp]
theorem coe_rkhsInclusion {K L : X → X → ℂ} (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hkerK : ∀ x y, scalarKernel H_K x y = K x y) (hkerL : ∀ x y, scalarKernel H_L x y = L x y)
    (hKL : KernelLoewnerLe K L) (f : H_K) :
    ⇑(rkhsInclusion hK hL hkerK hkerL hKL f) = ⇑f :=
  funext (rkhsInclusion_apply_eval hK hL hkerK hkerL hKL f)

/-- `rkhsInclusion` has operator norm at most `1`. -/
theorem norm_rkhsInclusion_le_one {K L : X → X → ℂ} (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hkerK : ∀ x y, scalarKernel H_K x y = K x y)
    (hkerL : ∀ x y, scalarKernel H_L x y = L x y) (hKL : KernelLoewnerLe K L) :
    ‖rkhsInclusion hK hL hkerK hkerL hKL‖ ≤ 1 := by
  rw [rkhsInclusion_def, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, one_mul]
  rw [LinearIsometryEquiv.norm_map]
  exact ((diracMap hK hL hKL).le_opNorm _).trans (by
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_right (norm_diracMap_le_one hK hL hKL) (norm_nonneg g)).trans_eq
      (one_mul _))

/-- `rkhsInclusion` is always injective. -/
theorem injective_rkhsInclusion {K L : X → X → ℂ} (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hkerK : ∀ x y, scalarKernel H_K x y = K x y) (hkerL : ∀ x y, scalarKernel H_L x y = L x y)
    (hKL : KernelLoewnerLe K L) :
    Function.Injective (rkhsInclusion hK hL hkerK hkerL hKL) := fun _ _ h ↦
  RKHS.ext fun x ↦ by simpa only [rkhsInclusion_apply_eval] using congrArg (fun g : H_L ↦ g x) h

private def conjAdjointInclusion {K L : X → X → ℂ} (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hkerK : ∀ x y, scalarKernel H_K x y = K x y) (hkerL : ∀ x y, scalarKernel H_L x y = L x y)
    (j : H_K →L[ℂ] H_L) : DiracCompletion L hL →L[ℂ] DiracCompletion K hK :=
  (diracCompletionEquivRKHS K hK hkerK).symm.toLinearIsometry.toContinuousLinearMap.comp
    (j.adjoint.comp (diracCompletionEquivRKHS L hL hkerL).toLinearIsometry.toContinuousLinearMap)

private lemma conjAdjointInclusion_diracVec {K L : X → X → ℂ} (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hkerK : ∀ x y, scalarKernel H_K x y = K x y)
    (hkerL : ∀ x y, scalarKernel H_L x y = L x y) {j : H_K →L[ℂ] H_L}
    (hj : ∀ f, ⇑(j f) = ⇑f) (x : X) :
    conjAdjointInclusion hK hL hkerK hkerL j (diracVec L hL x) = diracVec K hK x := by
  have hadj : j.adjoint (scalarKerFun H_L x) = scalarKerFun H_K x :=
    ext_inner_right ℂ fun f ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, inner_scalarKerFun, inner_scalarKerFun,
        congrFun (hj f) x]
  simp [conjAdjointInclusion, LinearIsometryEquiv.coe_toLinearIsometry, hadj]

/-- Adjoint intertwining between `rkhsInclusion` and `diracMap`. -/
theorem diracMap_eq_conj_adjoint_rkhsInclusion {K L : X → X → ℂ} (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hkerK : ∀ x y, scalarKernel H_K x y = K x y)
    (hkerL : ∀ x y, scalarKernel H_L x y = L x y) (hKL : KernelLoewnerLe K L) :
    diracMap hK hL hKL =
      (diracCompletionEquivRKHS K hK hkerK).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((rkhsInclusion hK hL hkerK hkerL hKL).adjoint.comp
          (diracCompletionEquivRKHS L hL hkerL).toLinearIsometry.toContinuousLinearMap) :=
  diracMap_unique (diracMap_diracVec hK hL hKL)
    (conjAdjointInclusion_diracVec hK hL hkerK hkerL (coe_rkhsInclusion hK hL hkerK hkerL hKL))

/-- **Loewner–RKHS–Dirac equivalence**: Loewner dominance `K ≤ L`, contractive inclusion of `H_K`
in `H_L`, contractive Dirac mapping `DiracCompletion L hL →L[ℂ] DiracCompletion K hK`, and formal
Dirac norm dominance are equivalent. -/
theorem loewner_rkhs_dirac_tfae {K L : X → X → ℂ} (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hkerK : ∀ x y, scalarKernel H_K x y = K x y) (hkerL : ∀ x y, scalarKernel H_L x y = L x y) :
    List.TFAE [
      KernelLoewnerLe K L,
      ∃ j : H_K →L[ℂ] H_L, (∀ f, ⇑(j f) = ⇑f) ∧ ‖j‖ ≤ 1,
      ∃ π : DiracCompletion L hL →L[ℂ] DiracCompletion K hK,
        (∀ x, π (diracVec L hL x) = diracVec K hK x) ∧ ‖π‖ ≤ 1,
      ∀ c : X →₀ ℂ,
        ‖c.sum fun x a ↦ a • diracVec K hK x‖ ≤ ‖c.sum fun x a ↦ a • diracVec L hL x‖] := by
  tfae_have 1 → 2 := fun hKL ↦
    ⟨rkhsInclusion hK hL hkerK hkerL hKL, coe_rkhsInclusion hK hL hkerK hkerL hKL,
      norm_rkhsInclusion_le_one hK hL hkerK hkerL hKL⟩
  tfae_have 2 → 3 := fun ⟨j, hj_coe, hj_norm⟩ ↦
    ⟨conjAdjointInclusion hK hL hkerK hkerL j,
      conjAdjointInclusion_diracVec hK hL hkerK hkerL hj_coe,
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
        simp only [conjAdjointInclusion, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          one_mul]
        rw [LinearIsometryEquiv.norm_map]
        exact (j.adjoint.le_opNorm _).trans (by
          rw [ContinuousLinearMap.adjoint.norm_map, LinearIsometryEquiv.norm_map]
          exact (mul_le_mul_of_nonneg_right hj_norm (norm_nonneg u)).trans_eq (one_mul _))⟩
  tfae_have 3 → 4 := fun ⟨π, hπ_vec, hπ_norm⟩ c ↦ by
    have hmap : π (c.sum fun x a ↦ a • diracVec L hL x) =
        c.sum fun x a ↦ a • diracVec K hK x := by
      rw [map_finsuppSum]; exact Finsupp.sum_congr fun x a ↦ by rw [map_smul, hπ_vec x]
    rw [← hmap]
    exact (π.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hπ_norm (norm_nonneg _)).trans_eq (one_mul _))
  tfae_have 4 → 1 := loewnerLe_of_forall_norm_finsupp_diracVec_le hK hL
  tfae_finish

/-- **Unconditional density of the Dirac map**: whenever `K ≤ L` in the Loewner order,
`diracMap hK hL hKL` has dense range in `DiracCompletion K hK`. -/
theorem denseRange_diracMap {X : Type*} {K L : X → X → ℂ} (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hKL : KernelLoewnerLe K L) :
    DenseRange (diracMap hK hL hKL) := by
  change Dense ((diracMap hK hL hKL).range : Set (DiracCompletion K hK))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hsub : Submodule.span ℂ (Set.range (diracVec K hK)) ≤ (diracMap hK hL hKL).range :=
    Submodule.span_le.mpr fun _ ⟨x, hx⟩ ↦ by
      subst hx; exact ⟨diracVec L hL x, diracMap_diracVec hK hL hKL x⟩
  exact top_unique ((dense_span_diracVec K hK).symm ▸ Submodule.topologicalClosure_mono hsub)

/-- **Sharp density–injectivity duality**: under `K ≤ L`, `rkhsInclusion` has dense range in `H_L`
if and only if `diracMap` is injective. -/
theorem denseRange_rkhsInclusion_iff_injective_diracMap {K L : X → X → ℂ} (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hkerK : ∀ x y, scalarKernel H_K x y = K x y)
    (hkerL : ∀ x y, scalarKernel H_L x y = L x y) (hKL : KernelLoewnerLe K L) :
    DenseRange (rkhsInclusion hK hL hkerK hkerL hKL) ↔
      Function.Injective (diracMap hK hL hKL) := by
  let j := rkhsInclusion hK hL hkerK hkerL hKL
  have horth_eq : j.range.topologicalClosureᗮ = j.rangeᗮ :=
    le_antisymm (Submodule.orthogonal_le j.range.le_topologicalClosure) fun v hv ↦
      (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ inner_eq_zero_symm.mp
        ((isClosed_eq (innerSL ℂ v).continuous continuous_const).closure_subset_iff.mpr
          (fun u hu ↦ inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hv u hu)) hw)
  have hdense_iff : DenseRange j ↔ Function.Injective j.adjoint := by
    change Dense (j.range : Set H_L) ↔ Function.Injective j.adjoint
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
      horth_eq, j.orthogonal_range, LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe]
  rw [hdense_iff, diracMap_eq_conj_adjoint_rkhsInclusion hK hL hkerK hkerL hKL]
  refine ⟨fun hinj u₁ u₂ h ↦ ?_, fun hinj g₁ g₂ h ↦ ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] at h
    exact (diracCompletionEquivRKHS L hL hkerL).injective
      (hinj ((diracCompletionEquivRKHS K hK hkerK).symm.injective h))
  · let eK := diracCompletionEquivRKHS K hK hkerK
    let eL := diracCompletionEquivRKHS L hL hkerL
    have h' : eK.symm.toLinearIsometry (j.adjoint (eL.toLinearIsometry (eL.symm g₁))) =
        eK.symm.toLinearIsometry (j.adjoint (eL.toLinearIsometry (eL.symm g₂))) := by
      rw [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
        eL.apply_symm_apply, eL.apply_symm_apply, h]
    exact eL.symm.injective (hinj h')

end WithPairRKHS

/-- Shifted Szegő kernel `K(z, w) = conj w * z * szegoKernel z w` on `unitDisk`. -/
@[expose]
def shiftedSzegoKernel (z w : unitDisk) : ℂ := conj (w : ℂ) * (z : ℂ) * szegoKernel z w

/-- Definitional unfolding of `shiftedSzegoKernel`. -/
theorem shiftedSzegoKernel_def (z w : unitDisk) :
    shiftedSzegoKernel z w = conj (w : ℂ) * (z : ℂ) * szegoKernel z w := rfl

@[simp, grind =]
theorem shiftedSzegoKernel_apply (z w : unitDisk) :
    shiftedSzegoKernel z w = conj (w : ℂ) * (z : ℂ) * szegoKernel z w := rfl

private theorem hasSum_monomial_shiftedSzegoKernel (z w : unitDisk) :
    HasSum (fun n : ℕ ↦ (z : ℂ) ^ (n + 1) * conj ((w : ℂ) ^ (n + 1))) (shiftedSzegoKernel z w) :=
  ((hasSum_szegoKernel z w).mul_left (conj (w : ℂ) * (z : ℂ))).congr_fun fun _ ↦ by
    rw [pow_succ, pow_succ, map_mul, map_pow]; ring

/-- The shifted Szegő kernel on `unitDisk` is positive definite. -/
theorem isPosDefKernel_shiftedSzegoKernel : IsPosDefKernel shiftedSzegoKernel :=
  isPosDefKernel_of_hasSum_mul_conj hasSum_monomial_shiftedSzegoKernel

/-- `szegoKernel - shiftedSzegoKernel` equals `constOneKernel unitDisk`. -/
theorem szegoKernel_sub_shiftedSzegoKernel :
    szegoKernel - shiftedSzegoKernel = constOneKernel unitDisk := by
  ext z w
  simp only [Pi.sub_apply, shiftedSzegoKernel_apply, szegoKernel_apply, constOneKernel_apply]
  calc (1 - conj (w : ℂ) * (z : ℂ))⁻¹ - conj (w : ℂ) * (z : ℂ) * (1 - conj (w : ℂ) * (z : ℂ))⁻¹
      = (1 - conj (w : ℂ) * (z : ℂ)) * (1 - conj (w : ℂ) * (z : ℂ))⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ (one_sub_conj_mul_ne_zero_unitDisk z w)

/-- `shiftedSzegoKernel ≤ szegoKernel` in the Loewner order on `unitDisk`. -/
theorem shiftedSzegoKernel_le_szegoKernel : KernelLoewnerLe shiftedSzegoKernel szegoKernel := by
  rw [kernelLoewnerLe_iff, szegoKernel_sub_shiftedSzegoKernel]
  exact isPosDefKernel_constOneKernel unitDisk

private def shiftSeq (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => c n

private lemma shiftSeq_add (a b : ℕ → ℂ) (m : ℕ) :
    shiftSeq (a + b) m = shiftSeq a m + shiftSeq b m := by
  cases m <;> simp [shiftSeq]

private lemma shiftSeq_smul (r : ℂ) (a : ℕ → ℂ) (m : ℕ) :
    shiftSeq (r • a) m = r * shiftSeq a m := by
  cases m <;> simp [shiftSeq]

private def shiftLp : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun c := ⟨shiftSeq c, memℓp_gen (by
    rw [← summable_nat_add_iff 1]
    exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp c.2)⟩
  map_add' a b := lp.ext (funext (shiftSeq_add a b))
  map_smul' r a := lp.ext (funext (shiftSeq_smul r a))
  norm_map' c := by
    let sc : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨shiftSeq c, memℓp_gen (by
      rw [← summable_nat_add_iff 1]
      exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp c.2)⟩
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) sc
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    have hsum : Summable fun m : ℕ ↦ ‖shiftSeq c m‖ ^ 2 := by
      rw [← summable_nat_add_iff 1]
      exact (lp.hasSum_norm (p := 2) (by norm_num) c).summable.congr fun _ ↦ by simp [shiftSeq]
    change ‖sc‖ = ‖c‖
    have hsq : ‖sc‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [h2]
      have hsc_eq : (∑' i : ℕ, ‖(sc : ℕ → ℂ) i‖ ^ 2) = ∑' m : ℕ, ‖shiftSeq c m‖ ^ 2 := rfl
      rw [hsc_eq, hsum.tsum_eq_zero_add]
      simp only [shiftSeq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      exact h1.symm
    exact (sq_eq_sq₀ (norm_nonneg sc) (norm_nonneg c)).mp hsq

private theorem injective_l2SynthesisMap_shiftedMonomial :
    Function.Injective (l2SynthesisMap (fun (n : ℕ) (z : unitDisk) ↦ (z : ℂ) ^ (n + 1))) := by
  intro c₁ c₂ hc
  have hrepr : ∀ (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : unitDisk),
      (szegoMonomialBasis.repr.symm (shiftLp c)) z =
        l2SynthesisMap (fun (n : ℕ) (w : unitDisk) ↦ (w : ℂ) ^ (n + 1)) c z := fun c z ↦ by
    have hh := (RKHS.eval _ z).hasSum
      (szegoMonomialBasis.hasSum_repr (szegoMonomialBasis.repr.symm (shiftLp c)))
    rw [szegoMonomialBasis.repr.apply_symm_apply, RKHS.eval_apply] at hh
    have hh' : HasSum (fun m : ℕ ↦ (shiftLp c : ℕ → ℂ) m * (z : ℂ) ^ m)
        ((szegoMonomialBasis.repr.symm (shiftLp c)) z) := hh.congr_fun fun m ↦ by simp
    rw [← hh'.tsum_eq, hh'.summable.tsum_eq_zero_add, l2SynthesisMap_apply]
    simp [shiftLp, shiftSeq]
  exact shiftLp.injective (szegoMonomialBasis.repr.symm.injective
    (RKHS.ext fun z ↦ by rw [hrepr, hrepr, congrFun hc z]))

/-- Shifted monomial orthonormal basis `{z^{n+1}}_{n ∈ ℕ}` of `KernelRKHS shiftedSzegoKernel _`. -/
def shiftedSzegoMonomialBasis :
    HilbertBasis ℕ ℂ (KernelRKHS shiftedSzegoKernel isPosDefKernel_shiftedSzegoKernel) :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum hasSum_monomial_shiftedSzegoKernel
    isPosDefKernel_shiftedSzegoKernel).2.mpr injective_l2SynthesisMap_shiftedMonomial).choose

@[simp, grind =]
theorem shiftedSzegoMonomialBasis_apply (n : ℕ) (z : unitDisk) :
    shiftedSzegoMonomialBasis n z = (z : ℂ) ^ (n + 1) :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum hasSum_monomial_shiftedSzegoKernel
    isPosDefKernel_shiftedSzegoKernel).2.mpr injective_l2SynthesisMap_shiftedMonomial).choose_spec
    n z

/-- Separability of `KernelRKHS shiftedSzegoKernel isPosDefKernel_shiftedSzegoKernel`. -/
theorem separableSpace_kernelRKHS_shiftedSzegoKernel :
    TopologicalSpace.SeparableSpace
      (KernelRKHS shiftedSzegoKernel isPosDefKernel_shiftedSzegoKernel) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  exact shiftedSzegoMonomialBasis.repr.symm.toHomeomorph.isQuotientMap.separableSpace

/-- Explicit witness on `unitDisk` for `shiftedSzegoKernel ≤ szegoKernel`: `diracMap` has dense
range, whereas `szegoMonomialBasis 0` is orthogonal to the range of `rkhsInclusion`, `rkhsInclusion`
does not have dense range, and `diracVec szegoKernel _ 0 ≠ 0` lies in the kernel of `diracMap`. -/
theorem not_denseRange_rkhsInclusion_shiftedSzegoKernel :
    let hK := isPosDefKernel_shiftedSzegoKernel
    let hL := isPosDefKernel_szegoKernel
    let hKL := shiftedSzegoKernel_le_szegoKernel
    let hkerK := scalarKernel_kernelRKHS shiftedSzegoKernel hK
    let hkerL := scalarKernel_kernelRKHS szegoKernel hL
    let z₀ : unitDisk := ⟨0, by simp⟩
    DenseRange (diracMap hK hL hKL) ∧
      (∀ f, ⟪szegoMonomialBasis 0, rkhsInclusion hK hL hkerK hkerL hKL f⟫_ℂ = 0) ∧
      ¬ DenseRange (rkhsInclusion hK hL hkerK hkerL hKL) ∧
      diracVec szegoKernel hL z₀ ≠ 0 ∧
      diracMap hK hL hKL (diracVec szegoKernel hL z₀) = 0 ∧
      ¬ Function.Injective (diracMap hK hL hKL) := by
  dsimp only
  let hK := isPosDefKernel_shiftedSzegoKernel
  let hL := isPosDefKernel_szegoKernel
  let hKL := shiftedSzegoKernel_le_szegoKernel
  let hkerK := scalarKernel_kernelRKHS shiftedSzegoKernel hK
  let hkerL := scalarKernel_kernelRKHS szegoKernel hL
  let z₀ : unitDisk := ⟨0, by simp⟩
  have hK0 : shiftedSzegoKernel z₀ z₀ = 0 := by simp [z₀]
  have hL0 : szegoKernel z₀ z₀ = 1 := by simp [z₀]
  have hdK0 : diracVec shiftedSzegoKernel hK z₀ = 0 := by
    have hsq : ‖diracVec shiftedSzegoKernel hK z₀‖ ^ 2 = 0 := by
      rw [norm_diracVec_sq, hK0, Complex.zero_re]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hdL0_ne : diracVec szegoKernel hL z₀ ≠ 0 := fun h0 ↦ by
    have hsq := norm_diracVec_sq szegoKernel hL z₀
    rw [h0, norm_zero, hL0, Complex.one_re] at hsq
    norm_num at hsq
  have hmap0 : diracMap hK hL hKL (diracVec szegoKernel hL z₀) = 0 := by
    rw [diracMap_diracVec, hdK0]
  have hnot_inj : ¬ Function.Injective (diracMap hK hL hKL) := fun hinj ↦
    hdL0_ne (hinj (hmap0.trans (map_zero _).symm))
  have hnot_dense : ¬ DenseRange (rkhsInclusion hK hL hkerK hkerL hKL) :=
    (denseRange_rkhsInclusion_iff_injective_diracMap hK hL hkerK hkerL hKL).not.mpr hnot_inj
  have he0_eq : szegoMonomialBasis 0 = reproducingVec szegoKernel hL z₀ :=
    RKHS.ext fun w ↦ by simp [z₀]
  have hrK0 : reproducingVec shiftedSzegoKernel hK z₀ = 0 :=
    inner_self_eq_zero.mp ((inner_reproducingVec_self _ _ z₀ z₀).trans hK0)
  have horth0 : ∀ f, ⟪szegoMonomialBasis 0, rkhsInclusion hK hL hkerK hkerL hKL f⟫_ℂ = 0 :=
    fun f ↦ by
      rw [he0_eq, inner_reproducingVec, rkhsInclusion_apply_eval,
        ← inner_reproducingVec shiftedSzegoKernel hK z₀ f, hrK0, inner_zero_left]
  exact ⟨denseRange_diracMap hK hL hKL, horth0, hnot_dense, hdL0_ne, hmap0, hnot_inj⟩

/-- **Counterexample to the Loewner-density equivalence**: on `unitDisk`, there exist positive
definite kernels `K ≤ L` (`shiftedSzegoKernel ≤ szegoKernel`) such that `diracMap` has dense range,
whereas `rkhsInclusion` does not have dense range and `diracMap` is not injective; in particular,
`DenseRange rkhsInclusion ↔ DenseRange diracMap` does not hold. -/
theorem exists_loewnerLe_not_dense_rkhs_and_not_injective_diracMap :
    ∃ (K L : unitDisk → unitDisk → ℂ) (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
      (hKL : KernelLoewnerLe K L),
      DenseRange (diracMap hK hL hKL) ∧
        ¬ DenseRange
          (rkhsInclusion hK hL (scalarKernel_kernelRKHS K hK) (scalarKernel_kernelRKHS L hL) hKL) ∧
        ¬ Function.Injective (diracMap hK hL hKL) ∧
        ¬ (DenseRange (rkhsInclusion hK hL (scalarKernel_kernelRKHS K hK)
              (scalarKernel_kernelRKHS L hL) hKL) ↔
            DenseRange (diracMap hK hL hKL)) := by
  obtain ⟨hdense, _, hnot_dense, _, _, hnot_inj⟩ := not_denseRange_rkhsInclusion_shiftedSzegoKernel
  refine ⟨shiftedSzegoKernel, szegoKernel, isPosDefKernel_shiftedSzegoKernel,
    isPosDefKernel_szegoKernel, shiftedSzegoKernel_le_szegoKernel, hdense, hnot_dense, hnot_inj,
    fun hiff ↦ hnot_dense (hiff.mpr hdense)⟩

end LoewnerDuality

/-! ### 3. Negative-binomial power kernels and Taylor/Dirac expansions on `(-1, 1)` -/

section IntervalPowerKernel

/-- Negative-binomial Taylor coefficient `a_k(n) = (n + k - 1).choose k` of `(1 - t)^{-n}`. -/
@[expose]
def negBinomCoeff (n k : ℕ) : ℕ := Nat.choose (n + k - 1) k

/-- Definitional unfolding of `negBinomCoeff`. -/
theorem negBinomCoeff_def (n k : ℕ) : negBinomCoeff n k = Nat.choose (n + k - 1) k := rfl

@[simp] theorem negBinomCoeff_zero (n : ℕ) : negBinomCoeff n 0 = 1 := by simp [negBinomCoeff]
@[simp] theorem negBinomCoeff_one (k : ℕ) : negBinomCoeff 1 k = 1 := by simp [negBinomCoeff]

/-- Positivity of `negBinomCoeff n k` for `1 ≤ n`. -/
theorem negBinomCoeff_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 < negBinomCoeff n k :=
  Nat.choose_pos (by omega)

/-- Rising-product factorial formula `((∏ j ∈ Finset.range k, (n + j : ℝ)) / k!) =
negBinomCoeff n k` for `1 ≤ n`. -/
theorem prod_div_factorial_eq_negBinomCoeff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∏ j ∈ Finset.range k, ((n : ℝ) + j)) / (k.factorial : ℝ) = (negBinomCoeff n k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
      show (∏ j ∈ Finset.range k, ((n : ℝ) + j)) * ((n : ℝ) + k) / (((k + 1 : ℕ) : ℝ) * k.factorial)
        = (((∏ j ∈ Finset.range k, ((n : ℝ) + j)) / k.factorial) * ((n : ℝ) + k)) / (k + 1 : ℕ)
        by ring, ih, div_eq_iff hk1_ne]
    have hnat : Nat.choose (n + k - 1) k * (n + k) =
        Nat.choose (n + (k + 1) - 1) (k + 1) * (k + 1) := by
      have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + k - 1)
      have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n + (k + 1) - 1)
      have hsub1 : n + k - 1 - k = n - 1 := by omega
      have hsub2 : n + (k + 1) - 1 - (k + 1) = n - 1 := by omega
      have htop : n + (k + 1) - 1 = (n + k - 1) + 1 := by omega
      have htop2 : (n + k - 1) + 1 = n + k := by omega
      rw [hsub1] at hf1
      rw [hsub2, htop, Nat.factorial_succ (n + k - 1), Nat.factorial_succ k, htop2] at hf2
      have hmul : (n + k - 1).choose k * (n + k) * (k.factorial * (n - 1).factorial) =
          (n + k).choose (k + 1) * (k + 1) * (k.factorial * (n - 1).factorial) := by
        calc (n + k - 1).choose k * (n + k) * (k.factorial * (n - 1).factorial)
            = ((n + k - 1).choose k * k.factorial * (n - 1).factorial) * (n + k) := by ring
          _ = (n + k - 1).factorial * (n + k) := by rw [hf1]
          _ = (n + k) * (n + k - 1).factorial := mul_comm _ _
          _ = (n + k).choose (k + 1) * ((k + 1) * k.factorial) * (n - 1).factorial := hf2.symm
          _ = (n + k).choose (k + 1) * (k + 1) * (k.factorial * (n - 1).factorial) := by ring
      have hpos : 0 < k.factorial * (n - 1).factorial :=
        mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - 1))
      simpa only [show n + (k + 1) - 1 = n + k by omega] using Nat.mul_right_cancel hpos hmul
    rw [negBinomCoeff_def, negBinomCoeff_def]; exact_mod_cast hnat

/-- Generalized binomial identity `(-1)^k * Ring.choose (-n) k = negBinomCoeff n k` over `ℝ` for
`1 ≤ n`. -/
theorem neg_one_pow_mul_ringChoose_neg_eq_negBinomCoeff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (-1 : ℝ) ^ k * Ring.choose (-(n : ℝ)) k = (negBinomCoeff n k : ℝ) := by
  rw [Ring.choose_neg]
  have harg : (n : ℝ) + (k : ℝ) - 1 = ((n + k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n + k), Nat.cast_add, Nat.cast_one]
  rw [harg, Units.smul_def, zsmul_eq_mul, Ring.choose_natCast, Int.cast_negOnePow, zpow_natCast,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, negBinomCoeff_def]

private lemma sum_antidiagonal_negBinomCoeff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ ij ∈ Finset.antidiagonal k, negBinomCoeff n ij.1) = negBinomCoeff (n + 1) k := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ negBinomCoeff n i)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, negBinomCoeff_def, negBinomCoeff_def, negBinomCoeff_def,
      show n + (k + 1) - 1 = n + k by omega, show n + 1 + (k + 1) - 1 = (n + k) + 1 by omega,
      show n + 1 + k - 1 = n + k by omega, Nat.choose_succ_succ]

private theorem summable_and_hasSum_negBinomCoeff_pow {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ ‖(negBinomCoeff n k : ℂ) * z ^ k‖) ∧
      HasSum (fun k : ℕ ↦ (negBinomCoeff n k : ℂ) * z ^ k) ((1 - z)⁻¹ ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp only [zero_add, negBinomCoeff_one, Nat.cast_one, one_mul, pow_one]
    exact ⟨by simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz,
      hasSum_geometric_of_norm_lt_one hz⟩
  | succ m ih =>
    obtain ⟨hsum_m, hhas_m⟩ := ih (by omega)
    have hsum_1 : Summable fun k : ℕ ↦ ‖z ^ k‖ := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
    have hconv : ∀ k : ℕ, (∑ ij ∈ Finset.antidiagonal k,
        ((negBinomCoeff (m + 1) ij.1 : ℂ) * z ^ ij.1) * z ^ ij.2) =
        (negBinomCoeff (m + 1 + 1) k : ℂ) * z ^ k := fun k ↦ by
      rw [Finset.sum_congr rfl fun ij hij ↦ by
          rw [mul_assoc, ← pow_add, Finset.mem_antidiagonal.mp hij],
        ← Finset.sum_mul, ← Nat.cast_sum, sum_antidiagonal_negBinomCoeff (by omega)]
    have hsum_next : Summable fun k : ℕ ↦ ‖(negBinomCoeff (m + 1 + 1) k : ℂ) * z ^ k‖ :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_m hsum_1).congr
        fun k ↦ congrArg norm (hconv k)
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_m hsum_1
    rw [hhas_m.tsum_eq, (hasSum_geometric_of_norm_lt_one hz).tsum_eq, ← pow_succ] at htsum
    have hhas_next := hsum_next.of_norm.hasSum
    rw [← tsum_congr hconv, ← htsum] at hhas_next
    exact ⟨hsum_next, hhas_next⟩

/-- Negative-binomial power kernel `K^n(x, y) = ((1 - x y)⁻¹)^n` on `(-1, 1)`. -/
@[expose]
def intervalPowerKernel (n : ℕ) (x y : Set.Ioo (-1 : ℝ) 1) : ℂ :=
  hadamardPow (fun a b : Set.Ioo (-1 : ℝ) 1 ↦ (1 - (a : ℂ) * (b : ℂ))⁻¹) n x y

/-- Definitional unfolding of `intervalPowerKernel`. -/
theorem intervalPowerKernel_def (n : ℕ) (x y : Set.Ioo (-1 : ℝ) 1) :
    intervalPowerKernel n x y =
      hadamardPow (fun a b : Set.Ioo (-1 : ℝ) 1 ↦ (1 - (a : ℂ) * (b : ℂ))⁻¹) n x y := rfl

@[simp, grind =]
theorem intervalPowerKernel_apply (n : ℕ) (x y : Set.Ioo (-1 : ℝ) 1) :
    intervalPowerKernel n x y = ((1 - (x : ℂ) * (y : ℂ))⁻¹) ^ n := by
  rw [intervalPowerKernel_def, hadamardPow_apply]

private lemma norm_mul_lt_one_Ioo (x y : Set.Ioo (-1 : ℝ) 1) : ‖(x : ℂ) * (y : ℂ)‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_lt.mpr ⟨x.2.1, x.2.2⟩, abs_lt.mpr ⟨y.2.1, y.2.2⟩,
    abs_nonneg (x : ℝ), abs_nonneg (y : ℝ)]

/-- Power-series expansion of `intervalPowerKernel n` on `(-1, 1)` for `1 ≤ n`. -/
theorem hasSum_intervalPowerKernel {n : ℕ} (hn : 1 ≤ n) (x y : Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ (negBinomCoeff n k : ℂ) * (x : ℂ) ^ k * (y : ℂ) ^ k)
      (intervalPowerKernel n x y) := by
  rw [intervalPowerKernel_apply]
  exact (summable_and_hasSum_negBinomCoeff_pow hn (norm_mul_lt_one_Ioo x y)).2.congr_fun
    fun _ ↦ by rw [mul_pow]; ring

/-- Every `intervalPowerKernel n` is a positive-definite kernel on `(-1, 1)`. -/
theorem isPosDefKernel_intervalPowerKernel (n : ℕ) : IsPosDefKernel (intervalPowerKernel n) :=
  (isPosDefKernel_of_hasSum_mul_conj (F := fun (k : ℕ) (a : Set.Ioo (-1 : ℝ) 1) ↦ (a : ℂ) ^ k)
    fun a b ↦ (hasSum_geometric_of_norm_lt_one (norm_mul_lt_one_Ioo a b)).congr_fun fun _ ↦ by
      rw [mul_pow, map_pow, Complex.conj_ofReal]).hadamardPow n

/-- Every `intervalPowerKernel n` is real-valued (`im = 0`). -/
theorem im_intervalPowerKernel (n : ℕ) (x y : Set.Ioo (-1 : ℝ) 1) :
    (intervalPowerKernel n x y).im = 0 := by
  rw [show intervalPowerKernel n x y = ((((1 - (x : ℝ) * (y : ℝ))⁻¹) ^ n : ℝ) : ℂ) by simp,
    Complex.ofReal_im]

/-- Canonical scaled-monomial feature family `\sqrt{a_k(n)} x^k` for `intervalPowerKernel n`. -/
@[expose]
def intervalPowerFeature (n k : ℕ) (x : Set.Ioo (-1 : ℝ) 1) : ℂ :=
  (Real.sqrt (negBinomCoeff n k) : ℂ) * (x : ℂ) ^ k

/-- Definitional unfolding of `intervalPowerFeature`. -/
theorem intervalPowerFeature_def (n k : ℕ) (x : Set.Ioo (-1 : ℝ) 1) :
    intervalPowerFeature n k x = (Real.sqrt (negBinomCoeff n k) : ℂ) * (x : ℂ) ^ k := rfl

@[simp, grind =]
theorem intervalPowerFeature_apply (n k : ℕ) (x : Set.Ioo (-1 : ℝ) 1) :
    intervalPowerFeature n k x = (Real.sqrt (negBinomCoeff n k) : ℂ) * (x : ℂ) ^ k := rfl

theorem hasSum_intervalPowerFeature {n : ℕ} (hn : 1 ≤ n) (x y : Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ intervalPowerFeature n k x * conj (intervalPowerFeature n k y))
      (intervalPowerKernel n x y) :=
  (hasSum_intervalPowerKernel hn x y).congr_fun fun k ↦ by
    simp only [intervalPowerFeature, map_mul, map_pow, Complex.conj_ofReal]
    have hsq : (Real.sqrt (negBinomCoeff n k) : ℂ) * (Real.sqrt (negBinomCoeff n k) : ℂ) =
        (negBinomCoeff n k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    calc (Real.sqrt (negBinomCoeff n k) : ℂ) * (x : ℂ) ^ k *
          ((Real.sqrt (negBinomCoeff n k) : ℂ) * (y : ℂ) ^ k)
        = ((Real.sqrt (negBinomCoeff n k) : ℂ) * (Real.sqrt (negBinomCoeff n k) : ℂ)) *
            (x : ℂ) ^ k * (y : ℂ) ^ k := by ring
      _ = (negBinomCoeff n k : ℂ) * (x : ℂ) ^ k * (y : ℂ) ^ k := by rw [hsq]

private def realToComplexPowerSeries (c : ℕ → ℂ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun k ↦ (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ).smulRight (c k)

private lemma realToComplexPowerSeries_apply (c : ℕ → ℂ) (k : ℕ) (t : ℝ) :
    realToComplexPowerSeries c k (fun _ ↦ t) = c k * (t : ℂ) ^ k := by
  simp [realToComplexPowerSeries, Algebra.smul_def, mul_comm]

private lemma norm_realToComplexPowerSeries_le (c : ℕ → ℂ) (k : ℕ) :
    ‖realToComplexPowerSeries c k‖ ≤ ‖c k‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ by
    change ‖(List.ofFn m).prod • c k‖ ≤ ‖c k‖ * ∏ i, ‖m i‖
    rw [norm_smul, List.prod_ofFn, Real.norm_eq_abs, Finset.abs_prod]
    simp_rw [← Real.norm_eq_abs]; rw [mul_comm]

private lemma summable_weighted_power_of_memℓp {n : ℕ} (hn : 1 ≤ n) {u : ℕ → ℂ}
    (hu : Memℓp u 2) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ‖u k * (Real.sqrt (negBinomCoeff n k) : ℂ)‖ * r ^ k := by
  have hu2 : Summable fun k : ℕ ↦ ‖u k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp hu
  have hr2_lt : ‖((r ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]; nlinarith
  have hw2 : Summable fun k : ℕ ↦ (Real.sqrt (negBinomCoeff n k) * r ^ k) ^ 2 :=
    (summable_and_hasSum_negBinomCoeff_pow hn hr2_lt).1.congr fun k ↦ by
      rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg r), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul,
        mul_comm 2 k, pow_mul]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_assoc]
      nlinarith [sq_nonneg (‖u k‖ - Real.sqrt (negBinomCoeff n k) * r ^ k)])
    ((hu2.add hw2).mul_left (1 / 2))

private lemma hasFPowerSeriesOnBall_tsum_of_memℓp {n : ℕ} (hn : 1 ≤ n) {u : ℕ → ℂ}
    (hu : Memℓp u 2) :
    HasFPowerSeriesOnBall
      (fun t : ℝ ↦ ∑' k : ℕ, (u k * (Real.sqrt (negBinomCoeff n k) : ℂ)) * (t : ℂ) ^ k)
      (realToComplexPowerSeries (fun k ↦ u k * (Real.sqrt (negBinomCoeff n k) : ℂ))) 0 1 := by
  let c : ℕ → ℂ := fun k ↦ u k * (Real.sqrt (negBinomCoeff n k) : ℂ)
  let p := realToComplexPowerSeries c
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := ENNReal.le_of_forall_nnreal_lt fun r hr ↦ by
    have hsum := summable_weighted_power_of_memℓp hn hu r.coe_nonneg (by exact_mod_cast hr)
    exact p.le_radius_of_bound (∑' k, ‖c k‖ * (r : ℝ) ^ k) fun k ↦
      (mul_le_mul_of_nonneg_right (norm_realToComplexPowerSeries_le c k) (by positivity)).trans
        (hsum.le_tsum k fun _ _ ↦ by positivity)
  refine { r_le := hrad, r_pos := zero_lt_one, hasSum := fun {t} ht ↦ ?_ }
  rw [zero_add]
  have hp := p.hasSum (Metric.eball_subset_eball hrad ht)
  have hp' : HasSum (fun k : ℕ ↦ c k * (t : ℂ) ^ k) (FormalMultilinearSeries.sum p t) :=
    hp.congr_fun fun k ↦ (realToComplexPowerSeries_apply c k t).symm
  change HasSum (fun k : ℕ ↦ p k fun _ ↦ t) (∑' k : ℕ, c k * (t : ℂ) ^ k)
  rw [hp'.tsum_eq]; exact hp

private lemma iteratedDeriv_zero_tsum_of_memℓp {n : ℕ} (hn : 1 ≤ n) {u : ℕ → ℂ}
    (hu : Memℓp u 2) (k : ℕ) :
    iteratedDeriv k
        (fun t : ℝ ↦ ∑' m : ℕ, (u m * (Real.sqrt (negBinomCoeff n m) : ℂ)) * (t : ℂ) ^ m) 0 =
      (k.factorial : ℂ) * (u k * (Real.sqrt (negBinomCoeff n k) : ℂ)) := by
  have hfact := (hasFPowerSeriesOnBall_tsum_of_memℓp hn hu).factorial_smul (1 : ℝ) k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [← hfact, realToComplexPowerSeries_apply, Complex.ofReal_one, one_pow, mul_one, nsmul_eq_mul]

/-- Injectivity of `l2SynthesisMap (intervalPowerFeature n)` for `1 ≤ n`. -/
theorem injective_l2SynthesisMap_intervalPowerFeature {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (l2SynthesisMap (intervalPowerFeature n)) := by
  intro u₁ u₂ hu
  let d := u₁ - u₂
  let g : ℝ → ℂ := fun t ↦ ∑' k : ℕ, (d k * (Real.sqrt (negBinomCoeff n k) : ℂ)) * (t : ℂ) ^ k
  have hg_zero : g =ᶠ[𝓝 0] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)] with t ht
    let x : Set.Ioo (-1 : ℝ) 1 := ⟨t, ht⟩
    have hs : ∀ u : lp (fun _ : ℕ ↦ ℂ) 2, Summable fun k : ℕ ↦ u k * intervalPowerFeature n k x :=
      fun u ↦ Summable.of_norm ((summable_weighted_power_of_memℓp hn u.2 (abs_nonneg t)
        (abs_lt.mpr ⟨ht.1, ht.2⟩)).congr fun k ↦ by
          change ‖(u : ℕ → ℂ) k * (Real.sqrt (negBinomCoeff n k) : ℂ)‖ * |t| ^ k =
            ‖(u : ℕ → ℂ) k * ((Real.sqrt (negBinomCoeff n k) : ℂ) * (t : ℂ) ^ k)‖
          rw [← mul_assoc, norm_mul]; simp [Real.norm_eq_abs])
    change ∑' k : ℕ, (d k * (Real.sqrt (negBinomCoeff n k) : ℂ)) * (x : ℂ) ^ k = 0
    have hterm : (fun k : ℕ ↦ (d k * (Real.sqrt (negBinomCoeff n k) : ℂ)) * (x : ℂ) ^ k) =
        fun k : ℕ ↦ u₁ k * intervalPowerFeature n k x - u₂ k * intervalPowerFeature n k x :=
      funext fun k ↦ by simp only [d, lp.coeFn_sub, Pi.sub_apply, intervalPowerFeature]; ring
    rw [hterm, (hs u₁).tsum_sub (hs u₂), ← l2SynthesisMap_apply, ← l2SynthesisMap_apply,
      congrFun hu x, sub_self]
  refine sub_eq_zero.mp (lp.ext (funext fun k ↦ ?_))
  have hderiv := Filter.EventuallyEq.iteratedDeriv_eq k hg_zero
  rw [iteratedDeriv_const_zero] at hderiv
  have hval := (iteratedDeriv_zero_tsum_of_memℓp hn d.2 k).symm.trans hderiv
  have hfact_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsqrt_ne : (Real.sqrt (negBinomCoeff n k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (negBinomCoeff_pos hn k))).ne'
  rcases mul_eq_zero.mp hval with hf | hprod
  · exact absurd hf hfact_ne
  · rcases mul_eq_zero.mp hprod with hdk | hs
    · exact hdk
    · exact absurd hs hsqrt_ne

/-- Scaled monomial orthonormal basis `{\sqrt{a_k} x^k}_{k ∈ ℕ}` of
`KernelRKHS (intervalPowerKernel n) _` for `1 ≤ n`. -/
def intervalPowerBasis {n : ℕ} (hn : 1 ≤ n) :
    HilbertBasis ℕ ℂ
      (KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum (hasSum_intervalPowerFeature hn)
    (isPosDefKernel_intervalPowerKernel n)).2.mpr
      (injective_l2SynthesisMap_intervalPowerFeature hn)).choose

@[simp, grind =]
theorem intervalPowerBasis_apply {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : Set.Ioo (-1 : ℝ) 1) :
    intervalPowerBasis hn k x = (Real.sqrt (negBinomCoeff n k) : ℂ) * (x : ℂ) ^ k :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum (hasSum_intervalPowerFeature hn)
    (isPosDefKernel_intervalPowerKernel n)).2.mpr
      (injective_l2SynthesisMap_intervalPowerFeature hn)).choose_spec k x

/-- Linear isometric equivalence between `KernelRKHS (intervalPowerKernel n) _` and `ℓ²(ℕ, ℂ)`. -/
@[expose]
def intervalPowerRKHSEquivLp {n : ℕ} (hn : 1 ≤ n) :
    KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n) ≃ₗᵢ[ℂ]
      lp (fun _ : ℕ ↦ ℂ) 2 := (intervalPowerBasis hn).repr

/-- Definitional unfolding of `intervalPowerRKHSEquivLp`. -/
theorem intervalPowerRKHSEquivLp_def {n : ℕ} (hn : 1 ≤ n) :
    intervalPowerRKHSEquivLp hn = (intervalPowerBasis hn).repr := rfl

/-- `k`-th Taylor coefficient `c_k(f) = \sqrt{a_k} ⟪b_k, f⟫` of `f`. -/
@[expose]
def intervalPowerTaylorCoeff {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) (k : ℕ) : ℂ :=
  (Real.sqrt (negBinomCoeff n k) : ℂ) * (intervalPowerRKHSEquivLp hn f) k

/-- Definitional unfolding of `intervalPowerTaylorCoeff`. -/
theorem intervalPowerTaylorCoeff_def {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) (k : ℕ) :
    intervalPowerTaylorCoeff hn f k =
      (Real.sqrt (negBinomCoeff n k) : ℂ) * (intervalPowerRKHSEquivLp hn f) k := rfl

@[simp, grind =]
theorem intervalPowerTaylorCoeff_div_sqrt {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) (k : ℕ) :
    intervalPowerTaylorCoeff hn f k / (Real.sqrt (negBinomCoeff n k) : ℂ) =
      (intervalPowerRKHSEquivLp hn f) k :=
  mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (negBinomCoeff_pos hn k))).ne')

/-- Weighted `ℓ²` membership `(c_k / \sqrt{a_k}) ∈ ℓ²` and squared-norm identity
`‖f‖ ^ 2 = ∑' k, ‖c_k‖ ^ 2 / a_k`. -/
theorem memℓp_and_norm_sq_intervalPowerTaylorCoeff {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) :
    Memℓp (fun k : ℕ ↦ intervalPowerTaylorCoeff hn f k / (Real.sqrt (negBinomCoeff n k) : ℂ)) 2 ∧
      ‖f‖ ^ 2 = ∑' k : ℕ, ‖intervalPowerTaylorCoeff hn f k‖ ^ 2 / (negBinomCoeff n k : ℝ) := by
  simp only [intervalPowerTaylorCoeff_div_sqrt]
  refine ⟨(intervalPowerRKHSEquivLp hn f).2, ?_⟩
  have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (intervalPowerRKHSEquivLp hn f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hlp
  rw [hlp]; refine tsum_congr fun k ↦ ?_
  have hpos : (0 : ℝ) < negBinomCoeff n k := Nat.cast_pos.mpr (negBinomCoeff_pos hn k)
  rw [intervalPowerTaylorCoeff_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hpos.le, mul_div_cancel_left₀ _ hpos.ne']

/-- Pointwise Taylor series expansion `HasSum (fun k ↦ c_k(f) * x^k) (f x)` on `(-1, 1)`. -/
theorem hasSum_intervalPowerTaylorCoeff {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n))
    (x : Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ intervalPowerTaylorCoeff hn f k * (x : ℂ) ^ k) (f x) := by
  have hh := (RKHS.eval _ x).hasSum ((intervalPowerBasis hn).hasSum_repr f)
  rw [RKHS.eval_apply] at hh
  exact hh.congr_fun fun k ↦ by
    simp only [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      intervalPowerBasis_apply, intervalPowerTaylorCoeff_def, intervalPowerRKHSEquivLp_def]; ring

/-- Canonical real-analytic extension `intervalPowerExt hn f : ℝ → ℂ` of `f`. -/
@[expose]
def intervalPowerExt {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) (t : ℝ) : ℂ :=
  ∑' k : ℕ, intervalPowerTaylorCoeff hn f k * (t : ℂ) ^ k

/-- Definitional unfolding of `intervalPowerExt`. -/
theorem intervalPowerExt_def {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) (t : ℝ) :
    intervalPowerExt hn f t = ∑' k : ℕ, intervalPowerTaylorCoeff hn f k * (t : ℂ) ^ k := rfl

@[simp, grind =]
theorem intervalPowerExt_coe {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n))
    (x : Set.Ioo (-1 : ℝ) 1) : intervalPowerExt hn f (x : ℝ) = f x :=
  (hasSum_intervalPowerTaylorCoeff hn f x).tsum_eq

/-- `intervalPowerExt hn f` is real-analytic on a neighborhood of every point of `(-1, 1)`. -/
theorem analyticOnNhd_intervalPowerExt {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) :
    AnalyticOnNhd ℝ (intervalPowerExt hn f) (Set.Ioo (-1 : ℝ) 1) := by
  have heball : Set.Ioo (-1 : ℝ) 1 = Metric.eball (0 : ℝ) 1 := by
    ext t; simp [Metric.mem_eball, edist_dist, abs_lt, ENNReal.ofReal_lt_one]
  have hp := (hasFPowerSeriesOnBall_tsum_of_memℓp hn (intervalPowerRKHSEquivLp hn f).2
    ).analyticOnNhd
  have heq : intervalPowerExt hn f = fun t : ℝ ↦ ∑' k : ℕ,
      ((intervalPowerRKHSEquivLp hn f) k * (Real.sqrt (negBinomCoeff n k) : ℂ)) * (t : ℂ) ^ k :=
    funext fun t ↦ tsum_congr fun k ↦ by rw [intervalPowerTaylorCoeff_def]; ring
  rwa [heball, heq]

/-- `intervalPowerExt hn f` is `ContDiffOn ℝ ∞` on `(-1, 1)`. -/
theorem contDiffOn_intervalPowerExt {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) :
    ContDiffOn ℝ ∞ (intervalPowerExt hn f) (Set.Ioo (-1 : ℝ) 1) :=
  (analyticOnNhd_intervalPowerExt hn f).contDiffOn_of_completeSpace

/-- The `k`-th derivative of `intervalPowerExt hn f` at `0` equals `k! * c_k(f)`. -/
theorem iteratedDeriv_intervalPowerExt_zero {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) (k : ℕ) :
    iteratedDeriv k (intervalPowerExt hn f) 0 =
      (k.factorial : ℂ) * intervalPowerTaylorCoeff hn f k := by
  have heq : intervalPowerExt hn f = fun t : ℝ ↦ ∑' m : ℕ,
      ((intervalPowerRKHSEquivLp hn f) m * (Real.sqrt (negBinomCoeff n m) : ℂ)) * (t : ℂ) ^ m :=
    funext fun t ↦ tsum_congr fun m ↦ by rw [intervalPowerTaylorCoeff_def]; ring
  rw [heq, iteratedDeriv_zero_tsum_of_memℓp hn (intervalPowerRKHSEquivLp hn f).2 k,
    intervalPowerTaylorCoeff_def, mul_comm ((Real.sqrt (negBinomCoeff n k) : ℂ))]

/-- Any `g : ℝ → ℂ` agreeing with `f` on `(-1, 1)` has `iteratedDeriv k g 0 = k! * c_k(f)`. -/
theorem iteratedDeriv_zero_of_eqOn_intervalPowerRKHS {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n))
    {g : ℝ → ℂ} (hg : ∀ x : Set.Ioo (-1 : ℝ) 1, g x = f x) (k : ℕ) :
    iteratedDeriv k g 0 = (k.factorial : ℂ) * intervalPowerTaylorCoeff hn f k := by
  have hev : g =ᶠ[𝓝 0] intervalPowerExt hn f := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)] with t ht
    exact (hg ⟨t, ht⟩).trans (intervalPowerExt_coe hn f ⟨t, ht⟩).symm
  rw [Filter.EventuallyEq.iteratedDeriv_eq k hev, iteratedDeriv_intervalPowerExt_zero hn f k]

private lemma inv_factorial_mul_iteratedDeriv_intervalPowerExt {n : ℕ} (hn : 1 ≤ n)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ * iteratedDeriv k (intervalPowerExt hn f) 0 =
      ⟪(Real.sqrt (negBinomCoeff n k) : ℂ) • intervalPowerBasis hn k, f⟫_ℂ := by
  rw [iteratedDeriv_intervalPowerExt_zero hn f k,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    intervalPowerTaylorCoeff_def, intervalPowerRKHSEquivLp_def, HilbertBasis.repr_apply_apply,
    inner_smul_left, Complex.conj_ofReal]

/-- Normalized Taylor derivative functional `D^k / k!` sending `f` to
`(k!)⁻¹ * (d/dt)^k (intervalPowerExt hn f)|_{t=0}`. -/
@[expose]
def taylorDerivFunctional {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    StrongDual ℂ (KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) where
  toFun f := (k.factorial : ℂ)⁻¹ * iteratedDeriv k (intervalPowerExt hn f) 0
  map_add' f g := by simp [inv_factorial_mul_iteratedDeriv_intervalPowerExt hn, inner_add_right]
  map_smul' r f := by simp [inv_factorial_mul_iteratedDeriv_intervalPowerExt hn, inner_smul_right]
  cont := by
    rw [show (fun f ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k (intervalPowerExt hn f) 0) =
      ⇑(InnerProductSpace.toDual ℂ _
        ((Real.sqrt (negBinomCoeff n k) : ℂ) • intervalPowerBasis hn k)) from
      funext fun f ↦ inv_factorial_mul_iteratedDeriv_intervalPowerExt hn f k]
    exact (InnerProductSpace.toDual ℂ _ _).continuous

@[simp, grind =]
theorem taylorDerivFunctional_apply {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) :
    taylorDerivFunctional hn k f =
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (intervalPowerExt hn f) 0 := rfl

theorem taylorDerivFunctional_eq_taylorCoeff {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (f : KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) :
    taylorDerivFunctional hn k f = intervalPowerTaylorCoeff hn f k := by
  rw [taylorDerivFunctional_apply, iteratedDeriv_intervalPowerExt_zero hn f k,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

theorem taylorDerivFunctional_eq_toDual {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    taylorDerivFunctional hn k =
      InnerProductSpace.toDual ℂ _
        ((Real.sqrt (negBinomCoeff n k) : ℂ) • intervalPowerBasis hn k) :=
  ContinuousLinearMap.ext fun f ↦ inv_factorial_mul_iteratedDeriv_intervalPowerExt hn f k

private def lpConjEquiv : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ⋆[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ conj (u k), memℓp_gen (by
    exact ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp u.2).congr fun _ ↦ by simp)⟩
  invFun u := ⟨fun k ↦ conj (u k), memℓp_gen (by
    exact ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp u.2).congr fun _ ↦ by simp)⟩
  map_add' u v := lp.ext (funext fun k ↦ map_add _ _ _)
  map_smul' r u := lp.ext (funext fun k ↦ map_mul _ _ _)
  left_inv u := lp.ext (funext fun k ↦ Complex.conj_conj (u k))
  right_inv u := lp.ext (funext fun k ↦ Complex.conj_conj (u k))
  norm_map' u := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (⟨fun k ↦ conj (u k), memℓp_gen (by
        exact ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp u.2).congr
          fun _ ↦ by simp)⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_conj] at h1 h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h2.trans h1.symm)

/-- Canonical complex-linear isometric equivalence between
`StrongDual ℂ (KernelRKHS (intervalPowerKernel n) _)` and `ℓ²(ℕ, ℂ)` sending
`(\sqrt{a_k})⁻¹ • taylorDerivFunctional hn k` to the `k`-th standard basis vector. -/
def intervalPowerDualEquivLp {n : ℕ} (hn : 1 ≤ n) :
    StrongDual ℂ (KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) ≃ₗᵢ[ℂ]
      lp (fun _ : ℕ ↦ ℂ) 2 :=
  (InnerProductSpace.toDual ℂ _).symm.trans ((intervalPowerBasis hn).repr.trans lpConjEquiv)

@[simp]
theorem intervalPowerDualEquivLp_symm_single {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (intervalPowerDualEquivLp hn).symm (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) =
      (Real.sqrt (negBinomCoeff n k) : ℂ)⁻¹ • taylorDerivFunctional hn k := by
  have hsqrt_ne : (Real.sqrt (negBinomCoeff n k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (negBinomCoeff_pos hn k))).ne'
  have hsingle : lpConjEquiv.symm (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) :=
    lp.ext (funext fun m ↦ by
      change conj ((lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) m) =
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) m
      by_cases hmk : m = k <;> simp [hmk, lp.single_apply])
  change InnerProductSpace.toDual ℂ _ ((intervalPowerBasis hn).repr.symm
    (lpConjEquiv.symm (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)))) = _
  rw [hsingle, (intervalPowerBasis hn).repr_symm_single, taylorDerivFunctional_eq_toDual,
    map_smulₛₗ, Complex.conj_ofReal, inv_smul_smul₀ hsqrt_ne]

/-- Dual orthonormal basis of `DiracCompletion (intervalPowerKernel n) _` whose image under
`diracCompletionLinearEquivDual` is `{D^k / (k! \sqrt{a_k})}_{k ∈ ℕ}`. -/
def intervalPowerDiracBasis {n : ℕ} (hn : 1 ≤ n) :
    HilbertBasis ℕ ℂ
      (DiracCompletion (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) :=
  HilbertBasis.ofRepr
    ((diracCompletionLinearEquivDual (intervalPowerKernel n)
      (isPosDefKernel_intervalPowerKernel n)
      (scalarKernel_kernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n))
      (im_intervalPowerKernel n)).trans (intervalPowerDualEquivLp hn))

@[simp]
theorem diracCompletionLinearEquivDual_intervalPowerDiracBasis {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    diracCompletionLinearEquivDual (intervalPowerKernel n)
      (isPosDefKernel_intervalPowerKernel n)
      (scalarKernel_kernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n))
      (im_intervalPowerKernel n) (intervalPowerDiracBasis hn k) =
      (Real.sqrt (negBinomCoeff n k) : ℂ)⁻¹ • taylorDerivFunctional hn k := by
  let e := diracCompletionLinearEquivDual (intervalPowerKernel n)
    (isPosDefKernel_intervalPowerKernel n)
    (scalarKernel_kernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n))
    (im_intervalPowerKernel n)
  have hb : intervalPowerDiracBasis hn k =
      (e.trans (intervalPowerDualEquivLp hn)).symm
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) :=
    (HilbertBasis.repr_symm_single (intervalPowerDiracBasis hn) k).symm
  rw [hb]; change e (e.symm ((intervalPowerDualEquivLp hn).symm
    (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)))) = _
  rw [e.apply_symm_apply, intervalPowerDualEquivLp_symm_single]

/-- Weighted `ℓ²` characterization and series expansion of `StrongDual` along
`taylorDerivFunctional`. -/
theorem hasSum_and_memℓp_strongDual_intervalPowerRKHS {n : ℕ} (hn : 1 ≤ n)
    (ℓ : StrongDual ℂ
      (KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n))) :
    let d : ℕ → ℂ := fun k ↦
      (Real.sqrt (negBinomCoeff n k) : ℂ)⁻¹ * ((intervalPowerDualEquivLp hn ℓ) : ℕ → ℂ) k
    Memℓp (fun k ↦ d k * (Real.sqrt (negBinomCoeff n k) : ℂ)) 2 ∧
      HasSum (fun k ↦ d k • taylorDerivFunctional hn k) ℓ ∧
      ‖ℓ‖ ^ 2 = ∑' k : ℕ, ‖d k * (Real.sqrt (negBinomCoeff n k) : ℂ)‖ ^ 2 := by
  intro d
  let u := intervalPowerDualEquivLp hn ℓ
  have hmul : ∀ k : ℕ, d k * (Real.sqrt (negBinomCoeff n k) : ℂ) = (u : ℕ → ℂ) k := fun k ↦ by
    have hsqrt_ne : (Real.sqrt (negBinomCoeff n k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (negBinomCoeff_pos hn k))).ne'
    simp only [d, u]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  simp_rw [hmul]; refine ⟨u.2, ?_, ?_⟩
  · have hh := (intervalPowerDualEquivLp hn).symm.toLinearIsometry.toContinuousLinearMap.hasSum
      (lp.hasSum_single (p := 2) (by norm_num) u)
    have hsum_eq : (intervalPowerDualEquivLp hn).symm.toLinearIsometry.toContinuousLinearMap u =
        ℓ := (intervalPowerDualEquivLp hn).symm_apply_apply ℓ
    rw [hsum_eq] at hh; refine hh.congr_fun fun k ↦ ?_
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    have hsingle : lp.single (E := fun _ : ℕ ↦ ℂ) 2 k ((u : ℕ → ℂ) k) =
        ((u : ℕ → ℂ) k) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) :=
      lp.ext (funext fun m ↦ by simp [lp.single_apply, Pi.single_apply])
    rw [hsingle, map_smul, intervalPowerDualEquivLp_symm_single, smul_smul, mul_comm]
  · have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
    simpa only [u, ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using hlp

/-- **Dirac derivative expansion** on `(-1, 1)`: for `1 ≤ n` and every `x : Set.Ioo (-1 : ℝ) 1`,
point evaluation `RKHS.eval (KernelRKHS (intervalPowerKernel n) _) x` expands unconditionally in
`StrongDual` norm as `∑_{k=0}^∞ x^k (D^k / k!)`. -/
theorem hasSum_dirac_taylorDerivFunctional {n : ℕ} (hn : 1 ≤ n) (x : Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ (x : ℂ) ^ k • taylorDerivFunctional hn k)
      (RKHS.eval
        (KernelRKHS (intervalPowerKernel n) (isPosDefKernel_intervalPowerKernel n)) x) := by
  let hKn := isPosDefKernel_intervalPowerKernel n
  let H_n := KernelRKHS (intervalPowerKernel n) hKn
  refine (hasSum_and_memℓp_strongDual_intervalPowerRKHS hn (RKHS.eval H_n x)).2.1.congr_fun
    fun k ↦ ?_
  have heval_dual : RKHS.eval H_n x =
      InnerProductSpace.toDual ℂ H_n (reproducingVec (intervalPowerKernel n) hKn x) := by
    ext f; rw [RKHS.eval_apply, InnerProductSpace.toDual_apply_apply, inner_reproducingVec]
  have hcoeff : ((intervalPowerDualEquivLp hn (RKHS.eval H_n x)) : ℕ → ℂ) k =
      (Real.sqrt (negBinomCoeff n k) : ℂ) * (x : ℂ) ^ k := by
    rw [heval_dual]
    change conj (((intervalPowerBasis hn).repr
      ((InnerProductSpace.toDual ℂ H_n).symm
        (InnerProductSpace.toDual ℂ H_n (reproducingVec (intervalPowerKernel n) hKn x)))) k) = _
    rw [LinearIsometryEquiv.symm_apply_apply, HilbertBasis.repr_apply_apply,
      ← inner_conj_symm, inner_reproducingVec, intervalPowerBasis_apply, Complex.conj_conj]
  have hsqrt_ne : (Real.sqrt (negBinomCoeff n k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (negBinomCoeff_pos hn k))).ne'
  dsimp only; rw [hcoeff, inv_mul_cancel_left₀ hsqrt_ne]

end IntervalPowerKernel

end Papers.arxiv_2501_11206

end
