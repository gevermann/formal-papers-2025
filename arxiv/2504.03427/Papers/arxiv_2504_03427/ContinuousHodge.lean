module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Family
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerAlgebra
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic

/-!
# Continuous Differential Forms, Laplace--Beltrami Energy, and Heat-Kernel Assumptions

This module formalizes the nonnegative Laplace--Beltrami operator, smooth empirical differential
forms, continuous up Dirichlet energy, and the heat-kernel, Gaussian upper-bound, and smoothness
predicates from Sections 4 and 5.1 of `arXiv:2504.03427v2`.

## Main declarations

* `posLaplaceBeltrami`, `inner_mgradient_eq_posLaplaceBeltrami`: nonnegative Laplace--Beltrami
  operator and carré du champ product rule.
* `alternatingFormInner_mextDeriv_ofFunction`,
  `alternatingFormInner_wedgeFamily_mextDeriv_ofFunction`, `contEmpiricalForm`,
  `mextDeriv_contEmpiricalForm`: smooth empirical forms and Gram-determinant inner-product formula.
* `contUpDirichletEnergy`, `contUpDirichletEnergy_eq_integralTopForm_codifferential`,
  `contUpDirichletEnergy_contEmpiricalForm`: continuous up Dirichlet energy.
* `extendOne`, `heatOp`, `IsHeatKernel`, `IsHeatTaylorBounded`, `IsGaussianHeatKernelBounded`:
  heat semigroup operator, heat kernel characterization, and quantitative bounds.

## Source correspondence

- Section 4 (`\label{section:LapMfld}`): `\eqref{eq:integral:kernel}` and continuous up
  Dirichlet energy.
- Section 5.1 (`\label{section:mainResult}`): `\eqref{eq:definition:emprical:l:form}`,
  Assumptions `\label{Ass:GHB}` and `\label{Ass:SP}`.
- Section 6 (`\label{section:bias}`): carré du champ identity `\eqref{eq:chain:rule}`.
-/

public section

noncomputable section

open Bundle Matrix MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2504_03427

/-! ### Section 1: Positive Laplace--Beltrami operator and exact-form Gram determinants -/

section PosLaplaceBeltrami

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The nonnegative Laplace--Beltrami operator `Δ f = -div (grad f)` on a smooth Riemannian
manifold, matching the nonnegative sign convention `⟨f, Δ f⟩ = ∫ ‖∇f‖²`. -/
def posLaplaceBeltrami (f : M → ℝ) (x : M) : ℝ :=
  -TauCeti.Manifold.laplaceBeltrami I f x

/-- Unfolding lemma for `posLaplaceBeltrami`. -/
theorem posLaplaceBeltrami_def (f : M → ℝ) (x : M) :
    posLaplaceBeltrami I f x = -TauCeti.Manifold.laplaceBeltrami I f x :=
  (rfl)

/-- The positive Laplace--Beltrami operator vanishes on constants. -/
@[simp]
theorem posLaplaceBeltrami_const (c : ℝ) (x : M) :
    posLaplaceBeltrami I (fun _ : M ↦ c) x = 0 := by
  simp [posLaplaceBeltrami]

/-- The carré du champ product rule for `C²` functions:
`⟪∇f, ∇g⟫_x = (1 / 2) * (f(x) Δg(x) + g(x) Δf(x) - Δ(fg)(x))`. -/
theorem inner_mgradient_eq_posLaplaceBeltrami {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (x : M) :
    inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I g x) =
      (1 / 2 : ℝ) * (f x * posLaplaceBeltrami I g x + g x * posLaplaceBeltrami I f x -
        posLaplaceBeltrami I (f * g) x) := by
  have hmul := TauCeti.Manifold.laplaceBeltrami_mul I hf hg x
  simp only [posLaplaceBeltrami_def]
  linarith

end PosLaplaceBeltrami

section ExactFormGram

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The musical identification `alternatingFormEquiv` sends the wedge of tangent gradients
`∇f_0 ∧ ⋯ ∧ ∇f_{ℓ-1}` to the wedge of exact 1-forms `df_0 ∧ ⋯ ∧ df_{ℓ-1}` at `x`. -/
private theorem alternatingFormEquiv_ιMulti_mgradient {ℓ : ℕ} (f : Fin ℓ → M → ℝ) (x : M) :
    alternatingFormEquiv (TangentSpace I x) ℓ
        (exteriorPower.ιMulti ℝ ℓ (fun a ↦ TauCeti.Manifold.mgradient I (f a) x)) =
      RoughForm.wedgeFamily (fun a ↦ mextDeriv (RoughForm.ofFunction I (f a))) x := by
  ext v
  rw [alternatingFormEquiv_ιMulti_apply, RoughForm.wedgeFamily_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
    TauCeti.Manifold.inner_mgradient]

/-- The pointwise inner product of two exact 1-forms `df` and `dg` equals the Riemannian inner
product of their gradients `⟪∇f, ∇g⟫`. -/
theorem alternatingFormInner_mextDeriv_ofFunction (f g : M → ℝ) (x : M) :
    alternatingFormInner (TangentSpace I x) 1
        (mextDeriv (RoughForm.ofFunction I f) x)
        (mextDeriv (RoughForm.ofFunction I g) x) =
      inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I g x) := by
  have h1 (h : M → ℝ) :
      mextDeriv (RoughForm.ofFunction I h) x =
        alternatingFormEquiv (TangentSpace I x) 1
          (exteriorPower.ιMulti ℝ 1 ![TauCeti.Manifold.mgradient I h x]) := by
    ext v
    rw [alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_one, Matrix.of_apply,
      Matrix.cons_val_zero, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, TauCeti.Manifold.inner_mgradient]
  rw [h1 f, h1 g, alternatingFormInner_alternatingFormEquiv, exteriorPower.inner_ιMulti_ιMulti,
    Matrix.det_fin_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_zero]

/-- **Gram-determinant formula for wedges of exact 1-forms**: at every `x : M`,
`⟨df_0 ∧ ⋯ ∧ df_{ℓ-1}, df_0 ∧ ⋯ ∧ df_{ℓ-1}⟩_x = det(⟪∇f_a(x), ∇f_b(x)⟫)`. -/
theorem alternatingFormInner_wedgeFamily_mextDeriv_ofFunction {ℓ : ℕ}
    (f : Fin ℓ → M → ℝ) (x : M) :
    alternatingFormInner (TangentSpace I x) ℓ
        (RoughForm.wedgeFamily (fun a ↦ mextDeriv (RoughForm.ofFunction I (f a))) x)
        (RoughForm.wedgeFamily (fun a ↦ mextDeriv (RoughForm.ofFunction I (f a))) x) =
      (Matrix.of fun a b : Fin ℓ ↦
        inner ℝ (TauCeti.Manifold.mgradient I (f a) x)
          (TauCeti.Manifold.mgradient I (f b) x)).det := by
  rw [← alternatingFormEquiv_ιMulti_mgradient, alternatingFormInner_alternatingFormEquiv,
    exteriorPower.inner_ιMulti_ιMulti, ← Matrix.det_transpose]
  congr 1

end ExactFormGram

section ContEmpiricalForm

/-- Helper: degree-cast invariance of `mextDeriv` on forms agreeing after `Fin.cast`. -/
private theorem mextDeriv_congr_degree {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {a b : ℕ} (h : a = b) {φ : RoughForm I M ℝ a}
    {ψ : RoughForm I M ℝ b} (hφψ : ∀ y u, φ y u = ψ y (u ∘ Fin.cast h.symm))
    (x : M) (v : Fin (a + 1) → TangentSpace I x) :
    mextDeriv φ x v = mextDeriv ψ x (v ∘ Fin.cast (congrArg (· + 1) h).symm) := by
  subst h
  have heq : φ = ψ := funext fun y ↦ ContinuousAlternatingMap.ext fun u ↦ by
    simpa only [Fin.cast_refl, Function.comp_id] using hφψ y u
  rw [heq, Fin.cast_refl, Function.comp_id]

/-- The smooth 1-form `df` associated to a smooth real function `f : M → ℝ`. -/
private def smoothDiffOne {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) : SmoothForm I M ℝ 1 :=
  mextDerivₗ I 0 (SmoothForm.ofFunction (I := I) (⟨f, hf⟩ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯))

private theorem coe_smoothDiffOne {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (smoothDiffOne (I := I) f hf).1 = mextDeriv (RoughForm.ofFunction I f) := by
  let g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨f, hf⟩
  have h1 : (smoothDiffOne (I := I) f hf).1 =
      (mextDerivₗ I 0 (SmoothForm.ofFunction (I := I) g)).1 := rfl
  rw [h1, mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The continuous empirical `m`-form `ω = f_0 (df_1 ∧ ⋯ ∧ df_m)` associated to `m + 1` smooth
functions `f : Fin (m + 1) → M → ℝ`. -/
def contEmpiricalForm {m : ℕ} (f : Fin (m + 1) → M → ℝ)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a)) : SmoothForm I M ℝ m :=
  ⟨fun x ↦ f 0 x • (SmoothForm.wedgeFamily
      fun a : Fin m ↦ smoothDiffOne (I := I) (f a.succ) (hf a.succ)).1 x,
    ((SmoothForm.wedgeFamily
      fun a : Fin m ↦ smoothDiffOne (I := I) (f a.succ) (hf a.succ)).isSmoothForm.fun_smul
      (hf 0)).mem_smoothBundleForms⟩

/-- Pointwise evaluation of the continuous empirical form `contEmpiricalForm`. -/
theorem contEmpiricalForm_apply {m : ℕ} (f : Fin (m + 1) → M → ℝ)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a)) (x : M) :
    (contEmpiricalForm (I := I) f hf).1 x =
      f 0 x • RoughForm.wedgeFamily
        (fun a : Fin m ↦ mextDeriv (RoughForm.ofFunction I (f a.succ))) x := by
  change f 0 x • (SmoothForm.wedgeFamily
      fun a : Fin m ↦ smoothDiffOne (I := I) (f a.succ) (hf a.succ)).1 x = _
  rw [SmoothForm.coe_wedgeFamily]
  simp only [coe_smoothDiffOne]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Helper: wedging a 1-form `α 0` on the left of `wedgeFamily (α ∘ Fin.succ)` yields
`wedgeFamily α`. -/
private theorem wedge_cons_wedgeFamily {m : ℕ} (α : Fin (m + 1) → RoughForm I M ℝ 1) (x : M)
    (v : Fin (m + 1) → TangentSpace I x) :
    (α 0).wedge (RoughForm.wedgeFamily (fun a : Fin m ↦ α a.succ)) x
        (v ∘ Fin.cast (show 1 + m = m + 1 by omega)) =
      RoughForm.wedgeFamily α x v := by
  let u : Fin (m + 1) → TangentSpace I x := fun a ↦
    Riemannian.Tensor.rieszDual x
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm (α a x))
  have hα (a : Fin (m + 1)) :
      α a x = alternatingFormEquiv (TangentSpace I x) 1 (exteriorPower.ιMulti ℝ 1 ![u a]) := by
    ext w
    rw [alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_one, Matrix.of_apply,
      Matrix.cons_val_zero, Riemannian.Tensor.inner_rieszDual]
    have hinv := Equiv.apply_symm_apply
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)) (α a x)
    have hval := congrArg (fun φ : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ ↦ φ w) hinv
    simpa only [ContinuousAlternatingMap.ofSubsingleton_apply_apply] using hval.symm
  have hfam {k : ℕ} (β : Fin k → RoughForm I M ℝ 1) (w : Fin k → TangentSpace I x)
      (hβ : ∀ a, β a x =
        alternatingFormEquiv (TangentSpace I x) 1 (exteriorPower.ιMulti ℝ 1 ![w a])) :
      RoughForm.wedgeFamily β x =
        alternatingFormEquiv (TangentSpace I x) k (exteriorPower.ιMulti ℝ k w) := by
    ext z
    rw [RoughForm.wedgeFamily_apply, alternatingFormEquiv_ιMulti_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, hβ j,
      alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_zero]
  have htail : RoughForm.wedgeFamily (fun a : Fin m ↦ α a.succ) x =
      alternatingFormEquiv (TangentSpace I x) m
        (exteriorPower.ιMulti ℝ m (fun a : Fin m ↦ u a.succ)) :=
    hfam _ _ fun a ↦ hα a.succ
  have hfull : RoughForm.wedgeFamily α x =
      alternatingFormEquiv (TangentSpace I x) (m + 1) (exteriorPower.ιMulti ℝ (m + 1) u) :=
    hfam _ _ hα
  have hwedge : (α 0).wedge (RoughForm.wedgeFamily (fun a : Fin m ↦ α a.succ)) x =
      alternatingFormEquiv (TangentSpace I x) (1 + m)
        (exteriorPower.ιMulti ℝ (1 + m) (Fin.append ![u 0] (fun a : Fin m ↦ u a.succ))) := by
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
      hα 0, htail, ← alternatingFormEquiv_wedge, exteriorPower.wedge_ιMulti]
  rw [hwedge, hfull, alternatingFormEquiv_ιMulti_apply, alternatingFormEquiv_ιMulti_apply]
  have hreindex :
      (Matrix.of fun i j : Fin (1 + m) ↦
          inner ℝ (Fin.append ![u 0] (fun a : Fin m ↦ u a.succ) j)
            ((v ∘ Fin.cast (show 1 + m = m + 1 by omega)) i)) =
        (Matrix.of fun i j : Fin (m + 1) ↦ inner ℝ (u j) (v i)).submatrix
          (finCongr (show 1 + m = m + 1 by omega))
          (finCongr (show 1 + m = m + 1 by omega)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, finCongr_apply, Function.comp_apply]
    congr 1
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    cases j with
    | zero =>
      have h0 : (⟨0, hj⟩ : Fin (1 + m)) = Fin.castAdd m (0 : Fin 1) := by ext; rfl
      rw [h0, Fin.append_left]
      rfl
    | succ j =>
      have hj' : j < m := by omega
      have h1 : (⟨j + 1, hj⟩ : Fin (1 + m)) = Fin.natAdd 1 ⟨j, hj'⟩ := by
        ext; simp [Fin.natAdd]; omega
      rw [h1, Fin.append_right]
      congr 1
      ext
      simp [Fin.natAdd]
      omega
  rw [hreindex, Matrix.det_submatrix_equiv_self]

/-- Helper: the wedge product of `m` closed smooth 1-forms is closed. -/
private theorem mextDeriv_wedgeFamily_closed {m : ℕ} (α : Fin m → SmoothForm I M ℝ 1)
    (hα : ∀ a, mextDeriv (α a).1 = 0) :
    mextDeriv (SmoothForm.wedgeFamily α).1 = 0 := by
  induction m with
  | zero =>
    funext x
    have hconst : (SmoothForm.wedgeFamily α).1 = RoughForm.ofFunction I (fun _ : M ↦ (1 : ℝ)) := by
      funext y
      ext v
      rw [SmoothForm.wedgeFamily_apply, Matrix.det_isEmpty, RoughForm.ofFunction_apply]
    rw [hconst, mextDeriv_ofFunction]
    ext v
    simp [mvfderiv_const]
  | succ m ih =>
    let tail : SmoothForm I M ℝ m := SmoothForm.wedgeFamily (fun a : Fin m ↦ α a.succ)
    let ψ : RoughForm I M ℝ (1 + m) := RoughForm.wedge (α 0).1 tail.1
    have hsplit : ∀ y (u : Fin (m + 1) → TangentSpace I y),
        (SmoothForm.wedgeFamily α).1 y u =
          ψ y (u ∘ Fin.cast (show 1 + m = m + 1 by omega)) := by
      intro y u
      dsimp only [ψ, tail]
      rw [SmoothForm.coe_wedgeFamily, SmoothForm.coe_wedgeFamily]
      exact (wedge_cons_wedgeFamily (fun a ↦ (α a).1) y u).symm
    funext x
    ext v
    rw [mextDeriv_congr_degree (show m + 1 = 1 + m by omega) hsplit x v,
      mextDeriv_wedge ((α 0).mdifferentiableAt x) (tail.mdifferentiableAt x),
      hα 0, ih (fun a ↦ α a.succ) (fun a ↦ hα a.succ)]
    simp [RoughForm.wedge_def, RoughForm.wedgeWith_apply']

/-- The exterior derivative of the continuous empirical `m`-form `f_0 (df_1 ∧ ⋯ ∧ df_m)` is
`df_0 ∧ df_1 ∧ ⋯ ∧ df_m`. -/
theorem mextDeriv_contEmpiricalForm {m : ℕ} (f : Fin (m + 1) → M → ℝ)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a)) :
    mextDeriv (contEmpiricalForm (I := I) f hf).1 =
      RoughForm.wedgeFamily (fun a : Fin (m + 1) ↦ mextDeriv (RoughForm.ofFunction I (f a))) := by
  let tail : SmoothForm I M ℝ m :=
    SmoothForm.wedgeFamily fun a : Fin m ↦ smoothDiffOne (I := I) (f a.succ) (hf a.succ)
  have hdtail : mextDeriv tail.1 = 0 :=
    mextDeriv_wedgeFamily_closed _ fun a ↦ by
      rw [coe_smoothDiffOne]
      exact mextDeriv_mextDeriv_ofFunction ((hf a.succ).of_le (by simp))
  have htail_eq : tail.1 =
      RoughForm.wedgeFamily (fun a : Fin m ↦ mextDeriv (RoughForm.ofFunction I (f a.succ))) := by
    rw [SmoothForm.coe_wedgeFamily]
    simp only [coe_smoothDiffOne]
  funext x
  ext v
  have hleib := mextDeriv_fun_smul (I := I) (f := f 0) (φ := tail.1) (x := x)
    ((hf 0).mdifferentiableAt (by simp)) (tail.mdifferentiableAt x) v
  change mextDeriv (fun y ↦ f 0 y • tail.1 y) x v = _
  rw [hleib, hdtail, htail_eq]
  change (mextDeriv (RoughForm.ofFunction I (f 0))).wedge
      (RoughForm.wedgeFamily fun a : Fin m ↦ mextDeriv (RoughForm.ofFunction I (f a.succ))) x
      (v ∘ Fin.cast (show 0 + 1 + m = m + 1 by omega)) + f 0 x * 0 = _
  rw [mul_zero, add_zero]
  exact wedge_cons_wedgeFamily (fun a : Fin (m + 1) ↦ mextDeriv (RoughForm.ofFunction I (f a))) x v

end ContEmpiricalForm

/-! ### Section 2: Continuous up Dirichlet energy -/

section DirichletEnergy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The continuous up Dirichlet energy `⟨ω, Δ_k^up ω⟩ = ∫_M ⟨dω, dω⟩_x dVol(x)` of a smooth
`k`-form `ω` on a compact Riemannian manifold. -/
def contUpDirichletEnergy {k : ℕ} (φ : SmoothForm I M ℝ k) : ℝ :=
  ∫ x, alternatingFormInner (TangentSpace I x) (k + 1) (mextDeriv φ.1 x) (mextDeriv φ.1 x)
    ∂riemannianVolume I M

/-- Unfolding lemma for `contUpDirichletEnergy`. -/
theorem contUpDirichletEnergy_def {k : ℕ} (φ : SmoothForm I M ℝ k) :
    contUpDirichletEnergy I φ =
      ∫ x, alternatingFormInner (TangentSpace I x) (k + 1) (mextDeriv φ.1 x) (mextDeriv φ.1 x)
        ∂riemannianVolume I M :=
  (rfl)

/-- On an oriented compact boundaryless Riemannian manifold, the up Dirichlet energy coincides with
the `L²` pairing `∫_M ⟨φ, d* d φ⟩ vol` against the up Hodge Laplacian `d* d`. -/
theorem contUpDirichletEnergy_eq_integralTopForm_codifferential
    [BoundarylessManifold I M] [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d k l : ℕ} (o : Manifold.Orientation I M (Fin d)) (hkl : k + 1 + l = d)
    (φ : SmoothForm I M ℝ k) :
    contUpDirichletEnergy I φ =
      integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (φ.1 x)
          ((SmoothForm.codifferential o hkl (mextDerivₗ I k φ)).1 x) •
          riemannianVolumeForm o x) := by
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  have hsm : IsSmoothForm I (0 : ℕ∞ω) (mextDerivₗ I k φ).1 :=
    (mextDerivₗ I k φ).isSmoothForm.of_le bot_le
  have hcont : Continuous (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
      ((mextDerivₗ I k φ).1 x) ((mextDerivₗ I k φ).1 x)) :=
    (hsm.contMDiff_alternatingFormInner hsm).continuous
  rw [contUpDirichletEnergy_def]
  have htop := integralTopForm_smul_riemannianVolumeForm_eq_integral o hcont
  simp only [mextDerivₗ_apply] at htop
  rw [← htop]
  have hcomp : φ ∈ compactlySupportedForms I M k :=
    (mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact
  have hgreen := SmoothForm.integralTopForm_inner_codifferential_mextDeriv o hkl φ φ (.inl hcomp)
  simp only [mextDerivₗ_apply] at hgreen
  rw [← hgreen, RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm]

/-- For a continuous empirical `m`-form `ω = f_0 (df_1 ∧ ⋯ ∧ df_m)`, the up Dirichlet energy equals
the integral of the Gram determinant `det(⟪∇f_a(x), ∇f_b(x)⟫)`. -/
theorem contUpDirichletEnergy_contEmpiricalForm {m : ℕ}
    (f : Fin (m + 1) → M → ℝ) (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a)) :
    contUpDirichletEnergy I (contEmpiricalForm (I := I) f hf) =
      ∫ x, (Matrix.of fun a b : Fin (m + 1) ↦
          inner ℝ (TauCeti.Manifold.mgradient I (f a) x)
            (TauCeti.Manifold.mgradient I (f b) x)).det
        ∂riemannianVolume I M := by
  rw [contUpDirichletEnergy_def, mextDeriv_contEmpiricalForm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact alternatingFormInner_wedgeFamily_mextDeriv_ofFunction f x

end DirichletEnergy

/-! ### Section 3: Heat kernel and smoothness assumptions -/

section ExtendOne

/-- Extend a family `f : Fin ℓ → M → ℝ` by prepending the constant function `1` at `none`
(representing `f_0 ≡ 1` in the smoothness assumption). -/
@[expose] def extendOne {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ) : Option (Fin ℓ) → M → ℝ
  | none => fun _ ↦ 1
  | some a => f a

@[simp]
theorem extendOne_none {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ) (x : M) :
    extendOne f none x = 1 :=
  rfl

@[simp]
theorem extendOne_some {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ) (a : Fin ℓ) (x : M) :
    extendOne f (some a) x = f a x :=
  rfl

/-- Unapplied evaluation of `extendOne` at `none`. -/
theorem extendOne_none_eq {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ) :
    extendOne f none = fun _ ↦ 1 :=
  rfl

/-- Unapplied evaluation of `extendOne` at `some a`. -/
theorem extendOne_some_eq {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ) (a : Fin ℓ) :
    extendOne f (some a) = f a :=
  rfl

end ExtendOne

section HeatKernel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The heat semigroup integral operator `(P_t f)(x) = ∫_M k_t(x, y) f(y) dy`. -/
def heatOp (k : ℝ → M → M → ℝ) (t : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  ∫ y, k t x y * f y ∂riemannianVolume I M

/-- Unfolding lemma for `heatOp`. -/
theorem heatOp_def (k : ℝ → M → M → ℝ) (t : ℝ) (f : M → ℝ) (x : M) :
    heatOp I k t f x = ∫ y, k t x y * f y ∂riemannianVolume I M :=
  (rfl)

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A family of kernels `k : ℝ → M → M → ℝ` is the integral kernel of the heat semigroup
`(e^{-t Δ})_{t > 0}` on `(M, g)` if for every `t > 0` it is jointly continuous, symmetric, strictly
positive, and Markov with respect to the Riemannian volume measure, and for every smooth function
`f : M → ℝ` the integral operator `heatOp I k t f` is smooth for `t > 0`, satisfies the heat
equation `∂_t (P_t f)(x) = -Δ(P_t f)(x)` for `t > 0`, and converges pointwise to `f(x)` as
`t → 0⁺`. -/
def IsHeatKernel (k : ℝ → M → M → ℝ) : Prop :=
  (∀ t > 0,
    Continuous (Function.uncurry (k t)) ∧
    (∀ x y : M, k t x y = k t y x) ∧
    (∀ x y : M, 0 < k t x y) ∧
    (∀ x : M, ∫ y, k t x y ∂riemannianVolume I M = 1)) ∧
  (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
    (∀ t > 0, ContMDiff I 𝓘(ℝ) ∞ (heatOp I k t f)) ∧
    (∀ t > 0, ∀ x : M,
      HasDerivAt (fun s ↦ heatOp I k s f x) (-posLaplaceBeltrami I (heatOp I k t f) x) t) ∧
    (∀ x : M, Filter.Tendsto (fun t ↦ heatOp I k t f x) (𝓝[>] 0) (𝓝 (f x))))

/-- Unfolding lemma for `IsHeatKernel`. -/
@[simp, grind =]
theorem isHeatKernel_iff (k : ℝ → M → M → ℝ) :
    IsHeatKernel I k ↔
      (∀ t > 0,
        Continuous (Function.uncurry (k t)) ∧
        (∀ x y : M, k t x y = k t y x) ∧
        (∀ x y : M, 0 < k t x y) ∧
        (∀ x : M, ∫ y, k t x y ∂riemannianVolume I M = 1)) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
        (∀ t > 0, ContMDiff I 𝓘(ℝ) ∞ (heatOp I k t f)) ∧
        (∀ t > 0, ∀ x : M,
          HasDerivAt (fun s ↦ heatOp I k s f x) (-posLaplaceBeltrami I (heatOp I k t f) x) t) ∧
        (∀ x : M, Filter.Tendsto (fun t ↦ heatOp I k t f x) (𝓝[>] 0) (𝓝 (f x)))) :=
  Iff.rfl

end HeatKernel

section SmoothnessBound

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Quantitative smoothness and heat-semigroup Taylor bounds for a family of functions
`f : Fin ℓ → M → ℝ` and heat kernel `k`: `C₂ > 0` uniformly bounds `|f_a|`, `|Δ(f_a f_b)|`, and
`|(P_t(f_a f_b) - f_a f_b + t Δ(f_a f_b)) / t²|` over all `a, b : Option (Fin ℓ)` (with `none`
standing for `1`), all `x : M`, and all `t ∈ (0, 1]`. -/
def IsHeatTaylorBounded {ℓ : ℕ} (k : ℝ → M → M → ℝ)
    (f : Fin ℓ → M → ℝ) (C₂ : ℝ) : Prop :=
  0 < C₂ ∧
  ∀ a b : Option (Fin ℓ), ∀ x : M, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    |extendOne f a x| ≤ C₂ ∧
    |posLaplaceBeltrami I (extendOne f a * extendOne f b) x| ≤ C₂ ∧
    |(heatOp I k t (extendOne f a * extendOne f b) x -
        (extendOne f a * extendOne f b) x +
        t * posLaplaceBeltrami I (extendOne f a * extendOne f b) x) / t ^ 2| ≤ C₂

/-- Unfolding lemma for `IsHeatTaylorBounded`. -/
@[simp, grind =]
theorem isHeatTaylorBounded_iff {ℓ : ℕ} (k : ℝ → M → M → ℝ)
    (f : Fin ℓ → M → ℝ) (C₂ : ℝ) :
    IsHeatTaylorBounded I k f C₂ ↔
      0 < C₂ ∧
      ∀ a b : Option (Fin ℓ), ∀ x : M, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        |extendOne f a x| ≤ C₂ ∧
        |posLaplaceBeltrami I (extendOne f a * extendOne f b) x| ≤ C₂ ∧
        |(heatOp I k t (extendOne f a * extendOne f b) x -
            (extendOne f a * extendOne f b) x +
            t * posLaplaceBeltrami I (extendOne f a * extendOne f b) x) / t ^ 2| ≤ C₂ :=
  Iff.rfl

end SmoothnessBound

section GlobalHeatKernelBound

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Global Gaussian upper bound on the heat kernel `k_t(x, y)` on a Riemannian manifold of dimension
`d = finrank ℝ E`, using the intrinsic distance `(Manifold.riemannianEDist I x y).toReal`:
for all `t ∈ (0, 1]` and `x, y : M`,
`k_t(x, y) ≤ (C₁ / t^{d/2}) * exp(-c₁ * d_M(x, y)² / t)`. -/
def IsGaussianHeatKernelBounded (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (k : ℝ → M → M → ℝ) (c₁ C₁ : ℝ) : Prop :=
  0 < c₁ ∧ 0 < C₁ ∧
  ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x y : M,
    k t x y ≤ C₁ / t ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-c₁ * ((Manifold.riemannianEDist I x y).toReal) ^ 2 / t)

/-- Unfolding lemma for `IsGaussianHeatKernelBounded`. -/
@[simp, grind =]
theorem isGaussianHeatKernelBounded_iff (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (k : ℝ → M → M → ℝ) (c₁ C₁ : ℝ) :
    IsGaussianHeatKernelBounded I k c₁ C₁ ↔
      0 < c₁ ∧ 0 < C₁ ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x y : M,
        k t x y ≤ C₁ / t ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-c₁ * ((Manifold.riemannianEDist I x y).toReal) ^ 2 / t) :=
  Iff.rfl

end GlobalHeatKernelBound


end Papers.arxiv_2504_03427
