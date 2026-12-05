module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.DualAndPiola
public import Papers.arxiv_2506_20188.ReferenceCells
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Section 2.1 Scalar and Vector Sobolev Spaces and Conforming Witnesses

This module formalizes the scalar and vector Sobolev spaces (`L²`, `H⁰`, `H¹`, `H¹₀`, `H(div)`,
`H(curl)`) and differential operators of Section 2.1 of `arXiv:2506.20188` under standard Lean
axioms, reusing `MeasureTheory.Lp`, `TauCeti.W1p`, `TauCeti.W1p0`, and `TauCeti.HasWeakLineDerivOn`,
together with concrete `H¹` conforming (`P_1`) and nonconforming (step-jump) finite-element
witnesses.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  * Section 2 (lines 591–595): `unitSquareOpens`, `h1ConformingSpace`,
    `isConforming_p1Triangle_h1`, `isNonconforming_stepJump_h1`.
  *  (lines 603–614, 669–680, 752–753): scalar and vector
    Sobolev spaces and operators (matrix spaces are in `MatrixSobolevSpaces`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open MeasureTheory TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Scalar Sobolev Spaces (`L² = H⁰`, `H¹`, `H¹₀`) -/

section ScalarSpaces

variable {d : ℕ}

/-- The Lebesgue space `L²(Ω)` of square-integrable real-valued functions on `Ω`. -/
abbrev L2Space (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- The zeroth-order Sobolev space `H⁰(Ω) = L²(Ω)`. -/
abbrev H0Space (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- `L²(Ω)` and `H⁰(Ω)` coincide identically. -/
theorem L2Space_eq_H0Space (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    L2Space Ω = H0Space Ω := by rfl

/-- The first-order Sobolev space `H¹(Ω) = W^{1,2}(Ω)` reusing `TauCeti.W1p`. -/
abbrev H1Space (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type := TauCeti.W1p volume Ω 2

/-- The homogeneous Dirichlet Sobolev space `H¹₀(Ω) = W^{1,2}_0(Ω)` reusing `TauCeti.W1p0`. -/
abbrev H1ZeroSpace (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type := TauCeti.W1p0 volume Ω 2

/-- The canonical continuous linear inclusion `H¹₀(Ω) →L[ℝ] H¹(Ω)`. -/
noncomputable def h1ZeroToH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    H1ZeroSpace Ω →L[ℝ] H1Space Ω := (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL

theorem h1ZeroToH1_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    h1ZeroToH1 Ω = (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL := by rfl

@[simp, grind =] theorem h1ZeroToH1_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : H1ZeroSpace Ω) : h1ZeroToH1 Ω u = (u : H1Space Ω) := by rfl

/-- The canonical inclusion `H¹₀(Ω) → H¹(Ω)` is injective. -/
theorem injective_h1ZeroToH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Function.Injective (h1ZeroToH1 Ω) := Subtype.coe_injective

/-- Embed a smooth compactly supported test function `φ ∈ 𝓓(Ω, ℝ)` into `H¹₀(Ω)`. -/
noncomputable def testToH1Zero (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    𝓓(Ω, ℝ) →ₗ[ℝ] H1ZeroSpace Ω where
  toFun φ := ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c φ := Subtype.ext (map_smul _ c φ)

theorem testToH1Zero_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (φ : 𝓓(Ω, ℝ)) :
    (testToH1Zero Ω φ : H1Space Ω) = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ := by rfl

@[simp, grind =] theorem testToH1Zero_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓓(Ω, ℝ)) :
    (testToH1Zero Ω φ : H1Space Ω) = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ := by rfl

/-- The `L²` value of `testToH1Zero Ω φ` agrees almost everywhere on `Ω` with `φ`. -/
theorem value_testToH1Zero_ae (Ω : Opens (EuclideanSpace ℝ (Fin d))) (φ : 𝓓(Ω, ℝ)) :
    (TauCeti.W1p0.valueL (testToH1Zero Ω φ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ := by
  rw [TauCeti.W1p0.valueL_apply, testToH1Zero_apply]; exact TauCeti.W1p.value_ofTestFunctionₗ_ae φ

private lemma memLp_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Coordinate characterization of `H¹(Ω)` (`main.tex:606–609`). -/
theorem mem_h1Space_iff_partialDeriv {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    (∃ U : H1Space Ω,
      (TauCeti.W1p.value U : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] u ∧
        (TauCeti.W1p.gradient U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Ω : Set _)] g) ↔
      MemLp u 2 (volume.restrict (Ω : Set _)) ∧ ∀ i : Fin d,
        TauCeti.HasWeakLineDerivOn volume Ω u (fun x ↦ g x i) (EuclideanSpace.single i 1) ∧
          MemLp (fun x ↦ g x i) 2 (volume.restrict (Ω : Set _)) := by
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))); constructor
  · rintro ⟨U, huU, hgU⟩
    refine ⟨(Lp.memLp (TauCeti.W1p.value U)).ae_eq huU, fun i ↦ ⟨?_, ?_⟩⟩
    · exact (((TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn
        (EuclideanSpace.single i 1)).congr_ae huU).congr_ae_deriv (hgU.mono fun x hx ↦ by
        simp [innerSL_apply_apply, hx, EuclideanSpace.inner_single_right])
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        ((Lp.memLp (TauCeti.W1p.gradient U)).ae_eq hgU)
  · rintro ⟨hu, hcoord⟩
    have hsum : (fun x ↦ ∑ i : Fin d, g x i • EuclideanSpace.single i (1 : ℝ)) = g := by
      ext x j; simp [Finset.sum_apply, Pi.single_apply]
    have hg_memLp : MemLp g 2 μ := by
      rw [← hsum]; exact memLp_finset_sum_fun Finset.univ fun i _ ↦
        (ContinuousLinearMap.toSpanSingleton ℝ
          (EuclideanSpace.single i (1 : ℝ))).comp_memLp' (hcoord i).2
    have hD_weak : TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) := by
      refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.hasWeakFDerivOn_of_forall
        (locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable one_le_two))
        fun i ↦ ?_
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact (hcoord i).1.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by
        simp [innerSL_apply_apply, EuclideanSpace.inner_single_right])
    obtain ⟨U, hUval, hUgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).comp_memLp' hg_memLp) hD_weak
    refine ⟨U, hUval, hUgrad.trans (Filter.Eventually.of_forall fun x ↦ ?_)⟩
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_eq.mpr
      (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])

end ScalarSpaces

/-! ### 2. Vector Differential Operators and Spaces (`H(div)`, `H(curl)`) -/

section VectorOperatorsAndSpaces

variable {d : ℕ}

/-- Classical `i`-th coordinate partial derivative `∂u/∂xᵢ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def partialDeriv (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := fderiv ℝ u x (EuclideanSpace.single i 1)
theorem partialDeriv_def : partialDeriv (d := d) =
    fun i u x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) := by rfl
@[grind =] theorem partialDeriv_apply (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i u x = fderiv ℝ u x (EuclideanSpace.single i 1) := by rfl

private lemma continuousOn_finset_sum_fun {X ι : Type*} [TopologicalSpace X] {S : Set X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Integrability of a finite sum of real-valued functions. -/
lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Bochner integral of a finite sum of integrable functions. -/
lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self _ _))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_three_pairs {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {a₁ b₁ a₂ b₂ a₃ b₃ : E → ℝ} (ha₁ : Integrable a₁ μ) (hb₁ : Integrable b₁ μ)
    (ha₂ : Integrable a₂ μ) (hb₂ : Integrable b₂ μ) (ha₃ : Integrable a₃ μ)
    (hb₃ : Integrable b₃ μ) :
    ∫ x, ((a₁ x - b₁ x) + (a₂ x - b₂ x) + (a₃ x - b₃ x)) ∂μ =
      (∫ x, a₁ x ∂μ - ∫ x, b₁ x ∂μ) + (∫ x, a₂ x ∂μ - ∫ x, b₂ x ∂μ) +
        (∫ x, a₃ x ∂μ - ∫ x, b₃ x ∂μ) := by
  rw [integral_add (f := fun x ↦ (a₁ x - b₁ x) + (a₂ x - b₂ x)) (g := fun x ↦ a₃ x - b₃ x)
      ((ha₁.sub hb₁).add (ha₂.sub hb₂)) (ha₃.sub hb₃),
    integral_add (f := fun x ↦ a₁ x - b₁ x) (g := fun x ↦ a₂ x - b₂ x)
      (ha₁.sub hb₁) (ha₂.sub hb₂),
    integral_sub ha₁ hb₁, integral_sub ha₂ hb₂, integral_sub ha₃ hb₃]

/-- Linearity of the Bochner integral on four-term alternating combinations. -/
lemma integral_sub_sub_add {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {a b c d : E → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) : ∫ x, (a x - b x - c x + d x) ∂μ =
      (∫ x, a x ∂μ - ∫ x, b x ∂μ) - ∫ x, c x ∂μ + ∫ x, d x ∂μ := by
  rw [integral_add (f := fun x ↦ a x - b x - c x) (g := d) ((ha.sub hb).sub hc) hd,
    integral_sub (f := fun x ↦ a x - b x) (g := c) (ha.sub hb) hc, integral_sub ha hb]

/-- Smoothness `ContDiffOn` of coordinate partial derivatives on an open set. -/
lemma contDiffOn_partialDeriv {Ω : Opens (EuclideanSpace ℝ (Fin d))} {m n : ℕ∞ω}
    (i : Fin d) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ n u (Ω : Set _))
    (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (partialDeriv i u) (Ω : Set _) :=
  ((hu.fderiv_of_isOpen Ω.isOpen hmn).clm_apply
    (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))).congr
    fun x _ ↦ (partialDeriv_apply i u x).symm ▸ rfl

/-- Continuity `ContinuousOn` of coordinate partial derivatives of `C¹` functions. -/
lemma continuousOn_partialDeriv {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 1 u (Ω : Set _)) :
    ContinuousOn (partialDeriv i u) (Ω : Set _) :=
  (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const

private lemma contDiff_partialDeriv_testFun (i : Fin d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (partialDeriv i ψ) :=
  (hψ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const

private lemma hasCompactSupport_partialDeriv_testFun (i : Fin d)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (partialDeriv i ψ) := hψ.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)

private lemma tsupport_partialDeriv_subset (i : Fin d) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (partialDeriv i ψ) ⊆ tsupport ψ :=
  closure_minimal (fun _ hx ↦ by
    by_contra h; exact hx (by rw [partialDeriv_apply, fderiv_of_notMem_tsupport ℝ h]; simp))
    (isClosed_tsupport ψ)

/-- Coordinate partial derivatives of compactly supported functions vanish outside `Ω`. -/
lemma partialDeriv_eq_zero_of_notMem {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : Fin d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hsub : tsupport ψ ⊆ (Ω : Set _))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ (Ω : Set _)) : partialDeriv i ψ x = 0 := by
  rw [partialDeriv_apply, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsub h)]; simp

/-- Second partial derivatives of test functions vanish outside `Ω`. -/
lemma partialDeriv2_eq_zero_of_notMem {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (j i : Fin d) (φ : 𝓓(Ω, ℝ)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ (Ω : Set _)) :
    partialDeriv j (partialDeriv i (φ : _ → ℝ)) x = 0 :=
  partialDeriv_eq_zero_of_notMem j ((tsupport_partialDeriv_subset i _).trans φ.tsupport_subset) hx

/-- Integrability of a continuous function on `Ω` times a compactly supported test function. -/
lemma integrable_mul_test {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (Ω : Set _))
    (hψ_c : Continuous ψ) (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ (Ω : Set _)) :
    Integrable (fun x ↦ f x * ψ x) volume :=
  (hf.locallyIntegrableOn Ω.isOpen.measurableSet).integrable_smul_right_of_hasCompactSupport
    hψ_c hψ_cs hψ_sub

/-- Integrability of a continuous function on `Ω` times a partial derivative of a test function. -/
lemma integrable_mul_partialDeriv_test {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : Fin d) {f ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (Ω : Set _))
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ (Ω : Set _)) :
    Integrable (fun x ↦ f x * partialDeriv i ψ x) volume :=
  integrable_mul_test hf (contDiff_partialDeriv_testFun i hψ_cd).continuous
    (hasCompactSupport_partialDeriv_testFun i hψ_cs)
    ((tsupport_partialDeriv_subset i _).trans hψ_sub)

/-- Integrability of a continuous function on `Ω` times a second partial of a test function. -/
lemma integrable_mul_partialDeriv2_test {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (k l : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (Ω : Set _))
    (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ f x * partialDeriv k (partialDeriv l (φ : _ → ℝ)) x) volume :=
  integrable_mul_partialDeriv_test k hf (contDiff_partialDeriv_testFun l φ.contDiff)
    (hasCompactSupport_partialDeriv_testFun l φ.hasCompactSupport)
    ((tsupport_partialDeriv_subset l _).trans φ.tsupport_subset)

/-- First-order coordinate integration by parts against compactly supported test functions. -/
lemma integral_mul_partialDeriv_eq_neg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : Fin d) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 1 u (Ω : Set _))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ (Ω : Set _)) :
    ∫ x, u x * partialDeriv i ψ x ∂volume = -∫ x, partialDeriv i u x * ψ x ∂volume := by
  let φ : 𝓓(Ω, ℝ) := ⟨ψ, hψ_cd, hψ_cs, hψ_sub⟩
  have hw0 := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hu.continuousOn.locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet)
    ((continuousOn_partialDeriv i hu).locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet)
    fun x hx ↦ ((hu.differentiableOn one_ne_zero).differentiableAt
      (Ω.isOpen.mem_nhds hx)).hasFDerivAt.hasLineDerivAt _
  have hw := hw0.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hL : (fun x ↦ u x * partialDeriv i ψ x) =
      fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) • u x := by
    ext x; rw [TestFunction.coe_mk, smul_eq_mul, mul_comm, partialDeriv_apply,
      (hψ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hR : (fun x ↦ partialDeriv i u x * ψ x) =
      fun x ↦ (φ : _ → ℝ) x • partialDeriv i u x := by ext x; simp [φ, mul_comm]
  rw [hL, hR, hw]

/-- Second-order coordinate integration by parts against compactly supported test functions. -/
lemma integral_mul_partialDeriv2_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i j : Fin d) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u (Ω : Set _))
    (φ : 𝓓(Ω, ℝ)) : ∫ x, u x * partialDeriv j (partialDeriv i (φ : _ → ℝ)) x ∂volume =
      ∫ x, partialDeriv i (partialDeriv j u) x * (φ : _ → ℝ) x ∂volume := by
  rw [integral_mul_partialDeriv_eq_neg j (hu.of_le one_le_two)
      (contDiff_partialDeriv_testFun i φ.contDiff)
      (hasCompactSupport_partialDeriv_testFun i φ.hasCompactSupport)
      ((tsupport_partialDeriv_subset i _).trans φ.tsupport_subset),
    integral_mul_partialDeriv_eq_neg i (contDiffOn_partialDeriv j hu (by rw [one_add_one_eq_two]))
      φ.contDiff φ.hasCompactSupport φ.tsupport_subset, neg_neg]

/-- Coordinate partial derivative commutes with finite sums of `C¹` functions on `Ω`. -/
lemma partialDeriv_sum_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ι : Type*}
    (s : Finset ι) (i : Fin d) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ k ∈ s, ContDiffOn ℝ 1 (f k) (Ω : Set _))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set _)) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  have hhas : HasFDerivAt (fun y ↦ ∑ k ∈ s, f k y) (∑ k ∈ s, fderiv ℝ (f k) x) x :=
    HasFDerivAt.fun_sum fun k hk ↦ ((hf k hk).differentiableOn one_ne_zero).differentiableAt
      (Ω.isOpen.mem_nhds hx) |>.hasFDerivAt
  simp [partialDeriv_apply, hhas.fderiv]

/-- Coordinate partial derivative commutes with subtraction of `C¹` functions on `Ω`. -/
lemma partialDeriv_sub_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f (Ω : Set _))
    (hg : ContDiffOn ℝ 1 g (Ω : Set _)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set _)) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  have hfd :=
    ((hf.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)).hasFDerivAt
  have hgd :=
    ((hg.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)).hasFDerivAt
  rw [partialDeriv_apply, (hfd.fun_sub hgd).fderiv]; simp [partialDeriv_apply]

/-- Bochner integrals agree when integrands match a.e. on `Ω` and vanish outside `Ω`. -/
lemma integral_congr_ae_restrict_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hae : f =ᵐ[volume.restrict (Ω : Set _)] g)
    (hf0 : ∀ x ∉ (Ω : Set _), f x = 0) (hg0 : ∀ x ∉ (Ω : Set _), g x = 0) :
    ∫ x, f x ∂volume = ∫ x, g x ∂volume := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0, integral_congr_ae hae,
    setIntegral_eq_integral_of_forall_compl_eq_zero hg0]

/-- Bochner integral against a test kernel is invariant under replacing `u` by `hu.toLp u`. -/
lemma integral_congr_ae_of_testZero {Ω : Opens (EuclideanSpace ℝ (Fin d))} {E : Type*}
    [NormedAddCommGroup E] {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : MemLp u 2 (volume.restrict (Ω : Set _))) (F : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF0 : ∀ (v : E) (x : EuclideanSpace ℝ (Fin d)), x ∉ (Ω : Set _) → F v x = 0) :
    ∫ x, F (hu.toLp u x) x ∂volume = ∫ x, F (u x) x ∂volume :=
  integral_congr_ae_restrict_eq_zero (hu.coeFn_toLp.mono fun x hx ↦ congrArg (F · x) hx)
    (fun x hx ↦ hF0 _ x hx) (fun x hx ↦ hF0 _ x hx)

/-- `L²(Ω)` inner product with `TauCeti.testFunctionLp 2 φ` equals global integral against `φ`. -/
lemma l2_inner_testFun {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : L2Space Ω) (φ : 𝓓(Ω, ℝ)) :
    ⟪w, TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ = ∫ x, (φ : _ → ℝ) x * w x ∂volume := by
  have hae : (fun x ↦ ⟪w x, (TauCeti.testFunctionLp (mu := volume) (Omega := Ω) 2 φ) x⟫_ℝ) =ᵐ[
        volume.restrict (Ω : Set _)] fun x ↦ (φ : _ → ℝ) x • w x := by
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
    simp [hx, mul_comm]
  rw [L2.inner_def, integral_congr_ae hae]
  simpa only [smul_eq_mul] using
    TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := (w : _ → ℝ)) φ

/-- `L²(Ω)` inner product with `hf.toLp f` for `f` vanishing outside `Ω`. -/
lemma l2_inner_memLp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : Lp E 2 (volume.restrict (Ω : Set _)))
    {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hf0 : ∀ x ∉ (Ω : Set _), f x = 0) : ⟪u, hf.toLp f⟫_ℝ = ∫ x, ⟪u x, f x⟫_ℝ ∂volume := by
  have hae : (fun x ↦ ⟪u x, (hf.toLp f) x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ⟪u x, f x⟫_ℝ := hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [L2.inner_def, integral_congr_ae hae]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hf0 x hx]

private noncomputable def submoduleOfInnerIff {E₁ E₂ T : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (P_prop : (EuclideanSpace ℝ (Fin d) → E₁) → (EuclideanSpace ℝ (Fin d) → E₂) → Prop)
    (lhs : T → Lp E₁ 2 μ) (rhs : T → Lp E₂ 2 μ)
    (hiff : ∀ P : WithLp 2 (Lp E₁ 2 μ × Lp E₂ 2 μ),
      P_prop ⇑P.fst ⇑P.snd ↔ ∀ φ : T, ⟪P.fst, lhs φ⟫_ℝ = ⟪P.snd, rhs φ⟫_ℝ) :
    Submodule ℝ (WithLp 2 (Lp E₁ 2 μ × Lp E₂ 2 μ)) where
  carrier := {P | P_prop ⇑P.fst ⇑P.snd}
  zero_mem' := (hiff 0).mpr fun φ ↦ by simp
  add_mem' {P Q} hP hQ := (hiff (P + Q)).mpr fun φ ↦ by
    simp [WithLp.add_fst, WithLp.add_snd, inner_add_left, (hiff P).mp hP φ, (hiff Q).mp hQ φ]
  smul_mem' c {P} hP := (hiff (c • P)).mpr fun φ ↦ by
    simp [WithLp.smul_fst, WithLp.smul_snd, inner_smul_left, (hiff P).mp hP φ]

private lemma isClosed_submoduleOfInnerIff {E₁ E₂ T : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (P_prop : (EuclideanSpace ℝ (Fin d) → E₁) → (EuclideanSpace ℝ (Fin d) → E₂) → Prop)
    (lhs : T → Lp E₁ 2 μ) (rhs : T → Lp E₂ 2 μ)
    (hiff : ∀ P : WithLp 2 (Lp E₁ 2 μ × Lp E₂ 2 μ),
      P_prop ⇑P.fst ⇑P.snd ↔ ∀ φ : T, ⟪P.fst, lhs φ⟫_ℝ = ⟪P.snd, rhs φ⟫_ℝ) :
    IsClosed (submoduleOfInnerIff P_prop lhs rhs hiff :
        Set (WithLp 2 (Lp E₁ 2 μ × Lp E₂ 2 μ))) := by
  have heq : (submoduleOfInnerIff P_prop lhs rhs hiff :
        Set (WithLp 2 (Lp E₁ 2 μ × Lp E₂ 2 μ))) =
      ⋂ φ : T, {P : WithLp 2 (Lp E₁ 2 μ × Lp E₂ 2 μ) | ⟪P.fst, lhs φ⟫_ℝ = ⟪P.snd, rhs φ⟫_ℝ} := by
    ext P; exact (hiff P).trans (by simp)
  rw [heq]; exact isClosed_iInter fun φ ↦ isClosed_eq
    ((WithLp.fstL 2 ℝ _ _).continuous.inner continuous_const)
    ((WithLp.sndL 2 ℝ _ _).continuous.inner continuous_const)

/-- Coordinate components of a `Cⁿ` vector field on `Ω` are `Cⁿ`. -/
lemma contDiffOn_vecComp {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ∞ω}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ n u (Ω : Set _))
    (i : Fin d) : ContDiffOn ℝ n (fun y ↦ u y i) (Ω : Set _) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hu

/-- Classical divergence `div u = ∑ i, ∂uᵢ/∂xᵢ`. -/
noncomputable def classicalDiv (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x
theorem classicalDiv_def : classicalDiv (d := d) =
    fun u x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x := by rfl
@[simp, grind =] theorem classicalDiv_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    classicalDiv u x = ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x := by rfl

/-- Distributional weak divergence `div u = g` on `Ω` (`main.tex:673`). -/
def HasWeakDivOn (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrableOn u (Ω : Set _) volume ∧ LocallyIntegrableOn g (Ω : Set _) volume ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪u x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ ∂volume =
      -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * g x ∂volume
@[simp, grind =] theorem hasWeakDivOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasWeakDivOn Ω u g ↔
      LocallyIntegrableOn u (Ω : Set _) volume ∧ LocallyIntegrableOn g (Ω : Set _) volume ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪u x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ ∂volume =
          -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * g x ∂volume := by rfl

/-- Consistency of `HasWeakDivOn` with `classicalDiv` for `C¹(Ω)` vector fields. -/
theorem hasWeakDivOn_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 1 u (Ω : Set _)) : HasWeakDivOn Ω u (classicalDiv u) := by
  have hu_c (i : Fin d) := contDiffOn_vecComp hu i
  refine ⟨hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    (continuousOn_finset_sum_fun Finset.univ fun i _ ↦
      continuousOn_partialDeriv i (hu_c i)).locallyIntegrableOn Ω.isOpen.measurableSet,
    fun φ ↦ ?_⟩
  have hL : (fun x ↦ ⟪u x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =
      fun x ↦ ∑ i : Fin d, u x i * partialDeriv i (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    ext x; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgrad : ∇ (φ : _ → ℝ) x i = partialDeriv i (φ : _ → ℝ) x := by
      simpa [partialDeriv_apply, inner_gradient_left] using
        (EuclideanSpace.inner_single_left i (1 : ℝ) (∇ (φ : _ → ℝ) x)).symm
    simp [hgrad, mul_comm]
  rw [hL, integral_finset_sum_fun Finset.univ fun i _ ↦ integrable_mul_partialDeriv_test i
    (hu_c i).continuousOn φ.contDiff φ.hasCompactSupport φ.tsupport_subset]
  have hsum_neg : (∑ i : Fin d, ∫ x, u x i * partialDeriv i (φ : _ → ℝ) x ∂volume) =
      -∑ i : Fin d, ∫ x, partialDeriv i (fun y ↦ u y i) x * (φ : _ → ℝ) x ∂volume := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦
      integral_mul_partialDeriv_eq_neg i (hu_c i) φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  rw [hsum_neg, ← integral_finset_sum_fun Finset.univ fun i _ ↦ integrable_mul_test
    (continuousOn_partialDeriv i (hu_c i)) φ.continuous φ.hasCompactSupport φ.tsupport_subset]
  simp_rw [← Finset.sum_mul, classicalDiv_apply, mul_comm ((φ : _ → ℝ) _)]

/-- Ambient `L²` graph Hilbert space for `H(div, Ω)`. -/
abbrev hdivAmbient (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  WithLp 2 (Lp (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × L2Space Ω)

private lemma hasWeakDivOn_iff_inner (Ω : Opens (EuclideanSpace ℝ (Fin d))) (P : hdivAmbient Ω) :
    HasWeakDivOn Ω ⇑P.fst ⇑P.snd ↔
      ∀ φ : 𝓓(Ω, ℝ), ⟪P.fst, TauCeti.gradientTestFunctionLp (mu := volume) 2 φ⟫_ℝ =
        ⟪P.snd, -TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ := by
  have hL (φ : 𝓓(Ω, ℝ)) : ⟪P.fst, TauCeti.gradientTestFunctionLp (mu := volume) 2 φ⟫_ℝ =
      ∫ x, ⟪P.fst x, ∇ (φ : _ → ℝ) x⟫_ℝ ∂volume := by
    have hae : (fun x ↦ ⟪P.fst x, (TauCeti.gradientTestFunctionLp
        (mu := volume) (Omega := Ω) 2 φ) x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ ⟪P.fst x, ∇ (φ : _ → ℝ) x⟫_ℝ := by
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ]
        with x hx; rw [hx]
    rw [L2.inner_def, integral_congr_ae hae]
    exact TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient φ _ φ.tsupport_subset
  refine ⟨fun h φ ↦ ?_, fun h ↦ ⟨Lp.locallyIntegrableOn P.fst one_le_two,
    Lp.locallyIntegrableOn P.snd one_le_two, fun φ ↦ ?_⟩⟩
  · rw [hL φ, inner_neg_right, l2_inner_testFun]; exact h.2.2 φ
  · rw [← hL φ, ← l2_inner_testFun, ← inner_neg_right]; exact h φ

/-- The closed `H(div, Ω)` graph submodule inside `hdivAmbient Ω`. -/
noncomputable def HDivSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (hdivAmbient Ω) :=
  submoduleOfInnerIff (HasWeakDivOn Ω)
    (fun φ : 𝓓(Ω, ℝ) ↦ TauCeti.gradientTestFunctionLp (mu := volume) 2 φ)
    (fun φ ↦ -TauCeti.testFunctionLp (mu := volume) 2 φ) (hasWeakDivOn_iff_inner Ω)
theorem HDivSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (HDivSubmodule Ω : Set (hdivAmbient Ω)) =
      {P : hdivAmbient Ω | HasWeakDivOn Ω ⇑P.fst ⇑P.snd} := by rfl
@[simp, grind =] theorem mem_hdivSubmodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {P : hdivAmbient Ω} : P ∈ HDivSubmodule Ω ↔ HasWeakDivOn Ω ⇑P.fst ⇑P.snd := by rfl

/-- Norm-closedness of `HDivSubmodule Ω` in `hdivAmbient Ω`. -/
theorem isClosed_hdivSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed (HDivSubmodule Ω : Set (hdivAmbient Ω)) :=
  isClosed_submoduleOfInnerIff (HasWeakDivOn Ω) _ _ (hasWeakDivOn_iff_inner Ω)

/-- The Sobolev space `H(div, Ω)` (`main.tex:673`). -/
@[ext] structure HDivSpace (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- The `L²` vector field component. -/
  value : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  /-- The `L²` weak divergence component. -/
  div : L2Space Ω
  /-- The weak divergence relation on `Ω`. -/
  hasWeakDivOn : HasWeakDivOn Ω value div

/-- Equivalence between `HDivSpace Ω` and `HDivSubmodule Ω`. -/
noncomputable def HDivSpace.equivSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    HDivSpace Ω ≃ HDivSubmodule Ω where
  toFun u := ⟨WithLp.toLp 2 (u.value, u.div), u.hasWeakDivOn⟩
  invFun P := ⟨P.1.fst, P.1.snd, P.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Construct an element of `H(div, Ω)` from a `C¹` vector field. -/
noncomputable def HDivSpace.ofContDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ 1 u (Ω : Set _))
    (huL2 : MemLp u 2 (volume.restrict (Ω : Set _)))
    (hdivL2 : MemLp (classicalDiv u) 2 (volume.restrict (Ω : Set _))) : HDivSpace Ω where
  value := huL2.toLp u
  div := hdivL2.toLp (classicalDiv u)
  hasWeakDivOn :=
    have hw := hasWeakDivOn_of_contDiffOn hu
    ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ ↦ by
      rw [integral_congr_ae_of_testZero huL2 (fun v x ↦ ⟪v, ∇ (φ : _ → ℝ) x⟫_ℝ)
          (fun _ x hx ↦ by
            rw [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (φ.tsupport_subset h)]; simp),
        hw.2.2 φ, ← integral_congr_ae_of_testZero hdivL2 (fun v x ↦ (φ : _ → ℝ) x * v)
          (fun _ x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)])]⟩

/-- Classical 2D curl `curl u = ∂u₁/∂x₀ - ∂u₀/∂x₁` (`main.tex:678–680`). -/
noncomputable def classicalCurl2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partialDeriv 0 (fun y ↦ u y 1) x - partialDeriv 1 (fun y ↦ u y 0) x
theorem classicalCurl2D_def : classicalCurl2D = fun u x ↦
    partialDeriv 0 (fun y ↦ u y 1) x - partialDeriv 1 (fun y ↦ u y 0) x := by rfl
@[simp, grind =] theorem classicalCurl2D_apply
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    classicalCurl2D u x =
      partialDeriv 0 (fun y ↦ u y 1) x - partialDeriv 1 (fun y ↦ u y 0) x := by rfl

private noncomputable def curlTestVec2D (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![partialDeriv 1 ψ x, -(partialDeriv 0 ψ x)]

private lemma contDiff_curlTestVec2D {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (curlTestVec2D ψ) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  fin_cases j <;> [exact contDiff_partialDeriv_testFun 1 hψ;
    exact (contDiff_partialDeriv_testFun 0 hψ).neg]

private lemma hasCompactSupport_curlTestVec2D {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (curlTestVec2D ψ) := by
  refine HasCompactSupport.of_support_subset_isCompact hψ.isCompact fun x hx ↦ ?_
  by_contra hnot; apply hx
  have h0 : partialDeriv 0 ψ x = 0 := by
    rw [partialDeriv_apply, fderiv_of_notMem_tsupport ℝ hnot]; simp
  have h1 : partialDeriv 1 ψ x = 0 := by
    rw [partialDeriv_apply, fderiv_of_notMem_tsupport ℝ hnot]; simp
  ext j; fin_cases j <;> [change curlTestVec2D ψ x 0 = 0; change curlTestVec2D ψ x 1 = 0] <;>
    simp [curlTestVec2D, h0, h1]

/-- Distributional 2D weak curl `curl u = w` on `Ω ⊆ ℝ²` (`main.tex:674, 678–680`). -/
def HasWeakCurl2DOn (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  LocallyIntegrableOn u (Ω : Set _) volume ∧ LocallyIntegrableOn w (Ω : Set _) volume ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, (u x 0 * partialDeriv 1 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x -
      u x 1 * partialDeriv 0 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∂volume =
      ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * w x ∂volume
@[simp, grind =] theorem hasWeakCurl2DOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {w : EuclideanSpace ℝ (Fin 2) → ℝ} :
    HasWeakCurl2DOn Ω u w ↔
      LocallyIntegrableOn u (Ω : Set _) volume ∧ LocallyIntegrableOn w (Ω : Set _) volume ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x, (u x 0 * partialDeriv 1 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x -
          u x 1 * partialDeriv 0 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∂volume =
          ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * w x ∂volume := by rfl

/-- Consistency of `HasWeakCurl2DOn` with `classicalCurl2D` for `C¹(Ω)` vector fields. -/
theorem hasWeakCurl2DOn_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 1 u (Ω : Set _)) : HasWeakCurl2DOn Ω u (classicalCurl2D u) := by
  have hu0 := contDiffOn_vecComp hu 0; have hu1 := contDiffOn_vecComp hu 1
  refine ⟨hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    ((continuousOn_partialDeriv 0 hu1).sub
      (continuousOn_partialDeriv 1 hu0)).locallyIntegrableOn Ω.isOpen.measurableSet, fun φ ↦ ?_⟩
  rw [integral_sub
      (integrable_mul_partialDeriv_test 1 hu0.continuousOn φ.contDiff φ.hasCompactSupport
        φ.tsupport_subset)
      (integrable_mul_partialDeriv_test 0 hu1.continuousOn φ.contDiff φ.hasCompactSupport
        φ.tsupport_subset),
    integral_mul_partialDeriv_eq_neg 1 hu0 φ.contDiff φ.hasCompactSupport φ.tsupport_subset,
    integral_mul_partialDeriv_eq_neg 0 hu1 φ.contDiff φ.hasCompactSupport φ.tsupport_subset,
    neg_sub_neg, ← integral_sub
      (integrable_mul_test (continuousOn_partialDeriv 0 hu1) φ.continuous φ.hasCompactSupport
        φ.tsupport_subset)
      (integrable_mul_test (continuousOn_partialDeriv 1 hu0) φ.continuous φ.hasCompactSupport
        φ.tsupport_subset)]
  congr 1; ext x; simp [classicalCurl2D_apply]; ring

/-- Ambient `L²` graph Hilbert space for 2D `H(curl, Ω)`. -/
abbrev hcurl2DAmbient (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : Type :=
  WithLp 2 (Lp (EuclideanSpace ℝ (Fin 2)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) × L2Space Ω)

private noncomputable def curlTestVec2DLp (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (φ : 𝓓(Ω, ℝ)) :
    Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ((contDiff_curlTestVec2D φ.contDiff).continuous.memLp_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_curlTestVec2D φ.hasCompactSupport)).restrict _ |>.toLp (curlTestVec2D φ)

private lemma hasWeakCurl2DOn_iff_inner (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (P : hcurl2DAmbient Ω) : HasWeakCurl2DOn Ω ⇑P.fst ⇑P.snd ↔ ∀ φ : 𝓓(Ω, ℝ),
      ⟪P.fst, curlTestVec2DLp Ω φ⟫_ℝ = ⟪P.snd, TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ := by
  have hL (φ : 𝓓(Ω, ℝ)) : ⟪P.fst, curlTestVec2DLp Ω φ⟫_ℝ =
      ∫ x, (P.fst x 0 * partialDeriv 1 (φ : _ → ℝ) x -
        P.fst x 1 * partialDeriv 0 (φ : _ → ℝ) x) ∂volume := by
    have heq := l2_inner_memLp_eq P.fst (((contDiff_curlTestVec2D φ.contDiff).continuous
      |>.memLp_of_hasCompactSupport (p := 2) (μ := volume)
        (hasCompactSupport_curlTestVec2D φ.hasCompactSupport)).restrict (Ω : Set _)) fun x hx ↦ by
      ext j; fin_cases j <;> [change curlTestVec2D (φ : _ → ℝ) x 0 = 0;
        change curlTestVec2D (φ : _ → ℝ) x 1 = 0] <;>
        simp [curlTestVec2D, partialDeriv_eq_zero_of_notMem 0 φ.tsupport_subset hx,
          partialDeriv_eq_zero_of_notMem 1 φ.tsupport_subset hx]
    dsimp only [curlTestVec2DLp]; rw [heq]; congr 1; ext x
    rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_two]; simp [curlTestVec2D, sub_eq_add_neg]
  refine ⟨fun h φ ↦ ?_, fun h ↦ ⟨Lp.locallyIntegrableOn P.fst one_le_two,
    Lp.locallyIntegrableOn P.snd one_le_two, fun φ ↦ ?_⟩⟩
  · rw [hL φ, l2_inner_testFun]; exact h.2.2 φ
  · rw [← hL φ, ← l2_inner_testFun]; exact h φ

/-- The closed 2D `H(curl, Ω)` graph submodule inside `hcurl2DAmbient Ω`. -/
noncomputable def HCurl2DSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Submodule ℝ (hcurl2DAmbient Ω) :=
  submoduleOfInnerIff (HasWeakCurl2DOn Ω) (curlTestVec2DLp Ω)
    (fun φ ↦ TauCeti.testFunctionLp (mu := volume) 2 φ) (hasWeakCurl2DOn_iff_inner Ω)
theorem HCurl2DSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    (HCurl2DSubmodule Ω : Set (hcurl2DAmbient Ω)) =
      {P : hcurl2DAmbient Ω | HasWeakCurl2DOn Ω ⇑P.fst ⇑P.snd} := by rfl
@[simp, grind =] theorem mem_hcurl2DSubmodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {P : hcurl2DAmbient Ω} : P ∈ HCurl2DSubmodule Ω ↔ HasWeakCurl2DOn Ω ⇑P.fst ⇑P.snd := by rfl

/-- Norm-closedness of `HCurl2DSubmodule Ω` in `hcurl2DAmbient Ω`. -/
theorem isClosed_hcurl2DSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    IsClosed (HCurl2DSubmodule Ω : Set (hcurl2DAmbient Ω)) :=
  isClosed_submoduleOfInnerIff (HasWeakCurl2DOn Ω) _ _ (hasWeakCurl2DOn_iff_inner Ω)

/-- The 2D Sobolev space `H(curl, Ω)` (`main.tex:674–680`). -/
@[ext] structure HCurl2DSpace (Ω : Opens (EuclideanSpace ℝ (Fin 2))) where
  /-- The `L²` vector field component. -/
  value : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  /-- The `L²` weak 2D curl component. -/
  curl : L2Space Ω
  /-- The weak 2D curl relation on `Ω`. -/
  hasWeakCurl2DOn : HasWeakCurl2DOn Ω value curl

/-- Equivalence between `HCurl2DSpace Ω` and `HCurl2DSubmodule Ω`. -/
noncomputable def HCurl2DSpace.equivSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    HCurl2DSpace Ω ≃ HCurl2DSubmodule Ω where
  toFun u := ⟨WithLp.toLp 2 (u.value, u.curl), u.hasWeakCurl2DOn⟩
  invFun P := ⟨P.1.fst, P.1.snd, P.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Construct an element of `HCurl2DSpace Ω` from a `C¹` vector field. -/
noncomputable def HCurl2DSpace.ofContDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : ContDiffOn ℝ 1 u (Ω : Set _))
    (huL2 : MemLp u 2 (volume.restrict (Ω : Set _)))
    (hcurlL2 : MemLp (classicalCurl2D u) 2 (volume.restrict (Ω : Set _))) : HCurl2DSpace Ω where
  value := huL2.toLp u
  curl := hcurlL2.toLp (classicalCurl2D u)
  hasWeakCurl2DOn :=
    have hw := hasWeakCurl2DOn_of_contDiffOn hu
    ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ ↦ by
      rw [integral_congr_ae_of_testZero huL2
          (fun v x ↦ v 0 * partialDeriv 1 (φ : _ → ℝ) x - v 1 * partialDeriv 0 (φ : _ → ℝ) x)
          (fun _ x hx ↦ by simp only [partialDeriv_eq_zero_of_notMem 0 φ.tsupport_subset hx,
            partialDeriv_eq_zero_of_notMem 1 φ.tsupport_subset hx, mul_zero, sub_self]), hw.2.2 φ,
        ← integral_congr_ae_of_testZero hcurlL2 (fun v x ↦ (φ : _ → ℝ) x * v) (fun _ x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)])]⟩

/-- Classical 3D curl `curl u = (∂₁u₂ - ∂₂u₁, ∂₂u₀ - ∂₀u₂, ∂₀u₁ - ∂₁u₀)`. -/
noncomputable def classicalCurl3D (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![partialDeriv 1 (fun y ↦ u y 2) x - partialDeriv 2 (fun y ↦ u y 1) x,
    partialDeriv 2 (fun y ↦ u y 0) x - partialDeriv 0 (fun y ↦ u y 2) x,
    partialDeriv 0 (fun y ↦ u y 1) x - partialDeriv 1 (fun y ↦ u y 0) x]
theorem classicalCurl3D_def : classicalCurl3D = fun u x ↦ WithLp.toLp 2
    ![partialDeriv 1 (fun y ↦ u y 2) x - partialDeriv 2 (fun y ↦ u y 1) x,
      partialDeriv 2 (fun y ↦ u y 0) x - partialDeriv 0 (fun y ↦ u y 2) x,
      partialDeriv 0 (fun y ↦ u y 1) x - partialDeriv 1 (fun y ↦ u y 0) x] := by rfl
@[simp, grind =] theorem classicalCurl3D_apply_zero
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalCurl3D u x 0 =
      partialDeriv 1 (fun y ↦ u y 2) x - partialDeriv 2 (fun y ↦ u y 1) x := by rfl
@[simp, grind =] theorem classicalCurl3D_apply_one
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalCurl3D u x 1 =
      partialDeriv 2 (fun y ↦ u y 0) x - partialDeriv 0 (fun y ↦ u y 2) x := by rfl
@[simp, grind =] theorem classicalCurl3D_apply_two
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalCurl3D u x 2 =
      partialDeriv 0 (fun y ↦ u y 1) x - partialDeriv 1 (fun y ↦ u y 0) x := by rfl

/-- Cross-product formula for `curl(f • c) = ∇f ×₃ c`. -/
theorem classicalCurl3D_smul_const (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (c x : EuclideanSpace ℝ (Fin 3)) (hf : DifferentiableAt ℝ f x) :
    classicalCurl3D (fun y ↦ f y • c) x = WithLp.toLp 2 ((∇ f x).ofLp ⨯₃ c.ofLp) := by
  have hpart (i k : Fin 3) :
      partialDeriv i (fun y ↦ f y * c.ofLp k) x = partialDeriv i f x * c.ofLp k := by
    rw [partialDeriv_apply, (hf.hasFDerivAt.mul_const (c.ofLp k)).fderiv]
    simp [partialDeriv_apply, mul_comm]
  have hgrad (i : Fin 3) : (∇ f x).ofLp i = partialDeriv i f x := by
    simpa [partialDeriv_apply, inner_gradient_left] using
      (EuclideanSpace.inner_single_left i (1 : ℝ) (∇ f x)).symm
  ext j; fin_cases j <;> [change classicalCurl3D (fun y ↦ f y • c) x 0 =
      WithLp.toLp 2 ((∇ f x).ofLp ⨯₃ c.ofLp) 0;
    change classicalCurl3D (fun y ↦ f y • c) x 1 = WithLp.toLp 2 ((∇ f x).ofLp ⨯₃ c.ofLp) 1;
    change classicalCurl3D (fun y ↦ f y • c) x 2 = WithLp.toLp 2 ((∇ f x).ofLp ⨯₃ c.ofLp) 2] <;>
    simp [hpart, hgrad, cross_apply]

/-- Smoothness `ContDiffOn` of `classicalCurl3D u` on an open set. -/
lemma contDiffOn_classicalCurl3D {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {m n : ℕ∞ω}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiffOn ℝ n u (Ω : Set _)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (classicalCurl3D u) (Ω : Set _) := by
  have hc := contDiffOn_vecComp hu
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun j ↦ ?_)
  fin_cases j
  · exact (contDiffOn_partialDeriv 1 (hc 2) hmn).sub (contDiffOn_partialDeriv 2 (hc 1) hmn)
  · exact (contDiffOn_partialDeriv 2 (hc 0) hmn).sub (contDiffOn_partialDeriv 0 (hc 2) hmn)
  · exact (contDiffOn_partialDeriv 0 (hc 1) hmn).sub (contDiffOn_partialDeriv 1 (hc 0) hmn)

/-- Continuity `ContinuousOn` of `classicalCurl3D u` for `C¹` vector fields. -/
lemma continuousOn_classicalCurl3D {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiffOn ℝ 1 u (Ω : Set _)) : ContinuousOn (classicalCurl3D u) (Ω : Set _) :=
  (contDiffOn_classicalCurl3D (m := 0) hu (by norm_num)).continuousOn

/-- Global `C^∞` smoothness of `classicalCurl3D u` for `C^∞` vector fields. -/
lemma contDiff_classicalCurl3D {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (classicalCurl3D u) :=
  contDiffOn_univ.mp
    (contDiffOn_classicalCurl3D (Ω := ⊤) (m := ∞) (contDiffOn_univ.mpr hu) le_rfl)

/-- Topological support of a coordinate projection is contained in the vector support. -/
lemma tsupport_comp_proj_subset {E : Type*} [TopologicalSpace E] (k : Fin 3)
    (u : E → EuclideanSpace ℝ (Fin 3)) : tsupport (fun y ↦ u y k) ⊆ tsupport u :=
  closure_mono fun _ hy h0 ↦ hy (by simp [h0])

/-- Topological support of `classicalCurl3D u` is contained in `tsupport u`. -/
lemma tsupport_classicalCurl3D_subset
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    tsupport (classicalCurl3D u) ⊆ tsupport u := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport u); by_contra hnot; apply hx
  have h0 (i k : Fin 3) : partialDeriv i (fun y ↦ u y k) x = 0 := by
    rw [partialDeriv_apply, fderiv_of_notMem_tsupport ℝ fun h ↦
      hnot (tsupport_comp_proj_subset k u h)]; simp
  ext j; fin_cases j <;> [change classicalCurl3D u x 0 = 0; change classicalCurl3D u x 1 = 0;
    change classicalCurl3D u x 2 = 0] <;> simp [h0]

/-- Compact support is preserved by `classicalCurl3D`. -/
lemma hasCompactSupport_classicalCurl3D
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : HasCompactSupport u) : HasCompactSupport (classicalCurl3D u) :=
  HasCompactSupport.of_support_subset_isCompact hu.isCompact
    ((subset_tsupport _).trans (tsupport_classicalCurl3D_subset u))

/-- Integration by parts for `classicalCurl3D` against smooth compactly supported test fields. -/
lemma integral_curl3D_ibp {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiffOn ℝ 1 u (Ω : Set _)) (hv_cd : ContDiff ℝ ∞ v) (hv_cs : HasCompactSupport v)
    (hv_sub : tsupport v ⊆ (Ω : Set _)) :
    ∫ x, ⟪u x, classicalCurl3D v x⟫_ℝ ∂volume = ∫ x, ⟪classicalCurl3D u x, v x⟫_ℝ ∂volume := by
  have hu_c := contDiffOn_vecComp hu
  have hv_c (k : Fin 3) : ContDiff ℝ ∞ (fun y ↦ v y k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hv_cd
  have hv_cs' (k : Fin 3) := hv_cs.comp_left (g := fun z ↦ z k) (by simp)
  have hv_sub' (k : Fin 3) := (tsupport_comp_proj_subset k v).trans hv_sub
  have hint_L (i k l : Fin 3) := integrable_mul_partialDeriv_test k (hu_c i).continuousOn
    (hv_c l) (hv_cs' l) (hv_sub' l)
  have hint_R (i k l : Fin 3) := integrable_mul_test (continuousOn_partialDeriv i (hu_c k))
    (hv_c l).continuous (hv_cs' l) (hv_sub' l)
  have hibp (i k l : Fin 3) :=
    integral_mul_partialDeriv_eq_neg k (hu_c i) (hv_c l) (hv_cs' l) (hv_sub' l)
  have hL : (fun x ↦ ⟪u x, classicalCurl3D v x⟫_ℝ) = fun x ↦
      (u x 0 * partialDeriv 1 (fun y ↦ v y 2) x - u x 0 * partialDeriv 2 (fun y ↦ v y 1) x) +
      (u x 1 * partialDeriv 2 (fun y ↦ v y 0) x - u x 1 * partialDeriv 0 (fun y ↦ v y 2) x) +
      (u x 2 * partialDeriv 0 (fun y ↦ v y 1) x - u x 2 * partialDeriv 1 (fun y ↦ v y 0) x) := by
    ext x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have hR : (fun x ↦ ⟪classicalCurl3D u x, v x⟫_ℝ) = fun x ↦
      (partialDeriv 1 (fun y ↦ u y 2) x * v x 0 - partialDeriv 2 (fun y ↦ u y 1) x * v x 0) +
      (partialDeriv 2 (fun y ↦ u y 0) x * v x 1 - partialDeriv 0 (fun y ↦ u y 2) x * v x 1) +
      (partialDeriv 0 (fun y ↦ u y 1) x * v x 2 - partialDeriv 1 (fun y ↦ u y 0) x * v x 2) := by
    ext x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  rw [hL, hR, integral_three_pairs (hint_L 0 1 2) (hint_L 0 2 1) (hint_L 1 2 0) (hint_L 1 0 2)
      (hint_L 2 0 1) (hint_L 2 1 0), hibp 0 1 2, hibp 0 2 1, hibp 1 2 0, hibp 1 0 2, hibp 2 0 1,
    hibp 2 1 0, integral_three_pairs (hint_R 1 2 0) (hint_R 2 1 0) (hint_R 2 0 1) (hint_R 0 2 1)
      (hint_R 0 1 2) (hint_R 1 0 2)]
  ring

/-- Distributional 3D weak curl `curl u = w` on `Ω ⊆ ℝ³` (`main.tex:674–676`). -/
def HasWeakCurl3DOn (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (u w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  LocallyIntegrableOn u (Ω : Set _) volume ∧ LocallyIntegrableOn w (Ω : Set _) volume ∧
    ∀ Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 3)),
      ∫ x, ⟪u x, classicalCurl3D Φ x⟫_ℝ ∂volume = ∫ x, ⟪w x, Φ x⟫_ℝ ∂volume
@[simp, grind =] theorem hasWeakCurl3DOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {u w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    HasWeakCurl3DOn Ω u w ↔
      LocallyIntegrableOn u (Ω : Set _) volume ∧ LocallyIntegrableOn w (Ω : Set _) volume ∧
        ∀ Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 3)),
          ∫ x, ⟪u x, classicalCurl3D Φ x⟫_ℝ ∂volume = ∫ x, ⟪w x, Φ x⟫_ℝ ∂volume := by rfl

/-- Consistency of `HasWeakCurl3DOn` with `classicalCurl3D` for `C¹(Ω)` vector fields. -/
theorem hasWeakCurl3DOn_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiffOn ℝ 1 u (Ω : Set _)) : HasWeakCurl3DOn Ω u (classicalCurl3D u) :=
  ⟨hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    (continuousOn_classicalCurl3D hu).locallyIntegrableOn Ω.isOpen.measurableSet,
    fun Φ ↦ integral_curl3D_ibp hu Φ.contDiff Φ.hasCompactSupport Φ.tsupport_subset⟩

/-- Ambient `L²` graph Hilbert space for 3D `H(curl, Ω)`. -/
abbrev hcurl3DAmbient (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : Type :=
  WithLp 2 (Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ×
    Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))

private noncomputable def curlTestVec3DLp (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 3))) :
    Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ((contDiff_classicalCurl3D Φ.contDiff).continuous.memLp_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_classicalCurl3D Φ.hasCompactSupport)).restrict _ |>.toLp
    (classicalCurl3D Φ)

private noncomputable def testVec3DLp (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 3))) :
    Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
  (Φ.continuous.memLp_of_hasCompactSupport (μ := volume) Φ.hasCompactSupport).restrict _ |>.toLp Φ

private lemma hasWeakCurl3DOn_iff_inner (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (P : hcurl3DAmbient Ω) : HasWeakCurl3DOn Ω ⇑P.fst ⇑P.snd ↔
      ∀ Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 3)),
        ⟪P.fst, curlTestVec3DLp Ω Φ⟫_ℝ = ⟪P.snd, testVec3DLp Ω Φ⟫_ℝ := by
  have hL (Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 3))) :
      ⟪P.fst, curlTestVec3DLp Ω Φ⟫_ℝ = ∫ x, ⟪P.fst x, classicalCurl3D Φ x⟫_ℝ ∂volume :=
    l2_inner_memLp_eq P.fst _ fun x hx ↦ image_eq_zero_of_notMem_tsupport
      fun h ↦ hx (Φ.tsupport_subset (tsupport_classicalCurl3D_subset Φ h))
  have hR (Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 3))) :
      ⟪P.snd, testVec3DLp Ω Φ⟫_ℝ = ∫ x, ⟪P.snd x, Φ x⟫_ℝ ∂volume :=
    l2_inner_memLp_eq P.snd _ fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (Φ.tsupport_subset h)
  refine ⟨fun h Φ ↦ ?_, fun h ↦ ⟨Lp.locallyIntegrableOn P.fst one_le_two,
    Lp.locallyIntegrableOn P.snd one_le_two, fun Φ ↦ ?_⟩⟩
  · rw [hL Φ, hR Φ]; exact h.2.2 Φ
  · rw [← hL Φ, ← hR Φ]; exact h Φ

/-- The closed 3D `H(curl, Ω)` graph submodule inside `hcurl3DAmbient Ω`. -/
noncomputable def HCurl3DSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    Submodule ℝ (hcurl3DAmbient Ω) :=
  submoduleOfInnerIff (HasWeakCurl3DOn Ω) (curlTestVec3DLp Ω) (testVec3DLp Ω)
    (hasWeakCurl3DOn_iff_inner Ω)
theorem HCurl3DSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    (HCurl3DSubmodule Ω : Set (hcurl3DAmbient Ω)) =
      {P : hcurl3DAmbient Ω | HasWeakCurl3DOn Ω ⇑P.fst ⇑P.snd} := by rfl
@[simp, grind =] theorem mem_hcurl3DSubmodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {P : hcurl3DAmbient Ω} : P ∈ HCurl3DSubmodule Ω ↔ HasWeakCurl3DOn Ω ⇑P.fst ⇑P.snd := by rfl

/-- Norm-closedness of `HCurl3DSubmodule Ω` in `hcurl3DAmbient Ω`. -/
theorem isClosed_hcurl3DSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    IsClosed (HCurl3DSubmodule Ω : Set (hcurl3DAmbient Ω)) :=
  isClosed_submoduleOfInnerIff (HasWeakCurl3DOn Ω) _ _ (hasWeakCurl3DOn_iff_inner Ω)

/-- The 3D Sobolev space `H(curl, Ω)` (`main.tex:674–676`). -/
@[ext] structure HCurl3DSpace (Ω : Opens (EuclideanSpace ℝ (Fin 3))) where
  /-- The `L²` vector field component. -/
  value : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))
  /-- The `L²` weak 3D curl component. -/
  curl : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))
  /-- The weak 3D curl relation on `Ω`. -/
  hasWeakCurl3DOn : HasWeakCurl3DOn Ω value curl

/-- Equivalence between `HCurl3DSpace Ω` and `HCurl3DSubmodule Ω`. -/
noncomputable def HCurl3DSpace.equivSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    HCurl3DSpace Ω ≃ HCurl3DSubmodule Ω where
  toFun u := ⟨WithLp.toLp 2 (u.value, u.curl), u.hasWeakCurl3DOn⟩
  invFun P := ⟨P.1.fst, P.1.snd, P.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Construct an element of `HCurl3DSpace Ω` from a `C¹` vector field. -/
noncomputable def HCurl3DSpace.ofContDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiffOn ℝ 1 u (Ω : Set _))
    (huL2 : MemLp u 2 (volume.restrict (Ω : Set _)))
    (hcurlL2 : MemLp (classicalCurl3D u) 2 (volume.restrict (Ω : Set _))) : HCurl3DSpace Ω where
  value := huL2.toLp u
  curl := hcurlL2.toLp (classicalCurl3D u)
  hasWeakCurl3DOn :=
    have hw := hasWeakCurl3DOn_of_contDiffOn hu
    ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ ↦ by
      rw [integral_congr_ae_of_testZero huL2 (fun v x ↦ ⟪v, classicalCurl3D Φ x⟫_ℝ)
          (fun _ x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport (f := classicalCurl3D (Φ : _ → _)) fun h ↦
              hx (Φ.tsupport_subset (tsupport_classicalCurl3D_subset Φ h))]),
        hw.2.2 Φ, ← integral_congr_ae_of_testZero hcurlL2 (fun v x ↦ ⟪v, Φ x⟫_ℝ) (fun _ x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (Φ.tsupport_subset h)])]⟩

/-- Target `L²` space `L̃` for `curl` in dimension `d ∈ {2, 3}` (`main.tex:676`). -/
abbrev HCurlTarget (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  match d with
  | 3 => Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))
  | 2 => L2Space Ω
  | _ => PUnit

/-- Unified Sobolev space `H(curl, Ω)` for `d = 2, 3` (`main.tex:674–680`). -/
abbrev HCurlSpace : (d : ℕ) → Opens (EuclideanSpace ℝ (Fin d)) → Type
  | 2, Ω => HCurl2DSpace Ω | 3, Ω => HCurl3DSpace Ω | _, _ => PUnit

end VectorOperatorsAndSpaces

/-! ### 3. Concrete `H¹` Conforming and Nonconforming Witnesses -/

section ConformingWitnesses

/-- The open unit square `(0, 1)² ⊂ EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}, by
    have heq : ({x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1} ∩
        {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∧ x 1 < 1}) =
        {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} := by ext x; simp [and_assoc]
    exact heq ▸ ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
      ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)⟩

@[simp, grind =] theorem mem_unitSquareOpens_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareOpens ↔
      0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by rfl

/-- `unitSquareOpens` maps into `CellType.quadrilateral.refSet`. -/
theorem unitSquareOpens_mapsTo_quadrilateralRefSet :
    Set.MapsTo WithLp.ofLp (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))
      CellType.quadrilateral.refSet := fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩

/-- `unitSquareOpens` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_unitSquareOpens :
    Bornology.IsBounded (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [SetLike.mem_coe, mem_unitSquareOpens_iff] at hx; nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- The `H¹(unitSquareOpens)` conforming function subspace of `EuclideanSpace ℝ (Fin 2) → ℝ`. -/
noncomputable def h1ConformingSpace : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {f | ∃ u : H1Space unitSquareOpens, (TauCeti.W1p.value u :
    EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (unitSquareOpens : Set _)] f}
  zero_mem' := ⟨0, by rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _⟩
  add_mem' {_ _} := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
    ⟨u + v, (TauCeti.W1p.value_add_ae u v).trans (hu.add hv)⟩
  smul_mem' c {_} := fun ⟨u, hu⟩ ↦
    ⟨c • u, (TauCeti.W1p.value_smul_ae c u).trans (hu.mono fun _ hx ↦ by simp [hx])⟩

@[simp, grind =] theorem mem_h1ConformingSpace_iff {f : EuclideanSpace ℝ (Fin 2) → ℝ} :
    f ∈ h1ConformingSpace ↔ ∃ u : H1Space unitSquareOpens, (TauCeti.W1p.value u :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (unitSquareOpens : Set _)] f := by rfl

private lemma mem_h1ConformingSpace_of_contDiff {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 f) : f ∈ h1ConformingSpace := by
  obtain ⟨u, hu, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitSquareOpens) (p := 2) isOpen_univ hf.contDiffOn
    isBounded_unitSquareOpens.isCompact_closure subset_closure (Set.subset_univ _)
  exact ⟨u, hu⟩

/-- Concrete `H¹`-conforming witness (`main.tex:593`): the linear Lagrange `P_1` nodal basis
functions belong to `h1ConformingSpace`. -/
theorem isConforming_p1Triangle_h1 :
    IsConforming h1ConformingSpace ![fun x ↦ 1 - x 0 - x 1, fun x ↦ x 0, fun x ↦ x 1] := by
  rw [isConforming_iff]; intro i; fin_cases i <;> dsimp
  · exact mem_h1ConformingSpace_of_contDiff (((contDiff_const (c := (1 : ℝ))).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff)
  · exact mem_h1ConformingSpace_of_contDiff (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  · exact mem_h1ConformingSpace_of_contDiff (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff

private lemma integral_bump_deriv_step {ε : ℝ} (hε : 0 < ε) (η : ContDiffBump (1 / 2 : ℝ))
    (hη_out : η.rOut = ε) : ∫ t : ℝ, deriv η t * (if t < 1 / 2 then 0 else 1) ∂volume = -1 := by
  have hind : (fun t : ℝ ↦ deriv η t * (if t < 1 / 2 then 0 else 1)) =
      (Set.Ioc (1 / 2) (1 / 2 + ε)).indicator (deriv η) := by
    ext t; by_cases ht : t ∈ Set.Ioc (1 / 2) (1 / 2 + ε)
    · rw [Set.indicator_of_mem ht, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.1.le),
        mul_one]
    · rw [Set.indicator_of_notMem ht]
      rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, mul_zero]
      · rw [η.eventuallyEq_one.deriv_eq, Pi.one_def, deriv_const', zero_mul]
      · have hle : 1 / 2 + ε < t := not_le.mp fun h ↦ ht ⟨hgt, h⟩
        have hzero : η =ᶠ[𝓝 t] 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds hle] with y hy
          rw [Set.mem_Ioi] at hy; refine η.zero_of_le_dist ?_
          rw [hη_out, Real.dist_eq, abs_of_pos (by linarith)]; linarith
        simp [hzero.deriv_eq]
  rw [hind, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (η.contDiff.differentiable (n := (∞ : ℕ∞ω)) (by simp) t).hasDerivAt)
      ((η.contDiff.continuous_deriv (n := (∞ : ℕ∞ω)) (by simp)).intervalIntegrable _ _),
    η.zero_of_le_dist (by rw [hη_out, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]),
    η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)]
  ring

private lemma integral_bump_sq_le {ε : ℝ} (hε : 0 < ε) (η : ContDiffBump (1 / 2 : ℝ))
    (hη_out : η.rOut = ε) : ∫ t : ℝ, η t ^ 2 ∂volume ≤ 2 * ε := by
  have hind : (fun t : ℝ ↦ η t ^ 2) = (Set.Icc (1 / 2 - ε) (1 / 2 + ε)).indicator
      (fun t ↦ η t ^ 2) := by
    ext t; by_cases ht : t ∈ Set.Icc (1 / 2 - ε) (1 / 2 + ε)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, ← Real.closedBall_eq_Icc, Metric.mem_closedBall,
        not_le] at *; simp [η.zero_of_le_dist (hη_out ▸ ht.le)]
  have hη2_cs : HasCompactSupport (fun t : ℝ ↦ η t ^ 2) :=
    η.hasCompactSupport.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
  have hmono : ∫ t in Set.Icc (1 / 2 - ε) (1 / 2 + ε), η t ^ 2 ∂volume ≤
      ∫ _ in Set.Icc (1 / 2 - ε) (1 / 2 + ε), (1 : ℝ) ∂volume :=
    setIntegral_mono_on ((η.continuous.pow 2).integrable_of_hasCompactSupport hη2_cs).integrableOn
      (integrableOn_const (by simp)) measurableSet_Icc fun t _ ↦ by
        have h0 := η.nonneg' t; have h1 := η.le_one (x := t); nlinarith
  rw [hind, integral_indicator measurableSet_Icc]; refine hmono.trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc, max_eq_left (by linarith)]
  linarith

/-- Concrete `H¹`-nonconforming witness (`main.tex:594`): a step-jump function across `x₀ = 1/2`
does not belong to `h1ConformingSpace`. -/
theorem isNonconforming_stepJump_h1 :
    IsNonconforming h1ConformingSpace ![fun x ↦ if x 0 < 1 / 2 then 0 else 1] := by
  rw [isNonconforming_iff]; refine ⟨0, fun ⟨u, hu⟩ ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x 0 < 1 / 2 then 0 else 1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (TauCeti.W1p.gradient u) x 0
  have hw : TauCeti.HasWeakLineDerivOn volume unitSquareOpens f g (EuclideanSpace.single 0 1) :=
    (((TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn
      (EuclideanSpace.single 0 1)).congr_ae hu).congr_ae_deriv (Filter.Eventually.of_forall
      fun x ↦ by simp [g, innerSL_apply_apply, EuclideanSpace.inner_single_right])
  have hg_memLp : MemLp g 2 (volume.restrict (unitSquareOpens : Set _)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient u))
  let gLp : L2Space unitSquareOpens := hg_memLp.toLp g
  let ψ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let Cψ : ℝ := ∫ y : ℝ, ψ y ∂volume; let Kψ : ℝ := ∫ y : ℝ, ψ y ^ 2 ∂volume
  have hCψ_pos : 0 < Cψ := (MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ ψ.nonneg)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)).mpr (by
      rw [ψ.support_eq]
      exact (Metric.isOpen_ball (x := (1 / 2 : ℝ)) (ε := 1 / 4)).measure_pos
        volume (Metric.nonempty_ball.mpr (by norm_num)))
  have hKψ_nn : 0 ≤ Kψ := integral_nonneg fun _ ↦ sq_nonneg _
  let M : ℝ := 2 * (Kψ * ‖gLp‖ ^ 2 + 1); have hM_pos : 0 < M := by positivity
  let ε : ℝ := min (1 / 8) (Cψ ^ 2 / (2 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 8 := min_le_left _ _
  let η : ContDiffBump (1 / 2 : ℝ) := ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
  let φfun : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ η (x 0) * ψ (x 1)
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Metric.closedBall (1 / 2) ε ∧ x 1 ∈ Metric.closedBall (1 / 2) (1 / 4)}
  have hS_closed : IsClosed S :=
    (Metric.isClosed_closedBall.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
      (Metric.isClosed_closedBall.preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
  have hS_sub : S ⊆ (unitSquareOpens : Set _) := fun x ⟨hx0, hx1⟩ ↦ by
    rw [Real.closedBall_eq_Icc, Set.mem_Icc] at hx0 hx1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsupp_sub : Function.support φfun ⊆ S := fun x hx ↦ by
    by_contra hnot; apply hx; by_cases h0 : x 0 ∈ Metric.closedBall (1 / 2) ε
    · have h1 : x 1 ∉ Metric.closedBall (1 / 2) (1 / 4) := fun h ↦ hnot ⟨h0, h⟩
      rw [Metric.mem_closedBall, not_le] at h1; simp [φfun, ψ.zero_of_le_dist h1.le]
    · rw [Metric.mem_closedBall, not_le] at h0; simp [φfun, η.zero_of_le_dist h0.le]
  have hφ_sub : tsupport φfun ⊆ (unitSquareOpens : Set _) :=
    (closure_minimal hsupp_sub hS_closed).trans hS_sub
  have hφ_cs : HasCompactSupport φfun := HasCompactSupport.of_support_subset_isCompact
    (isBounded_unitSquareOpens.isCompact_closure.of_isClosed_subset hS_closed
      (hS_sub.trans subset_closure)) hsupp_sub
  have hφ_cd : ContDiff ℝ ∞ φfun :=
    (η.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).mul
      (ψ.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff)
  let φ : 𝓓(unitSquareOpens, ℝ) := ⟨φfun, hφ_cd, hφ_cs, hφ_sub⟩
  have hld (x : EuclideanSpace ℝ (Fin 2)) :
      HasLineDerivAt ℝ (φ : _ → ℝ) (deriv η (x 0) * ψ (x 1)) x (EuclideanSpace.single 0 1) := by
    have heq : (fun t : ℝ ↦ (φ : _ → ℝ) (x + t • EuclideanSpace.single 0 1)) =
        fun t : ℝ ↦ η (x 0 + t) * ψ (x 1) := by ext t; simp [φ, φfun]
    rw [HasLineDerivAt, heq]; simpa using (((η.contDiff.differentiable (n := (∞ : ℕ∞ω)) (by simp)
      (x 0 + 0)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id 0).const_add (x 0))).mul_const (ψ (x 1)))
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := (MeasureTheory.volume_preserving_finTwoArrow ℝ)
    |>.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hLHS : ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single 0 1) * f x ∂volume = -Cψ := by
    have heq : (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single 0 1) * f x) =
        fun x ↦ (deriv η (e x).1 * (if (e x).1 < 1 / 2 then 0 else 1)) * ψ (e x).2 := by
      ext x; rw [(hld x).lineDeriv]; simp [e, f]
    rw [heq, he.integral_comp' (fun p : ℝ × ℝ ↦ (deriv η p.1 *
        (if p.1 < 1 / 2 then 0 else 1)) * ψ p.2), Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (fun t : ℝ ↦ deriv η t * (if t < 1 / 2 then 0 else 1))
        (fun y : ℝ ↦ (ψ y : ℝ)), integral_bump_deriv_step hε_pos η rfl, neg_one_mul]
  have hibp := hw.integral_lineDeriv_smul_eq_neg_integral_smul φ; simp only [smul_eq_mul] at hibp
  have hibp' : ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single 0 1) * f x ∂volume =
      -∫ x, φfun x * g x ∂volume := hibp
  have hCψ_eq : Cψ = ∫ x, φfun x * g x ∂volume := by linarith [hibp', hLHS]
  let φLp : L2Space unitSquareOpens := TauCeti.testFunctionLp (mu := volume) 2 φ
  have hinner : ∫ x, φfun x * g x ∂volume = ⟪φLp, gLp⟫_ℝ := by
    have hae : (fun x ↦ ⟪φLp x, gLp x⟫_ℝ) =ᵐ[volume.restrict (unitSquareOpens : Set _)]
        fun x ↦ (φ : _ → ℝ) x * g x := by
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume)
        (Omega := unitSquareOpens) 2 φ, hg_memLp.coeFn_toLp] with x hx1 hx2
      simp [φLp, gLp, hx1, hx2, mul_comm]
    rw [L2.inner_def, integral_congr_ae hae]
    exact (TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := g) φ).symm
  have hcs_ineq : Cψ ^ 2 ≤ ‖φLp‖ ^ 2 * ‖gLp‖ ^ 2 := by
    have h1 : Cψ ≤ ‖φLp‖ * ‖gLp‖ := by
      rw [hCψ_eq, hinner]; exact le_trans (le_abs_self _) (abs_real_inner_le_norm φLp gLp)
    nlinarith [sq_nonneg (Cψ - ‖φLp‖ * ‖gLp‖), norm_nonneg φLp, norm_nonneg gLp, hCψ_pos]
  have hφ_norm_sq : ‖φLp‖ ^ 2 = (∫ t : ℝ, η t ^ 2 ∂volume) * Kψ := by
    have hae : (fun x ↦ ⟪φLp x, φLp x⟫_ℝ) =ᵐ[volume.restrict (unitSquareOpens : Set _)]
        fun x ↦ φfun x ^ 2 := by
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume)
        (Omega := unitSquareOpens) 2 φ] with x hx; simp [φLp, φ, hx, sq]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hae,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ_sub h)]]
    have heq : (fun x ↦ φfun x ^ 2) = fun x ↦ η (e x).1 ^ 2 * ψ (e x).2 ^ 2 := by
      ext x; simp [e, φfun]; ring
    rw [heq, he.integral_comp' (fun p : ℝ × ℝ ↦ η p.1 ^ 2 * ψ p.2 ^ 2), Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (fun t : ℝ ↦ η t ^ 2) (fun y : ℝ ↦ ψ y ^ 2)]
  have hbound : 2 * ε * Kψ * ‖gLp‖ ^ 2 < Cψ ^ 2 := by
    have h1 : 2 * ε * Kψ * ‖gLp‖ ^ 2 ≤ 2 * (Cψ ^ 2 / (2 * M)) * Kψ * ‖gLp‖ ^ 2 := by
      have := min_le_right (1 / 8) (Cψ ^ 2 / (2 * M)); gcongr
    have h2 : 2 * (Cψ ^ 2 / (2 * M)) * Kψ * ‖gLp‖ ^ 2 = Cψ ^ 2 * ((Kψ * ‖gLp‖ ^ 2) / M) := by
      field_simp [hM_pos.ne']
    have h3 : (Kψ * ‖gLp‖ ^ 2) / M ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num)]; simp only [M]; linarith
    have h4 : Cψ ^ 2 * ((Kψ * ‖gLp‖ ^ 2) / M) ≤ Cψ ^ 2 * (1 / 2) := by gcongr
    linarith [sq_pos_of_pos hCψ_pos]
  have hcontr : Cψ ^ 2 ≤ 2 * ε * Kψ * ‖gLp‖ ^ 2 := by
    rw [hφ_norm_sq] at hcs_ineq
    exact hcs_ineq.trans (by gcongr; exact integral_bump_sq_le hε_pos η rfl)
  linarith

end ConformingWitnesses

end Papers.arxiv_2506_20188
