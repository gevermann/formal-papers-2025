module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Adela Mihai, Cihan
   Özgür, "Torqued and Anti-Torqued Vector Fields on Hyperbolic Spaces", arXiv:2504.13514v1,
   https://arxiv.org/abs/2504.13514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13514.CurvatureGradient
public import Papers.arxiv_2504_13514.Hyperboloid
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2504_13514.SubmersionFlow
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita

/-!
# Global non-existence of proper-scalar torqued and anti-torqued vector fields on hyperbolic space

This module completes the global non-existence theory and counterexample classification for
torqued and anti-torqued vector fields on both canonical models of real hyperbolic space—the upper
half-space `TauCeti.UpperHalfSpace E` and the hyperboloid `TauCeti.hyperboloid F`—under standard
Lean axioms, following Aydin, Mihai, and Özgür (`arXiv:2504.13514v1`).

## Main declarations

* `Papers.arxiv_2504_13514.not_isProperTorqued_of_finrank_le_one` and
  `Papers.arxiv_2504_13514.upperHalfSpaceHomeomorphModel`: low-dimensional obstruction and
  homeomorphism `UpperHalfSpace E ≃ₜ WithLp 2 (E × ℝ)`.
* `Papers.arxiv_2504_13514.not_isProperTorqued_upperHalfSpace_of_isProperMap`,
  `Papers.arxiv_2504_13514.not_isTorqued_upperHalfSpace_of_isProperMap`,
  `Papers.arxiv_2504_13514.not_isAntiTorqued_upperHalfSpace_of_isProperMap`, and matching
  counterexamples (`exists_isProperTorqued_upperHalfSpace`,
  `exists_isAntiTorqued_nonconst_upperHalfSpace`,
  `exists_isAntiTorqued_isProperMap_upperHalfSpace_oneDim`) on `UpperHalfSpace`.
* `Papers.arxiv_2504_13514.horosphericalIsometry`, `.pullbackIsometry` invariance lemmas, and
  transported non-existence and counterexample theorems on `TauCeti.hyperboloid F`.

## Source correspondence

* Section 4 (`Manuscript-Aydin-Mihai-Ozgur.tex`, labels `torq-hyp-nonexis` and
  `anti-hyp-nonexis`): global non-existence of proper torqued and nowhere-`{-1, 0, 1}`
  anti-torqued vector fields on `ℍⁿ` when the conformal scalar is proper (compact level sets) and
  `n ≥ 2` in the anti-torqued case, proved on `UpperHalfSpace E` and transported to
  `hyperboloid F` via `horosphericalIsometry`.

## Formalization notes

See `README.md#formalization-notes`: `torq-hyp-nonexis` and `anti-hyp-nonexis` use compactness
of level sets `Σ_x = f⁻¹{f(p)}` of a submersion `f : ℍⁿ → ℝ` without assuming `IsProperMap f`, and
`anti-hyp-nonexis` also omits `n ≥ 2`. The `exists_*` counterexample theorems refute the
unrepaired statements on both models, while `not_*_of_isProperMap` prove the sharp repairs.
-/

public section

noncomputable section

open Bundle Function Set TopologicalSpace
open CovariantDerivative TauCeti
open scoped Manifold TauCeti Topology

namespace Papers.arxiv_2504_13514

/-! ### Low-dimensional obstruction and upper half-space non-existence & counterexamples -/

section LowDimensionObstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

/-- On any Riemannian manifold of dimension at most one, the generating 1-form of a torqued vector
field vanishes identically: a nowhere-zero vector field spans each tangent space, so orthogonality
forces the 1-form to vanish at every point. -/
theorem form_eq_zero_of_isTorqued_of_finrank_le_one (hdim : Module.finrank ℝ E ≤ 1)
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (h : IsTorqued V f ω) (x₀ : M) : ω.1 x₀ = 0 := by
  have hfin : Module.finrank ℝ (TangentSpace I x₀) ≤ 1 := by
    rwa [(tangentSpaceCastModel I x₀).toLinearEquiv.finrank_eq]
  have _ : FiniteDimensional ℝ (TangentSpace I x₀) :=
    (tangentSpaceCastModel I x₀).symm.toLinearEquiv.finiteDimensional
  have hV0 : V x₀ ≠ 0 := h.isTorseForming.ne_zero x₀
  have hspan_dim : Module.finrank ℝ (ℝ ∙ V x₀) = 1 := finrank_span_singleton hV0
  have hle_dim : 1 ≤ Module.finrank ℝ (TangentSpace I x₀) :=
    hspan_dim ▸ Submodule.finrank_le (ℝ ∙ V x₀)
  have htop : (ℝ ∙ V x₀ : Submodule ℝ (TangentSpace I x₀)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (htop ▸ Submodule.mem_top : generative ω x₀ ∈ (ℝ ∙ V x₀ : Submodule ℝ (TangentSpace I x₀)))
  have horth : inner ℝ (generative ω x₀) (V x₀) = 0 := by rw [inner_generative]; exact h.orth x₀
  rw [← hc, real_inner_smul_left] at horth
  have hc0 : c = 0 := (mul_eq_zero.mp horth).resolve_right (inner_self_ne_zero.mpr hV0)
  exact generative_eq_zero_iff.mp (by rw [← hc, hc0, zero_smul])

/-- On any Riemannian manifold of dimension at most one, no torqued vector field whose generating
1-form is nonzero at some point exists (without requiring `[Nonempty M]` or pointwise
nowhere-vanishing). -/
theorem not_isTorqued_of_finrank_le_one_of_exists_form_ne_zero (hdim : Module.finrank ℝ E ≤ 1)
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (hω : ∃ x : M, ω.1 x ≠ 0) : ¬ IsTorqued V f ω := by
  intro h
  obtain ⟨x, hx⟩ := hω
  exact hx (form_eq_zero_of_isTorqued_of_finrank_le_one hdim h x)

/-- On any nonempty Riemannian manifold of dimension at most one, no proper torqued vector field
exists: a nowhere-zero vector field spans each tangent space, so orthogonality of the generating
1-form to the field forces the 1-form to vanish. -/
theorem not_isProperTorqued_of_finrank_le_one [Nonempty M] (hdim : Module.finrank ℝ E ≤ 1)
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1} :
    ¬ IsProperTorqued V f ω := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty M›
  exact h.isProperTorseForming.form_ne_zero x₀
    (form_eq_zero_of_isTorqued_of_finrank_le_one hdim h.isTorqued x₀)

end LowDimensionObstruction

section UpperHalfSpaceNonExistence

open TauCeti.UpperHalfSpace

/-- Global homeomorphism from `UpperHalfSpace E` onto its model space `WithLp 2 (E × ℝ)` given by
`(x, t) ↦ (x, log t)` with inverse `(x, s) ↦ (x, exp s)`. -/
@[nolint defsWithUnderscore]
def upperHalfSpaceHomeomorphModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    UpperHalfSpace E ≃ₜ WithLp 2 (E × ℝ) where
  toFun x := WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst, Real.log (height x))
  invFun p :=
    UpperHalfSpace.mk (WithLp.toLp 2 (p.fst, Real.exp p.snd))
      (by simpa only [WithLp.toLp_snd] using Real.exp_pos p.snd)
  left_inv x := ext_fst_height (by simp) (by simp [Real.exp_log (height_pos x)])
  right_inv p := (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp [Real.log_exp]))
  continuous_toFun := by
    let P := WithLp 2 (E × ℝ)
    let toP := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    have hfst : Continuous fun x : UpperHalfSpace E ↦ (x : P).fst :=
      (WithLp.continuous_fst 2 E ℝ).comp (contMDiff_coe (E := E)).continuous
    have hlog : Continuous fun x : UpperHalfSpace E ↦ Real.log (height x) :=
      contMDiff_height.continuous.log fun x ↦ (height_pos x).ne'
    exact toP.continuous.comp (hfst.prodMk hlog)
  continuous_invFun := by
    let P := WithLp 2 (E × ℝ)
    let toP := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    let ψ : P → UpperHalfSpace E := fun p ↦
      UpperHalfSpace.mk (WithLp.toLp 2 (p.fst, Real.exp p.snd))
        (by simpa only [WithLp.toLp_snd] using Real.exp_pos p.snd)
    have hcoe_eq : (UpperHalfSpace.coe : UpperHalfSpace E → P) ∘ ψ =
        toP ∘ fun p : P ↦ (p.fst, Real.exp p.snd) := funext fun p ↦ by simp [ψ, toP]
    have hcoe : Continuous ((UpperHalfSpace.coe : UpperHalfSpace E → P) ∘ ψ) := by
      rw [hcoe_eq]
      exact toP.continuous.comp ((WithLp.continuous_fst 2 E ℝ).prodMk
        (Real.continuous_exp.comp (WithLp.continuous_snd 2 E ℝ)))
    have hmd : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, P) 0 ((UpperHalfSpace.coe : UpperHalfSpace E → P) ∘ ψ) :=
      contMDiff_zero_iff.mpr hcoe
    exact (contMDiff_coe_comp_iff.mp hmd).continuous

/-- Defining formula for `upperHalfSpaceHomeomorphModel` as a function. -/
theorem upperHalfSpaceHomeomorphModel_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ⇑(upperHalfSpaceHomeomorphModel E) = fun x : UpperHalfSpace E ↦
      WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst, Real.log (height x)) := by
  ext x; rw [upperHalfSpaceHomeomorphModel]; rfl

/-- Evaluating `upperHalfSpaceHomeomorphModel` sends `(x, t)` to `(x, log t)`. -/
@[simp]
theorem upperHalfSpaceHomeomorphModel_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : UpperHalfSpace E) :
    upperHalfSpaceHomeomorphModel E x =
      WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst, Real.log (height x)) :=
  congrFun (upperHalfSpaceHomeomorphModel_def E) x

/-- Evaluating the inverse of `upperHalfSpaceHomeomorphModel` sends `(x, s)` to `(x, exp s)`. -/
@[simp]
theorem upperHalfSpaceHomeomorphModel_symm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : WithLp 2 (E × ℝ)) :
    ((upperHalfSpaceHomeomorphModel E).symm p : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2 (p.fst, Real.exp p.snd) := by
  change (UpperHalfSpace.mk (WithLp.toLp 2 (p.fst, Real.exp p.snd)) _ : WithLp 2 (E × ℝ)) = _
  rw [coe_mk]

private theorem finrank_withLp_prod_real (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Every proper real-valued function on `UpperHalfSpace E` is non-constant. -/
theorem exists_ne_of_isProperMap_upperHalfSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : UpperHalfSpace E → ℝ}
    (hproper : IsProperMap f) : ∃ x y : UpperHalfSpace E, f x ≠ f y := by
  refine exists_ne_of_isProperMap_of_pos_finrank ⟨upperHalfSpaceHomeomorphModel E⟩ ?_ hproper
  rw [finrank_withLp_prod_real]; omega

private lemma exists_unit_vector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] : ∃ e : V, ‖e‖ = 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  exact ⟨‖u‖⁻¹ • u, norm_smul_inv_norm hu⟩

section RepairedUpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- On `UpperHalfSpace E` of dimension at least two (`[Nontrivial E]`), there is no torqued vector
field whose conformal scalar is nowhere zero and proper. -/
theorem not_isTorqued_upperHalfSpace_of_isProperMap [Nontrivial E]
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    {ω : SmoothForm J (UpperHalfSpace E) ℝ 1} (hf : ∀ x, f x ≠ 0) (hproper : IsProperMap f) :
    ¬ IsTorqued V f ω := fun h ↦ by
  have hdim : 2 ≤ Module.finrank ℝ P := by
    have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
    rw [finrank_withLp_prod_real]; omega
  exact not_exists_mgradient_ne_zero_of_isProperMap (I := J) ⟨upperHalfSpaceHomeomorphModel E⟩
    hdim ⟨f, h.isTorseForming.contMDiff_scalar, hproper,
      mgradient_ne_zero_of_isTorqued_upperHalfSpace h hf⟩

/-- **Repaired global non-existence of proper torqued vector fields on `UpperHalfSpace E`.**
For every finite-dimensional real inner product space `E` (covering `ℍⁿ` for all `n ≥ 1`), there
is no proper torqued vector field on `UpperHalfSpace E` whose conformal scalar `f` is proper. -/
theorem not_isProperTorqued_upperHalfSpace_of_isProperMap
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    {ω : SmoothForm J (UpperHalfSpace E) ℝ 1} (hproper : IsProperMap f) :
    ¬ IsProperTorqued V f ω := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine not_isProperTorqued_of_finrank_le_one ?_
    rw [finrank_withLp_prod_real, Module.finrank_zero_of_subsingleton]
  · exact fun h ↦ not_isTorqued_upperHalfSpace_of_isProperMap
      h.isProperTorseForming.scalar_ne_zero hproper h.isTorqued

/-- **Repaired global non-existence of anti-torqued vector fields on `UpperHalfSpace E`.**
For `n ≥ 2` (`[Nontrivial E]`), there is no anti-torqued vector field on `UpperHalfSpace E` whose
conformal scalar avoids `1` and `-1` and is a proper map. -/
theorem not_isAntiTorqued_upperHalfSpace_of_isProperMap [Nontrivial E]
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    (hf₁ : ∀ x, f x ≠ 1) (hf_neg₁ : ∀ x, f x ≠ -1) (hproper : IsProperMap f) :
    ¬ IsAntiTorqued V f := fun h ↦ by
  have hdim : 2 ≤ Module.finrank ℝ P := by
    have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
    rw [finrank_withLp_prod_real]; omega
  exact not_exists_mgradient_ne_zero_of_isProperMap (I := J) ⟨upperHalfSpaceHomeomorphModel E⟩
    hdim ⟨f, h.contMDiff_scalar, hproper,
      mgradient_ne_zero_of_isAntiTorqued_upperHalfSpace h hf₁ hf_neg₁⟩

/-- In every dimension at least two (`[Nontrivial E]`), `UpperHalfSpace E` admits a global proper
torqued vector field (whose conformal scalar is nowhere zero, though not proper), refuting the
unrepaired global non-existence statement. -/
theorem exists_isProperTorqued_upperHalfSpace [Nontrivial E] :
    ∃ (V : Π x : UpperHalfSpace E, TangentSpace J x) (f : UpperHalfSpace E → ℝ)
      (ω : SmoothForm J (UpperHalfSpace E) ℝ 1), IsProperTorqued V f ω := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (V := E)
  exact ⟨torquedCounterexampleField e₀, torquedCounterexampleScalar e₀, torquedForm e₀,
    isProperTorqued_torquedCounterexample he₀⟩

/-- In every dimension (`n ≥ 1`), `UpperHalfSpace E` admits a global anti-torqued vector field
whose conformal scalar is non-constant and nowhere takes values `-1`, `0`, or `1`. -/
theorem exists_isAntiTorqued_nonconst_upperHalfSpace :
    ∃ (V : Π x : UpperHalfSpace E, TangentSpace J x) (f : UpperHalfSpace E → ℝ),
      IsAntiTorqued V f ∧ (∃ x y, f x ≠ f y) ∧ ∀ x, f x ≠ -1 ∧ f x ≠ 0 ∧ f x ≠ 1 := by
  refine ⟨antiTorquedCounterexampleField, antiTorquedCounterexampleScalar,
    isAntiTorqued_antiTorquedCounterexample, exists_ne_antiTorquedCounterexampleScalar,
    fun x ↦ ?_⟩
  obtain ⟨h0, h1⟩ := antiTorquedCounterexampleScalar_mem_Ioo x
  exact ⟨by linarith, h0.ne', h1.ne⟩

/-- In dimension one (`[Subsingleton E]`), `UpperHalfSpace E` admits a global anti-torqued vector
field whose conformal scalar is proper, non-constant, and avoids `-1`, `0`, and `1`, showing that
`n ≥ 2` is indispensable even when `f` is proper. -/
theorem exists_isAntiTorqued_isProperMap_upperHalfSpace_oneDim [Subsingleton E] :
    ∃ (V : Π x : UpperHalfSpace E, TangentSpace J x) (f : UpperHalfSpace E → ℝ),
      IsAntiTorqued V f ∧ IsProperMap f ∧ (∃ x y, f x ≠ f y) ∧
        ∀ x, f x ≠ -1 ∧ f x ≠ 0 ∧ f x ≠ 1 := by
  refine ⟨verticalAntiTorquedField, antiTorquedOneDimScalar,
    isAntiTorqued_verticalAntiTorquedField_oneDim, isProperMap_antiTorquedOneDimScalar,
    exists_ne_antiTorquedOneDimScalar, fun x ↦ ?_⟩
  have h3 := three_le_antiTorquedOneDimScalar x
  exact ⟨by linarith, by linarith, by linarith⟩

end RepairedUpperHalfSpace

/-- Concrete parameter-free counterexample on `UpperHalfSpace ℝ` (`ℍ²`): a global proper torqued
vector field exists on the hyperbolic plane when properness of `f` is omitted. -/
theorem exists_isProperTorqued_upperHalfSpace_real :
    ∃ (V : Π x : UpperHalfSpace ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x)
      (f : UpperHalfSpace ℝ → ℝ) (ω : SmoothForm 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) ℝ 1),
      IsProperTorqued V f ω :=
  exists_isProperTorqued_upperHalfSpace

/-- Concrete parameter-free counterexample on `UpperHalfSpace ℝ` (`ℍ²`): a global anti-torqued
vector field with non-constant conformal scalar avoiding `-1`, `0`, and `1` exists on `ℍ²`. -/
theorem exists_isAntiTorqued_nonconst_upperHalfSpace_real :
    ∃ (V : Π x : UpperHalfSpace ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x)
      (f : UpperHalfSpace ℝ → ℝ),
      IsAntiTorqued V f ∧ (∃ x y, f x ≠ f y) ∧ ∀ x, f x ≠ -1 ∧ f x ≠ 0 ∧ f x ≠ 1 :=
  exists_isAntiTorqued_nonconst_upperHalfSpace

/-- Concrete parameter-free counterexample on `UpperHalfSpace Unit` (`ℍ¹`): a global anti-torqued
vector field with proper, non-constant conformal scalar avoiding `-1`, `0`, and `1` exists in
dimension one. -/
theorem exists_isAntiTorqued_isProperMap_upperHalfSpace_unit :
    ∃ (V : Π x : UpperHalfSpace Unit, TangentSpace 𝓘(ℝ, WithLp 2 (Unit × ℝ)) x)
      (f : UpperHalfSpace Unit → ℝ),
      IsAntiTorqued V f ∧ IsProperMap f ∧ (∃ x y, f x ≠ f y) ∧
        ∀ x, f x ≠ -1 ∧ f x ≠ 0 ∧ f x ≠ 1 :=
  exists_isAntiTorqued_isProperMap_upperHalfSpace_oneDim

end UpperHalfSpaceNonExistence

/-! ### Pullback invariance along Riemannian isometries -/

section PullbackIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Precomposing a map to a topological space with a `RiemannianIsometry` preserves properness. -/
theorem isProperMap_comp_riemannianIsometry_iff {Z : Type*} [TopologicalSpace Z]
    (Φ : RiemannianIsometry I J M N) {g : N → Z} :
    IsProperMap (g ∘ Φ) ↔ IsProperMap g := by
  let e : M ≃ₜ N := Φ.toDiffeomorph.toHomeomorph
  refine ⟨fun hgΦ ↦ ?_, fun hg ↦ hg.comp e.isProperMap⟩
  have hcomp : g = (g ∘ Φ) ∘ e.symm :=
    funext fun y ↦ congrArg g (Φ.toDiffeomorph.apply_symm_apply y).symm
  exact hcomp ▸ hgΦ.comp e.symm.isProperMap

variable [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [IsManifold J (⊤ : ℕ∞) N]
  [IsContMDiffRiemannianBundle J (⊤ : ℕ∞) F (fun y : N ↦ TangentSpace J y)]

/-- Pulling a torse-forming vector field back along a `RiemannianIsometry` produces a
torse-forming vector field with pulled-back conformal scalar and generating 1-form. -/
theorem IsTorseForming.pullbackIsometry {V : Π y : N, TangentSpace J y} {f : N → ℝ}
    {ω : SmoothForm J N ℝ 1} (h : IsTorseForming V f ω) (Φ : RiemannianIsometry I J M N) :
    IsTorseForming (VectorField.mpullback I J Φ V) (f ∘ Φ)
      (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff ω) := by
  have hiso := Φ.isLocalRiemannianIsometry
  refine ⟨hiso.contMDiff_mpullback h.contMDiff_field,
    h.contMDiff_scalar.comp Φ.toDiffeomorph.contMDiff,
    fun x h0 ↦ h.ne_zero (Φ x) (by rw [← hiso.mfderiv_apply_mpullback V x, h0, map_zero]),
    fun x v ↦ hiso.mfderiv_injective x ?_⟩
  have hVd : MDiffAt (T% V) (Φ x) := (h.contMDiff_field (Φ x)).mdifferentiableAt (by simp)
  have hv_vec : (fun i : Fin 1 ↦ mfderiv I J Φ x (![v] i)) = ![mfderiv I J Φ x v] :=
    funext fun i ↦ by fin_cases i; rfl
  rw [hiso.mfderiv_leviCivitaConnection_mpullback hVd v, map_add, map_smul, map_smul,
    Function.comp_apply, SmoothForm.mpullback_apply, hv_vec, hiso.mfderiv_apply_mpullback]
  exact h.covariantDerivative_eq (Φ x) (mfderiv I J Φ x v)

/-- Pulling a proper torse-forming vector field back along a `RiemannianIsometry` produces a
proper torse-forming vector field. -/
theorem IsProperTorseForming.pullbackIsometry {V : Π y : N, TangentSpace J y} {f : N → ℝ}
    {ω : SmoothForm J N ℝ 1} (h : IsProperTorseForming V f ω) (Φ : RiemannianIsometry I J M N) :
    IsProperTorseForming (VectorField.mpullback I J Φ V) (f ∘ Φ)
      (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff ω) := by
  refine ⟨h.isTorseForming.pullbackIsometry Φ, fun x ↦ h.scalar_ne_zero (Φ x),
    fun x h0 ↦ h.form_ne_zero (Φ x) ?_⟩
  ext w
  obtain ⟨u, hu⟩ := Φ.isLocalRiemannianIsometry.mfderiv_surjective x (w 0)
  have heval : (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff ω).1 x ![u] = 0 := by
    rw [h0]; rfl
  have hv_vec : (fun i : Fin 1 ↦ mfderiv I J Φ x (![u] i)) = w :=
    funext fun i ↦ by fin_cases i; exact hu
  rwa [SmoothForm.mpullback_apply, hv_vec] at heval

/-- Pulling a torqued vector field back along a `RiemannianIsometry` produces a torqued vector
field. -/
theorem IsTorqued.pullbackIsometry {V : Π y : N, TangentSpace J y} {f : N → ℝ}
    {ω : SmoothForm J N ℝ 1} (h : IsTorqued V f ω) (Φ : RiemannianIsometry I J M N) :
    IsTorqued (VectorField.mpullback I J Φ V) (f ∘ Φ)
      (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff ω) := by
  refine ⟨h.isTorseForming.pullbackIsometry Φ, fun x ↦ ?_⟩
  have hv_vec :
      (fun i : Fin 1 ↦ mfderiv I J Φ x (![VectorField.mpullback I J Φ V x] i)) = ![V (Φ x)] :=
    funext fun i ↦ by fin_cases i; exact Φ.isLocalRiemannianIsometry.mfderiv_apply_mpullback V x
  rw [SmoothForm.mpullback_apply, hv_vec]
  exact h.orth (Φ x)

/-- Pulling a proper torqued vector field back along a `RiemannianIsometry` produces a proper
torqued vector field. -/
theorem IsProperTorqued.pullbackIsometry {V : Π y : N, TangentSpace J y} {f : N → ℝ}
    {ω : SmoothForm J N ℝ 1} (h : IsProperTorqued V f ω) (Φ : RiemannianIsometry I J M N) :
    IsProperTorqued (VectorField.mpullback I J Φ V) (f ∘ Φ)
      (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff ω) :=
  ⟨h.isProperTorseForming.pullbackIsometry Φ, (h.isTorqued.pullbackIsometry Φ).2⟩

/-- Pulling an anti-torqued vector field back along a `RiemannianIsometry` produces an
anti-torqued vector field. -/
theorem IsAntiTorqued.pullbackIsometry {V : Π y : N, TangentSpace J y} {f : N → ℝ}
    (h : IsAntiTorqued V f) (Φ : RiemannianIsometry I J M N) :
    IsAntiTorqued (VectorField.mpullback I J Φ V) (f ∘ Φ) := by
  have hiso := Φ.isLocalRiemannianIsometry
  refine ⟨hiso.contMDiff_mpullback h.contMDiff_field,
    h.contMDiff_scalar.comp Φ.toDiffeomorph.contMDiff,
    fun x h0 ↦ h.ne_zero (Φ x) (by rw [← hiso.mfderiv_apply_mpullback V x, h0, map_zero]),
    fun x ↦ h.scalar_ne_zero (Φ x), fun x v ↦ hiso.mfderiv_injective x ?_⟩
  have hVd : MDiffAt (T% V) (Φ x) := (h.contMDiff_field (Φ x)).mdifferentiableAt (by simp)
  have hinner :
      inner ℝ (VectorField.mpullback I J Φ V x) v = inner ℝ (V (Φ x)) (mfderiv I J Φ x v) := by
    rw [← Φ.inner_mfderiv x, hiso.mfderiv_apply_mpullback]
  rw [hiso.mfderiv_leviCivitaConnection_mpullback hVd v, map_smul, map_sub, map_smul,
    Function.comp_apply, hinner, hiso.mfderiv_apply_mpullback]
  exact h.covariantDerivative_eq (Φ x) (mfderiv I J Φ x v)

end PullbackIsometry

/-! ### Horospherical Riemannian isometry onto `TauCeti.hyperboloid F` -/

section HorosphericalIsometry

open TauCeti.UpperHalfSpace
open scoped Papers.arxiv_2504_13514

section AmbientConstruction

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

local notation:max "Orth" e:arg => ↥(ℝ ∙ e)ᗮ
local notation:max "UHP" e:arg => WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)

private lemma mem_orthogonal_span_sub {e : F} (he : ‖e‖ = 1) (v : F) :
    v - inner ℝ e v • e ∈ (ℝ ∙ e)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he, one_pow, mul_one, sub_self, mul_zero]

private def orthProjSpanComplCLM {e : F} (he : ‖e‖ = 1) : F →L[ℝ] Orth e :=
  (ContinuousLinearMap.id ℝ F - (innerSL ℝ e).smulRight e).codRestrict (ℝ ∙ e)ᗮ fun v ↦ by
    simpa only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply] using mem_orthogonal_span_sub he v

private lemma coe_orthProjSpanComplCLM_apply {e : F} (he : ‖e‖ = 1) (v : F) :
    (orthProjSpanComplCLM he v : F) = v - inner ℝ v e • e := by
  rw [orthProjSpanComplCLM, ContinuousLinearMap.coe_codRestrict_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_comm]

private lemma inner_coe_orth_span (e : F) (x : Orth e) : inner ℝ (x : F) e = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self e) x.2

private def horosphericalAmb (e : F) (p : UHP e) : ℝ × F :=
  ((1 + ‖p.fst‖ ^ 2 + p.snd ^ 2) / (2 * p.snd),
    p.snd⁻¹ • (p.fst : F) + ((1 - ‖p.fst‖ ^ 2 - p.snd ^ 2) / (2 * p.snd)) • e)

private lemma horosphericalAmb_mem {e : F} (he : ‖e‖ = 1) {p : UHP e} (hp : 0 < p.snd) :
    horosphericalAmb e p ∈ hyperboloid F := by
  rw [mem_hyperboloid, minkowskiNormSq_def]
  have ht : p.snd ≠ 0 := hp.ne'
  refine ⟨div_pos (by positivity) (by positivity), ?_⟩
  dsimp only [horosphericalAmb]
  have horth : inner ℝ (p.fst : F) e = 0 := inner_coe_orth_span e p.fst
  have horth' : inner ℝ e (p.fst : F) = 0 := by rw [real_inner_comm, horth]
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hxx : inner ℝ (p.fst : F) (p.fst : F) = ‖p.fst‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hnorm_sq :
      ‖p.snd⁻¹ • (p.fst : F) + ((1 - ‖p.fst‖ ^ 2 - p.snd ^ 2) / (2 * p.snd)) • e‖ ^ 2 =
        (p.snd⁻¹) ^ 2 * ‖p.fst‖ ^ 2 + ((1 - ‖p.fst‖ ^ 2 - p.snd ^ 2) / (2 * p.snd)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      horth, horth', hee, hxx]; ring
  rw [hnorm_sq]; field_simp; ring

private def horosphericalToFun {e : F} (he : ‖e‖ = 1) (q : UpperHalfSpace (Orth e)) :
    hyperboloid F :=
  ⟨horosphericalAmb e (q : UHP e), horosphericalAmb_mem he (by rw [snd_coe]; exact height_pos q)⟩

private lemma norm_sub_proj_sq {e : F} (he : ‖e‖ = 1) (v : F) :
    ‖v - inner ℝ v e • e‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ v e ^ 2 := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [← real_inner_self_eq_norm_sq (v - inner ℝ v e • e), inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v e, hee, real_inner_self_eq_norm_sq]; ring

private lemma nullCoord_pos {e : F} (he : ‖e‖ = 1) (p : hyperboloid F) :
    0 < (p : ℝ × F).1 + inner ℝ (p : ℝ × F).2 e := by
  have hy_sq := norm_sub_proj_sq he (p : ℝ × F).2
  nlinarith [sq_nonneg ‖(p : ℝ × F).2 - inner ℝ (p : ℝ × F).2 e • e‖, Hyperboloid.time_sq p,
    Hyperboloid.time_pos p]

private def horosphericalInvFun {e : F} (he : ‖e‖ = 1) (p : hyperboloid F) :
    UpperHalfSpace (Orth e) :=
  let s : ℝ := (p : ℝ × F).1 + inner ℝ (p : ℝ × F).2 e
  UpperHalfSpace.mk (WithLp.toLp 2 (orthProjSpanComplCLM he (s⁻¹ • (p : ℝ × F).2), s⁻¹))
    (by simpa only [WithLp.toLp_snd] using inv_pos.mpr (nullCoord_pos he p))

private lemma horospherical_left_inv {e : F} (he : ‖e‖ = 1) (q : UpperHalfSpace (Orth e)) :
    horosphericalInvFun he (horosphericalToFun he q) = q := by
  have ht : height q ≠ 0 := (height_pos q).ne'
  have horth : inner ℝ ((q : UHP e).fst : F) e = 0 := inner_coe_orth_span e (q : UHP e).fst
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hs : (horosphericalToFun he q : ℝ × F).1 +
      inner ℝ (horosphericalToFun he q : ℝ × F).2 e = (height q)⁻¹ := by
    dsimp only [horosphericalToFun, horosphericalAmb]
    rw [snd_coe, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, hee]
    field_simp; ring
  apply ext_fst_height
  · apply Subtype.ext; dsimp only [horosphericalInvFun]
    rw [coe_mk, WithLp.toLp_fst, hs, inv_inv, coe_orthProjSpanComplCLM_apply]
    dsimp only [horosphericalToFun, horosphericalAmb]
    rw [snd_coe, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, horth, hee, mul_one, zero_add, smul_smul,
      add_sub_cancel_right]
  · dsimp only [horosphericalInvFun]; rw [height_mk, WithLp.toLp_snd, hs, inv_inv]

private lemma horospherical_right_inv {e : F} (he : ‖e‖ = 1) (p : hyperboloid F) :
    horosphericalToFun he (horosphericalInvFun he p) = p := by
  set s : ℝ := (p : ℝ × F).1 + inner ℝ (p : ℝ × F).2 e
  have hs_pos : 0 < s := nullCoord_pos he p
  have hs_ne : s ≠ 0 := hs_pos.ne'
  set y : F := (p : ℝ × F).2 - inner ℝ (p : ℝ × F).2 e • e
  have hy_sq : 1 + ‖y‖ ^ 2 = ((p : ℝ × F).1 - inner ℝ (p : ℝ × F).2 e) * s := by
    have h1 := norm_sub_proj_sq he (p : ℝ × F).2
    have htime_sq := Hyperboloid.time_sq p
    dsimp only [y, s] at *; nlinarith
  have hx_coe : ((orthProjSpanComplCLM he (s⁻¹ • (p : ℝ × F).2) : Orth e) : F) = s⁻¹ • y := by
    rw [coe_orthProjSpanComplCLM_apply, real_inner_smul_left, smul_sub, smul_smul]
  have hnorm_sum : ‖orthProjSpanComplCLM he (s⁻¹ • (p : ℝ × F).2)‖ ^ 2 + (s⁻¹) ^ 2 =
      ((p : ℝ × F).1 - inner ℝ (p : ℝ × F).2 e) / s := by
    change ‖((orthProjSpanComplCLM he (s⁻¹ • (p : ℝ × F).2) : Orth e) : F)‖ ^ 2 + (s⁻¹) ^ 2 = _
    rw [hx_coe, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow]
    calc (s⁻¹) ^ 2 * ‖y‖ ^ 2 + (s⁻¹) ^ 2 = (s⁻¹) ^ 2 * (1 + ‖y‖ ^ 2) := by ring
      _ = (s⁻¹) ^ 2 * (((p : ℝ × F).1 - inner ℝ (p : ℝ × F).2 e) * s) := by rw [hy_sq]
      _ = ((p : ℝ × F).1 - inner ℝ (p : ℝ × F).2 e) / s := by field_simp
  apply Subtype.ext
  dsimp only [horosphericalToFun, horosphericalInvFun, horosphericalAmb]
  rw [coe_mk, WithLp.toLp_fst, WithLp.toLp_snd, hx_coe]
  have h1 : (1 + ‖orthProjSpanComplCLM he (s⁻¹ • (p : ℝ × F).2)‖ ^ 2 + (s⁻¹) ^ 2) / (2 * s⁻¹) =
      (p : ℝ × F).1 := by
    rw [add_assoc, hnorm_sum]
    have h1' : (1 + ((p : ℝ × F).1 - inner ℝ (p : ℝ × F).2 e) / s) / (2 * s⁻¹) =
        (s + ((p : ℝ × F).1 - inner ℝ (p : ℝ × F).2 e)) / 2 := by field_simp
    rw [h1']; dsimp only [s]; ring
  have h2 : (1 - ‖orthProjSpanComplCLM he (s⁻¹ • (p : ℝ × F).2)‖ ^ 2 - (s⁻¹) ^ 2) / (2 * s⁻¹) =
      inner ℝ (p : ℝ × F).2 e := by
    rw [sub_sub, hnorm_sum]
    have h2' : (1 - ((p : ℝ × F).1 - inner ℝ (p : ℝ × F).2 e) / s) / (2 * s⁻¹) =
        (s - ((p : ℝ × F).1 - inner ℝ (p : ℝ × F).2 e)) / 2 := by field_simp
    rw [h2']; dsimp only [s]; ring
  refine Prod.ext h1 ?_
  rw [h2, inv_inv, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]; simp [y]

private lemma norm_sq_withLp_orth (e : F) (p : UHP e) : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + p.snd ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; rfl

private lemma contMDiff_horosphericalToFun {e : F} (he : ‖e‖ = 1) :
    ContMDiff 𝓘(ℝ, UHP e) 𝓘(ℝ, F) (⊤ : ℕ∞) (horosphericalToFun he) := by
  let fstF : UHP e →L[ℝ] F := (ℝ ∙ e)ᗮ.subtypeL.comp (WithLp.fstL 2 ℝ (Orth e) ℝ)
  let ξ : UpperHalfSpace (Orth e) → F := fun q ↦
    (height q)⁻¹ • fstF (q : UHP e) + ((1 - ‖(q : UHP e)‖ ^ 2) / (2 * height q)) • e
  have hcomp : horosphericalToFun he = (hyperboloidToModelDiffeomorph (E := F)).symm ∘ ξ := by
    funext q; rw [Function.comp_apply,
      ← (hyperboloidToModelDiffeomorph (E := F)).symm_apply_apply (horosphericalToFun he q)]
    congr 1; rw [coe_hyperboloidToModelDiffeomorph, Hyperboloid.parametrization_symm_apply]
    dsimp only [horosphericalToFun, horosphericalAmb, ξ, fstF]
    rw [norm_sq_withLp_orth, snd_coe, sub_sub]; rfl
  have hcoe : ContMDiff 𝓘(ℝ, UHP e) 𝓘(ℝ, UHP e) (⊤ : ℕ∞)
      (UpperHalfSpace.coe : UpperHalfSpace (Orth e) → UHP e) := contMDiff_coe.of_le le_top
  have hnorm_sq := (contDiff_id.norm_sq ℝ (E := UHP e)).contMDiff.comp hcoe
  have hβ : ContMDiff 𝓘(ℝ, UHP e) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun q : UpperHalfSpace (Orth e) ↦ (1 - ‖(q : UHP e)‖ ^ 2) / (2 * height q)) :=
    (contMDiff_const.sub hnorm_sq).div₀ (contMDiff_const.mul contMDiff_height)
      fun q ↦ mul_ne_zero two_ne_zero (height_pos q).ne'
  have hξ : ContMDiff 𝓘(ℝ, UHP e) 𝓘(ℝ, F) (⊤ : ℕ∞) ξ :=
    ((contMDiff_height.inv₀ fun q ↦ (height_pos q).ne').smul
      (fstF.contDiff.contMDiff.comp hcoe)).add (hβ.smul contMDiff_const)
  exact hcomp ▸ ((hyperboloidToModelDiffeomorph (E := F)).symm.contMDiff.of_le le_top).comp hξ

private lemma contMDiff_horosphericalInvFun {e : F} (he : ‖e‖ = 1) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, UHP e) (⊤ : ℕ∞) (horosphericalInvFun he) := by
  refine contMDiff_coe_comp_iff.mp ?_
  let s : hyperboloid F → ℝ := fun p ↦ (p : ℝ × F).1 + inner ℝ (p : ℝ × F).2 e
  have hcoe : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (⊤ : ℕ∞) (Subtype.val : hyperboloid F → ℝ × F) :=
    contMDiff_hyperboloid_coe.of_le le_top
  have hp1 := (ContinuousLinearMap.fst ℝ ℝ F).contDiff.contMDiff.comp hcoe
  have hp2 := (ContinuousLinearMap.snd ℝ ℝ F).contDiff.contMDiff.comp hcoe
  have hinner : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun p : hyperboloid F ↦ inner ℝ (p : ℝ × F).2 e) :=
    (funext fun p : hyperboloid F ↦ (real_inner_comm e (p : ℝ × F).2).symm) ▸
      (innerSL ℝ e).contDiff.contMDiff.comp hp2
  have hsinv : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) (⊤ : ℕ∞) (fun p : hyperboloid F ↦ (s p)⁻¹) :=
    (hp1.add hinner).inv₀ fun p ↦ (nullCoord_pos he p).ne'
  have hproj := (orthProjSpanComplCLM he).contDiff.contMDiff.comp (hsinv.smul hp2)
  let toP := (WithLp.prodContinuousLinearEquiv 2 ℝ (Orth e) ℝ).symm.toContinuousLinearMap
  have heq : (UpperHalfSpace.coe : UpperHalfSpace (Orth e) → UHP e) ∘ horosphericalInvFun he =
      toP ∘ fun p : hyperboloid F ↦
        (orthProjSpanComplCLM he ((s p)⁻¹ • (p : ℝ × F).2), (s p)⁻¹) :=
    funext fun p ↦ by simp [horosphericalInvFun, toP, s]
  exact heq ▸ toP.contDiff.contMDiff.comp (hproj.prodMk_space hsinv)

private def horosphericalAmbDeriv (e : F) (p : UHP e) : UHP e →L[ℝ] ℝ × F :=
  (((2⁻¹ * (1 + ‖p‖ ^ 2)) • (-(p.snd ^ 2)⁻¹ • WithLp.sndL 2 ℝ (Orth e) ℝ)) +
      ((2⁻¹ * p.snd⁻¹) • (2 • innerSL ℝ p))).prod
    ((-(p.snd ^ 2)⁻¹ • WithLp.sndL 2 ℝ (Orth e) ℝ).smulRight (p.fst : F) +
      p.snd⁻¹ • ((ℝ ∙ e)ᗮ.subtypeL.comp (WithLp.fstL 2 ℝ (Orth e) ℝ)) +
      (((2⁻¹ * (1 - ‖p‖ ^ 2)) • (-(p.snd ^ 2)⁻¹ • WithLp.sndL 2 ℝ (Orth e) ℝ)) -
        ((2⁻¹ * p.snd⁻¹) • (2 • innerSL ℝ p))).smulRight e)

private lemma hasFDerivAt_horosphericalAmb (e : F) {p : UHP e} (hp : p.snd ≠ 0) :
    HasFDerivAt (horosphericalAmb e) (horosphericalAmbDeriv e p) p := by
  let fstF : UHP e →L[ℝ] F := (ℝ ∙ e)ᗮ.subtypeL.comp (WithLp.fstL 2 ℝ (Orth e) ℝ)
  let sndR : UHP e →L[ℝ] ℝ := WithLp.sndL 2 ℝ (Orth e) ℝ
  have hInv : HasFDerivAt (fun q : UHP e ↦ (q.snd)⁻¹) (-(p.snd ^ 2)⁻¹ • sndR) p := by
    simpa only [Function.comp_def, WithLp.sndL_apply, ContinuousLinearMap.comp_smul, neg_smul]
      using (hasDerivAt_inv hp).comp_hasFDerivAt p sndR.hasFDerivAt
  have hHalfInv := hInv.const_mul 2⁻¹
  have hNormSq := (hasStrictFDerivAt_norm_sq p).hasFDerivAt
  have hPlus : HasFDerivAt (fun q : UHP e ↦ 1 + ‖q‖ ^ 2) (2 • innerSL ℝ p) p := by
    simpa only [zero_add] using (hasFDerivAt_const (1 : ℝ) p).fun_add hNormSq
  have hMinus : HasFDerivAt (fun q : UHP e ↦ 1 - ‖q‖ ^ 2) (-(2 • innerSL ℝ p)) p := by
    simpa only [zero_sub] using (hasFDerivAt_const (1 : ℝ) p).fun_sub hNormSq
  have hα := hHalfInv.fun_mul hPlus
  have hξ := (hInv.fun_smul fstF.hasFDerivAt).fun_add ((hHalfInv.fun_mul hMinus).smul_const e)
  have hfun : horosphericalAmb e = fun q : UHP e ↦
      ((2⁻¹ * (q.snd)⁻¹) * (1 + ‖q‖ ^ 2),
        (q.snd)⁻¹ • fstF q + ((2⁻¹ * (q.snd)⁻¹) * (1 - ‖q‖ ^ 2)) • e) := by
    funext q; dsimp only [horosphericalAmb, fstF]; rw [norm_sq_withLp_orth]
    refine Prod.ext (by ring) ?_
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, WithLp.fstL_apply]
    congr 2; ring
  rw [hfun]; refine (hα.prodMk hξ).congr_fderiv ?_
  ext u
  · dsimp only [horosphericalAmbDeriv, sndR]
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, innerSL_apply_apply,
      WithLp.sndL_apply, smul_eq_mul]; ring
  · dsimp only [horosphericalAmbDeriv, fstF, sndR]
    simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply, neg_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply,
      smul_eq_mul, add_smul, sub_smul, neg_smul, smul_smul]; module

private lemma lorentzForm_horosphericalAmbDeriv {e : F} (he : ‖e‖ = 1) {p : UHP e}
    (hp : p.snd ≠ 0) (u₁ u₂ : UHP e) :
    lorentzForm (horosphericalAmbDeriv e p u₁) (horosphericalAmbDeriv e p u₂) =
      inner ℝ u₁ u₂ / p.snd ^ 2 := by
  have hx_orth : inner ℝ (p.fst : F) e = 0 := inner_coe_orth_span e p.fst
  have hu₁_orth : inner ℝ (u₁.fst : F) e = 0 := inner_coe_orth_span e u₁.fst
  have hex_orth : inner ℝ e (p.fst : F) = 0 := by rw [real_inner_comm, hx_orth]
  have heu₂_orth : inner ℝ e (u₂.fst : F) = 0 := by
    rw [real_inner_comm, inner_coe_orth_span e u₂.fst]
  have hp_sq : ‖p‖ ^ 2 = inner ℝ (p.fst : F) (p.fst : F) + p.snd ^ 2 := by
    rw [norm_sq_withLp_orth, real_inner_self_eq_norm_sq (p.fst : F)]; rfl
  have hpu₁ : inner ℝ p u₁ = inner ℝ (p.fst : F) (u₁.fst : F) + p.snd * u₁.snd := by
    rw [WithLp.prod_inner_apply]; simp [Submodule.coe_inner, mul_comm]
  have hpu₂ : inner ℝ p u₂ = inner ℝ (p.fst : F) (u₂.fst : F) + p.snd * u₂.snd := by
    rw [WithLp.prod_inner_apply]; simp [Submodule.coe_inner, mul_comm]
  have hu₁u₂ : inner ℝ u₁ u₂ = inner ℝ (u₁.fst : F) (u₂.fst : F) + u₁.snd * u₂.snd := by
    rw [WithLp.prod_inner_apply]; simp [Submodule.coe_inner, mul_comm]
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [horosphericalAmbDeriv]
  simp only [lorentzForm_apply, ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hx_orth, hu₁_orth, hex_orth, heu₂_orth, hee, hp_sq, hpu₁, hpu₂, hu₁u₂,
    real_inner_comm (p.fst : F) (u₁.fst : F), smul_eq_mul]
  field_simp; ring

end AmbientConstruction

/-- **Horospherical Riemannian isometry** from `UpperHalfSpace ↥(ℝ ∙ e)ᗮ` onto
`TauCeti.hyperboloid F` associated to a unit vector `e : F`. -/
@[nolint defsWithUnderscore]
def horosphericalIsometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (e : F) (he : ‖e‖ = 1) :
    RiemannianIsometry 𝓘(ℝ, WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)) 𝓘(ℝ, F)
      (UpperHalfSpace ↥(ℝ ∙ e)ᗮ) (hyperboloid F) where
  toFun := horosphericalToFun he
  invFun := horosphericalInvFun he
  left_inv := horospherical_left_inv he
  right_inv := horospherical_right_inv he
  contMDiff_toFun := contMDiff_horosphericalToFun he
  contMDiff_invFun := contMDiff_horosphericalInvFun he
  inner_mfderiv' q v₁ v₂ := by
    let P := WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)
    let J := 𝓘(ℝ, P)
    change inner ℝ (mfderiv J 𝓘(ℝ, F) (horosphericalToFun he) q v₁)
        (mfderiv J 𝓘(ℝ, F) (horosphericalToFun he) q v₂) = inner ℝ v₁ v₂
    have ht : (q : P).snd ≠ 0 := by rw [snd_coe]; exact (height_pos q).ne'
    have hAmb := hasFDerivAt_horosphericalAmb e ht
    have hTo_md := ((contMDiff_horosphericalToFun he) q).mdifferentiableAt (by simp)
    have hSub_md := (contMDiff_hyperboloid_coe (horosphericalToFun he q)).mdifferentiableAt
      (by simp)
    have hCoe_md : MDifferentiableAt J J (UpperHalfSpace.coe : UpperHalfSpace ↥(ℝ ∙ e)ᗮ → P) q :=
      (contMDiff_coe q).mdifferentiableAt (by simp)
    have hmvf_coe (v : TangentSpace J q) :
        mvfderiv J (UpperHalfSpace.coe : UpperHalfSpace ↥(ℝ ∙ e)ᗮ → P) q v =
          tangentSpaceCastModel J q v := by
      have h := hCoe_md.tangentSpaceCastModel_mfderiv_apply v
      have hmem : (extChartAt J q).target ∈ 𝓝 (extChartAt J q q) := by
        have hm := extChartAt_target_mem_nhdsWithin (I := J) q
        rwa [(J).range_eq_univ, nhdsWithin_univ] at hm
      have hwritten : writtenInExtChartAt J J q
          (UpperHalfSpace.coe : UpperHalfSpace ↥(ℝ ∙ e)ᗮ → P) =ᶠ[𝓝 (extChartAt J q q)] id := by
        filter_upwards [hmem] with p hp
        calc writtenInExtChartAt J J q (UpperHalfSpace.coe : UpperHalfSpace ↥(ℝ ∙ e)ᗮ → P) p
            = (UpperHalfSpace.coe ((extChartAt J q).symm p) : P) := by
              simp [writtenInExtChartAt, J]
          _ = chartAt P q ((extChartAt J q).symm p) := (chartAt_apply q _).symm
          _ = extChartAt J q ((extChartAt J q).symm p) := by simp [J, extChartAt]
          _ = p := (extChartAt J q).right_inv hp
      rw [hwritten.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply] at h
      rwa [mvfderiv_apply_eq_mfderiv_apply]
    have hamb_deriv (v : TangentSpace J q) :
        hyperboloidAmbientTangent (horosphericalToFun he q)
            (mfderiv J 𝓘(ℝ, F) (horosphericalToFun he) q v) =
          horosphericalAmbDeriv e (q : P) (tangentSpaceCastModel J q v) := by
      rw [← mvfderiv_hyperboloid_coe, ← mvfderiv_comp_apply q hSub_md hTo_md v]
      have hcomp_eq : (Subtype.val : hyperboloid F → ℝ × F) ∘ horosphericalToFun he =
          horosphericalAmb e ∘ (UpperHalfSpace.coe : UpperHalfSpace ↥(ℝ ∙ e)ᗮ → P) := rfl
      rw [hcomp_eq, mvfderiv_comp_apply_of_differentiableAt hAmb.differentiableAt hCoe_md v,
        hAmb.fderiv, hmvf_coe v]
    rw [hyperboloid_inner_eq_lorentzForm_ambientTangent, hamb_deriv v₁, hamb_deriv v₂,
      lorentzForm_horosphericalAmbDeriv he ht, snd_coe, inner_def]

section HyperboloidResults

/-- Every proper real-valued function on `hyperboloid F` (`1 ≤ Module.finrank ℝ F`) is
non-constant. -/
theorem exists_ne_of_isProperMap_hyperboloid {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (hdim : 1 ≤ Module.finrank ℝ F) {f : hyperboloid F → ℝ}
    (hproper : IsProperMap f) : ∃ p q : hyperboloid F, f p ≠ f q :=
  exists_ne_of_isProperMap_of_pos_finrank ⟨Hyperboloid.parametrization.symm⟩ hdim hproper

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Ambient coordinate map of `horosphericalIsometry e he` in `ℝ × F`. -/
theorem coe_horosphericalIsometry_def {e : F} (he : ‖e‖ = 1) :
    (Subtype.val : hyperboloid F → ℝ × F) ∘ horosphericalIsometry e he =
      fun q : UpperHalfSpace ↥(ℝ ∙ e)ᗮ ↦
        ((1 + ‖(q : WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)).fst‖ ^ 2 + height q ^ 2) / (2 * height q),
          (height q)⁻¹ • ((q : WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)).fst : F) +
            ((1 - ‖(q : WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)).fst‖ ^ 2 - height q ^ 2) / (2 * height q)) •
              e) := by
  funext q
  change horosphericalAmb e (q : WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)) = _
  rw [horosphericalAmb, snd_coe]

/-- Evaluating `horosphericalIsometry e he` in ambient coordinates `ℝ × F`. -/
@[simp]
theorem coe_horosphericalIsometry_apply {e : F} (he : ‖e‖ = 1) (q : UpperHalfSpace ↥(ℝ ∙ e)ᗮ) :
    (horosphericalIsometry e he q : ℝ × F) =
      ((1 + ‖(q : WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)).fst‖ ^ 2 + height q ^ 2) / (2 * height q),
        (height q)⁻¹ • ((q : WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)).fst : F) +
          ((1 - ‖(q : WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)).fst‖ ^ 2 - height q ^ 2) / (2 * height q)) •
            e) :=
  congrFun (coe_horosphericalIsometry_def he) q

/-- Evaluating the horizontal coordinate of `(horosphericalIsometry e he).symm p` in `F`. -/
@[simp]
theorem fst_coe_horosphericalIsometry_symm_apply {e : F} (he : ‖e‖ = 1) (p : hyperboloid F) :
    ((((horosphericalIsometry e he).symm p : WithLp 2 (↥(ℝ ∙ e)ᗮ × ℝ)).fst : ↥(ℝ ∙ e)ᗮ) : F) =
      ((p : ℝ × F).1 + inner ℝ (p : ℝ × F).2 e)⁻¹ •
        ((p : ℝ × F).2 - inner ℝ (p : ℝ × F).2 e • e) := by
  have hsymm : (horosphericalIsometry e he).symm p = horosphericalInvFun he p := by
    rw [RiemannianIsometry.coe_symm]; rfl
  rw [hsymm, horosphericalInvFun, coe_mk, WithLp.toLp_fst, coe_orthProjSpanComplCLM_apply,
    real_inner_smul_left, smul_sub, smul_smul]

/-- Evaluating the height of `(horosphericalIsometry e he).symm p` gives
`((p : ℝ × F).1 + ⟪(p : ℝ × F).2, e⟫)⁻¹`. -/
@[simp]
theorem height_horosphericalIsometry_symm_apply {e : F} (he : ‖e‖ = 1) (p : hyperboloid F) :
    height ((horosphericalIsometry e he).symm p) =
      ((p : ℝ × F).1 + inner ℝ (p : ℝ × F).2 e)⁻¹ := by
  have hsymm : (horosphericalIsometry e he).symm p = horosphericalInvFun he p := by
    rw [RiemannianIsometry.coe_symm]; rfl
  rw [hsymm, horosphericalInvFun, height_mk, WithLp.toLp_snd]

/-! ### Repaired global non-existence and counterexamples on `TauCeti.hyperboloid F` -/

private lemma finrank_orth_span_unit {e : F} (he : ‖e‖ = 1) :
    Module.finrank ℝ ↥(ℝ ∙ e)ᗮ + 1 = Module.finrank ℝ F := by
  have he0 : e ≠ 0 := fun h0 ↦ by simp [h0] at he
  have hspan : Module.finrank ℝ (ℝ ∙ e) = 1 := finrank_span_singleton he0
  have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  omega

private lemma exists_unit_vector_nontrivial_orth (hdim : 2 ≤ Module.finrank ℝ F) :
    ∃ e : F, ‖e‖ = 1 ∧ Nontrivial ↥(ℝ ∙ e)ᗮ := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_unit_vector (V := F)
  have horth := finrank_orth_span_unit he
  exact ⟨e, he, Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)⟩

/-- On `hyperboloid F` of dimension at least two (`2 ≤ Module.finrank ℝ F`), there is no torqued
vector field whose conformal scalar is nowhere zero and proper. -/
theorem not_isTorqued_hyperboloid_of_isProperMap (hdim : 2 ≤ Module.finrank ℝ F)
    {V : Π p : hyperboloid F, TangentSpace 𝓘(ℝ, F) p} {f : hyperboloid F → ℝ}
    {ω : SmoothForm 𝓘(ℝ, F) (hyperboloid F) ℝ 1} (hf : ∀ p, f p ≠ 0) (hproper : IsProperMap f) :
    ¬ IsTorqued V f ω := fun h ↦ by
  obtain ⟨e, he, _⟩ := exists_unit_vector_nontrivial_orth hdim
  let Φ := horosphericalIsometry e he
  exact not_isTorqued_upperHalfSpace_of_isProperMap (fun q ↦ hf (Φ q))
    ((isProperMap_comp_riemannianIsometry_iff Φ).mpr hproper) (h.pullbackIsometry Φ)

/-- **Repaired global non-existence of proper torqued vector fields on `hyperboloid F`.**
For every finite-dimensional real inner product space `F`, there is no proper torqued vector field
on `hyperboloid F` whose conformal scalar `f` is a proper map. -/
theorem not_isProperTorqued_hyperboloid_of_isProperMap
    {V : Π p : hyperboloid F, TangentSpace 𝓘(ℝ, F) p} {f : hyperboloid F → ℝ}
    {ω : SmoothForm 𝓘(ℝ, F) (hyperboloid F) ℝ 1} (hproper : IsProperMap f) :
    ¬ IsProperTorqued V f ω := by
  by_cases hdim : Module.finrank ℝ F ≤ 1
  · have _ : Nonempty (hyperboloid F) := ⟨Hyperboloid.parametrization 0⟩
    exact not_isProperTorqued_of_finrank_le_one hdim
  · push Not at hdim
    exact fun h ↦ not_isTorqued_hyperboloid_of_isProperMap hdim
      h.isProperTorseForming.scalar_ne_zero hproper h.isTorqued

/-- **Repaired global non-existence of anti-torqued vector fields on `hyperboloid F`.**
For `2 ≤ Module.finrank ℝ F`, there is no anti-torqued vector field on `hyperboloid F` whose
conformal scalar avoids `1` and `-1` and is a proper map. -/
theorem not_isAntiTorqued_hyperboloid_of_isProperMap (hdim : 2 ≤ Module.finrank ℝ F)
    {V : Π p : hyperboloid F, TangentSpace 𝓘(ℝ, F) p} {f : hyperboloid F → ℝ}
    (hf₁ : ∀ p, f p ≠ 1) (hf_neg₁ : ∀ p, f p ≠ -1) (hproper : IsProperMap f) :
    ¬ IsAntiTorqued V f := fun h ↦ by
  obtain ⟨e, he, _⟩ := exists_unit_vector_nontrivial_orth hdim
  let Φ := horosphericalIsometry e he
  exact not_isAntiTorqued_upperHalfSpace_of_isProperMap (fun q ↦ hf₁ (Φ q))
    (fun q ↦ hf_neg₁ (Φ q)) ((isProperMap_comp_riemannianIsometry_iff Φ).mpr hproper)
    (h.pullbackIsometry Φ)

/-- For every `F` with `2 ≤ Module.finrank ℝ F`, `hyperboloid F` admits a global proper torqued
vector field (whose conformal scalar is nowhere zero, though not proper), refuting the unrepaired
global non-existence statement on the hyperboloid model. -/
theorem exists_isProperTorqued_hyperboloid (hdim : 2 ≤ Module.finrank ℝ F) :
    ∃ (V : Π p : hyperboloid F, TangentSpace 𝓘(ℝ, F) p) (f : hyperboloid F → ℝ)
      (ω : SmoothForm 𝓘(ℝ, F) (hyperboloid F) ℝ 1), IsProperTorqued V f ω := by
  obtain ⟨e, he, _⟩ := exists_unit_vector_nontrivial_orth hdim
  obtain ⟨V, f, ω, h⟩ := exists_isProperTorqued_upperHalfSpace (E := ↥(ℝ ∙ e)ᗮ)
  let Ψ := (horosphericalIsometry e he).symm
  exact ⟨VectorField.mpullback 𝓘(ℝ, F) _ Ψ V, f ∘ Ψ,
    SmoothForm.mpullback Ψ Ψ.toDiffeomorph.contMDiff ω, h.pullbackIsometry Ψ⟩

/-- For every `F` with `1 ≤ Module.finrank ℝ F`, `hyperboloid F` admits a global anti-torqued
vector field whose conformal scalar is non-constant and avoids `-1`, `0`, and `1`. -/
theorem exists_isAntiTorqued_nonconst_hyperboloid (hdim : 1 ≤ Module.finrank ℝ F) :
    ∃ (V : Π p : hyperboloid F, TangentSpace 𝓘(ℝ, F) p) (f : hyperboloid F → ℝ),
      IsAntiTorqued V f ∧ (∃ p q, f p ≠ f q) ∧ ∀ p, f p ≠ -1 ∧ f p ≠ 0 ∧ f p ≠ 1 := by
  have _ : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_unit_vector (V := F)
  obtain ⟨V, f, h, ⟨x, y, hxy⟩, hvals⟩ :=
    exists_isAntiTorqued_nonconst_upperHalfSpace (E := ↥(ℝ ∙ e)ᗮ)
  let Φ := horosphericalIsometry e he
  let Ψ := Φ.symm
  refine ⟨VectorField.mpullback 𝓘(ℝ, F) _ Ψ V, f ∘ Ψ, h.pullbackIsometry Ψ,
    ⟨Φ x, Φ y, ?_⟩, fun p ↦ hvals (Ψ p)⟩
  simpa only [Ψ, Function.comp_apply, Φ.symm_apply_apply] using hxy

/-- When `Module.finrank ℝ F = 1`, `hyperboloid F` admits a global anti-torqued vector field whose
conformal scalar is proper, non-constant, and avoids `-1`, `0`, and `1`. -/
theorem exists_isAntiTorqued_isProperMap_hyperboloid_dim_one (hdim : Module.finrank ℝ F = 1) :
    ∃ (V : Π p : hyperboloid F, TangentSpace 𝓘(ℝ, F) p) (f : hyperboloid F → ℝ),
      IsAntiTorqued V f ∧ IsProperMap f ∧ (∃ p q, f p ≠ f q) ∧
        ∀ p, f p ≠ -1 ∧ f p ≠ 0 ∧ f p ≠ 1 := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_unit_vector (V := F)
  have : Subsingleton ↥(ℝ ∙ e)ᗮ := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    have hpos_orth : 0 < Module.finrank ℝ ↥(ℝ ∙ e)ᗮ := Module.finrank_pos
    have horth := finrank_orth_span_unit he
    omega
  obtain ⟨V, f, h, hprop, ⟨x, y, hxy⟩, hvals⟩ :=
    exists_isAntiTorqued_isProperMap_upperHalfSpace_oneDim (E := ↥(ℝ ∙ e)ᗮ)
  let Φ := horosphericalIsometry e he
  let Ψ := Φ.symm
  refine ⟨VectorField.mpullback 𝓘(ℝ, F) _ Ψ V, f ∘ Ψ, h.pullbackIsometry Ψ,
    (isProperMap_comp_riemannianIsometry_iff Ψ).mpr hprop,
    ⟨Φ x, Φ y, ?_⟩, fun p ↦ hvals (Ψ p)⟩
  simpa only [Ψ, Function.comp_apply, Φ.symm_apply_apply] using hxy

end HyperboloidResults

/-- Concrete parameter-free counterexample on `hyperboloid (EuclideanSpace ℝ (Fin 2))` (`ℍ²`): a
global proper torqued vector field exists on the hyperboloid model of the hyperbolic plane. -/
theorem exists_isProperTorqued_hyperboloid_fin2 :
    ∃ (V : Π p : hyperboloid (EuclideanSpace ℝ (Fin 2)),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p)
      (f : hyperboloid (EuclideanSpace ℝ (Fin 2)) → ℝ)
      (ω : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (hyperboloid (EuclideanSpace ℝ (Fin 2))) ℝ 1),
      IsProperTorqued V f ω :=
  exists_isProperTorqued_hyperboloid (by simp [finrank_euclideanSpace])

/-- Concrete parameter-free counterexample on `hyperboloid (EuclideanSpace ℝ (Fin 2))` (`ℍ²`): a
global anti-torqued vector field with non-constant conformal scalar avoiding `-1`, `0`, and `1`
exists on the hyperboloid model of `ℍ²`. -/
theorem exists_isAntiTorqued_nonconst_hyperboloid_fin2 :
    ∃ (V : Π p : hyperboloid (EuclideanSpace ℝ (Fin 2)),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p)
      (f : hyperboloid (EuclideanSpace ℝ (Fin 2)) → ℝ),
      IsAntiTorqued V f ∧ (∃ p q, f p ≠ f q) ∧ ∀ p, f p ≠ -1 ∧ f p ≠ 0 ∧ f p ≠ 1 :=
  exists_isAntiTorqued_nonconst_hyperboloid (by simp [finrank_euclideanSpace])

/-- Concrete parameter-free counterexample on `hyperboloid ℝ` (`ℍ¹`): a global anti-torqued vector
field with proper, non-constant conformal scalar avoiding `-1`, `0`, and `1` exists on the
one-dimensional hyperboloid model. -/
theorem exists_isAntiTorqued_isProperMap_hyperboloid_real :
    ∃ (V : Π p : hyperboloid ℝ, TangentSpace 𝓘(ℝ, ℝ) p) (f : hyperboloid ℝ → ℝ),
      IsAntiTorqued V f ∧ IsProperMap f ∧ (∃ p q, f p ≠ f q) ∧
        ∀ p, f p ≠ -1 ∧ f p ≠ 0 ∧ f p ≠ 1 :=
  exists_isAntiTorqued_isProperMap_hyperboloid_dim_one (Module.finrank_self ℝ)

end HorosphericalIsometry

end Papers.arxiv_2504_13514

end
