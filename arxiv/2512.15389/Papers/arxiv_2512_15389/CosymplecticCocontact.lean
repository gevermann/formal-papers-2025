module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fraser Aidan Kelvin Sanders, "Contact
   geometry in infinite dimensions", arXiv:2512.15389, https://arxiv.org/abs/2512.15389.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2512_15389.ContactManifolds
public import Papers.arxiv_2512_15389.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Cosymplectic and Cocontact Structures in Infinite Dimensions (Section 6)

This module formalizes the general theory of Section 6 of Fraser A.K. Sanders, *Contact geometry
in infinite dimensions* (`arXiv:2512.15389`), under standard Lean axioms (the Sobolev wave
equation examples are formalized separately):

- Section 6.1 (Theorem 6.1, Definitions 6.2–6.4, Section 6.1.2): Almost contact structures
  (`almostContact_tfae`, `isAlmostContact_iff_weaklyNondegenerateOn`,
  `isAlmostContact_iff_almostContactFlat_injective`, global `C^∞(M)`-module flat maps
  `almostContactFlatₗ` and `almostContactFlatSectionₗ`, specialization to contact forms
  `isAlmostContact_mextDeriv_iff_isWeaklyContactForm`), existence and uniqueness of the Reeb
  vector field (`IsAlmostContactReeb`, `almostContactReeb`,
  `IsAlmostContact.existsUnique_almostContactReeb`,
  `IsAlmostContact.almostContactFlat_almostContactReeb`), evolution vector fields
  (`IsEvolutionVectorField`, `IsEvolutionVectorField.unique`,
  `IsCosymplectic.isEvolutionVectorField_iff`), Lie derivative invariance along the Reeb field
  (`IsCosymplectic.mlieDerivForm_omega_eq_zero`, `IsCosymplectic.mlieDerivForm_theta_eq_zero`),
  and rank-one vertical distribution (`IsAlmostContact.finrank_almostContactVertical_eq_one`).
- Section 6.2 (Theorem 6.6, Definition 6.7, Remark 6.8, Reeb and Hamiltonian fields):
  - Finite-dimensional counterexample on `ℝ⁴` (`cocontact_literal_theorem_counterexample`)
    refuting both the literal implication `(3) ⇒ (1)` of Theorem 6.6 under mere degeneracy of
    `dη|_{ℋ_t}` and `dη|_{ℋ_z}` and the finite-dimensionality claim in Remark 6.8.
  - Sharp repair (`cocontact_tfae`, `isCocontact_iff_weaklyNondegenerateOn`,
    `isCocontact_iff_cocontactFlat_injective`, global `cocontactFlatₗ`) under pointwise
    nontriviality of `𝒱_t` and `𝒱_z`, valid in arbitrary dimension.
  - Existence, uniqueness, and component characterizations of the `t`-Reeb and `z`-Reeb vector
    fields (`IsCocontactReebT`, `IsCocontactReebZ`, `IsCocontact.existsUnique_cocontactReebT`,
    `IsCocontact.existsUnique_cocontactReebZ`) and of the cocontact Hamiltonian vector field
    (`IsCocontactHamiltonianVF`, `IsCocontactHamiltonianVF.unique`,
    `IsCocontact.isCocontactHamiltonianVF_iff`).
-/

public section

noncomputable section

open Module Submodule TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2512_15389

/-! ### Section 6.1: Almost Contact and Cosymplectic Structures -/

section AlmostContact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Helper: `almostContactHorizontal θ x` coincides with `horizontalDist θ x`. -/
private theorem almostContactHorizontal_eq_horizontalDist
    (θ : SmoothForm I M ℝ 1) (x : M) :
    almostContactHorizontal θ x = horizontalDist θ x := by
  rw [almostContactHorizontal_def, horizontalDist_def]

/-- Helper: `almostContactVertical (mextDerivₗ I 1 η) x` coincides with `verticalDist η x`. -/
private theorem almostContactVertical_mextDeriv_eq_verticalDist
    (η : SmoothForm I M ℝ 1) (x : M) :
    almostContactVertical (mextDerivₗ I 1 η) x = verticalDist η x := by
  rw [almostContactVertical_def, verticalDist_def]

/-- Helper: antisymmetry of a smooth 2-form evaluated on two tangent vectors. -/
private theorem eval₂_swap (σ : SmoothTwoForm I M) (x : M) (v w : TangentSpace I x) :
    σ.eval₂ x v w = -σ.eval₂ x w v := by
  have h := SmoothForm.isAlt_bilinFormAt σ x (v + w)
  have h1 := SmoothForm.isAlt_bilinFormAt σ x v
  have h2 := SmoothForm.isAlt_bilinFormAt σ x w
  simp only [map_add, LinearMap.add_apply, h1, h2, zero_add, add_zero,
    SmoothForm.bilinFormAt_apply] at h
  linarith

/-- Helper: if `θ_x ≠ 0`, then `TangentSpace I x ⧸ almostContactHorizontal θ x` is
finite-dimensional of dimension `1`. -/
private theorem finiteDimensional_quot_almostContactHorizontal
    {θ : SmoothForm I M ℝ 1} {x : M} (hθx : θ.1 x ≠ 0) :
    FiniteDimensional ℝ (TangentSpace I x ⧸ almostContactHorizontal θ x) ∧
      fincodim (almostContactHorizontal θ x) = 1 := by
  have hsurj :
      Function.Surjective (SmoothForm.degreeOneEquiv θ x : TangentSpace I x →ₗ[ℝ] ℝ) := by
    have hex : ∃ v : TangentSpace I x, θ.1 x ![v] ≠ 0 := by
      by_contra h
      push Not at h
      apply hθx
      ext w
      have hw : w = ![w 0] := by ext i; fin_cases i; rfl
      rw [hw]
      exact h (w 0)
    obtain ⟨v, hv⟩ := hex
    intro r
    refine ⟨(r * (θ.1 x ![v])⁻¹) • v, ?_⟩
    simp only [SmoothForm.degreeOneEquiv_coe_apply, map_smul, smul_eq_mul]
    field_simp [hv]
  have hker : almostContactHorizontal θ x =
      LinearMap.ker (SmoothForm.degreeOneEquiv θ x : TangentSpace I x →ₗ[ℝ] ℝ) := by
    ext v
    simp [mem_almostContactHorizontal, LinearMap.mem_ker, SmoothForm.degreeOneEquiv_coe_apply]
  let e : (TangentSpace I x ⧸ almostContactHorizontal θ x) ≃ₗ[ℝ] ℝ :=
    (Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective _ hsurj)
  exact ⟨e.symm.finiteDimensional, by rw [fincodim_def, e.finrank_eq, Module.finrank_self]⟩

/-- Helper: evaluating a smooth 1-form on a smooth vector field yields a smooth real function. -/
private def evalOneFormSmooth (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ θ.1 x ![X x], fun x ↦ by
    have h := ((SmoothForm.degreeOneEquiv θ).contMDiff x).clm_bundle_apply (X.contMDiff x)
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ SmoothForm.degreeOneEquiv θ y (X y)) x := by
      simpa only [Bundle.Trivial.eq_trivialization M ℝ,
        Bundle.Trivial.trivialization_apply] using (Bundle.contMDiffAt_totalSpace_iff.1 h).2
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    exact (SmoothForm.degreeOneEquiv_apply_apply_vec θ y (X y)).symm⟩

@[simp]
private theorem evalOneFormSmooth_apply (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M) :
    evalOneFormSmooth θ X x = θ.1 x ![X x] :=
  (rfl)

/-- For a smooth 1-form `θ` and a pointwise degenerate smooth 2-form `σ`, the following three
conditions are equivalent:
1. `T_x M = ℋ_x ⊕ 𝒱_x` at every `x ∈ M`;
2. `σ` is weakly non-degenerate on `ℋ = ker θ`;
3. the almost contact flat map `♭_{θ,σ}` is pointwise injective. -/
theorem almostContact_tfae {θ : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
    (hdeg : IsPointwiseDegenerate σ) :
    List.TFAE
      [ ∀ x : M, IsCompl (almostContactHorizontal θ x) (almostContactVertical σ x),
        WeaklyNondegenerateOn σ (almostContactHorizontal θ),
        ∀ x : M, Function.Injective (almostContactFlat θ σ x) ] := by
  tfae_have 1 → 2 := by
    intro hcompl
    rw [weaklyNondegenerateOn_iff]
    intro x v hv hvw
    have hvV : v ∈ almostContactVertical σ x := by
      rw [mem_almostContactVertical]
      intro w
      have hw : w ∈ almostContactHorizontal θ x ⊔ almostContactVertical σ x := by
        rw [(hcompl x).sup_eq_top]
        trivial
      obtain ⟨wH, hwH, wV, hwV, rfl⟩ := Submodule.mem_sup.1 hw
      have hadd : σ.eval₂ x v (wH + wV) = σ.eval₂ x v wH + σ.eval₂ x v wV := by
        rw [← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply,
          ← SmoothForm.bilinFormAt_apply]
        exact map_add (σ.bilinFormAt x v) wH wV
      rw [hadd, hvw wH hwH, zero_add, eval₂_swap, mem_almostContactVertical.1 hwV v, neg_zero]
    exact (Submodule.disjoint_def.1 (hcompl x).disjoint) v hv hvV
  tfae_have 2 → 3 := by
    intro hnd x
    rw [weaklyNondegenerateOn_iff] at hnd
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_self : almostContactFlat θ σ x v v = 0 := by rw [hv]; rfl
    rw [almostContactFlat_apply] at hv_self
    have hdiag : σ.eval₂ x v v = 0 := by
      rw [← SmoothForm.bilinFormAt_apply]
      exact SmoothForm.isAlt_bilinFormAt σ x v
    rw [hdiag, zero_add, mul_self_eq_zero] at hv_self
    have hvH : v ∈ almostContactHorizontal θ x := mem_almostContactHorizontal.2 hv_self
    refine hnd x v hvH fun w _ ↦ ?_
    have hvw : almostContactFlat θ σ x v w = 0 := by rw [hv]; rfl
    rw [almostContactFlat_apply, hv_self, zero_mul, add_zero] at hvw
    exact hvw
  tfae_have 3 → 1 := by
    intro hinj x
    have hinf : almostContactVertical σ x ⊓ almostContactHorizontal θ x = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvV, hvH⟩
      apply hinj x
      rw [map_zero]
      ext w
      rw [almostContactFlat_apply, mem_almostContactVertical.1 hvV w,
        mem_almostContactHorizontal.1 hvH, zero_mul, add_zero]
      rfl
    obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := (isPointwiseDegenerate_iff σ).1 hdeg x
    have hv₀V : v₀ ∈ almostContactVertical σ x := mem_almostContactVertical.2 hv₀_ker
    have hv₀_notH : v₀ ∉ almostContactHorizontal θ x := fun hv₀H ↦
      hv₀_ne ((Submodule.mem_bot ℝ).1 (hinf ▸ ⟨hv₀V, hv₀H⟩))
    have hθx : θ.1 x ≠ 0 := by
      intro h0
      apply hv₀_notH
      rw [mem_almostContactHorizontal, h0]
      rfl
    obtain ⟨hfinQ, hcodim⟩ := finiteDimensional_quot_almostContactHorizontal hθx
    have hle : Module.finrank ℝ (almostContactVertical σ x) ≤ 1 := by
      rw [← hcodim]
      exact codimension_lemma_finrank_le hinf
    have hfinV : FiniteDimensional ℝ (almostContactVertical σ x) :=
      Module.Finite.of_injective _ (mkQ_restrict_injective hinf)
    have hpos : 0 < Module.finrank ℝ (almostContactVertical σ x) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v₀, hv₀V⟩, Subtype.coe_ne_coe.1 hv₀_ne⟩
    have hdim : Module.finrank ℝ (almostContactVertical σ x) =
        fincodim (almostContactHorizontal θ x) := by
      omega
    exact (codimension_lemma_isCompl hinf hdim).symm
  tfae_finish

/-- Characterization of an almost contact structure via the splitting `TM = ℋ ⊕ 𝒱`. -/
theorem isAlmostContact_iff_isCompl {θ : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M} :
    IsAlmostContact θ σ ↔
      IsPointwiseDegenerate σ ∧
        ∀ x : M, IsCompl (almostContactHorizontal θ x) (almostContactVertical σ x) :=
  ⟨fun h ↦ ⟨h.degenerate, h.isCompl⟩, fun ⟨hdeg, hcompl⟩ ↦ ⟨hdeg, hcompl⟩⟩

/-- Characterization of an almost contact structure via weak non-degeneracy of `σ` on `ℋ`. -/
theorem isAlmostContact_iff_weaklyNondegenerateOn {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} :
    IsAlmostContact θ σ ↔
      IsPointwiseDegenerate σ ∧ WeaklyNondegenerateOn σ (almostContactHorizontal θ) := by
  rw [isAlmostContact_iff_isCompl]
  exact and_congr_right fun hdeg ↦ (almostContact_tfae hdeg).out 1 2

/-- Characterization of an almost contact structure via pointwise injectivity of `♭_{θ,σ}`. -/
theorem isAlmostContact_iff_almostContactFlat_injective {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} :
    IsAlmostContact θ σ ↔
      IsPointwiseDegenerate σ ∧ ∀ x : M, Function.Injective (almostContactFlat θ σ x) := by
  rw [isAlmostContact_iff_isCompl]
  exact and_congr_right fun hdeg ↦ (almostContact_tfae hdeg).out 1 3

private def almostContactFlatForm (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) : SmoothForm I M ℝ 1 :=
  σ.interiorₗ X + SmoothForm.funSMulₗ (evalOneFormSmooth θ X) θ

private theorem almostContactFlatForm_apply (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M) (v : Fin 1 → TangentSpace I x) :
    (almostContactFlatForm θ σ X).1 x v = almostContactFlat θ σ x (X x) (v 0) := by
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv]
  change (σ.interiorₗ X).1 x ![v 0] + (SmoothForm.funSMulₗ (evalOneFormSmooth θ X) θ).1 x ![v 0] =
    almostContactFlat θ σ x (X x) (v 0)
  rw [SmoothTwoForm.coe_interiorₗ, SmoothTwoForm.interior_apply_eq_ofSubsingleton_flat,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, SmoothTwoForm.flat_apply,
    SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, evalOneFormSmooth_apply,
    smul_eq_mul, almostContactFlat_apply]
  rfl

/-- The global almost contact flat map `♭_{θ,σ} : 𝔛(M) → Ω¹(M)` on smooth vector fields. -/
def almostContactFlatₗ (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ →ₗ[ℝ] SmoothForm I M ℝ 1 where
  toFun := almostContactFlatForm θ σ
  map_add' X Y := by
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      almostContactFlatForm_apply, almostContactFlatForm_apply, almostContactFlatForm_apply]
    simp [map_add]
  map_smul' c X := by
    apply Subtype.ext; funext x; ext v
    rw [RingHom.id_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, almostContactFlatForm_apply,
      almostContactFlatForm_apply]
    simp [map_smul]

@[simp]
theorem almostContactFlatₗ_apply (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M) (v : Fin 1 → TangentSpace I x) :
    (almostContactFlatₗ θ σ X).1 x v = almostContactFlat θ σ x (X x) (v 0) :=
  almostContactFlatForm_apply θ σ X x v

@[simp]
theorem degreeOneEquiv_almostContactFlatₗ (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M) :
    SmoothForm.degreeOneEquiv (almostContactFlatₗ θ σ X) x = almostContactFlat θ σ x (X x) := by
  ext v
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, almostContactFlatₗ_apply]
  rfl

/-- The global almost contact flat map is `C^∞(M)`-linear. -/
theorem almostContactFlatₗ_funSMul (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (f : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    almostContactFlatₗ θ σ (f • X) = SmoothForm.funSMulₗ f (almostContactFlatₗ θ σ X) := by
  apply Subtype.ext; funext x; ext v
  simp [almostContactFlatₗ_apply]

/-- The global almost contact flat map as a `C^∞(M)`-module homomorphism from smooth vector
fields to smooth sections of the cotangent bundle. -/
def almostContactFlatSectionₗ (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ where
  toFun X := SmoothForm.degreeOneEquiv (almostContactFlatₗ θ σ X)
  map_add' X Y := by
    ext x v
    simp [degreeOneEquiv_almostContactFlatₗ]
  map_smul' f X := by
    ext x v
    simp [degreeOneEquiv_almostContactFlatₗ]

@[simp]
theorem almostContactFlatSectionₗ_apply (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M) :
    almostContactFlatSectionₗ θ σ X x = almostContactFlat θ σ x (X x) :=
  degreeOneEquiv_almostContactFlatₗ θ σ X x

/-- Pointwise injectivity of `♭_{θ,σ}` implies injectivity of the global map
`almostContactFlatₗ θ σ : 𝔛(M) → Ω¹(M)`. -/
theorem almostContactFlatₗ_injective_of_pointwise {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (hinj : ∀ x : M, Function.Injective (almostContactFlat θ σ x)) :
    Function.Injective (almostContactFlatₗ θ σ) := by
  intro X Y hXY
  ext x
  apply hinj x
  have hx := congrArg (fun (α : SmoothForm I M ℝ 1) ↦ SmoothForm.degreeOneEquiv α x) hXY
  simpa only [degreeOneEquiv_almostContactFlatₗ] using hx

/-- Pointwise injectivity of `♭_{θ,σ}` implies injectivity of the `C^∞(M)`-module homomorphism
`almostContactFlatSectionₗ θ σ`. -/
theorem almostContactFlatSectionₗ_injective_of_pointwise {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (hinj : ∀ x : M, Function.Injective (almostContactFlat θ σ x)) :
    Function.Injective (almostContactFlatSectionₗ θ σ) := by
  intro X Y hXY
  ext x
  apply hinj x
  have hx := congrArg (fun s ↦ s x) hXY
  simpa only [almostContactFlatSectionₗ_apply] using hx

/-- The global flat map of an almost contact structure is injective on smooth vector fields. -/
theorem IsAlmostContact.almostContactFlatₗ_injective {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) :
    Function.Injective (almostContactFlatₗ θ σ) :=
  almostContactFlatₗ_injective_of_pointwise
    (isAlmostContact_iff_almostContactFlat_injective.1 h).2

/-- The global `C^∞(M)`-module flat map of an almost contact structure is injective. -/
theorem IsAlmostContact.almostContactFlatSectionₗ_injective {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) :
    Function.Injective (almostContactFlatSectionₗ θ σ) :=
  almostContactFlatSectionₗ_injective_of_pointwise
    (isAlmostContact_iff_almostContactFlat_injective.1 h).2

/-- Specialization to exact 2-forms: `(η, dη)` is an almost contact structure if and only if
`η` is a weakly contact form. -/
theorem isAlmostContact_mextDeriv_iff_isWeaklyContactForm {η : SmoothForm I M ℝ 1} :
    IsAlmostContact η (mextDerivₗ I 1 η) ↔ IsWeaklyContactForm η := by
  rw [isAlmostContact_iff_isCompl, isWeaklyContactForm_iff_isCompl]
  simp only [almostContactHorizontal_eq_horizontalDist,
    almostContactVertical_mextDeriv_eq_verticalDist]

/-! #### Reeb Vector Field of an Almost Contact / Cosymplectic Structure -/

/-- A vector field `R` is a **Reeb vector field** of `(θ, σ)` when `θ(R) = 1` and `ι_R σ = 0`
at every point `x ∈ M`. -/
def IsAlmostContactReeb (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (R : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M, θ.1 x ![R x] = 1 ∧ ∀ w : TangentSpace I x, σ.eval₂ x (R x) w = 0

theorem isAlmostContactReeb_iff (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (R : (x : M) → TangentSpace I x) :
    IsAlmostContactReeb θ σ R ↔
      ∀ x : M, θ.1 x ![R x] = 1 ∧ ∀ w : TangentSpace I x, σ.eval₂ x (R x) w = 0 :=
  (Iff.rfl)

/-- On an almost contact manifold, at every point `x ∈ M` there exists a unique tangent vector
`R ∈ T_x M` with `θ_x(R) = 1` and `ι_R σ_x = 0`. -/
theorem IsAlmostContact.existsUnique_reebVector {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) (x : M) :
    ∃! R : TangentSpace I x,
      θ.1 x ![R] = 1 ∧ ∀ w : TangentSpace I x, σ.eval₂ x R w = 0 := by
  have hcompl := h.isCompl x
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := (isPointwiseDegenerate_iff σ).1 h.degenerate x
  have hv₀V : v₀ ∈ almostContactVertical σ x := mem_almostContactVertical.2 hv₀_ker
  have hv₀_theta : θ.1 x ![v₀] ≠ 0 := fun h0 ↦
    hv₀_ne (Submodule.disjoint_def.1 hcompl.disjoint v₀
      (mem_almostContactHorizontal.2 h0) hv₀V)
  let R : TangentSpace I x := (θ.1 x ![v₀])⁻¹ • v₀
  have hR_theta : θ.1 x ![R] = 1 := by
    have hsmul := map_smul (SmoothForm.degreeOneEquiv θ x) (θ.1 x ![v₀])⁻¹ v₀
    simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul] at hsmul
    rw [show R = (θ.1 x ![v₀])⁻¹ • v₀ from rfl, hsmul, inv_mul_cancel₀ hv₀_theta]
  have hR_sigma : ∀ w : TangentSpace I x, σ.eval₂ x R w = 0 := fun w ↦ by
    rw [← SmoothForm.bilinFormAt_apply, show R = (θ.1 x ![v₀])⁻¹ • v₀ from rfl,
      map_smul, LinearMap.smul_apply, SmoothForm.bilinFormAt_apply, hv₀_ker w, smul_zero]
  refine ⟨R, ⟨hR_theta, hR_sigma⟩, ?_⟩
  rintro R' ⟨hR'_theta, hR'_sigma⟩
  have hsubH : R' - R ∈ almostContactHorizontal θ x := by
    rw [mem_almostContactHorizontal]
    have hsub := map_sub (SmoothForm.degreeOneEquiv θ x) R' R
    simp only [SmoothForm.degreeOneEquiv_apply_apply_vec] at hsub
    rw [hsub, hR'_theta, hR_theta, sub_self]
  have hsubV : R' - R ∈ almostContactVertical σ x := by
    rw [mem_almostContactVertical]
    intro w
    have hsub : σ.eval₂ x (R' - R) w = σ.eval₂ x R' w - σ.eval₂ x R w := by
      rw [← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply,
        ← SmoothForm.bilinFormAt_apply]
      exact map_sub ((σ.bilinFormAt x).flip w) R' R
    rw [hsub, hR'_sigma w, hR_sigma w, sub_self]
  exact sub_eq_zero.1 (Submodule.disjoint_def.1 hcompl.disjoint (R' - R) hsubH hsubV)

/-- The canonical Reeb vector field of an almost contact (or cosymplectic) pair `(θ, σ)`. -/
def almostContactReeb (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M) (x : M) :
    TangentSpace I x :=
  Module.Dual.reebVector (SmoothForm.degreeOneEquiv θ x : TangentSpace I x →ₗ[ℝ] ℝ)
    (σ.bilinFormAt x)

theorem almostContactReeb_def (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M) (x : M) :
    almostContactReeb θ σ x =
      Module.Dual.reebVector (SmoothForm.degreeOneEquiv θ x : TangentSpace I x →ₗ[ℝ] ℝ)
        (σ.bilinFormAt x) :=
  (rfl)

/-- For an almost contact structure `(θ, σ)`, `almostContactReeb θ σ` satisfies the Reeb
equations at every point. -/
theorem IsAlmostContact.isAlmostContactReeb {θ : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
    (h : IsAlmostContact θ σ) :
    IsAlmostContactReeb θ σ (almostContactReeb θ σ) := by
  intro x
  obtain ⟨R, ⟨hR_theta, hR_sigma⟩, _⟩ := h.existsUnique_reebVector x
  have hex : ∃ r : TangentSpace I x,
      (SmoothForm.degreeOneEquiv θ x : TangentSpace I x →ₗ[ℝ] ℝ) r = 1 ∧
        ∀ w : TangentSpace I x,
          (SmoothForm.degreeOneEquiv θ x : TangentSpace I x →ₗ[ℝ] ℝ) w = 0 →
            σ.bilinFormAt x r w = 0 :=
    ⟨R, by simpa [SmoothForm.degreeOneEquiv_coe_apply] using hR_theta,
      fun w _ ↦ by rw [SmoothForm.bilinFormAt_apply]; exact hR_sigma w⟩
  have hspec := Module.Dual.reebVector_spec_of_exists hex
  have hR_eq : almostContactReeb θ σ x = R := by
    have hnd := (weaklyNondegenerateOn_iff σ _).1
      (isAlmostContact_iff_weaklyNondegenerateOn.1 h).2 x
    have hsubH : almostContactReeb θ σ x - R ∈ almostContactHorizontal θ x := by
      rw [mem_almostContactHorizontal]
      have h1 : θ.1 x ![almostContactReeb θ σ x] = 1 := by
        simpa [almostContactReeb_def, SmoothForm.degreeOneEquiv_coe_apply] using hspec.1
      have hsub := map_sub (SmoothForm.degreeOneEquiv θ x) (almostContactReeb θ σ x) R
      simp only [SmoothForm.degreeOneEquiv_apply_apply_vec] at hsub
      rw [hsub, h1, hR_theta, sub_self]
    refine sub_eq_zero.1 (hnd (almostContactReeb θ σ x - R) hsubH fun w hw ↦ ?_)
    have hsub : σ.eval₂ x (almostContactReeb θ σ x - R) w =
        σ.eval₂ x (almostContactReeb θ σ x) w - σ.eval₂ x R w := by
      rw [← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply,
        ← SmoothForm.bilinFormAt_apply]
      exact map_sub ((σ.bilinFormAt x).flip w) (almostContactReeb θ σ x) R
    have h1 : σ.eval₂ x (almostContactReeb θ σ x) w = 0 := by
      have hw' : (SmoothForm.degreeOneEquiv θ x : TangentSpace I x →ₗ[ℝ] ℝ) w = 0 := by
        simpa [SmoothForm.degreeOneEquiv_coe_apply] using mem_almostContactHorizontal.1 hw
      rw [← SmoothForm.bilinFormAt_apply, almostContactReeb_def]
      exact hspec.2 w hw'
    rw [hsub, h1, hR_sigma w, sub_self]
  rw [hR_eq]
  exact ⟨hR_theta, hR_sigma⟩

@[simp]
theorem IsAlmostContact.apply_almostContactReeb {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) (x : M) :
    θ.1 x ![almostContactReeb θ σ x] = 1 :=
  (h.isAlmostContactReeb x).1

theorem IsAlmostContact.eval₂_almostContactReeb_left {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) (x : M) (w : TangentSpace I x) :
    σ.eval₂ x (almostContactReeb θ σ x) w = 0 :=
  (h.isAlmostContactReeb x).2 w

theorem IsAlmostContact.eval₂_almostContactReeb_right {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) (x : M) (w : TangentSpace I x) :
    σ.eval₂ x w (almostContactReeb θ σ x) = 0 := by
  rw [eval₂_swap, h.eval₂_almostContactReeb_left, neg_zero]

/-- Global existence and uniqueness of the Reeb vector field of an almost contact structure. -/
theorem IsAlmostContact.existsUnique_almostContactReeb {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) :
    ∃! R : (x : M) → TangentSpace I x, IsAlmostContactReeb θ σ R := by
  refine ⟨almostContactReeb θ σ, h.isAlmostContactReeb, fun R hR ↦ ?_⟩
  funext x
  obtain ⟨_, _, huniq⟩ := h.existsUnique_reebVector x
  exact (huniq (R x) (hR x)).trans
    (huniq (almostContactReeb θ σ x) (h.isAlmostContactReeb x)).symm

/-- Global existence and uniqueness of the Reeb vector field of a cosymplectic manifold. -/
theorem IsCosymplectic.existsUnique_almostContactReeb {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsCosymplectic θ σ) :
    ∃! R : (x : M) → TangentSpace I x, IsAlmostContactReeb θ σ R :=
  h.toIsAlmostContact.existsUnique_almostContactReeb

/-- Any Reeb vector field of an almost contact structure agrees with `almostContactReeb θ σ`. -/
theorem IsAlmostContact.eq_almostContactReeb {θ : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
    (h : IsAlmostContact θ σ) {R : (x : M) → TangentSpace I x}
    (hR : IsAlmostContactReeb θ σ R) :
    R = almostContactReeb θ σ := by
  obtain ⟨_, _, huniq⟩ := h.existsUnique_almostContactReeb
  exact (huniq R hR).trans (huniq (almostContactReeb θ σ) h.isAlmostContactReeb).symm

/-- The almost contact flat map sends the Reeb vector field to `θ`. -/
theorem IsAlmostContact.almostContactFlat_almostContactReeb {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) (x : M) :
    almostContactFlat θ σ x (almostContactReeb θ σ x) = SmoothForm.degreeOneEquiv θ x := by
  ext w
  rw [almostContactFlat_apply, h.eval₂_almostContactReeb_left, h.apply_almostContactReeb,
    zero_add, one_mul, SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- On an almost contact manifold, `♭_{θ,σ}(v) = θ_x` if and only if `v` satisfies the Reeb
equations at `x`. -/
theorem IsAlmostContact.almostContactFlat_eq_theta_iff {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) {x : M} {v : TangentSpace I x} :
    almostContactFlat θ σ x v = SmoothForm.degreeOneEquiv θ x ↔
      θ.1 x ![v] = 1 ∧ ∀ w : TangentSpace I x, σ.eval₂ x v w = 0 := by
  constructor
  · intro hv
    have hinj := (isAlmostContact_iff_almostContactFlat_injective.1 h).2 x
    rw [hinj (hv.trans (h.almostContactFlat_almostContactReeb x).symm)]
    exact h.isAlmostContactReeb x
  · rintro ⟨hv1, hv2⟩
    ext w
    rw [almostContactFlat_apply, hv2 w, hv1, zero_add, one_mul,
      SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- For an almost contact structure `(θ, σ)`, the vertical distribution at `x` is the line
spanned by `almostContactReeb θ σ x`. -/
theorem IsAlmostContact.almostContactVertical_eq_span_reeb {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) (x : M) :
    almostContactVertical σ x = ℝ ∙ almostContactReeb θ σ x := by
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_span_singleton]
    refine ⟨θ.1 x ![v], ?_⟩
    have hsubH : θ.1 x ![v] • almostContactReeb θ σ x - v ∈ almostContactHorizontal θ x := by
      rw [mem_almostContactHorizontal]
      have h1 := map_sub (SmoothForm.degreeOneEquiv θ x) (θ.1 x ![v] • almostContactReeb θ σ x) v
      simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1
      rw [h1, h.apply_almostContactReeb, mul_one, sub_self]
    have hsubV : θ.1 x ![v] • almostContactReeb θ σ x - v ∈ almostContactVertical σ x :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem_almostContactVertical.2
        (h.eval₂_almostContactReeb_left x))) hv
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 (h.isCompl x).disjoint _ hsubH hsubV)
  · rw [Submodule.span_singleton_le_iff_mem, mem_almostContactVertical]
    exact h.eval₂_almostContactReeb_left x

/-- The vertical distribution of an almost contact (hence cosymplectic) structure has rank `1`
at every point. -/
theorem IsAlmostContact.finrank_almostContactVertical_eq_one {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) (x : M) :
    Module.finrank ℝ (almostContactVertical σ x) = 1 := by
  rw [h.almostContactVertical_eq_span_reeb x]
  refine finrank_span_singleton fun h0 ↦ ?_
  have h1 := h.apply_almostContactReeb x
  rw [h0, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_zero] at h1
  exact zero_ne_one h1

/-! #### Evolution Vector Field of a Cosymplectic Hamiltonian System -/

/-- A vector field `X` is the **evolution vector field** associated to a Hamiltonian `H : M → ℝ`
on `(M, θ, σ)` when `♭_{θ,σ}(X) = dH + (1 - R(H)) θ` pointwise, where `R` is the Reeb field. -/
def IsEvolutionVectorField (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (H : M → ℝ) (X : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M,
    almostContactFlat θ σ x (X x) =
      mvfderiv I H x +
        (1 - mvfderiv I H x (almostContactReeb θ σ x)) • SmoothForm.degreeOneEquiv θ x

theorem isEvolutionVectorField_def (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (H : M → ℝ) (X : (x : M) → TangentSpace I x) :
    IsEvolutionVectorField θ σ H X ↔
      ∀ x : M,
        almostContactFlat θ σ x (X x) =
          mvfderiv I H x +
            (1 - mvfderiv I H x (almostContactReeb θ σ x)) • SmoothForm.degreeOneEquiv θ x :=
  (Iff.rfl)

/-- Uniqueness of the evolution vector field on any almost contact (or cosymplectic)
manifold. -/
theorem IsEvolutionVectorField.unique {θ : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
    (h : IsAlmostContact θ σ) {H : M → ℝ} {X₁ X₂ : (x : M) → TangentSpace I x}
    (h₁ : IsEvolutionVectorField θ σ H X₁) (h₂ : IsEvolutionVectorField θ σ H X₂) :
    X₁ = X₂ := by
  funext x
  exact (isAlmostContact_iff_almostContactFlat_injective.1 h).2 x ((h₁ x).trans (h₂ x).symm)

/-- Equivalent component characterization of the evolution vector field:
`θ(X) = 1` and `ι_X σ = dH - R(H) θ`. -/
theorem IsAlmostContact.isEvolutionVectorField_iff {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsAlmostContact θ σ) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x} :
    IsEvolutionVectorField θ σ H X ↔
      ∀ x : M,
        θ.1 x ![X x] = 1 ∧
        ∀ w : TangentSpace I x,
          σ.eval₂ x (X x) w =
            mvfderiv I H x w - mvfderiv I H x (almostContactReeb θ σ x) * θ.1 x ![w] := by
  constructor
  · intro hX x
    have hθ : θ.1 x ![X x] = 1 := by
      have hR := ContinuousLinearMap.ext_iff.1 (hX x) (almostContactReeb θ σ x)
      rw [almostContactFlat_apply, h.eval₂_almostContactReeb_right,
        h.apply_almostContactReeb] at hR
      change 0 + θ.1 x ![X x] * 1 = mvfderiv I H x (almostContactReeb θ σ x) +
        (1 - mvfderiv I H x (almostContactReeb θ σ x)) *
          SmoothForm.degreeOneEquiv θ x (almostContactReeb θ σ x) at hR
      rw [SmoothForm.degreeOneEquiv_apply_apply_vec, h.apply_almostContactReeb] at hR
      linarith
    refine ⟨hθ, fun w ↦ ?_⟩
    have hw := ContinuousLinearMap.ext_iff.1 (hX x) w
    rw [almostContactFlat_apply, hθ] at hw
    change σ.eval₂ x (X x) w + 1 * θ.1 x ![w] =
      mvfderiv I H x w +
        (1 - mvfderiv I H x (almostContactReeb θ σ x)) * SmoothForm.degreeOneEquiv θ x w at hw
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec] at hw
    linarith
  · intro hcomp x
    ext w
    obtain ⟨hθ, hσ⟩ := hcomp x
    rw [almostContactFlat_apply, hθ, hσ w]
    change mvfderiv I H x w - mvfderiv I H x (almostContactReeb θ σ x) * θ.1 x ![w] +
        1 * θ.1 x ![w] =
      mvfderiv I H x w +
        (1 - mvfderiv I H x (almostContactReeb θ σ x)) * SmoothForm.degreeOneEquiv θ x w
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec]
    ring

/-- Equivalent component characterization of the evolution vector field on a cosymplectic
manifold. -/
theorem IsCosymplectic.isEvolutionVectorField_iff {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsCosymplectic θ σ) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x} :
    IsEvolutionVectorField θ σ H X ↔
      ∀ x : M,
        θ.1 x ![X x] = 1 ∧
        ∀ w : TangentSpace I x,
          σ.eval₂ x (X x) w =
            mvfderiv I H x w - mvfderiv I H x (almostContactReeb θ σ x) * θ.1 x ![w] :=
  h.toIsAlmostContact.isEvolutionVectorField_iff

/-! #### Lie Derivative Invariance along the Cosymplectic Reeb Field -/

/-- On a cosymplectic manifold `(M, θ, σ)`, the 2-form `σ` has vanishing Lie derivative along
any differentiable Reeb vector field `R`, by Cartan's magic formula `L_R σ = ι_R dσ + d ι_R σ`. -/
theorem IsCosymplectic.mlieDerivForm_omega_eq_zero {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsCosymplectic θ σ) {R : (x : M) → TangentSpace I x}
    (hR : IsAlmostContactReeb θ σ R)
    (hR_diff : MDifferentiable I I.tangent (fun y ↦ (R y : TangentBundle I M))) :
    mlieDerivForm R σ.1 = 0 := by
  rw [SmoothForm.mlieDerivForm_eq_mextDeriv_interior hR_diff h.omega_closed]
  have hint : RoughForm.interior R σ.1 = 0 := by
    funext x; ext v
    rw [RoughForm.interior_apply]
    have hv : Matrix.vecCons (R x) v = ![R x, v 0] := by ext i; fin_cases i <;> rfl
    rw [hv]
    simpa [SmoothBundleForm.eval₂_apply] using (hR x).2 (v 0)
  rw [hint]
  exact mextDeriv_zero

/-- On a cosymplectic manifold `(M, θ, σ)`, the 1-form `θ` also has vanishing Lie derivative
along any differentiable Reeb vector field `R`, since `dθ = 0` and `ι_R θ = 1` is constant. -/
theorem IsCosymplectic.mlieDerivForm_theta_eq_zero {θ : SmoothForm I M ℝ 1}
    {σ : SmoothTwoForm I M} (h : IsCosymplectic θ σ) {R : (x : M) → TangentSpace I x}
    (hR : IsAlmostContactReeb θ σ R)
    (hR_diff : MDifferentiable I I.tangent (fun y ↦ (R y : TangentBundle I M))) :
    mlieDerivForm R θ.1 = 0 := by
  rw [SmoothForm.mlieDerivForm_eq_mextDeriv_interior hR_diff h.theta_closed]
  have hint : RoughForm.interior R θ.1 = RoughForm.ofFunction I (fun _ : M ↦ (1 : ℝ)) := by
    funext x; ext v
    rw [RoughForm.interior_apply, RoughForm.ofFunction_apply]
    have hv : Matrix.vecCons (R x) v = ![R x] := by ext i; fin_cases i; rfl
    rw [hv]
    exact (hR x).1
  rw [hint]
  funext x; ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, mextDeriv_ofFunction_apply, mfderiv_const]
  rfl

end AlmostContact

/-! ### Section 6.2: Cocontact Structures, Erratum Counterexample, and Sharp Repair -/

section CocontactCounterexample

/-- Model space `ℝ⁴` (encoded as `ℝ × ℝ × ℝ × ℝ`) for the finite-dimensional counterexample
to the literal cocontact equivalence under degeneracy of `dη|_{ℋ_t}` and `dη|_{ℋ_z}`. -/
abbrev CocontactCounterexampleSpace : Type := ℝ × ℝ × ℝ × ℝ

private def ceFst : CocontactCounterexampleSpace →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)

private def ceSnd : CocontactCounterexampleSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

private def ceThd : CocontactCounterexampleSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private def ceFth : CocontactCounterexampleSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

/-- The closed 1-form `θ = dx₁` on `ℝ⁴`. -/
def cocontactCounterexampleTheta :
    SmoothForm 𝓘(ℝ, CocontactCounterexampleSpace) CocontactCounterexampleSpace ℝ 1 :=
  SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ CocontactCounterexampleSpace ℝ 0 ceFst)

private def ceDy1 :
    SmoothForm 𝓘(ℝ, CocontactCounterexampleSpace) CocontactCounterexampleSpace ℝ 1 :=
  SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ CocontactCounterexampleSpace ℝ 0 ceSnd)

private def ceDy2 :
    SmoothForm 𝓘(ℝ, CocontactCounterexampleSpace) CocontactCounterexampleSpace ℝ 1 :=
  SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ CocontactCounterexampleSpace ℝ 0 ceFth)

private def ceExpX1 :
    C^∞⟮𝓘(ℝ, CocontactCounterexampleSpace), CocontactCounterexampleSpace; ℝ⟯ :=
  ⟨fun p ↦ Real.exp p.1, (Real.contDiff_exp.comp ceFst.contDiff).contMDiff⟩

private def ceX2 :
    C^∞⟮𝓘(ℝ, CocontactCounterexampleSpace), CocontactCounterexampleSpace; ℝ⟯ :=
  ⟨fun p ↦ p.2.2.1, ceThd.contDiff.contMDiff⟩

/-- The smooth 1-form `η = e^{x₁} dy₁ + x₂ dy₂` on `ℝ⁴`. -/
def cocontactCounterexampleEta :
    SmoothForm 𝓘(ℝ, CocontactCounterexampleSpace) CocontactCounterexampleSpace ℝ 1 :=
  SmoothForm.funSMulₗ ceExpX1 ceDy1 + SmoothForm.funSMulₗ ceX2 ceDy2

@[simp]
theorem cocontactCounterexampleTheta_apply (p : CocontactCounterexampleSpace)
    (v : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p) :
    cocontactCounterexampleTheta.1 p ![v] = v.1 := by
  rw [cocontactCounterexampleTheta, SmoothForm.const_apply]
  rfl

@[simp]
theorem cocontactCounterexampleEta_apply (p : CocontactCounterexampleSpace)
    (v : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p) :
    cocontactCounterexampleEta.1 p ![v] = Real.exp p.1 * v.2.1 + p.2.2.1 * v.2.2.2 := by
  rw [cocontactCounterexampleEta, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    ceDy1, ceDy2, SmoothForm.const_apply, SmoothForm.const_apply]
  rfl

/-- `θ = dx₁` is closed on `ℝ⁴`. -/
theorem cocontactCounterexampleTheta_isClosed : cocontactCounterexampleTheta.IsClosed :=
  SmoothForm.isClosed_const _

private theorem mvfderiv_ceExpX1 (p : CocontactCounterexampleSpace)
    (v : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p) :
    mvfderiv 𝓘(ℝ, CocontactCounterexampleSpace) ceExpX1 p v = Real.exp p.1 * v.1 := by
  have h1 : HasDerivAt Real.exp (Real.exp p.1) (ceFst p) := Real.hasDerivAt_exp p.1
  have hhas : HasFDerivAt (Real.exp ∘ ceFst) ((Real.exp p.1) • ceFst) p :=
    h1.comp_hasFDerivAt p ceFst.hasFDerivAt
  have heq : mvfderiv 𝓘(ℝ, CocontactCounterexampleSpace) ceExpX1 p = (Real.exp p.1) • ceFst :=
    hhas.hasMFDerivAt.mfderiv
  rw [heq]
  rfl

private theorem mvfderiv_ceX2 (p : CocontactCounterexampleSpace)
    (v : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p) :
    mvfderiv 𝓘(ℝ, CocontactCounterexampleSpace) ceX2 p v = v.2.2.1 := by
  have heq : mvfderiv 𝓘(ℝ, CocontactCounterexampleSpace) ceX2 p = ceThd :=
    (ceThd.hasFDerivAt (x := p)).hasMFDerivAt.mfderiv
  rw [heq]
  rfl

/-- Explicit formula for `dη` on `ℝ⁴`:
`dη_p(v, w) = e^{x₁}(v₁ w₂ - w₁ v₂) + (v₃ w₄ - w₃ v₄)`. -/
theorem cocontactCounterexampleEta_mextDeriv_apply (p : CocontactCounterexampleSpace)
    (v w : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p) :
    mextDeriv cocontactCounterexampleEta.1 p ![v, w] =
      Real.exp p.1 * (v.1 * w.2.1 - w.1 * v.2.1) +
        (v.2.2.1 * w.2.2.2 - w.2.2.1 * v.2.2.2) := by
  have hsum : mextDeriv cocontactCounterexampleEta.1 p ![v, w] =
      mextDeriv (SmoothForm.funSMulₗ ceExpX1 ceDy1).1 p ![v, w] +
        mextDeriv (SmoothForm.funSMulₗ ceX2 ceDy2).1 p ![v, w] := by
    have hadd := map_add (mextDerivₗ 𝓘(ℝ, CocontactCounterexampleSpace) 1)
      (SmoothForm.funSMulₗ ceExpX1 ceDy1) (SmoothForm.funSMulₗ ceX2 ceDy2)
    have hpt := congrArg (fun (α : SmoothTwoForm 𝓘(ℝ, CocontactCounterexampleSpace)
        CocontactCounterexampleSpace) ↦ α.1 p ![v, w]) hadd
    simpa only [cocontactCounterexampleEta, mextDerivₗ_apply, SmoothForm.add_toRoughForm,
      Pi.add_apply, ContinuousAlternatingMap.add_apply] using hpt
  rw [hsum]
  have h1 := mextDeriv_fun_smul_apply
    ((ceExpX1.contMDiff p).mdifferentiableAt (by simp)) (ceDy1.mdifferentiableAt p) v w
  have h2 := mextDeriv_fun_smul_apply
    ((ceX2.contMDiff p).mdifferentiableAt (by simp)) (ceDy2.mdifferentiableAt p) v w
  have hd1 : mextDeriv ceDy1.1 p ![v, w] = 0 := by
    rw [(SmoothForm.isClosed_def ceDy1).1 (SmoothForm.isClosed_const _)]; rfl
  have hd2 : mextDeriv ceDy2.1 p ![v, w] = 0 := by
    rw [(SmoothForm.isClosed_def ceDy2).1 (SmoothForm.isClosed_const _)]; rfl
  rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ, h1, h2, hd1, hd2,
    mvfderiv_ceExpX1, mvfderiv_ceExpX1, mvfderiv_ceX2, mvfderiv_ceX2]
  have hdy1 : ∀ u : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p,
      ceDy1.1 p ![u] = u.2.1 := fun u ↦ by rw [ceDy1, SmoothForm.const_apply]; rfl
  have hdy2 : ∀ u : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p,
      ceDy2.1 p ![u] = u.2.2.2 := fun u ↦ by rw [ceDy2, SmoothForm.const_apply]; rfl
  rw [hdy1, hdy1, hdy2, hdy2]
  ring

/-- `dη|_{ℋ_t}` is pointwise degenerate at every `p ∈ ℝ⁴` (witness `v = (0, 1, 0, 0)`). -/
theorem cocontactCounterexample_deg_horT (p : CocontactCounterexampleSpace) :
    ∃ v ∈ cocontactHorT cocontactCounterexampleTheta p, v ≠ 0 ∧
      ∀ w ∈ cocontactHorT cocontactCounterexampleTheta p,
        (mextDerivₗ 𝓘(ℝ, CocontactCounterexampleSpace) 1 cocontactCounterexampleEta).eval₂
          p v w = 0 := by
  let v₀ : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p := (0, 1, 0, 0)
  refine ⟨v₀, ?_, ?_, ?_⟩
  · rw [mem_cocontactHorT, cocontactCounterexampleTheta_apply]
  · intro h0
    have := congrArg (fun q : CocontactCounterexampleSpace ↦ q.2.1) h0
    change (1 : ℝ) = 0 at this
    exact one_ne_zero this
  · intro w hw
    have hw1 : w.1 = 0 := by
      have := mem_cocontactHorT.1 hw
      rwa [cocontactCounterexampleTheta_apply] at this
    rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
      cocontactCounterexampleEta_mextDeriv_apply]
    simp [v₀, hw1]

/-- `dη|_{ℋ_z}` is pointwise degenerate at every `p ∈ ℝ⁴` (witness `v = (1, 0, p.2.2.1, 0)`). -/
theorem cocontactCounterexample_deg_horZ (p : CocontactCounterexampleSpace) :
    ∃ v ∈ cocontactHorZ cocontactCounterexampleEta p, v ≠ 0 ∧
      ∀ w ∈ cocontactHorZ cocontactCounterexampleEta p,
        (mextDerivₗ 𝓘(ℝ, CocontactCounterexampleSpace) 1 cocontactCounterexampleEta).eval₂
          p v w = 0 := by
  let v₀ : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p := (1, 0, p.2.2.1, 0)
  refine ⟨v₀, ?_, ?_, ?_⟩
  · rw [mem_cocontactHorZ, cocontactCounterexampleEta_apply]
    simp [v₀]
  · intro h0
    have := congrArg (fun q : CocontactCounterexampleSpace ↦ q.1) h0
    change (1 : ℝ) = 0 at this
    exact one_ne_zero this
  · intro w hw
    have hwη : Real.exp p.1 * w.2.1 + p.2.2.1 * w.2.2.2 = 0 := by
      have := mem_cocontactHorZ.1 hw
      rwa [cocontactCounterexampleEta_apply] at this
    rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
      cocontactCounterexampleEta_mextDeriv_apply]
    change Real.exp p.1 * (1 * w.2.1 - w.1 * 0) + (p.2.2.1 * w.2.2.2 - w.2.2.1 * 0) = 0
    linarith

/-- Condition (2) holds on `ℝ⁴`: `dη` is weakly non-degenerate on `ℋ_{tz} = ker θ ∩ ker η`. -/
theorem cocontactCounterexample_weaklyNondegenerateOn_horTZ :
    WeaklyNondegenerateOn
      (mextDerivₗ 𝓘(ℝ, CocontactCounterexampleSpace) 1 cocontactCounterexampleEta)
      (cocontactHorTZ cocontactCounterexampleTheta cocontactCounterexampleEta) := by
  rw [weaklyNondegenerateOn_iff]
  intro p v hv hvw
  obtain ⟨hvθ, hvη⟩ := mem_cocontactHorTZ.1 hv
  rw [cocontactCounterexampleTheta_apply] at hvθ
  rw [cocontactCounterexampleEta_apply] at hvη
  let w₁ : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p := (0, 0, 1, 0)
  have h1 :
      (mextDerivₗ 𝓘(ℝ, CocontactCounterexampleSpace) 1 cocontactCounterexampleEta).eval₂
        p v w₁ = 0 := by
    refine hvw w₁ (mem_cocontactHorTZ.2 ⟨?_, ?_⟩)
    · rw [cocontactCounterexampleTheta_apply]
    · rw [cocontactCounterexampleEta_apply]; simp [w₁]
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
    cocontactCounterexampleEta_mextDeriv_apply] at h1
  have hv4 : v.2.2.2 = 0 := by
    change Real.exp p.1 * (v.1 * 0 - 0 * v.2.1) + (v.2.2.1 * 0 - 1 * v.2.2.2) = 0 at h1
    linarith
  have hv2 : v.2.1 = 0 := by
    rw [hv4, mul_zero, add_zero] at hvη
    exact (mul_eq_zero.1 hvη).resolve_left (Real.exp_pos p.1).ne'
  let w₂ : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p :=
    (0, -p.2.2.1 * Real.exp (-p.1), 0, 1)
  have h2 :
      (mextDerivₗ 𝓘(ℝ, CocontactCounterexampleSpace) 1 cocontactCounterexampleEta).eval₂
        p v w₂ = 0 := by
    refine hvw w₂ (mem_cocontactHorTZ.2 ⟨?_, ?_⟩)
    · rw [cocontactCounterexampleTheta_apply]
    · rw [cocontactCounterexampleEta_apply]
      have hexp : Real.exp p.1 * Real.exp (-p.1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      change Real.exp p.1 * (-p.2.2.1 * Real.exp (-p.1)) + p.2.2.1 * 1 = 0
      linear_combination -p.2.2.1 * hexp
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
    cocontactCounterexampleEta_mextDeriv_apply] at h2
  have hv3 : v.2.2.1 = 0 := by
    change Real.exp p.1 * (v.1 * (-p.2.2.1 * Real.exp (-p.1)) - 0 * v.2.1) +
      (v.2.2.1 * 1 - 0 * v.2.2.2) = 0 at h2
    rw [hvθ] at h2
    linarith
  rcases v with ⟨v1, v2, v3, v4⟩
  simp only at hvθ hv2 hv3 hv4
  subst hvθ; subst hv2; subst hv3; subst hv4
  rfl

/-- `dη` is globally symplectic (non-degenerate) on `ℝ⁴`, so `𝒱 = ker dη = ⊥` everywhere. -/
theorem cocontactCounterexample_verticalDist_eq_bot (p : CocontactCounterexampleSpace) :
    verticalDist cocontactCounterexampleEta p = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have h := mem_verticalDist.1 hv
  let e1 : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p := (0, 1, 0, 0)
  let e2 : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p := (1, 0, 0, 0)
  let e3 : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p := (0, 0, 0, 1)
  let e4 : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p := (0, 0, 1, 0)
  have h1 := h e1
  have h2 := h e2
  have h3 := h e3
  have h4 := h e4
  rw [cocontactCounterexampleEta_mextDeriv_apply] at h1 h2 h3 h4
  have hv1 : v.1 = 0 := by
    have : Real.exp p.1 * v.1 = 0 := by
      change Real.exp p.1 * (v.1 * 1 - 0 * v.2.1) + (v.2.2.1 * 0 - 0 * v.2.2.2) = 0 at h1
      linarith
    exact (mul_eq_zero.1 this).resolve_left (Real.exp_pos p.1).ne'
  have hv2 : v.2.1 = 0 := by
    have : Real.exp p.1 * v.2.1 = 0 := by
      change Real.exp p.1 * (v.1 * 0 - 1 * v.2.1) + (v.2.2.1 * 0 - 0 * v.2.2.2) = 0 at h2
      linarith
    exact (mul_eq_zero.1 this).resolve_left (Real.exp_pos p.1).ne'
  have hv3 : v.2.2.1 = 0 := by
    change Real.exp p.1 * (v.1 * 0 - 0 * v.2.1) + (v.2.2.1 * 1 - 0 * v.2.2.2) = 0 at h3
    linarith
  have hv4 : v.2.2.2 = 0 := by
    change Real.exp p.1 * (v.1 * 0 - 0 * v.2.1) + (v.2.2.1 * 0 - 1 * v.2.2.2) = 0 at h4
    linarith
  rcases v with ⟨v1, v2, v3, v4⟩
  simp only at hv1 hv2 hv3 hv4
  subst hv1; subst hv2; subst hv3; subst hv4
  rfl

/-- Both vertical distributions `𝒱_t` and `𝒱_z` vanish identically on `ℝ⁴`. -/
theorem cocontactCounterexample_verT_eq_bot (p : CocontactCounterexampleSpace) :
    cocontactVerT cocontactCounterexampleEta p = ⊥ := by
  rw [cocontactVerT_def, cocontactCounterexample_verticalDist_eq_bot, bot_inf_eq]

theorem cocontactCounterexample_verZ_eq_bot (p : CocontactCounterexampleSpace) :
    cocontactVerZ cocontactCounterexampleTheta cocontactCounterexampleEta p = ⊥ := by
  rw [cocontactVerZ_def, cocontactCounterexample_verticalDist_eq_bot, bot_inf_eq]

/-- Condition (1) fails at every point `p ∈ ℝ⁴`. -/
theorem cocontactCounterexample_not_splitting (p : CocontactCounterexampleSpace) :
    ¬ IsCocontactSplitting cocontactCounterexampleTheta cocontactCounterexampleEta p := by
  intro hsplit
  have htop : cocontactHorTZ cocontactCounterexampleTheta cocontactCounterexampleEta p = ⊤ := by
    have h := ((isCocontactSplitting_iff _ _ _).1 hsplit).1.sup_eq_top
    rw [cocontactCounterexample_verT_eq_bot, cocontactCounterexample_verZ_eq_bot,
      sup_bot_eq, sup_bot_eq] at h
    exact h
  let w : TangentSpace 𝓘(ℝ, CocontactCounterexampleSpace) p := (1, 0, 0, 0)
  have hmem : w ∈ cocontactHorTZ cocontactCounterexampleTheta cocontactCounterexampleEta p := by
    rw [htop]
    trivial
  have h0 := (mem_cocontactHorTZ.1 hmem).1
  rw [cocontactCounterexampleTheta_apply] at h0
  exact one_ne_zero h0

end CocontactCounterexample

/-! ### Sharp Repair of the Cocontact Characterization, Reeb Fields, and Hamiltonian Fields -/

section Cocontact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Unconditional implication `(2) ⇒ (3)`: weak non-degeneracy of `dη` on `ℋ_{tz}` implies
pointwise injectivity of the cocontact flat map `♭_{θ,η}`. -/
theorem cocontactFlat_injective_of_weaklyNondegenerateOn {θ η : SmoothForm I M ℝ 1}
    (hnd : WeaklyNondegenerateOn (mextDerivₗ I 1 η) (cocontactHorTZ θ η)) :
    ∀ x : M, Function.Injective (cocontactFlat θ η x) := by
  rw [weaklyNondegenerateOn_iff] at hnd
  intro x
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv_self : cocontactFlat θ η x v v = 0 := by rw [hv]; rfl
  rw [cocontactFlat_apply] at hv_self
  have hdiag : mextDeriv η.1 x ![v, v] = 0 := by
    rw [SmoothForm.mextDeriv_eq_bilinFormAt]
    exact SmoothForm.isAlt_bilinFormAt (mextDerivₗ I 1 η) x v
  rw [hdiag, add_zero] at hv_self
  have hθ0 : θ.1 x ![v] = 0 := by nlinarith
  have hη0 : η.1 x ![v] = 0 := by nlinarith
  have hvTZ : v ∈ cocontactHorTZ θ η x := mem_cocontactHorTZ.2 ⟨hθ0, hη0⟩
  refine hnd x v hvTZ fun w _ ↦ ?_
  have hvw : cocontactFlat θ η x v w = 0 := by rw [hv]; rfl
  rw [cocontactFlat_apply, hθ0, hη0, zero_mul, zero_mul, zero_add, add_zero] at hvw
  simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hvw

/-- Condition (3) also holds on the `ℝ⁴` counterexample: `♭_{θ,η}` is injective everywhere. -/
theorem cocontactCounterexample_flat_injective :
    ∀ p : CocontactCounterexampleSpace,
      Function.Injective
        (cocontactFlat cocontactCounterexampleTheta cocontactCounterexampleEta p) :=
  cocontactFlat_injective_of_weaklyNondegenerateOn
    cocontactCounterexample_weaklyNondegenerateOn_horTZ

/-- Complete finite-dimensional counterexample on `ℝ⁴` (`finrank = 4`) refuting the literal
cocontact equivalence under degeneracy of `dη|_{ℋ_t}` and `dη|_{ℋ_z}` as well as the claim
that finite dimensionality forces `𝒱_t` and `𝒱_z` to be nontrivial: `θ` is closed, `dη|_{ℋ_t}`
and `dη|_{ℋ_z}` are pointwise degenerate everywhere, `(2)` and `(3)` hold everywhere, yet
`𝒱_t = 𝒱_z = ⊥` and the splitting `(1)` fails at every point. -/
theorem cocontact_literal_theorem_counterexample :
    Module.finrank ℝ CocontactCounterexampleSpace = 4 ∧
    cocontactCounterexampleTheta.IsClosed ∧
    (∀ p : CocontactCounterexampleSpace,
      ∃ v ∈ cocontactHorT cocontactCounterexampleTheta p, v ≠ 0 ∧
        ∀ w ∈ cocontactHorT cocontactCounterexampleTheta p,
          (mextDerivₗ 𝓘(ℝ, CocontactCounterexampleSpace) 1 cocontactCounterexampleEta).eval₂
            p v w = 0) ∧
    (∀ p : CocontactCounterexampleSpace,
      ∃ v ∈ cocontactHorZ cocontactCounterexampleEta p, v ≠ 0 ∧
        ∀ w ∈ cocontactHorZ cocontactCounterexampleEta p,
          (mextDerivₗ 𝓘(ℝ, CocontactCounterexampleSpace) 1 cocontactCounterexampleEta).eval₂
            p v w = 0) ∧
    WeaklyNondegenerateOn
      (mextDerivₗ 𝓘(ℝ, CocontactCounterexampleSpace) 1 cocontactCounterexampleEta)
      (cocontactHorTZ cocontactCounterexampleTheta cocontactCounterexampleEta) ∧
    (∀ p : CocontactCounterexampleSpace,
      Function.Injective
        (cocontactFlat cocontactCounterexampleTheta cocontactCounterexampleEta p)) ∧
    (∀ p : CocontactCounterexampleSpace,
      cocontactVerT cocontactCounterexampleEta p = ⊥ ∧
      cocontactVerZ cocontactCounterexampleTheta cocontactCounterexampleEta p = ⊥ ∧
      ¬ IsCocontactSplitting cocontactCounterexampleTheta cocontactCounterexampleEta p) := by
  refine ⟨?_, cocontactCounterexampleTheta_isClosed, cocontactCounterexample_deg_horT,
    cocontactCounterexample_deg_horZ, cocontactCounterexample_weaklyNondegenerateOn_horTZ,
    cocontactCounterexample_flat_injective, fun p ↦ ⟨cocontactCounterexample_verT_eq_bot p,
      cocontactCounterexample_verZ_eq_bot p, cocontactCounterexample_not_splitting p⟩⟩
  simp [CocontactCounterexampleSpace, Module.finrank_prod, Module.finrank_self]

/-- Helper: `𝒱_t ⊔ 𝒱_z ≤ 𝒱`. -/
private theorem cocontactVer_sup_le_verticalDist (θ η : SmoothForm I M ℝ 1) (x : M) :
    cocontactVerT η x ⊔ cocontactVerZ θ η x ≤ verticalDist η x := by
  refine sup_le ?_ ?_
  · rw [cocontactVerT_def]; exact inf_le_left
  · rw [cocontactVerZ_def]; exact inf_le_left

/-- Helper: normalized `t`-Reeb vector from nontrivial `𝒱_t` and injectivity of `♭_{θ,η}`. -/
private theorem exists_cocontactReebT_of_injective {θ η : SmoothForm I M ℝ 1} {x : M}
    (hVt : cocontactVerT η x ≠ ⊥) (hinj : Function.Injective (cocontactFlat θ η x)) :
    ∃ rt : TangentSpace I x,
      rt ∈ cocontactVerT η x ∧ θ.1 x ![rt] = 1 ∧
        cocontactFlat θ η x rt = SmoothForm.degreeOneEquiv θ x := by
  obtain ⟨vt, hvt_mem, hvt_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVt
  obtain ⟨hvt_d, hvt_η⟩ := mem_cocontactVerT.1 hvt_mem
  have hvt_θ : θ.1 x ![vt] ≠ 0 := fun h0 ↦ hvt_ne <| hinj <| by
    rw [map_zero]; ext w; rw [cocontactFlat_apply, h0, hvt_d w, hvt_η]; simp
  let rt : TangentSpace I x := (θ.1 x ![vt])⁻¹ • vt
  have hrt_mem : rt ∈ cocontactVerT η x := Submodule.smul_mem _ _ hvt_mem
  have hrt_θ : θ.1 x ![rt] = 1 := by
    have h1 := map_smul (SmoothForm.degreeOneEquiv θ x) (θ.1 x ![vt])⁻¹ vt
    simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul] at h1
    rw [show rt = (θ.1 x ![vt])⁻¹ • vt from rfl, h1, inv_mul_cancel₀ hvt_θ]
  obtain ⟨hrt_d, hrt_η⟩ := mem_cocontactVerT.1 hrt_mem
  refine ⟨rt, hrt_mem, hrt_θ, ?_⟩
  ext w
  rw [cocontactFlat_apply, hrt_θ, hrt_d w, hrt_η, one_mul, zero_mul, add_zero, add_zero,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Helper: normalized `z`-Reeb vector from nontrivial `𝒱_z` and injectivity of `♭_{θ,η}`. -/
private theorem exists_cocontactReebZ_of_injective {θ η : SmoothForm I M ℝ 1} {x : M}
    (hVz : cocontactVerZ θ η x ≠ ⊥) (hinj : Function.Injective (cocontactFlat θ η x)) :
    ∃ rz : TangentSpace I x,
      rz ∈ cocontactVerZ θ η x ∧ η.1 x ![rz] = 1 ∧
        cocontactFlat θ η x rz = SmoothForm.degreeOneEquiv η x := by
  obtain ⟨vz, hvz_mem, hvz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVz
  obtain ⟨hvz_d, hvz_θ⟩ := mem_cocontactVerZ.1 hvz_mem
  have hvz_η : η.1 x ![vz] ≠ 0 := fun h0 ↦ hvz_ne <| hinj <| by
    rw [map_zero]; ext w; rw [cocontactFlat_apply, hvz_θ, hvz_d w, h0]; simp
  let rz : TangentSpace I x := (η.1 x ![vz])⁻¹ • vz
  have hrz_mem : rz ∈ cocontactVerZ θ η x := Submodule.smul_mem _ _ hvz_mem
  have hrz_η : η.1 x ![rz] = 1 := by
    have h1 := map_smul (SmoothForm.degreeOneEquiv η x) (η.1 x ![vz])⁻¹ vz
    simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul] at h1
    rw [show rz = (η.1 x ![vz])⁻¹ • vz from rfl, h1, inv_mul_cancel₀ hvz_η]
  obtain ⟨hrz_d, hrz_θ⟩ := mem_cocontactVerZ.1 hrz_mem
  refine ⟨rz, hrz_mem, hrz_η, ?_⟩
  ext w
  rw [cocontactFlat_apply, hrz_θ, hrz_d w, hrz_η, zero_mul, one_mul, add_zero, zero_add,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Sharp repair of the cocontact characterization: when both vertical distributions
`𝒱_t = ker dη ∩ ker η` and `𝒱_z = ker dη ∩ ker θ` are pointwise nontrivial, the following three
conditions are equivalent (in arbitrary dimension):
1. `T_x M = ℋ_{tz,x} ⊕ 𝒱_{t,x} ⊕ 𝒱_{z,x}` at every `x ∈ M`;
2. `dη` is weakly non-degenerate on `ℋ_{tz} = ker θ ∩ ker η`;
3. the cocontact flat map `♭_{θ,η}` is pointwise injective. -/
theorem cocontact_tfae {θ η : SmoothForm I M ℝ 1}
    (hVt : ∀ x : M, cocontactVerT η x ≠ ⊥)
    (hVz : ∀ x : M, cocontactVerZ θ η x ≠ ⊥) :
    List.TFAE
      [ ∀ x : M, IsCocontactSplitting θ η x,
        WeaklyNondegenerateOn (mextDerivₗ I 1 η) (cocontactHorTZ θ η),
        ∀ x : M, Function.Injective (cocontactFlat θ η x) ] := by
  tfae_have 1 → 2 := by
    intro hsplit
    rw [weaklyNondegenerateOn_iff]
    intro x v hv hvw
    have hsp := (isCocontactSplitting_iff θ η x).1 (hsplit x)
    have hvV : v ∈ verticalDist η x := by
      rw [mem_verticalDist]
      intro w
      have hw : w ∈ cocontactHorTZ θ η x ⊔ (cocontactVerT η x ⊔ cocontactVerZ θ η x) := by
        rw [hsp.1.sup_eq_top]
        trivial
      obtain ⟨wH, hwH, wV, hwV, rfl⟩ := Submodule.mem_sup.1 hw
      have hwV' : wV ∈ verticalDist η x := cocontactVer_sup_le_verticalDist θ η x hwV
      have hadd : mextDeriv η.1 x ![v, wH + wV] =
          mextDeriv η.1 x ![v, wH] + mextDeriv η.1 x ![v, wV] := by
        rw [SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt,
          SmoothForm.mextDeriv_eq_bilinFormAt]
        exact map_add ((mextDerivₗ I 1 η).bilinFormAt x v) wH wV
      rw [hadd]
      have h1 : mextDeriv η.1 x ![v, wH] = 0 := by
        simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hvw wH hwH
      have h2 : mextDeriv η.1 x ![v, wV] = 0 := by
        rw [mextDeriv_apply_swap, (mem_verticalDist.1 hwV') v, neg_zero]
      rw [h1, h2, add_zero]
    have hvVt : v ∈ cocontactVerT η x :=
      mem_cocontactVerT.2 ⟨mem_verticalDist.1 hvV, (mem_cocontactHorTZ.1 hv).2⟩
    exact (Submodule.disjoint_def.1 hsp.1.disjoint) v hv (Submodule.mem_sup_left hvVt)
  tfae_have 2 → 3 := cocontactFlat_injective_of_weaklyNondegenerateOn
  tfae_have 3 → 1 := by
    intro hinj x
    rw [isCocontactSplitting_iff]
    have hdisj_tz :
        Disjoint (cocontactHorTZ θ η x) (cocontactVerT η x ⊔ cocontactVerZ θ η x) := by
      rw [Submodule.disjoint_def]
      intro u huH huV
      have huV' : u ∈ verticalDist η x := cocontactVer_sup_le_verticalDist θ η x huV
      obtain ⟨huθ, huη⟩ := mem_cocontactHorTZ.1 huH
      apply hinj x; rw [map_zero]; ext w
      rw [cocontactFlat_apply, huθ, huη, mem_verticalDist.1 huV' w]; simp
    have hdisj_vz : Disjoint (cocontactVerT η x) (cocontactVerZ θ η x) := by
      rw [Submodule.disjoint_def]
      intro u huT huZ
      obtain ⟨huV, huη⟩ := mem_cocontactVerT.1 huT
      obtain ⟨_, huθ⟩ := mem_cocontactVerZ.1 huZ
      apply hinj x; rw [map_zero]; ext w
      rw [cocontactFlat_apply, huθ, huη, huV w]; simp
    have hcodisj :
        Codisjoint (cocontactHorTZ θ η x) (cocontactVerT η x ⊔ cocontactVerZ θ η x) := by
      rw [codisjoint_iff, eq_top_iff]
      obtain ⟨rt, hrt_mem, hrt_θ, _⟩ := exists_cocontactReebT_of_injective (hVt x) (hinj x)
      obtain ⟨rz, hrz_mem, hrz_η, _⟩ := exists_cocontactReebZ_of_injective (hVz x) (hinj x)
      have hrt_η : η.1 x ![rt] = 0 := (mem_cocontactVerT.1 hrt_mem).2
      have hrz_θ : θ.1 x ![rz] = 0 := (mem_cocontactVerZ.1 hrz_mem).2
      intro w _
      let wH : TangentSpace I x := w - θ.1 x ![w] • rt - η.1 x ![w] • rz
      have hwH : wH ∈ cocontactHorTZ θ η x := by
        rw [mem_cocontactHorTZ]
        constructor
        · have h1 := map_sub (SmoothForm.degreeOneEquiv θ x)
            (w - θ.1 x ![w] • rt) (η.1 x ![w] • rz)
          have h2 := map_sub (SmoothForm.degreeOneEquiv θ x) w (θ.1 x ![w] • rt)
          simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1 h2
          rw [show wH = w - θ.1 x ![w] • rt - η.1 x ![w] • rz from rfl, h1, h2,
            hrt_θ, hrz_θ, mul_one, mul_zero, sub_self, sub_zero]
        · have h1 := map_sub (SmoothForm.degreeOneEquiv η x)
            (w - θ.1 x ![w] • rt) (η.1 x ![w] • rz)
          have h2 := map_sub (SmoothForm.degreeOneEquiv η x) w (θ.1 x ![w] • rt)
          simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1 h2
          rw [show wH = w - θ.1 x ![w] • rt - η.1 x ![w] • rz from rfl, h1, h2,
            hrt_η, hrz_η, mul_zero, mul_one, sub_zero, sub_self]
      have hwV : θ.1 x ![w] • rt + η.1 x ![w] • rz ∈ cocontactVerT η x ⊔ cocontactVerZ θ η x :=
        Submodule.add_mem_sup (Submodule.smul_mem _ _ hrt_mem) (Submodule.smul_mem _ _ hrz_mem)
      have hw_eq : w = wH + (θ.1 x ![w] • rt + η.1 x ![w] • rz) := by simp only [wH]; abel
      rw [hw_eq]
      exact Submodule.add_mem_sup hwH hwV
    exact ⟨⟨hdisj_tz, hcodisj⟩, hdisj_vz⟩
  tfae_finish

/-- Characterization of a cocontact structure via weak non-degeneracy of `dη` on `ℋ_{tz}`. -/
theorem isCocontact_iff_weaklyNondegenerateOn {θ η : SmoothForm I M ℝ 1} :
    IsCocontact θ η ↔
      θ.IsClosed ∧
      (∀ x : M, cocontactVerT η x ≠ ⊥) ∧
      (∀ x : M, cocontactVerZ θ η x ≠ ⊥) ∧
      WeaklyNondegenerateOn (mextDerivₗ I 1 η) (cocontactHorTZ θ η) :=
  ⟨fun h ↦ ⟨h.theta_closed, h.verT_nontrivial, h.verZ_nontrivial,
      ((cocontact_tfae h.verT_nontrivial h.verZ_nontrivial).out 1 2).1 h.splitting⟩,
   fun ⟨hcl, hVt, hVz, hnd⟩ ↦ ⟨hcl, hVt, hVz, ((cocontact_tfae hVt hVz).out 1 2).2 hnd⟩⟩

/-- Characterization of a cocontact structure via pointwise injectivity of `♭_{θ,η}`. -/
theorem isCocontact_iff_cocontactFlat_injective {θ η : SmoothForm I M ℝ 1} :
    IsCocontact θ η ↔
      θ.IsClosed ∧
      (∀ x : M, cocontactVerT η x ≠ ⊥) ∧
      (∀ x : M, cocontactVerZ θ η x ≠ ⊥) ∧
      ∀ x : M, Function.Injective (cocontactFlat θ η x) :=
  ⟨fun h ↦ ⟨h.theta_closed, h.verT_nontrivial, h.verZ_nontrivial,
      ((cocontact_tfae h.verT_nontrivial h.verZ_nontrivial).out 1 3).1 h.splitting⟩,
   fun ⟨hcl, hVt, hVz, hinj⟩ ↦ ⟨hcl, hVt, hVz, ((cocontact_tfae hVt hVz).out 1 3).2 hinj⟩⟩

private def cocontactFlatForm (θ η : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) : SmoothForm I M ℝ 1 :=
  SmoothForm.funSMulₗ (evalOneFormSmooth θ X) θ +
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) X +
    SmoothForm.funSMulₗ (evalOneFormSmooth η X) η

private theorem cocontactFlatForm_apply (θ η : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M) (v : Fin 1 → TangentSpace I x) :
    (cocontactFlatForm θ η X).1 x v = cocontactFlat θ η x (X x) (v 0) := by
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv]
  change (SmoothForm.funSMulₗ (evalOneFormSmooth θ X) θ).1 x ![v 0] +
      (SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) X).1 x ![v 0] +
      (SmoothForm.funSMulₗ (evalOneFormSmooth η X) η).1 x ![v 0] =
    cocontactFlat θ η x (X x) (v 0)
  rw [SmoothTwoForm.coe_interiorₗ, SmoothTwoForm.interior_apply_eq_ofSubsingleton_flat,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, SmoothForm.coe_funSMulₗ,
    SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, evalOneFormSmooth_apply, evalOneFormSmooth_apply,
    smul_eq_mul, smul_eq_mul, cocontactFlat_apply]
  rfl

/-- The global cocontact flat map `♭_{θ,η} : 𝔛(M) → Ω¹(M)` on smooth vector fields. -/
def cocontactFlatₗ (θ η : SmoothForm I M ℝ 1) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ →ₗ[ℝ] SmoothForm I M ℝ 1 where
  toFun := cocontactFlatForm θ η
  map_add' X Y := by
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      cocontactFlatForm_apply, cocontactFlatForm_apply, cocontactFlatForm_apply]
    simp [map_add]
  map_smul' c X := by
    apply Subtype.ext; funext x; ext v
    rw [RingHom.id_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, cocontactFlatForm_apply, cocontactFlatForm_apply]
    simp [map_smul]

@[simp]
theorem cocontactFlatₗ_apply (θ η : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M) (v : Fin 1 → TangentSpace I x) :
    (cocontactFlatₗ θ η X).1 x v = cocontactFlat θ η x (X x) (v 0) :=
  cocontactFlatForm_apply θ η X x v

/-- Pointwise injectivity of `♭_{θ,η}` implies injectivity of `cocontactFlatₗ θ η`. -/
theorem cocontactFlatₗ_injective_of_pointwise {θ η : SmoothForm I M ℝ 1}
    (hinj : ∀ x : M, Function.Injective (cocontactFlat θ η x)) :
    Function.Injective (cocontactFlatₗ θ η) := by
  intro X Y hXY
  ext x
  apply hinj x
  ext v
  have hx := congrArg (fun (α : SmoothForm I M ℝ 1) ↦ α.1 x ![v]) hXY
  simpa only [cocontactFlatₗ_apply, Matrix.cons_val_zero] using hx

/-- The global cocontact flat map of a cocontact manifold is injective. -/
theorem IsCocontact.cocontactFlatₗ_injective {θ η : SmoothForm I M ℝ 1}
    (h : IsCocontact θ η) :
    Function.Injective (cocontactFlatₗ θ η) :=
  cocontactFlatₗ_injective_of_pointwise
    (isCocontact_iff_cocontactFlat_injective.1 h).2.2.2

/-! #### Cocontact Reeb Fields and Cocontact Hamiltonian Vector Fields -/

/-- A vector field `R_t` is the **`t`-Reeb vector field** of `(θ, η)` when `♭_{θ,η}(R_t) = θ`
at every point `x ∈ M`. -/
def IsCocontactReebT (θ η : SmoothForm I M ℝ 1) (R_t : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M, cocontactFlat θ η x (R_t x) = SmoothForm.degreeOneEquiv θ x

/-- A vector field `R_z` is the **`z`-Reeb vector field** of `(θ, η)` when `♭_{θ,η}(R_z) = η`
at every point `x ∈ M`. -/
def IsCocontactReebZ (θ η : SmoothForm I M ℝ 1) (R_z : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M, cocontactFlat θ η x (R_z x) = SmoothForm.degreeOneEquiv η x

theorem isCocontactReebT_def (θ η : SmoothForm I M ℝ 1) (R_t : (x : M) → TangentSpace I x) :
    IsCocontactReebT θ η R_t ↔
      ∀ x : M, cocontactFlat θ η x (R_t x) = SmoothForm.degreeOneEquiv θ x :=
  (Iff.rfl)

theorem isCocontactReebZ_def (θ η : SmoothForm I M ℝ 1) (R_z : (x : M) → TangentSpace I x) :
    IsCocontactReebZ θ η R_z ↔
      ∀ x : M, cocontactFlat θ η x (R_z x) = SmoothForm.degreeOneEquiv η x :=
  (Iff.rfl)

/-- On a cocontact manifold, at every point `x ∈ M` there exists a unique `t`-Reeb vector
`v ∈ T_x M` with `♭_{θ,η}(v) = θ_x`. -/
theorem IsCocontact.existsUnique_reebT_at {θ η : SmoothForm I M ℝ 1} (h : IsCocontact θ η)
    (x : M) :
    ∃! v : TangentSpace I x, cocontactFlat θ η x v = SmoothForm.degreeOneEquiv θ x := by
  have hinj := (isCocontact_iff_cocontactFlat_injective.1 h).2.2.2 x
  obtain ⟨rt, _, _, hrt_flat⟩ := exists_cocontactReebT_of_injective (h.verT_nontrivial x) hinj
  exact ⟨rt, hrt_flat, fun u hu ↦ hinj (hu.trans hrt_flat.symm)⟩

/-- On a cocontact manifold, at every point `x ∈ M` there exists a unique `z`-Reeb vector
`v ∈ T_x M` with `♭_{θ,η}(v) = η_x`. -/
theorem IsCocontact.existsUnique_reebZ_at {θ η : SmoothForm I M ℝ 1} (h : IsCocontact θ η)
    (x : M) :
    ∃! v : TangentSpace I x, cocontactFlat θ η x v = SmoothForm.degreeOneEquiv η x := by
  have hinj := (isCocontact_iff_cocontactFlat_injective.1 h).2.2.2 x
  obtain ⟨rz, _, _, hrz_flat⟩ := exists_cocontactReebZ_of_injective (h.verZ_nontrivial x) hinj
  exact ⟨rz, hrz_flat, fun u hu ↦ hinj (hu.trans hrz_flat.symm)⟩

/-- Global existence and uniqueness of the `t`-Reeb vector field on a cocontact manifold. -/
theorem IsCocontact.existsUnique_cocontactReebT {θ η : SmoothForm I M ℝ 1}
    (h : IsCocontact θ η) :
    ∃! R_t : (x : M) → TangentSpace I x, IsCocontactReebT θ η R_t := by
  refine ⟨fun x ↦ (h.existsUnique_reebT_at x).choose,
    fun x ↦ (h.existsUnique_reebT_at x).choose_spec.1, fun R hR ↦ ?_⟩
  funext x
  exact (h.existsUnique_reebT_at x).choose_spec.2 (R x) (hR x)

/-- Global existence and uniqueness of the `z`-Reeb vector field on a cocontact manifold. -/
theorem IsCocontact.existsUnique_cocontactReebZ {θ η : SmoothForm I M ℝ 1}
    (h : IsCocontact θ η) :
    ∃! R_z : (x : M) → TangentSpace I x, IsCocontactReebZ θ η R_z := by
  refine ⟨fun x ↦ (h.existsUnique_reebZ_at x).choose,
    fun x ↦ (h.existsUnique_reebZ_at x).choose_spec.1, fun R hR ↦ ?_⟩
  funext x
  exact (h.existsUnique_reebZ_at x).choose_spec.2 (R x) (hR x)

/-- Component characterization of the `t`-Reeb equation on a cocontact manifold. -/
theorem IsCocontact.cocontactFlat_eq_theta_iff {θ η : SmoothForm I M ℝ 1}
    (h : IsCocontact θ η) {x : M} {v : TangentSpace I x} :
    cocontactFlat θ η x v = SmoothForm.degreeOneEquiv θ x ↔
      θ.1 x ![v] = 1 ∧ η.1 x ![v] = 0 ∧
        ∀ w : TangentSpace I x, mextDeriv η.1 x ![v, w] = 0 := by
  constructor
  · intro hv
    have hinj := (isCocontact_iff_cocontactFlat_injective.1 h).2.2.2 x
    obtain ⟨rt, hrt_mem, hrt_θ, hrt_flat⟩ :=
      exists_cocontactReebT_of_injective (h.verT_nontrivial x) hinj
    obtain ⟨hrt_d, hrt_η⟩ := mem_cocontactVerT.1 hrt_mem
    rw [hinj (hv.trans hrt_flat.symm)]
    exact ⟨hrt_θ, hrt_η, hrt_d⟩
  · rintro ⟨hvθ, hvη, hvd⟩
    ext w
    rw [cocontactFlat_apply, hvθ, hvd w, hvη, one_mul, zero_mul, add_zero, add_zero,
      SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Component characterization of the `z`-Reeb equation on a cocontact manifold. -/
theorem IsCocontact.cocontactFlat_eq_eta_iff {θ η : SmoothForm I M ℝ 1}
    (h : IsCocontact θ η) {x : M} {v : TangentSpace I x} :
    cocontactFlat θ η x v = SmoothForm.degreeOneEquiv η x ↔
      θ.1 x ![v] = 0 ∧ η.1 x ![v] = 1 ∧
        ∀ w : TangentSpace I x, mextDeriv η.1 x ![v, w] = 0 := by
  constructor
  · intro hv
    have hinj := (isCocontact_iff_cocontactFlat_injective.1 h).2.2.2 x
    obtain ⟨rz, hrz_mem, hrz_η, hrz_flat⟩ :=
      exists_cocontactReebZ_of_injective (h.verZ_nontrivial x) hinj
    obtain ⟨hrz_d, hrz_θ⟩ := mem_cocontactVerZ.1 hrz_mem
    rw [hinj (hv.trans hrz_flat.symm)]
    exact ⟨hrz_θ, hrz_η, hrz_d⟩
  · rintro ⟨hvθ, hvη, hvd⟩
    ext w
    rw [cocontactFlat_apply, hvθ, hvd w, hvη, zero_mul, one_mul, add_zero, zero_add,
      SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Global component characterization of the `t`-Reeb vector field on a cocontact manifold. -/
theorem IsCocontact.isCocontactReebT_iff {θ η : SmoothForm I M ℝ 1} (h : IsCocontact θ η)
    {R_t : (x : M) → TangentSpace I x} :
    IsCocontactReebT θ η R_t ↔
      ∀ x : M, θ.1 x ![R_t x] = 1 ∧ η.1 x ![R_t x] = 0 ∧
        ∀ w : TangentSpace I x, mextDeriv η.1 x ![R_t x, w] = 0 :=
  forall_congr' fun _ ↦ h.cocontactFlat_eq_theta_iff

/-- Global component characterization of the `z`-Reeb vector field on a cocontact manifold. -/
theorem IsCocontact.isCocontactReebZ_iff {θ η : SmoothForm I M ℝ 1} (h : IsCocontact θ η)
    {R_z : (x : M) → TangentSpace I x} :
    IsCocontactReebZ θ η R_z ↔
      ∀ x : M, θ.1 x ![R_z x] = 0 ∧ η.1 x ![R_z x] = 1 ∧
        ∀ w : TangentSpace I x, mextDeriv η.1 x ![R_z x, w] = 0 :=
  forall_congr' fun _ ↦ h.cocontactFlat_eq_eta_iff

/-- A vector field `X` is the **cocontact Hamiltonian vector field** associated to a Hamiltonian
`H : M → ℝ` and Reeb fields `R_t`, `R_z` when
`♭_{θ,η}(X) = dH - (R_z(H) + H) η + (1 - R_t(H)) θ`. -/
def IsCocontactHamiltonianVF (θ η : SmoothForm I M ℝ 1)
    (R_t R_z : (x : M) → TangentSpace I x) (H : M → ℝ)
    (X : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M,
    cocontactFlat θ η x (X x) =
      mvfderiv I H x -
        (mvfderiv I H x (R_z x) + H x) • SmoothForm.degreeOneEquiv η x +
        (1 - mvfderiv I H x (R_t x)) • SmoothForm.degreeOneEquiv θ x

theorem isCocontactHamiltonianVF_def (θ η : SmoothForm I M ℝ 1)
    (R_t R_z : (x : M) → TangentSpace I x) (H : M → ℝ)
    (X : (x : M) → TangentSpace I x) :
    IsCocontactHamiltonianVF θ η R_t R_z H X ↔
      ∀ x : M,
        cocontactFlat θ η x (X x) =
          mvfderiv I H x -
            (mvfderiv I H x (R_z x) + H x) • SmoothForm.degreeOneEquiv η x +
            (1 - mvfderiv I H x (R_t x)) • SmoothForm.degreeOneEquiv θ x :=
  (Iff.rfl)

/-- Uniqueness of the cocontact Hamiltonian vector field on a cocontact manifold. -/
theorem IsCocontactHamiltonianVF.unique {θ η : SmoothForm I M ℝ 1} (h : IsCocontact θ η)
    {R_t R_z : (x : M) → TangentSpace I x} {H : M → ℝ}
    {X₁ X₂ : (x : M) → TangentSpace I x}
    (h₁ : IsCocontactHamiltonianVF θ η R_t R_z H X₁)
    (h₂ : IsCocontactHamiltonianVF θ η R_t R_z H X₂) :
    X₁ = X₂ := by
  funext x
  exact (isCocontact_iff_cocontactFlat_injective.1 h).2.2.2 x ((h₁ x).trans (h₂ x).symm)

/-- Component characterization of the cocontact Hamiltonian vector field:
`θ(X) = 1`, `η(X) = -H`, and `ι_X dη = dH - R_z(H) η - R_t(H) θ`. -/
theorem IsCocontact.isCocontactHamiltonianVF_iff {θ η : SmoothForm I M ℝ 1}
    (h : IsCocontact θ η) {R_t R_z : (x : M) → TangentSpace I x}
    (hRt : IsCocontactReebT θ η R_t) (hRz : IsCocontactReebZ θ η R_z)
    {H : M → ℝ} {X : (x : M) → TangentSpace I x} :
    IsCocontactHamiltonianVF θ η R_t R_z H X ↔
      ∀ x : M,
        θ.1 x ![X x] = 1 ∧
        η.1 x ![X x] = -H x ∧
        ∀ w : TangentSpace I x,
          mextDeriv η.1 x ![X x, w] =
            mvfderiv I H x w -
              mvfderiv I H x (R_z x) * η.1 x ![w] -
              mvfderiv I H x (R_t x) * θ.1 x ![w] := by
  have hRt' := h.isCocontactReebT_iff.1 hRt
  have hRz' := h.isCocontactReebZ_iff.1 hRz
  constructor
  · intro hX x
    obtain ⟨hrt_θ, hrt_η, hrt_d⟩ := hRt' x
    obtain ⟨hrz_θ, hrz_η, hrz_d⟩ := hRz' x
    have hθ : θ.1 x ![X x] = 1 := by
      have h1 := ContinuousLinearMap.ext_iff.1 (hX x) (R_t x)
      have hd0 : mextDeriv η.1 x ![X x, R_t x] = 0 := by
        rw [mextDeriv_apply_swap, hrt_d (X x), neg_zero]
      rw [cocontactFlat_apply, hrt_θ, hrt_η, hd0] at h1
      change θ.1 x ![X x] * 1 + 0 + η.1 x ![X x] * 0 =
        mvfderiv I H x (R_t x) -
          (mvfderiv I H x (R_z x) + H x) * SmoothForm.degreeOneEquiv η x (R_t x) +
          (1 - mvfderiv I H x (R_t x)) * SmoothForm.degreeOneEquiv θ x (R_t x) at h1
      rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
        hrt_θ, hrt_η] at h1
      linarith
    have hη : η.1 x ![X x] = -H x := by
      have h1 := ContinuousLinearMap.ext_iff.1 (hX x) (R_z x)
      have hd0 : mextDeriv η.1 x ![X x, R_z x] = 0 := by
        rw [mextDeriv_apply_swap, hrz_d (X x), neg_zero]
      rw [cocontactFlat_apply, hrz_θ, hrz_η, hd0] at h1
      change θ.1 x ![X x] * 0 + 0 + η.1 x ![X x] * 1 =
        mvfderiv I H x (R_z x) -
          (mvfderiv I H x (R_z x) + H x) * SmoothForm.degreeOneEquiv η x (R_z x) +
          (1 - mvfderiv I H x (R_t x)) * SmoothForm.degreeOneEquiv θ x (R_z x) at h1
      rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
        hrz_θ, hrz_η] at h1
      linarith
    refine ⟨hθ, hη, fun w ↦ ?_⟩
    have hw := ContinuousLinearMap.ext_iff.1 (hX x) w
    rw [cocontactFlat_apply, hθ, hη] at hw
    change 1 * θ.1 x ![w] + mextDeriv η.1 x ![X x, w] + (-H x) * η.1 x ![w] =
      mvfderiv I H x w -
        (mvfderiv I H x (R_z x) + H x) * SmoothForm.degreeOneEquiv η x w +
        (1 - mvfderiv I H x (R_t x)) * SmoothForm.degreeOneEquiv θ x w at hw
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.degreeOneEquiv_apply_apply_vec] at hw
    linarith
  · intro hcomp x
    ext w
    obtain ⟨hθ, hη, hd⟩ := hcomp x
    rw [cocontactFlat_apply, hθ, hη, hd w]
    change 1 * θ.1 x ![w] +
        (mvfderiv I H x w - mvfderiv I H x (R_z x) * η.1 x ![w] -
          mvfderiv I H x (R_t x) * θ.1 x ![w]) +
        (-H x) * η.1 x ![w] =
      mvfderiv I H x w -
        (mvfderiv I H x (R_z x) + H x) * SmoothForm.degreeOneEquiv η x w +
        (1 - mvfderiv I H x (R_t x)) * SmoothForm.degreeOneEquiv θ x w
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]
    ring

end Cocontact

end Papers.arxiv_2512_15389
