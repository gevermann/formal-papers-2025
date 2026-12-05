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

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Papers.arxiv_2512_15389.Defs
public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.BilinearForm.Contact
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Infinite-Dimensional Contact Manifolds (Section 3)

This module formalizes all definitions, theorems, and lemmata of Section 3 of Fraser A.K. Sanders,
*Contact geometry in infinite dimensions* (`arXiv:2512.15389`), under standard Lean axioms:

- Theorem 3.2 & Definition 3.3: Equivalent characterizations of weakly contact forms via the
  splitting `TM = ℋ ⊕ 𝒱`, weak non-degeneracy of `dη|_ℋ`, and injectivity of the flat map `♭`
  (`weaklyContactForm_tfae`, `isWeaklyContactForm_iff_isCompl`,
  `isWeaklyContactForm_iff_weaklyNondegenerateOn`,
  `isWeaklyContactForm_iff_contactFlat_injective`, `contactFlatₗ_injective_of_pointwise`).
- Definitions 3.4–3.7 & Theorem 3.6: Contact distributions, co-orientable distributions and
  characterization via global nowhere-vanishing 1-forms (`isCoorientable_iff_exists_ker_oneForm`),
  and conformal rescaling (`horizontalDist_funSMulₗ`, `isContactForm_funSMulₗ_iff`,
  `isWeaklyContactForm_smul_iff`, `isWeaklyContactForm_funSMulₗ_iff_exists_hor`,
  `isStronglyContactForm_funSMulₗ_iff`).
- Definition 3.9: Existence and uniqueness of the Reeb vector field of a weakly contact form
  (`IsWeaklyContactForm.existsUnique_reebVector`, `IsWeaklyContactForm.eq_reebVectorField_iff`).
- Theorem 3.10 & Definition 3.11: Strongly contact forms and bijectivity of `♭`
  (`stronglyNondegenerate_iff_contactFlat_bijective`,
  `isStronglyContactForm_iff_contactFlat_bijective`).
- Lemma 3.13: Symplectic orthogonal complement of a finite-dimensional symplectic subspace
  (`symplectic_orthogonal_compl_and_weaklySymplectic`).
- Theorem 3.12: Non-vanishing of `η ∧ (dη)^k` for every `k : ℕ` on an infinite-dimensional
  contact manifold (`contactTopForm_apply_ne_zero_of_infiniteDimensional`,
  `wedge_extDeriv_pow_ne_zero_of_infiniteDimensional`).
- Lemma 3.14: Involutivity of `ℋ ∩ 𝒱` for an arbitrary smooth 1-form `η`
  (`horizontal_inter_vertical_involutive`).
-/

public section

noncomputable section

open Module Submodule TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2512_15389

/-! ### Section 3.1: Equivalent Characterizations of Weakly Contact Forms (Theorem 3.2) -/

section WeaklyContact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Helper: if `η_x ≠ 0`, then `TangentSpace I x ⧸ horizontalDist η x ≃ₗ[ℝ] ℝ`. -/
private def quotHorizontalEquivReal {η : SmoothForm I M ℝ 1} {x : M} (hηx : η.1 x ≠ 0) :
    (TangentSpace I x ⧸ horizontalDist η x) ≃ₗ[ℝ] ℝ := by
  have hsurj : Function.Surjective (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ) := by
    have hex : ∃ v : TangentSpace I x, η.1 x ![v] ≠ 0 := by
      by_contra h
      push Not at h
      apply hηx
      ext w
      have hw : w = ![w 0] := by ext i; fin_cases i; rfl
      rw [hw]
      exact h (w 0)
    obtain ⟨v, hv⟩ := hex
    intro r
    refine ⟨(r * (η.1 x ![v])⁻¹) • v, ?_⟩
    simp only [SmoothForm.degreeOneEquiv_coe_apply, map_smul, smul_eq_mul]
    field_simp [hv]
  have hker : horizontalDist η x =
      LinearMap.ker (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ) := by
    ext v
    simp [mem_horizontalDist, LinearMap.mem_ker, SmoothForm.degreeOneEquiv_coe_apply]
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (LinearMap.quotKerEquivOfSurjective _ hsurj)

/-- If `η_x ≠ 0`, then `horizontalDist η x` has finite codimension `1`. -/
theorem fincodim_horizontalDist_eq_one {η : SmoothForm I M ℝ 1} {x : M} (hηx : η.1 x ≠ 0) :
    fincodim (horizontalDist η x) = 1 := by
  rw [fincodim_def, (quotHorizontalEquivReal hηx).finrank_eq, Module.finrank_self]

/-- If `η_x ≠ 0`, then `horizontalDist η x` has cardinal codimension `1`. -/
theorem codim_horizontalDist_eq_one {η : SmoothForm I M ℝ 1} {x : M} (hηx : η.1 x ≠ 0) :
    codim (horizontalDist η x) = 1 := by
  rw [codim_def]
  have h := (quotHorizontalEquivReal hηx).lift_rank_eq
  rw [rank_self, Cardinal.lift_one] at h
  simpa using h

/-- Theorem 3.2: For a smooth 1-form `η` whose exterior derivative `dη` is pointwise degenerate,
the following three conditions are equivalent:
1. `T_x M = ℋ_x ⊕ 𝒱_x` for all `x ∈ M`;
2. `dη` is weakly non-degenerate on `ℋ = ker η`;
3. the contact flat map `♭_x : T_x M → T_x' M` is injective for all `x ∈ M`. -/
theorem weaklyContactForm_tfae {η : SmoothForm I M ℝ 1}
    (hdeg : IsPointwiseDegenerate (mextDerivₗ I 1 η)) :
    List.TFAE
      [ ∀ x : M, IsCompl (horizontalDist η x) (verticalDist η x),
        WeaklyNondegenerateOn (mextDerivₗ I 1 η) (horizontalDist η),
        ∀ x : M, Function.Injective (η.contactFlat x) ] := by
  tfae_have 1 → 2 := by
    intro hcompl
    rw [weaklyNondegenerateOn_iff]
    intro x v hv hvw
    have hvV : v ∈ verticalDist η x := by
      rw [mem_verticalDist]
      intro w
      have hw : w ∈ horizontalDist η x ⊔ verticalDist η x := by
        rw [(hcompl x).sup_eq_top]
        trivial
      obtain ⟨wH, hwH, wV, hwV, rfl⟩ := Submodule.mem_sup.1 hw
      have hadd : mextDeriv η.1 x ![v, wH + wV] =
          mextDeriv η.1 x ![v, wH] + mextDeriv η.1 x ![v, wV] := by
        rw [SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt,
          SmoothForm.mextDeriv_eq_bilinFormAt]
        exact map_add (((mextDerivₗ I 1 η).bilinFormAt x) v) wH wV
      rw [hadd]
      have h1 : mextDeriv η.1 x ![v, wH] = 0 := by
        simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hvw wH hwH
      have h2 : mextDeriv η.1 x ![v, wV] = 0 := by
        rw [mextDeriv_apply_swap, (mem_verticalDist.1 hwV) v, neg_zero]
      rw [h1, h2, add_zero]
    exact (Submodule.disjoint_def.1 (hcompl x).disjoint) v hv hvV
  tfae_have 2 → 3 := by
    intro hnd x
    rw [weaklyNondegenerateOn_iff] at hnd
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_self : η.contactFlat x v v = 0 := by rw [hv]; rfl
    rw [SmoothForm.contactFlat_apply] at hv_self
    have hdiag : mextDeriv η.1 x ![v, v] = 0 := by
      rw [SmoothForm.mextDeriv_eq_bilinFormAt]
      exact SmoothForm.isAlt_bilinFormAt (mextDerivₗ I 1 η) x v
    rw [hdiag, zero_add, mul_self_eq_zero] at hv_self
    have hvH : v ∈ horizontalDist η x := mem_horizontalDist.2 hv_self
    refine hnd x v hvH fun w _ ↦ ?_
    have hvw : η.contactFlat x v w = 0 := by rw [hv]; rfl
    rw [SmoothForm.contactFlat_apply, hv_self, zero_mul, add_zero] at hvw
    simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hvw
  tfae_have 3 → 1 := by
    intro hinj x
    have hinf : verticalDist η x ⊓ horizontalDist η x = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvV, hvH⟩
      apply hinj x
      rw [map_zero]
      ext w
      rw [SmoothForm.contactFlat_apply, mem_verticalDist.1 hvV w, mem_horizontalDist.1 hvH,
        zero_mul, add_zero]
      rfl
    obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := (isPointwiseDegenerate_iff _).1 hdeg x
    have hv₀V : v₀ ∈ verticalDist η x := by
      rw [mem_verticalDist]
      intro w
      simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hv₀_ker w
    have hv₀_notH : v₀ ∉ horizontalDist η x := fun hv₀H ↦
      hv₀_ne ((Submodule.mem_bot ℝ).1 (hinf ▸ ⟨hv₀V, hv₀H⟩))
    have hηx : η.1 x ≠ 0 := by
      intro h0
      apply hv₀_notH
      rw [mem_horizontalDist, h0]
      rfl
    have hfinQ : FiniteDimensional ℝ (TangentSpace I x ⧸ horizontalDist η x) :=
      (quotHorizontalEquivReal hηx).symm.finiteDimensional
    have hcodim : fincodim (horizontalDist η x) = 1 := fincodim_horizontalDist_eq_one hηx
    have hle : Module.finrank ℝ (verticalDist η x) ≤ 1 := by
      rw [← hcodim]
      exact codimension_lemma_finrank_le hinf
    have hfinV : FiniteDimensional ℝ (verticalDist η x) :=
      Module.Finite.of_injective _ (mkQ_restrict_injective hinf)
    have hpos : 0 < Module.finrank ℝ (verticalDist η x) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v₀, hv₀V⟩, Subtype.coe_ne_coe.1 hv₀_ne⟩
    have hdim : Module.finrank ℝ (verticalDist η x) = fincodim (horizontalDist η x) := by
      omega
    exact (codimension_lemma_isCompl hinf hdim).symm
  tfae_finish

/-- Under pointwise degeneracy of `dη`, `η.IsContactForm` is equivalent to weak non-degeneracy of
`dη` on `ℋ = ker η`. -/
theorem isContactForm_iff_weaklyNondegenerateOn {η : SmoothForm I M ℝ 1}
    (hdeg : IsPointwiseDegenerate (mextDerivₗ I 1 η)) :
    η.IsContactForm ↔ WeaklyNondegenerateOn (mextDerivₗ I 1 η) (horizontalDist η) := by
  rw [SmoothForm.isContactForm_iff, weaklyNondegenerateOn_iff]
  constructor
  · intro h x v hv hvw
    exact (h x).2 v (mem_horizontalDist.1 hv) fun w hw ↦ by
      simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using
        hvw w (mem_horizontalDist.2 hw)
  · intro hnd x
    refine ⟨?_, fun v hv hvw ↦ hnd x v (mem_horizontalDist.2 hv) fun w hw ↦ ?_⟩
    · by_contra h0
      push Not at h0
      obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := (isPointwiseDegenerate_iff _).1 hdeg x
      have hv₀H : v₀ ∈ horizontalDist η x := mem_horizontalDist.2 (h0 v₀)
      exact hv₀_ne (hnd x v₀ hv₀H fun w _ ↦ hv₀_ker w)
    · simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using
        hvw w (mem_horizontalDist.1 hw)

/-- Characterization (1) of a weakly contact form: `dη` is pointwise degenerate and
`T_x M = ℋ_x ⊕ 𝒱_x` at every `x ∈ M`. -/
theorem isWeaklyContactForm_iff_isCompl {η : SmoothForm I M ℝ 1} :
    IsWeaklyContactForm η ↔
      IsPointwiseDegenerate (mextDerivₗ I 1 η) ∧
        ∀ x : M, IsCompl (horizontalDist η x) (verticalDist η x) := by
  constructor
  · intro h
    refine ⟨h.degenerate, ?_⟩
    exact ((weaklyContactForm_tfae h.degenerate).out 2 1).1
      ((isContactForm_iff_weaklyNondegenerateOn h.degenerate).1 h.isContactForm)
  · rintro ⟨hdeg, hcompl⟩
    exact ⟨hdeg, (isContactForm_iff_weaklyNondegenerateOn hdeg).2
      (((weaklyContactForm_tfae hdeg).out 1 2).1 hcompl)⟩

/-- Characterization (2) of a weakly contact form: `dη` is pointwise degenerate and weakly
non-degenerate on `ℋ = ker η`. -/
theorem isWeaklyContactForm_iff_weaklyNondegenerateOn {η : SmoothForm I M ℝ 1} :
    IsWeaklyContactForm η ↔
      IsPointwiseDegenerate (mextDerivₗ I 1 η) ∧
        WeaklyNondegenerateOn (mextDerivₗ I 1 η) (horizontalDist η) := by
  constructor
  · intro h
    exact ⟨h.degenerate, (isContactForm_iff_weaklyNondegenerateOn h.degenerate).1 h.isContactForm⟩
  · rintro ⟨hdeg, hnd⟩
    exact ⟨hdeg, (isContactForm_iff_weaklyNondegenerateOn hdeg).2 hnd⟩

/-- Characterization (3) of a weakly contact form: `dη` is pointwise degenerate and the contact
flat map `♭_x` is injective at every `x ∈ M`. -/
theorem isWeaklyContactForm_iff_contactFlat_injective {η : SmoothForm I M ℝ 1} :
    IsWeaklyContactForm η ↔
      IsPointwiseDegenerate (mextDerivₗ I 1 η) ∧
        ∀ x : M, Function.Injective (η.contactFlat x) := by
  rw [isWeaklyContactForm_iff_weaklyNondegenerateOn]
  exact and_congr_right fun hdeg ↦ (weaklyContactForm_tfae hdeg).out 2 3

/-- Pointwise injectivity of the contact flat map implies injectivity of the global map
`♭ : 𝔛(M) → Ω¹(M)` on smooth vector fields. -/
theorem contactFlatₗ_injective_of_pointwise {η : SmoothForm I M ℝ 1}
    (hinj : ∀ x : M, Function.Injective (η.contactFlat x)) :
    Function.Injective η.contactFlatₗ := by
  intro X Y hXY
  ext x
  apply hinj x
  have hx := congrArg (fun (α : SmoothForm I M ℝ 1) ↦ SmoothForm.degreeOneEquiv α x) hXY
  simpa only [SmoothForm.degreeOneEquiv_contactFlatₗ] using hx

/-- The global contact flat map `♭ : 𝔛(M) → Ω¹(M)` of any weakly contact form is injective. -/
theorem IsWeaklyContactForm.contactFlatₗ_injective {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) :
    Function.Injective η.contactFlatₗ :=
  contactFlatₗ_injective_of_pointwise (isWeaklyContactForm_iff_contactFlat_injective.1 hη).2

end WeaklyContact

/-! ### Section 3.2: Contact Distributions, Co-orientability, and Conformal Classes -/

section Distributions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Definition 3.4: A codimension-1 distribution `ξ ⊂ TM` is a **contact distribution** if every
point `p ∈ M` admits an open neighborhood `U` and a smooth local 1-form `η_U` on `U` with
`ξ|_U = ker η_U` such that `η_U` is a weakly contact form on `U` (non-vanishing, `dη_U|_ξ` weakly
non-degenerate, and `dη_U` degenerate at every point of `U`). -/
structure IsContactDistribution
    (ξ : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop where
  codim_one : ∀ x : M, codim (ξ x) = 1
  locally_contact : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ η : RoughForm I M ℝ 1,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
        (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (η y)) U ∧
      (∀ y ∈ U, ξ y = RoughForm.ker η y) ∧
      (∀ y ∈ U, IsContactFormAt η y) ∧
      (∀ y ∈ U, ∃ v : TangentSpace I y, v ≠ 0 ∧
        ∀ w : TangentSpace I y, mextDeriv η y ![v, w] = 0)

/-- The horizontal distribution `ℋ = ker η` of a weakly contact form is a contact distribution. -/
theorem IsWeaklyContactForm.isContactDistribution {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) :
    IsContactDistribution (horizontalDist η) where
  codim_one x := codim_horizontalDist_eq_one (hη.isContactForm.apply_ne_zero x)
  locally_contact p := by
    refine ⟨Set.univ, isOpen_univ, trivial, η.1, ?_, ?_, ?_, ?_⟩
    · exact (SmoothForm.isSmoothForm η).contMDiff.contMDiffOn
    · intro y _
      ext v
      simp [mem_horizontalDist, RoughForm.mem_ker]
    · intro y _
      exact (SmoothForm.isContactForm_iff_forall_isContactFormAt.1 hη.isContactForm) y
    · intro y _
      obtain ⟨v, hv_ne, hv_ker⟩ := (isPointwiseDegenerate_iff _).1 hη.degenerate y
      refine ⟨v, hv_ne, fun w ↦ ?_⟩
      simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hv_ker w

/-- Definition 3.5: A distribution `ξ ⊂ TM` is **co-orientable** if the quotient line bundle
`TM ⧸ ξ` admits a global smooth trivialization `τ : (x : M) → (T_x M ⧸ ξ_x) ≃ₗ[ℝ] ℝ`, meaning
that the pulled-back family of linear functionals `x ↦ (v ↦ τ_x (π_x v))` defines a smooth
1-form on `M`. -/
def IsCoorientableDistribution
    (ξ : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  ∃ (τ : (x : M) → (TangentSpace I x ⧸ ξ x) ≃ₗ[ℝ] ℝ)
    (hcont : ∀ x : M, Continuous fun v : TangentSpace I x ↦ τ x ((ξ x).mkQ v)),
    IsSmoothForm I ∞
      (fun x : M ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        ⟨(τ x).toLinearMap.comp (ξ x).mkQ, hcont x⟩)

/-- Theorem 3.6 (Geiges, p. 3): A distribution `ξ ⊂ TM` is co-orientable if and only if
`ξ = ker α` for some globally defined nowhere-vanishing smooth 1-form `α ∈ Ω¹(M)`. -/
theorem isCoorientable_iff_exists_ker_oneForm
    {ξ : (x : M) → Submodule ℝ (TangentSpace I x)} :
    IsCoorientableDistribution ξ ↔
      ∃ α : SmoothForm I M ℝ 1, (∀ x : M, α.1 x ≠ 0) ∧ ∀ x : M, ξ x = horizontalDist α x := by
  constructor
  · rintro ⟨τ, hcont, hsmooth⟩
    let φ : RoughForm I M ℝ 1 := fun x ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        ⟨(τ x).toLinearMap.comp (ξ x).mkQ, hcont x⟩
    let α : SmoothForm I M ℝ 1 := ⟨φ, hsmooth.mem_smoothBundleForms⟩
    refine ⟨α, ?_, ?_⟩
    · intro x h0
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective (ξ x) ((τ x).symm 1)
      have hval : α.1 x ![v] = 1 := by
        change τ x ((ξ x).mkQ v) = 1
        rw [hv, LinearEquiv.apply_symm_apply]
      have hzero : α.1 x ![v] = 0 := by rw [h0]; rfl
      linarith
    · intro x
      ext v
      rw [mem_horizontalDist]
      change v ∈ ξ x ↔ τ x ((ξ x).mkQ v) = 0
      rw [LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  · rintro ⟨α, hα, hξ⟩
    let τ : (x : M) → (TangentSpace I x ⧸ ξ x) ≃ₗ[ℝ] ℝ := fun x ↦
      (Submodule.quotEquivOfEq _ _ (hξ x)).trans (quotHorizontalEquivReal (hα x))
    have hτ_apply : ∀ (x : M) (v : TangentSpace I x), τ x ((ξ x).mkQ v) = α.1 x ![v] := by
      intro x v
      simp only [τ, quotHorizontalEquivReal, LinearEquiv.trans_apply,
        Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
        LinearMap.quotKerEquivOfSurjective_apply_mk, SmoothForm.degreeOneEquiv_coe_apply]
    have hcont : ∀ x : M, Continuous fun v : TangentSpace I x ↦ τ x ((ξ x).mkQ v) := by
      intro x
      have heq : (fun v : TangentSpace I x ↦ τ x ((ξ x).mkQ v)) =
          fun v ↦ SmoothForm.degreeOneEquiv α x v := funext fun v ↦ by
        rw [hτ_apply x v, SmoothForm.degreeOneEquiv_apply_apply_vec]
      rw [heq]
      exact (SmoothForm.degreeOneEquiv α x).continuous
    refine ⟨τ, hcont, ?_⟩
    have hform :
        (fun x : M ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          ⟨(τ x).toLinearMap.comp (ξ x).mkQ, hcont x⟩) = α.1 := by
      funext x
      ext v
      have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      exact hτ_apply x (v 0)
    rw [hform]
    exact SmoothForm.isSmoothForm α

/-- Definition 3.7: A distribution `ξ ⊂ TM` is a **co-orientable contact distribution** if
`ξ = ker η` for some global weakly contact form `η ∈ Ω¹(M)`. -/
def IsCoorientableContactDistribution
    (ξ : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  ∃ η : SmoothForm I M ℝ 1, IsWeaklyContactForm η ∧ ∀ x : M, ξ x = horizontalDist η x

theorem IsCoorientableContactDistribution.isContactDistribution
    {ξ : (x : M) → Submodule ℝ (TangentSpace I x)} (hξ : IsCoorientableContactDistribution ξ) :
    IsContactDistribution ξ := by
  obtain ⟨η, hη, hker⟩ := hξ
  have heq : ξ = horizontalDist η := funext hker
  rw [heq]
  exact hη.isContactDistribution

theorem IsCoorientableContactDistribution.isCoorientable
    {ξ : (x : M) → Submodule ℝ (TangentSpace I x)} (hξ : IsCoorientableContactDistribution ξ) :
    IsCoorientableDistribution ξ := by
  obtain ⟨η, hη, hker⟩ := hξ
  exact isCoorientable_iff_exists_ker_oneForm.2
    ⟨η, fun x ↦ hη.isContactForm.apply_ne_zero x, hker⟩

/-- Conformal rescaling of a smooth 1-form by a nowhere-vanishing smooth function preserves its
horizontal distribution `ℋ = ker η`. -/
theorem horizontalDist_funSMulₗ {η : SmoothForm I M ℝ 1} (f : C^∞⟮I, M; ℝ⟯)
    (hf₀ : ∀ x : M, f x ≠ 0) :
    horizontalDist (SmoothForm.funSMulₗ f η) = horizontalDist η := by
  funext x
  ext v
  simp only [mem_horizontalDist, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, mul_eq_zero, or_iff_right (hf₀ x)]

/-- Conformal rescaling by a nowhere-vanishing smooth function preserves
`TauCeti.SmoothForm.IsContactForm`. -/
theorem isContactForm_funSMulₗ_iff {η : SmoothForm I M ℝ 1} (f : C^∞⟮I, M; ℝ⟯)
    (hf₀ : ∀ x : M, f x ≠ 0) :
    (SmoothForm.funSMulₗ f η).IsContactForm ↔ η.IsContactForm :=
  SmoothForm.isContactForm_iff_of_eq_smul (f.contMDiff.of_le (by simp)) hf₀ fun x ↦
    congrFun (SmoothForm.coe_funSMulₗ f η) x

/-- Rescaling by a nonzero constant preserves `IsWeaklyContactForm`. -/
theorem isWeaklyContactForm_smul_iff {η : SmoothForm I M ℝ 1} {c : ℝ} (hc : c ≠ 0) :
    IsWeaklyContactForm (c • η) ↔ IsWeaklyContactForm η := by
  have hdeg : IsPointwiseDegenerate (mextDerivₗ I 1 (c • η)) ↔
      IsPointwiseDegenerate (mextDerivₗ I 1 η) := by
    simp only [isPointwiseDegenerate_iff, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
      SmoothForm.smul_toRoughForm, mextDeriv_smul, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]
  exact ⟨fun h ↦ ⟨hdeg.1 h.degenerate, (SmoothForm.isContactForm_smul_iff hc).1 h.isContactForm⟩,
    fun h ↦ ⟨hdeg.2 h.degenerate, (SmoothForm.isContactForm_smul_iff hc).2 h.isContactForm⟩⟩

end Distributions

/-! ### Section 3.3: Existence and Uniqueness of the Reeb Vector Field (Definition 3.9) -/

section ReebVectorField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Definition 3.9 (Existence and uniqueness of the Reeb vector): For a weakly contact form `η`,
at every point `x ∈ M` there exists a unique tangent vector `R ∈ T_x M` satisfying `η_x(R) = 1`
and `ι_R dη_x = 0`. -/
theorem IsWeaklyContactForm.existsUnique_reebVector {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) (x : M) :
    ∃! R : TangentSpace I x,
      η.1 x ![R] = 1 ∧ ∀ w : TangentSpace I x, mextDeriv η.1 x ![R, w] = 0 := by
  have hcompl := (isWeaklyContactForm_iff_isCompl.1 hη).2 x
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := (isPointwiseDegenerate_iff _).1 hη.degenerate x
  have hv₀V : v₀ ∈ verticalDist η x := by
    rw [mem_verticalDist]
    intro w
    simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hv₀_ker w
  have hv₀_eta : η.1 x ![v₀] ≠ 0 := by
    intro h0
    exact hv₀_ne (Submodule.disjoint_def.1 hcompl.disjoint v₀ (mem_horizontalDist.2 h0) hv₀V)
  let R : TangentSpace I x := (η.1 x ![v₀])⁻¹ • v₀
  have hR_eta : η.1 x ![R] = 1 := by
    have hsmul := map_smul (SmoothForm.degreeOneEquiv η x) (η.1 x ![v₀])⁻¹ v₀
    simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul] at hsmul
    rw [show R = (η.1 x ![v₀])⁻¹ • v₀ from rfl, hsmul, inv_mul_cancel₀ hv₀_eta]
  have hR_deta : ∀ w : TangentSpace I x, mextDeriv η.1 x ![R, w] = 0 := by
    intro w
    rw [mextDeriv_apply_smul_left, mem_verticalDist.1 hv₀V w, smul_zero]
  refine ⟨R, ⟨hR_eta, hR_deta⟩, ?_⟩
  rintro R' ⟨hR'_eta, hR'_deta⟩
  have hsubH : R' - R ∈ horizontalDist η x := by
    rw [mem_horizontalDist]
    have hsub := map_sub (SmoothForm.degreeOneEquiv η x) R' R
    simp only [SmoothForm.degreeOneEquiv_apply_apply_vec] at hsub
    rw [hsub, hR'_eta, hR_eta, sub_self]
  have hsubV : R' - R ∈ verticalDist η x := by
    rw [mem_verticalDist]
    intro w
    rw [SmoothForm.mextDeriv_eq_bilinFormAt]
    have hsub : (mextDerivₗ I 1 η).bilinFormAt x (R' - R) w =
        (mextDerivₗ I 1 η).bilinFormAt x R' w - (mextDerivₗ I 1 η).bilinFormAt x R w := by
      exact map_sub (((mextDerivₗ I 1 η).bilinFormAt x).flip w) R' R
    rw [hsub, ← SmoothForm.mextDeriv_eq_bilinFormAt, ← SmoothForm.mextDeriv_eq_bilinFormAt,
      hR'_deta w, hR_deta w, sub_self]
  exact sub_eq_zero.1 (Submodule.disjoint_def.1 hcompl.disjoint (R' - R) hsubH hsubV)

/-- Definition 3.9: The **Reeb vector field** of a smooth 1-form `η`, defined pointwise via
`Module.Dual.reebVector` (the same construction as `TauCeti.SmoothForm.reebVectorField`,
without a finite-dimensionality assumption). -/
def reebVectorField (η : SmoothForm I M ℝ 1) (x : M) : TangentSpace I x :=
  Module.Dual.reebVector (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ)
    ((mextDerivₗ I 1 η).bilinFormAt x)

theorem reebVectorField_def (η : SmoothForm I M ℝ 1) (x : M) :
    reebVectorField η x =
      Module.Dual.reebVector (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ)
        ((mextDerivₗ I 1 η).bilinFormAt x) :=
  (rfl)

/-- At every point `x`, the Reeb vector field `reebVectorField η x` of a weakly contact form
satisfies `η_x(R_x) = 1` and `ι_{R_x} dη_x = 0`. -/
theorem IsWeaklyContactForm.reebVectorField_spec {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) (x : M) :
    η.1 x ![reebVectorField η x] = 1 ∧
      ∀ w : TangentSpace I x, mextDeriv η.1 x ![reebVectorField η x, w] = 0 := by
  obtain ⟨R, ⟨hR_eta, hR_deta⟩, _⟩ := hη.existsUnique_reebVector x
  have hex : ∃ r : TangentSpace I x,
      (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ) r = 1 ∧
        ∀ w : TangentSpace I x,
          (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ) w = 0 →
            (mextDerivₗ I 1 η).bilinFormAt x r w = 0 := by
    refine ⟨R, ?_, fun w _ ↦ ?_⟩
    · simpa [SmoothForm.degreeOneEquiv_coe_apply] using hR_eta
    · rw [← SmoothForm.mextDeriv_eq_bilinFormAt]
      exact hR_deta w
  have hspec := Module.Dual.reebVector_spec_of_exists hex
  have hR_eq : reebVectorField η x = R := by
    have hnd := (weaklyNondegenerateOn_iff _ _).1
      (isWeaklyContactForm_iff_weaklyNondegenerateOn.1 hη).2 x
    have hsubH : reebVectorField η x - R ∈ horizontalDist η x := by
      rw [mem_horizontalDist]
      have h1 : η.1 x ![reebVectorField η x] = 1 := by
        simpa [reebVectorField_def, SmoothForm.degreeOneEquiv_coe_apply] using hspec.1
      have hsub := map_sub (SmoothForm.degreeOneEquiv η x) (reebVectorField η x) R
      simp only [SmoothForm.degreeOneEquiv_apply_apply_vec] at hsub
      rw [hsub, h1, hR_eta, sub_self]
    refine sub_eq_zero.1 (hnd (reebVectorField η x - R) hsubH fun w hw ↦ ?_)
    have hsub : mextDeriv η.1 x ![reebVectorField η x - R, w] =
        mextDeriv η.1 x ![reebVectorField η x, w] - mextDeriv η.1 x ![R, w] := by
      rw [SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt,
        SmoothForm.mextDeriv_eq_bilinFormAt]
      exact map_sub (((mextDerivₗ I 1 η).bilinFormAt x).flip w) (reebVectorField η x) R
    have h1 : mextDeriv η.1 x ![reebVectorField η x, w] = 0 := by
      have hw' : (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ) w = 0 := by
        simpa [SmoothForm.degreeOneEquiv_coe_apply] using mem_horizontalDist.1 hw
      rw [SmoothForm.mextDeriv_eq_bilinFormAt, reebVectorField_def]
      exact hspec.2 w hw'
    simp [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, hsub, h1, hR_deta w]
  rw [hR_eq]
  exact ⟨hR_eta, hR_deta⟩

@[simp]
theorem IsWeaklyContactForm.apply_reebVectorField {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) (x : M) :
    η.1 x ![reebVectorField η x] = 1 :=
  (hη.reebVectorField_spec x).1

@[simp]
theorem IsWeaklyContactForm.mextDeriv_reebVectorField_left {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) (x : M) (w : TangentSpace I x) :
    mextDeriv η.1 x ![reebVectorField η x, w] = 0 :=
  (hη.reebVectorField_spec x).2 w

@[simp]
theorem IsWeaklyContactForm.mextDeriv_reebVectorField_right {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) (x : M) (w : TangentSpace I x) :
    mextDeriv η.1 x ![w, reebVectorField η x] = 0 := by
  rw [mextDeriv_apply_swap, hη.mextDeriv_reebVectorField_left, neg_zero]

/-- Characterization of the Reeb vector field of a weakly contact form. -/
theorem IsWeaklyContactForm.eq_reebVectorField_iff {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) {x : M} {v : TangentSpace I x} :
    v = reebVectorField η x ↔
      η.1 x ![v] = 1 ∧ ∀ w : TangentSpace I x, mextDeriv η.1 x ![v, w] = 0 := by
  constructor
  · rintro rfl
    exact hη.reebVectorField_spec x
  · intro hv
    obtain ⟨_, _, huniq⟩ := hη.existsUnique_reebVector x
    exact (huniq v hv).trans (huniq (reebVectorField η x) (hη.reebVectorField_spec x)).symm

/-- In finite dimensions, `reebVectorField η x` coincides with `η.reebVectorField x` from
`TauCeti.Geometry.Contact.Reeb`. -/
theorem IsWeaklyContactForm.reebVectorField_eq_tauCeti [FiniteDimensional ℝ E]
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) (x : M) :
    reebVectorField η x = η.reebVectorField x :=
  (hη.isContactForm.eq_reebVectorField_iff).2 (hη.reebVectorField_spec x)

/-- For a weakly contact form `η`, the vertical distribution at `x` is the line spanned by
`reebVectorField η x`. -/
theorem IsWeaklyContactForm.verticalDist_eq_span_reebVectorField {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) (x : M) :
    verticalDist η x = ℝ ∙ reebVectorField η x := by
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_span_singleton]
    refine ⟨η.1 x ![v], ?_⟩
    have hcompl := (isWeaklyContactForm_iff_isCompl.1 hη).2 x
    have hsubH : η.1 x ![v] • reebVectorField η x - v ∈ horizontalDist η x := by
      rw [mem_horizontalDist]
      have h1 := map_sub (SmoothForm.degreeOneEquiv η x) (η.1 x ![v] • reebVectorField η x) v
      simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1
      rw [h1, hη.apply_reebVectorField, mul_one, sub_self]
    have hsubV : η.1 x ![v] • reebVectorField η x - v ∈ verticalDist η x :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem_verticalDist.2
        (hη.mextDeriv_reebVectorField_left x))) hv
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 hcompl.disjoint _ hsubH hsubV)
  · rw [Submodule.span_singleton_le_iff_mem, mem_verticalDist]
    exact hη.mextDeriv_reebVectorField_left x

end ReebVectorField

/-! ### Section 3.4: Strongly Contact Forms and Conformal Rescaling (Theorem 3.10 & Def. 3.11) -/

section StronglyContact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Theorem 3.10: For a weakly contact form `η`, `(ℋ, dη|_ℋ)` is strongly symplectic if and only
if the contact flat map `♭_x : T_x M → T_x' M` is bijective at every point `x ∈ M`. -/
theorem stronglyNondegenerate_iff_contactFlat_bijective {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) :
    StronglyNondegenerateOn (mextDerivₗ I 1 η) (horizontalDist η) ↔
      ∀ x : M, Function.Bijective (η.contactFlat x) := by
  rw [stronglyNondegenerateOn_iff]
  have hinj_flat := (isWeaklyContactForm_iff_contactFlat_injective.1 hη).2
  have hnd := (weaklyNondegenerateOn_iff _ _).1
    (isWeaklyContactForm_iff_weaklyNondegenerateOn.1 hη).2
  constructor
  · intro hstrong x
    refine ⟨hinj_flat x, fun α ↦ ?_⟩
    let R := reebVectorField η x
    obtain ⟨X, hX⟩ := (hstrong x).2 (α.comp (horizontalDist η x).subtypeL)
    refine ⟨(X : TangentSpace I x) + α R • R, ?_⟩
    ext w
    let Z : TangentSpace I x := w - η.1 x ![w] • R
    have hZ : Z ∈ horizontalDist η x := by
      rw [mem_horizontalDist]
      have h1 := map_sub (SmoothForm.degreeOneEquiv η x) w (η.1 x ![w] • R)
      simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1
      rw [show Z = w - η.1 x ![w] • R from rfl, h1, hη.apply_reebVectorField, mul_one, sub_self]
    have hw_eq : w = Z + η.1 x ![w] • R := by simp [Z]
    rw [SmoothForm.contactFlat_apply]
    have hd1 : mextDeriv η.1 x ![(X : TangentSpace I x) + α R • R, w] =
        mextDeriv η.1 x ![X.1, Z] := by
      have ha : mextDeriv η.1 x ![(X : TangentSpace I x) + α R • R, w] =
          mextDeriv η.1 x ![X.1, w] + α R * mextDeriv η.1 x ![R, w] := by
        rw [SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt,
          SmoothForm.mextDeriv_eq_bilinFormAt]
        exact (map_add (((mextDerivₗ I 1 η).bilinFormAt x).flip w) X.1 (α R • R)).trans
          (by simp [map_smul, smul_eq_mul])
      rw [ha, hη.mextDeriv_reebVectorField_left, mul_zero, add_zero]
      conv_lhs => rw [hw_eq]
      have hb : mextDeriv η.1 x ![X.1, Z + η.1 x ![w] • R] =
          mextDeriv η.1 x ![X.1, Z] + η.1 x ![w] * mextDeriv η.1 x ![X.1, R] := by
        rw [SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt,
          SmoothForm.mextDeriv_eq_bilinFormAt]
        exact (map_add ((mextDerivₗ I 1 η).bilinFormAt x X.1) Z (η.1 x ![w] • R)).trans
          (by simp [map_smul, smul_eq_mul])
      rw [hb, hη.mextDeriv_reebVectorField_right, mul_zero, add_zero]
    have hd2 : mextDeriv η.1 x ![X.1, Z] = α Z := by
      have hXZ := ContinuousLinearMap.ext_iff.1 hX ⟨Z, hZ⟩
      simpa [restrictFlat_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hXZ
    have heta : η.1 x ![(X : TangentSpace I x) + α R • R] = α R := by
      have h1 := map_add (SmoothForm.degreeOneEquiv η x) X.1 (α R • R)
      simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1
      rw [h1, mem_horizontalDist.1 X.2, hη.apply_reebVectorField, zero_add, mul_one]
    rw [hd1, hd2, heta]
    conv_rhs => rw [hw_eq]
    rw [map_add, map_smul, smul_eq_mul, mul_comm (α R)]
  · intro hbij x
    refine ⟨?_, fun β ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro v hv
      apply Subtype.ext
      refine hnd x v.1 v.2 fun w hw ↦ ?_
      have hvw := ContinuousLinearMap.ext_iff.1 hv ⟨w, hw⟩
      simpa [restrictFlat_apply] using hvw
    · let R := reebVectorField η x
      let proj : TangentSpace I x →L[ℝ] TangentSpace I x :=
        ContinuousLinearMap.id ℝ (TangentSpace I x) -
          (SmoothForm.degreeOneEquiv η x).smulRight R
      have hproj_mem : ∀ w : TangentSpace I x, proj w ∈ horizontalDist η x := fun w ↦ by
        rw [mem_horizontalDist]
        have h1 := map_sub (SmoothForm.degreeOneEquiv η x) w (η.1 x ![w] • R)
        simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1
        change η.1 x ![w - (SmoothForm.degreeOneEquiv η x w) • R] = 0
        rw [SmoothForm.degreeOneEquiv_apply_apply_vec, h1, hη.apply_reebVectorField,
          mul_one, sub_self]
      let α : StrongDual ℝ (TangentSpace I x) := β.comp (proj.codRestrict _ hproj_mem)
      obtain ⟨v, hv⟩ := (hbij x).2 α
      let Z : horizontalDist η x := ⟨proj v, hproj_mem v⟩
      refine ⟨Z, ?_⟩
      ext w
      rw [restrictFlat_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
      have hZ_deta : mextDeriv η.1 x ![Z.1, w.1] = mextDeriv η.1 x ![v, w.1] := by
        change mextDeriv η.1 x ![v - (SmoothForm.degreeOneEquiv η x v) • R, w.1] =
          mextDeriv η.1 x ![v, w.1]
        rw [SmoothForm.degreeOneEquiv_apply_apply_vec]
        have hsub : mextDeriv η.1 x ![v - η.1 x ![v] • R, w.1] =
            mextDeriv η.1 x ![v, w.1] - η.1 x ![v] * mextDeriv η.1 x ![R, w.1] := by
          rw [SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt,
            SmoothForm.mextDeriv_eq_bilinFormAt]
          exact (map_sub (((mextDerivₗ I 1 η).bilinFormAt x).flip w.1) v (η.1 x ![v] • R)).trans
            (by simp [map_smul, smul_eq_mul])
        rw [hsub, hη.mextDeriv_reebVectorField_left, mul_zero, sub_zero]
      have hflat : η.contactFlat x v w.1 = mextDeriv η.1 x ![v, w.1] := by
        rw [SmoothForm.contactFlat_apply, mem_horizontalDist.1 w.2, mul_zero, add_zero]
      have hαw : α w.1 = β w := by
        change β ⟨w.1 - (SmoothForm.degreeOneEquiv η x w.1) • R, _⟩ = β w
        congr 1
        apply Subtype.ext
        simp [SmoothForm.degreeOneEquiv_apply_apply_vec, mem_horizontalDist.1 w.2]
      rw [hZ_deta, ← hflat, hv, hαw]

/-- Definition 3.11: A smooth 1-form `η` is a strongly contact form if and only if it is weakly
contact and its contact flat map `♭_x` is bijective at every point `x ∈ M`. -/
theorem isStronglyContactForm_iff_contactFlat_bijective {η : SmoothForm I M ℝ 1} :
    IsStronglyContactForm η ↔
      IsWeaklyContactForm η ∧ ∀ x : M, Function.Bijective (η.contactFlat x) := by
  constructor
  · intro h
    exact ⟨h.toIsWeaklyContactForm,
      (stronglyNondegenerate_iff_contactFlat_bijective h.toIsWeaklyContactForm).1
        h.stronglyNondegenerate⟩
  · rintro ⟨hη, hbij⟩
    exact ⟨hη, (stronglyNondegenerate_iff_contactFlat_bijective hη).2 hbij⟩

/-- Exact characterization of when a conformal rescaling `f • η` of a weakly contact form `η`
remains a weakly contact form in infinite dimensions: `d(f η)` is pointwise degenerate iff
`df|_ℋ` lies in the range of `dη|_ℋ` at every point. -/
theorem isWeaklyContactForm_funSMulₗ_iff_exists_hor {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) (f : C^∞⟮I, M; ℝ⟯) (hf₀ : ∀ x : M, f x ≠ 0) :
    IsWeaklyContactForm (SmoothForm.funSMulₗ f η) ↔
      ∀ x : M, ∃ y ∈ horizontalDist η x,
        ∀ w ∈ horizontalDist η x, mextDeriv η.1 x ![y, w] = mvfderiv I f x w := by
  have hcf : (SmoothForm.funSMulₗ f η).IsContactForm :=
    (isContactForm_funSMulₗ_iff f hf₀).2 hη.isContactForm
  have hmd_f : ∀ x : M, MDifferentiableAt I 𝓘(ℝ, ℝ) f x := fun x ↦
    (f.contMDiff x).mdifferentiableAt (by simp)
  have hmd_η : ∀ x : M, MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (η.1 y)) x :=
    fun x ↦ η.mdifferentiableAt x
  have hformula : ∀ x v w, mextDeriv (SmoothForm.funSMulₗ f η).1 x ![v, w] =
      mvfderiv I f x v * η.1 x ![w] - mvfderiv I f x w * η.1 x ![v] +
        f x * mextDeriv η.1 x ![v, w] := fun x v w ↦ by
    rw [SmoothForm.coe_funSMulₗ]
    exact mextDeriv_fun_smul_apply (hmd_f x) (hmd_η x) v w
  constructor
  · intro hfη x
    obtain ⟨v, hv_ne, hv_ker⟩ := (isPointwiseDegenerate_iff _).1 hfη.degenerate x
    have hv_d : ∀ w, mextDeriv (SmoothForm.funSMulₗ f η).1 x ![v, w] = 0 := fun w ↦ by
      simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hv_ker w
    let R := reebVectorField η x
    have hc_ne : η.1 x ![v] ≠ 0 := by
      intro h0
      have hvH : v ∈ horizontalDist η x := mem_horizontalDist.2 h0
      have hnd := (weaklyNondegenerateOn_iff _ _).1
        (isWeaklyContactForm_iff_weaklyNondegenerateOn.1 hη).2 x
      apply hv_ne (hnd v hvH fun w hw ↦ ?_)
      have hvw := hv_d w
      rw [hformula, h0, mem_horizontalDist.1 hw, mul_zero, mul_zero, sub_zero, zero_add] at hvw
      have hd0 : mextDeriv η.1 x ![v, w] = 0 := (mul_eq_zero.1 hvw).resolve_left (hf₀ x)
      simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hd0
    let y : TangentSpace I x := (f x * (η.1 x ![v])⁻¹) • (v - η.1 x ![v] • R)
    have hyH : y ∈ horizontalDist η x := by
      have hsubH : v - η.1 x ![v] • R ∈ horizontalDist η x := by
        rw [mem_horizontalDist]
        have h1 := map_sub (SmoothForm.degreeOneEquiv η x) v (η.1 x ![v] • R)
        simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1
        rw [h1, hη.apply_reebVectorField, mul_one, sub_self]
      exact Submodule.smul_mem _ _ hsubH
    refine ⟨y, hyH, fun w hw ↦ ?_⟩
    have hvw := hv_d w
    rw [hformula, mem_horizontalDist.1 hw, mul_zero, zero_sub] at hvw
    have hd_eq : f x * mextDeriv η.1 x ![v, w] = mvfderiv I f x w * η.1 x ![v] := by linarith
    have hy_d : mextDeriv η.1 x ![y, w] =
        (f x * (η.1 x ![v])⁻¹) * mextDeriv η.1 x ![v, w] := by
      rw [mextDeriv_apply_smul_left, smul_eq_mul]
      congr 1
      have hsub : mextDeriv η.1 x ![v - η.1 x ![v] • R, w] =
          mextDeriv η.1 x ![v, w] - η.1 x ![v] * mextDeriv η.1 x ![R, w] := by
        rw [SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt,
          SmoothForm.mextDeriv_eq_bilinFormAt]
        exact (map_sub (((mextDerivₗ I 1 η).bilinFormAt x).flip w) v (η.1 x ![v] • R)).trans
          (by simp [map_smul, smul_eq_mul])
      rw [hsub, hη.mextDeriv_reebVectorField_left, mul_zero, sub_zero]
    rw [hy_d]
    have hmul : (f x * (η.1 x ![v])⁻¹) * mextDeriv η.1 x ![v, w] =
        (η.1 x ![v])⁻¹ * (f x * mextDeriv η.1 x ![v, w]) := by ring
    rw [hmul, hd_eq]
    field_simp [hc_ne]
  · intro hex
    refine ⟨(isPointwiseDegenerate_iff _).2 fun x ↦ ?_, hcf⟩
    obtain ⟨y, hyH, hy_eq⟩ := hex x
    let R := reebVectorField η x
    let v : TangentSpace I x := (f x)⁻¹ • R + (f x ^ 2)⁻¹ • y
    have hv_eta : η.1 x ![v] = (f x)⁻¹ := by
      have h1 := map_add (SmoothForm.degreeOneEquiv η x) ((f x)⁻¹ • R) ((f x ^ 2)⁻¹ • y)
      simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1
      rw [show v = (f x)⁻¹ • R + (f x ^ 2)⁻¹ • y from rfl, h1, hη.apply_reebVectorField,
        mem_horizontalDist.1 hyH, mul_one, mul_zero, add_zero]
    have hv_ne : v ≠ 0 := by
      intro h0
      have : η.1 x ![v] = 0 := by
        rw [h0, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_zero]
      rw [hv_eta] at this
      exact inv_ne_zero (hf₀ x) this
    refine ⟨v, hv_ne, fun w ↦ ?_⟩
    simp only [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
    let Z : TangentSpace I x := w - η.1 x ![w] • R
    have hZ : Z ∈ horizontalDist η x := by
      rw [mem_horizontalDist]
      have h1 := map_sub (SmoothForm.degreeOneEquiv η x) w (η.1 x ![w] • R)
      simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1
      rw [show Z = w - η.1 x ![w] • R from rfl, h1, hη.apply_reebVectorField, mul_one, sub_self]
    have hw_eq : w = Z + (η.1 x ![w] * f x) • v - (η.1 x ![w] * (f x)⁻¹) • y := by
      simp only [Z, v, smul_add, smul_smul]
      have h1 : η.1 x ![w] * f x * (f x)⁻¹ = η.1 x ![w] := by field_simp [hf₀ x]
      have h2 : η.1 x ![w] * f x * (f x ^ 2)⁻¹ = η.1 x ![w] * (f x)⁻¹ := by field_simp [hf₀ x]
      rw [h1, h2]
      abel
    have h_hor : ∀ u ∈ horizontalDist η x, mextDeriv (SmoothForm.funSMulₗ f η).1 x ![v, u] = 0 := by
      intro u hu
      rw [hformula, mem_horizontalDist.1 hu, mul_zero, zero_sub, hv_eta]
      have hdv : mextDeriv η.1 x ![v, u] = (f x ^ 2)⁻¹ * mextDeriv η.1 x ![y, u] := by
        have h1 : mextDeriv η.1 x ![v, u] =
            (f x)⁻¹ * mextDeriv η.1 x ![R, u] + (f x ^ 2)⁻¹ * mextDeriv η.1 x ![y, u] := by
          rw [SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt,
            SmoothForm.mextDeriv_eq_bilinFormAt]
          exact (map_add (((mextDerivₗ I 1 η).bilinFormAt x).flip u) ((f x)⁻¹ • R)
            ((f x ^ 2)⁻¹ • y)).trans (by simp [map_smul, smul_eq_mul])
        rw [h1, hη.mextDeriv_reebVectorField_left, mul_zero, zero_add]
      rw [hdv, hy_eq u hu]
      field_simp [hf₀ x]
      ring
    have hvv : mextDeriv (SmoothForm.funSMulₗ f η).1 x ![v, v] = 0 := by
      rw [SmoothForm.mextDeriv_eq_bilinFormAt]
      exact SmoothForm.isAlt_bilinFormAt (mextDerivₗ I 1 (SmoothForm.funSMulₗ f η)) x v
    have hZ_d := h_hor Z hZ
    have hy_d := h_hor y hyH
    have hexp : mextDeriv (SmoothForm.funSMulₗ f η).1 x ![v, w] =
        mextDeriv (SmoothForm.funSMulₗ f η).1 x ![v, Z] +
        (η.1 x ![w] * f x) * mextDeriv (SmoothForm.funSMulₗ f η).1 x ![v, v] -
        (η.1 x ![w] * (f x)⁻¹) * mextDeriv (SmoothForm.funSMulₗ f η).1 x ![v, y] := by
      conv_lhs => rw [hw_eq]
      rw [SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt,
        SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt]
      exact (map_sub ((mextDerivₗ I 1 (SmoothForm.funSMulₗ f η)).bilinFormAt x v)
        (Z + (η.1 x ![w] * f x) • v) ((η.1 x ![w] * (f x)⁻¹) • y)).trans
        (by simp [map_add, map_smul, smul_eq_mul])
    rw [hexp, hZ_d, hvv, hy_d]
    ring

/-- Conformal invariance of strongly contact forms (Definition 3.7): rescaling a strongly contact
form by any nowhere-vanishing smooth function `f : M → ℝ` yields a strongly contact form. -/
theorem isStronglyContactForm_funSMulₗ_iff {η : SmoothForm I M ℝ 1} (f : C^∞⟮I, M; ℝ⟯)
    (hf₀ : ∀ x : M, f x ≠ 0) :
    IsStronglyContactForm (SmoothForm.funSMulₗ f η) ↔ IsStronglyContactForm η := by
  have hmd_f : ∀ x : M, MDifferentiableAt I 𝓘(ℝ, ℝ) f x := fun x ↦
    (f.contMDiff x).mdifferentiableAt (by simp)
  have hmd_η : ∀ x : M, MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (η.1 y)) x :=
    fun x ↦ η.mdifferentiableAt x
  have hres_eq : ∀ (x : M) (v : horizontalDist η x) (w : horizontalDist η x),
      mextDeriv (SmoothForm.funSMulₗ f η).1 x ![v.1, w.1] = f x * mextDeriv η.1 x ![v.1, w.1] := by
    intro x v w
    rw [SmoothForm.coe_funSMulₗ, mextDeriv_fun_smul_apply (hmd_f x) (hmd_η x) v.1 w.1,
      mem_horizontalDist.1 v.2, mem_horizontalDist.1 w.2, mul_zero, mul_zero, sub_self, zero_add]
  have hstrong_iff :
      StronglyNondegenerateOn (mextDerivₗ I 1 (SmoothForm.funSMulₗ f η))
        (horizontalDist (SmoothForm.funSMulₗ f η)) ↔
      StronglyNondegenerateOn (mextDerivₗ I 1 η) (horizontalDist η) := by
    rw [horizontalDist_funSMulₗ f hf₀, stronglyNondegenerateOn_iff, stronglyNondegenerateOn_iff]
    refine forall_congr' fun x ↦ ?_
    have hmap : restrictFlat (mextDerivₗ I 1 (SmoothForm.funSMulₗ f η)) (horizontalDist η) x =
        f x • restrictFlat (mextDerivₗ I 1 η) (horizontalDist η) x := by
      ext v w
      simp only [restrictFlat_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
        LinearMap.smul_apply, smul_apply, smul_eq_mul]
      exact hres_eq x v w
    rw [hmap]
    let e := LinearEquiv.smulOfNeZero ℝ (StrongDual ℝ (horizontalDist η x)) (f x) (hf₀ x)
    have hcomp :
        ⇑(f x • restrictFlat (mextDerivₗ I 1 η) (horizontalDist η) x) =
          ⇑e ∘ ⇑(restrictFlat (mextDerivₗ I 1 η) (horizontalDist η) x) := rfl
    rw [hcomp]
    refine ⟨fun h ↦ ?_, fun h ↦ e.bijective.comp h⟩
    have h1 := e.symm.bijective.comp h
    have h2 : ⇑e.symm ∘ ⇑e ∘ ⇑(restrictFlat (mextDerivₗ I 1 η) (horizontalDist η) x) =
        ⇑(restrictFlat (mextDerivₗ I 1 η) (horizontalDist η) x) := by
      funext v
      simp
    rwa [h2] at h1
  constructor
  · intro hfη
    have hstrong : StronglyNondegenerateOn (mextDerivₗ I 1 η) (horizontalDist η) :=
      hstrong_iff.1 hfη.stronglyNondegenerate
    have hdeg_η : IsPointwiseDegenerate (mextDerivₗ I 1 η) := by
      have hfinv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (f x)⁻¹) :=
        f.contMDiff.inv₀ hf₀
      let finv : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ (f x)⁻¹, hfinv⟩
      have heq : SmoothForm.funSMulₗ finv (SmoothForm.funSMulₗ f η) = η := by
        apply Subtype.ext
        rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ]
        funext x
        change (f x)⁻¹ • (f x • η.1 x) = η.1 x
        rw [smul_smul, inv_mul_cancel₀ (hf₀ x), one_smul]
      have hwk : IsWeaklyContactForm (SmoothForm.funSMulₗ finv (SmoothForm.funSMulₗ f η)) := by
        rw [isWeaklyContactForm_funSMulₗ_iff_exists_hor hfη.toIsWeaklyContactForm finv
          (fun x ↦ inv_ne_zero (hf₀ x))]
        intro x
        obtain ⟨y, hy⟩ := ((stronglyNondegenerateOn_iff _ _).1 hfη.stronglyNondegenerate x).2
          ((mvfderiv I finv x).comp (horizontalDist (SmoothForm.funSMulₗ f η) x).subtypeL)
        refine ⟨y.1, y.2, fun w hw ↦ ?_⟩
        have hyw := ContinuousLinearMap.ext_iff.1 hy ⟨w, hw⟩
        simpa [restrictFlat_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hyw
      rw [heq] at hwk
      exact hwk.degenerate
    exact ⟨⟨hdeg_η, (isContactForm_funSMulₗ_iff f hf₀).1 hfη.isContactForm⟩, hstrong⟩
  · intro hη
    have hwk : IsWeaklyContactForm (SmoothForm.funSMulₗ f η) := by
      rw [isWeaklyContactForm_funSMulₗ_iff_exists_hor hη.toIsWeaklyContactForm f hf₀]
      intro x
      obtain ⟨y, hy⟩ := ((stronglyNondegenerateOn_iff _ _).1 hη.stronglyNondegenerate x).2
        ((mvfderiv I f x).comp (horizontalDist η x).subtypeL)
      refine ⟨y.1, y.2, fun w hw ↦ ?_⟩
      have hyw := ContinuousLinearMap.ext_iff.1 hy ⟨w, hw⟩
      simpa [restrictFlat_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hyw
    exact ⟨hwk, hstrong_iff.2 hη.stronglyNondegenerate⟩

/-- Conformal invariance of strongly contact forms for strictly positive smooth rescaling
functions `f > 0` (Definition 3.7). -/
theorem isStronglyContactForm_funSMulₗ_of_pos {η : SmoothForm I M ℝ 1}
    (hη : IsStronglyContactForm η) (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x : M, 0 < f x) :
    IsStronglyContactForm (SmoothForm.funSMulₗ f η) :=
  (isStronglyContactForm_funSMulₗ_iff f fun x ↦ ne_of_gt (hf x)).2 hη

end StronglyContact

/-! ### Section 3.5: Symplectic Orthogonal Complement (Lemma 3.13) -/

section SymplecticLinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem isAlt_swap {Ω : LinearMap.BilinForm ℝ V} (hAlt : Ω.IsAlt) (u v : V) :
    Ω u v = -Ω v u := by
  have h := hAlt (u + v)
  simp only [map_add, LinearMap.add_apply, hAlt u, hAlt v, zero_add, add_zero] at h
  linarith

private theorem isAlt_isRefl {Ω : LinearMap.BilinForm ℝ V} (hAlt : Ω.IsAlt) : Ω.IsRefl :=
  fun u v huv ↦ by rw [isAlt_swap hAlt, huv, neg_zero]

/-- The symplectic orthogonal complement `W^{⊥_Ω} = { v ∈ V | ∀ w ∈ W, Ω(v, w) = 0 }`. -/
def symplecticOrthogonal (Ω : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) : Submodule ℝ V where
  carrier := { v : V | ∀ w ∈ W, Ω v w = 0 }
  add_mem' {u v} hu hv w hw := by rw [map_add, LinearMap.add_apply, hu w hw, hv w hw, add_zero]
  zero_mem' w _ := by simp
  smul_mem' c {v} hv w hw := by rw [map_smul, LinearMap.smul_apply, hv w hw, smul_zero]

@[simp]
theorem mem_symplecticOrthogonal {Ω : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} {v : V} :
    v ∈ symplecticOrthogonal Ω W ↔ ∀ w ∈ W, Ω v w = 0 :=
  Iff.rfl

/-- For an alternating bilinear form `Ω`, `symplecticOrthogonal Ω W` coincides with
`LinearMap.BilinForm.orthogonal Ω W`. -/
theorem symplecticOrthogonal_eq_orthogonal {Ω : LinearMap.BilinForm ℝ V} (hAlt : Ω.IsAlt)
    (W : Submodule ℝ V) :
    symplecticOrthogonal Ω W = LinearMap.BilinForm.orthogonal Ω W := by
  ext v
  rw [mem_symplecticOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff]
  refine forall₂_congr fun w _ ↦ ?_
  rw [isAlt_swap hAlt w v, neg_eq_zero]

/-- Lemma 3.13: Let `(V, Ω)` be a weakly symplectic real vector space (`Ω` alternating and
non-degenerate), and let `W ≤ V` be a finite-dimensional subspace on which `Ω|_W` is weakly
non-degenerate. Then `V = W ⊕ W^{⊥_Ω}` and `Ω|_{W^{⊥_Ω}}` is weakly non-degenerate. -/
theorem symplectic_orthogonal_compl_and_weaklySymplectic {Ω : LinearMap.BilinForm ℝ V}
    (hAlt : Ω.IsAlt) (hnd : Ω.Nondegenerate) (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (hWnd : (Ω.restrict W).Nondegenerate) :
    IsCompl W (symplecticOrthogonal Ω W) ∧
      (Ω.restrict (symplecticOrthogonal Ω W)).Nondegenerate := by
  rw [symplecticOrthogonal_eq_orthogonal hAlt W]
  have hflip_inj : Function.Injective (Ω.flip.restrict W) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply hWnd.1 x
    intro y
    have hy := congrArg (fun f : Module.Dual ℝ W ↦ f y) hx
    simp only [LinearMap.BilinForm.restrict_apply, LinearMap.zero_apply] at hy ⊢
    change Ω y.1 x.1 = 0 at hy
    rwa [isAlt_swap hAlt y.1 x.1, neg_eq_zero] at hy
  have hflip_bij : Function.Bijective (Ω.flip.restrict W) :=
    ⟨hflip_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq.symm)).1 hflip_inj⟩
  have hcompl : IsCompl W (LinearMap.BilinForm.orthogonal Ω W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_flip_restrict_bijective Ω W hflip_bij
  exact ⟨hcompl, LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl
    (isAlt_isRefl hAlt) hnd hcompl⟩

end SymplecticLinearAlgebra

/-! ### Section 3.6: Non-Vanishing of `η ∧ (dη)^k` in Infinite Dimensions (Theorem 3.12) -/

section InfiniteDimensionalWedge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The `(1 + 2k)`-form `η ∧ (dη)^k` associated to a smooth 1-form `η`. -/
def contactTopForm (η : SmoothForm I M ℝ 1) (k : ℕ) : SmoothForm I M ℝ (1 + 2 * k) :=
  SmoothForm.wedge η ((mextDerivₗ I 1 η).wedgePow k)

theorem contactTopForm_def (η : SmoothForm I M ℝ 1) (k : ℕ) :
    contactTopForm η k = SmoothForm.wedge η ((mextDerivₗ I 1 η).wedgePow k) :=
  (rfl)

@[simp]
theorem contactTopForm_apply (η : SmoothForm I M ℝ 1) (k : ℕ) (x : M) :
    (contactTopForm η k).1 x =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (η.1 x) ((mextDeriv η.1 x).wedgePow k) := by
  rw [contactTopForm, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    SmoothForm.wedgePow_apply, mextDerivₗ_apply]

/-- Inductive construction of a symplectic `2k`-tuple in an infinite-dimensional weakly symplectic
vector space `(V, Ω)`, using Lemma 3.13. -/
private theorem exists_symplectic_family_of_not_finiteDimensional {V : Type*}
    [AddCommGroup V] [Module ℝ V] (hinf : ¬ FiniteDimensional ℝ V)
    {Ω : LinearMap.BilinForm ℝ V} (hAlt : Ω.IsAlt) (hnd : Ω.Nondegenerate) (k : ℕ) :
    ∃ b : Fin k × Fin 2 → V,
      (∀ i j, Ω (b (i, 0)) (b (j, 0)) = 0) ∧
      (∀ i j, Ω (b (i, 1)) (b (j, 1)) = 0) ∧
      (∀ i j, Ω (b (i, 0)) (b (j, 1)) = if i = j then 1 else 0) := by
  induction k with
  | zero =>
    exact ⟨fun p ↦ Fin.elim0 p.1, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨b, h₀₀, h₁₁, h₀₁⟩ := ih
    let W : Submodule ℝ V := Submodule.span ℝ (Set.range b)
    have hfinW : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    have hW_sepL : (Ω.restrict W).SeparatingLeft := by
      intro w hw
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 w.2
      have hczero : ∀ p : Fin k × Fin 2, c p = 0 := by
        rintro ⟨i, j⟩
        fin_cases j
        · have h1 : Ω w.1 (b (i, 1)) = 0 := by
            simpa [LinearMap.BilinForm.restrict_apply] using
              hw ⟨b (i, 1), Submodule.subset_span (Set.mem_range_self (i, 1))⟩
          rw [← hc, map_sum, LinearMap.sum_apply, Fintype.sum_prod_type] at h1
          simp only [Fin.sum_univ_two, map_smul, LinearMap.smul_apply, smul_eq_mul, h₀₁, h₁₁,
            mul_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            at h1
          exact h1
        · have h1 : Ω w.1 (b (i, 0)) = 0 := by
            simpa [LinearMap.BilinForm.restrict_apply] using
              hw ⟨b (i, 0), Submodule.subset_span (Set.mem_range_self (i, 0))⟩
          rw [← hc, map_sum, LinearMap.sum_apply, Fintype.sum_prod_type] at h1
          have h₁₀ : ∀ r s : Fin k, Ω (b (r, 1)) (b (s, 0)) = if r = s then -1 else 0 := by
            intro r s
            rw [isAlt_swap hAlt, h₀₁ s r]
            split_ifs with hrs hsr <;> simp_all
          simp only [Fin.sum_univ_two, map_smul, LinearMap.smul_apply, smul_eq_mul, h₀₀, h₁₀,
            mul_zero, zero_add, mul_ite, mul_neg, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, neg_eq_zero] at h1
          exact h1
      apply Subtype.ext
      rw [← hc]
      simp [hczero]
    have hWnd : (Ω.restrict W).Nondegenerate :=
      ⟨hW_sepL, fun w hw ↦ hW_sepL w fun u ↦ by
        have h := hw u
        simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at h ⊢
        rwa [isAlt_swap hAlt w.1 u.1, neg_eq_zero]⟩
    obtain ⟨hcompl, horth_nd⟩ :=
      symplectic_orthogonal_compl_and_weaklySymplectic hAlt hnd W hWnd
    have horth_ne_bot : symplecticOrthogonal Ω W ≠ ⊥ := by
      intro hbot
      have htop : W = ⊤ := by
        have hsup := hcompl.sup_eq_top
        rw [hbot, sup_bot_eq] at hsup
        exact hsup
      apply hinf
      exact (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ W htop.symm)).symm.finiteDimensional
    obtain ⟨e₀, he₀_mem, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    have hex_f : ∃ f₀ ∈ symplecticOrthogonal Ω W, Ω e₀ f₀ ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : (⟨e₀, he₀_mem⟩ : symplecticOrthogonal Ω W) = 0 :=
        horth_nd.1 ⟨e₀, he₀_mem⟩ fun y ↦ h y.1 y.2
      exact he₀_ne (congrArg Subtype.val h0)
    obtain ⟨f₀, hf₀_mem, hef_ne⟩ := hex_f
    let f₁ : V := (Ω e₀ f₀)⁻¹ • f₀
    have hf₁_mem : f₁ ∈ symplecticOrthogonal Ω W := Submodule.smul_mem _ _ hf₀_mem
    have hef₁ : Ω e₀ f₁ = 1 := by
      simp only [f₁, map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hef_ne
    have he₀_orth : ∀ p : Fin k × Fin 2, Ω e₀ (b p) = 0 := fun p ↦
      (mem_symplecticOrthogonal.1 he₀_mem) (b p) (Submodule.subset_span (Set.mem_range_self p))
    have hf₁_orth : ∀ p : Fin k × Fin 2, Ω f₁ (b p) = 0 := fun p ↦
      (mem_symplecticOrthogonal.1 hf₁_mem) (b p) (Submodule.subset_span (Set.mem_range_self p))
    let b' : Fin (k + 1) × Fin 2 → V := fun p ↦
      Fin.cases (if p.2 = 0 then e₀ else f₁) (fun i ↦ b (i, p.2)) p.1
    refine ⟨b', ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simpa [b'] using hAlt e₀
        · simpa [b'] using he₀_orth (j', 0)
      · rw [show b' (i'.succ, 0) = b (i', 0) by rfl, show b' (0, 0) = e₀ by rfl,
          isAlt_swap hAlt, he₀_orth (i', 0), neg_zero]
      · exact h₀₀ i' j'
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simpa [b'] using hAlt f₁
        · simpa [b'] using hf₁_orth (j', 1)
      · rw [show b' (i'.succ, 1) = b (i', 1) by rfl, show b' (0, 1) = f₁ by rfl,
          isAlt_swap hAlt, hf₁_orth (i', 1), neg_zero]
      · exact h₁₁ i' j'
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simpa [b'] using hef₁
        · simp [b', he₀_orth (j', 1), (Fin.succ_ne_zero j').symm]
      · simp only [Fin.succ_ne_zero, ↓reduceIte]
        rw [show b' (i'.succ, 0) = b (i', 0) by rfl, show b' (0, 1) = f₁ by rfl,
          isAlt_swap hAlt, hf₁_orth (i', 0), neg_zero]
      · simpa [b'] using h₀₁ i' j'

/-- Pointwise Reeb contraction of `η ∧ (dη)^k` in arbitrary (possibly infinite) dimension. -/
private theorem contactTopForm_apply_reebVectorField_vecCons {η : SmoothForm I M ℝ 1}
    (hη : IsWeaklyContactForm η) (k : ℕ) (x : M) (w : Fin (2 * k) → TangentSpace I x) :
    (contactTopForm η k).1 x
        (Matrix.vecCons (reebVectorField η x) w ∘ Fin.cast (Nat.add_comm 1 (2 * k))) =
      ((mextDeriv η.1 x).wedgePow k) w := by
  rw [contactTopForm_apply]
  cases k with
  | zero =>
    have h0 : Matrix.vecCons (reebVectorField η x) w ∘ Fin.cast (Nat.add_comm 1 0) =
        ![reebVectorField η x] := by ext i; fin_cases i; rfl
    rw [h0, ContinuousAlternatingMap.pairedWedge_apply_zero_right,
      ContinuousLinearMap.mul_apply', hη.apply_reebVectorField, one_mul,
      ContinuousAlternatingMap.wedgePow_zero_apply, ContinuousAlternatingMap.wedgePow_zero_apply]
  | succ m =>
    have hcons : Matrix.vecCons (reebVectorField η x) w ∘ Fin.cast (Nat.add_comm 1 (2 * (m + 1))) =
        Matrix.vecCons (reebVectorField η x)
          (w ∘ Fin.cast (show 1 + (2 * m + 1) = 2 * (m + 1) by omega)) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Function.comp_apply]
        have hj : Fin.cast (Nat.add_comm 1 (2 * (m + 1))) j.succ =
            (Fin.cast (show 1 + (2 * m + 1) = 2 * (m + 1) by omega) j).succ :=
          Fin.ext (by simp)
        rw [hj, Matrix.cons_val_succ, Matrix.cons_val_succ]
        rfl
    rw [hcons, ← ContinuousAlternatingMap.curryLeftTopological_apply_apply (n := 1 + (2 * m + 1)),
      ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 0) (l := 2 * m + 1),
      ContinuousAlternatingMap.curryLeftTopological_wedgePow_succ_eq_zero (mextDeriv η.1 x) m
        (hη.mextDeriv_reebVectorField_left x),
      ContinuousAlternatingMap.pairedWedge_zero_right, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, smul_zero, add_zero, ContinuousAlternatingMap.pairedWedge_apply_zero_left,
      ContinuousLinearMap.mul_apply']
    have h0 : ContinuousAlternatingMap.curryLeftTopological (n := 0) (η.1 x)
        (reebVectorField η x) 0 = 1 := by
      rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
      have hv : Matrix.vecCons (reebVectorField η x) (0 : Fin 0 → TangentSpace I x) =
          ![reebVectorField η x] := by ext i; fin_cases i; rfl
      rw [hv, hη.apply_reebVectorField]
    rw [h0, one_mul]
    congr 1

/-- Theorem 3.12 (Pointwise form): On an infinite-dimensional weakly contact manifold `(M, η)`,
for every `k : ℕ` and every `p ∈ M`, `(η ∧ (dη)^k)_p ≠ 0`. -/
theorem contactTopForm_apply_ne_zero_of_infiniteDimensional (hinf : ¬ FiniteDimensional ℝ E)
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) (k : ℕ) (p : M) :
    (contactTopForm η k).1 p ≠ 0 := by
  have hH_inf : ¬ FiniteDimensional ℝ (horizontalDist η p) := by
    intro hfinH
    have hfinQ : Module.Finite ℝ (TangentSpace I p ⧸ horizontalDist η p) :=
      (quotHorizontalEquivReal (hη.isContactForm.apply_ne_zero p)).symm.finiteDimensional
    exact hinf (@Module.Finite.of_submodule_quotient ℝ (TangentSpace I p) _ _ _
      (horizontalDist η p) hfinH hfinQ)
  let Ω : LinearMap.BilinForm ℝ (horizontalDist η p) :=
    ((mextDerivₗ I 1 η).bilinFormAt p).restrict (horizontalDist η p)
  have hAlt : Ω.IsAlt := fun v ↦ SmoothForm.isAlt_bilinFormAt (mextDerivₗ I 1 η) p v.1
  have hSepL : Ω.SeparatingLeft := by
    intro v hv
    apply Subtype.ext
    refine (weaklyNondegenerateOn_iff _ _).1
      (isWeaklyContactForm_iff_weaklyNondegenerateOn.1 hη).2 p v.1 v.2 fun w hw ↦ ?_
    simpa [Ω, LinearMap.BilinForm.restrict_apply, SmoothForm.bilinFormAt_apply] using
      hv ⟨w, hw⟩
  have hnd : Ω.Nondegenerate :=
    ⟨hSepL, fun v hv ↦ hSepL v fun w ↦ by
      have h := hv w
      rwa [isAlt_swap hAlt v w, neg_eq_zero]⟩
  obtain ⟨b, h₀₀, _, h₀₁⟩ :=
    exists_symplectic_family_of_not_finiteDimensional hH_inf hAlt hnd k
  let bT : Fin k × Fin 2 → TangentSpace I p := fun q ↦ (b q).1
  let w : Fin (2 * k) → TangentSpace I p :=
    fun r ↦ bT (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 k) r))
  have hval : (contactTopForm η k).1 p
      (Matrix.vecCons (reebVectorField η p) w ∘ Fin.cast (Nat.add_comm 1 (2 * k))) =
      (k.factorial : ℝ) := by
    rw [contactTopForm_apply_reebVectorField_vecCons hη k p w]
    refine ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv (mextDeriv η.1 p) bT ?_ ?_
    · intro i j
      rw [SmoothForm.mextDeriv_eq_bilinFormAt]
      exact h₀₀ i j
    · intro i j
      rw [SmoothForm.mextDeriv_eq_bilinFormAt]
      exact h₀₁ i j
  intro hzero
  rw [hzero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hval
  exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k) hval.symm

/-- Theorem 3.12: If `(M, η)` is a nonempty infinite-dimensional weakly contact manifold, then
`η ∧ (dη)^k ≠ 0` for all `k : ℕ`. -/
theorem wedge_extDeriv_pow_ne_zero_of_infiniteDimensional [Nonempty M]
    (hinf : ¬ FiniteDimensional ℝ E) {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η)
    (k : ℕ) :
    contactTopForm η k ≠ 0 := by
  obtain ⟨p⟩ := ‹Nonempty M›
  intro hzero
  have hp : (contactTopForm η k).1 p = 0 := by rw [hzero]; rfl
  exact contactTopForm_apply_ne_zero_of_infiniteDimensional hinf hη k p hp

end InfiniteDimensionalWedge

/-! ### Section 3.7: Involutivity of `ℋ ∩ 𝒱` (Lemma 3.14) -/

section Involutivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Lemma 3.14: For any smooth 1-form `η ∈ Ω¹(M)`, the intersection distribution
`ℋ ∩ 𝒱 = ker η ∩ ker dη` is involutive: the Lie bracket of any two smooth vector fields taking
values in `ℋ ∩ 𝒱` again takes values in `ℋ ∩ 𝒱`. -/
theorem horizontal_inter_vertical_involutive (η : SmoothForm I M ℝ 1)
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hX_mem : ∀ x : M, X x ∈ horizontalDist η x ⊓ verticalDist η x)
    (hY_mem : ∀ x : M, Y x ∈ horizontalDist η x ⊓ verticalDist η x) :
    ∀ x : M, VectorField.mlieBracket I X Y x ∈ horizontalDist η x ⊓ verticalDist η x := by
  intro x
  have hX_md : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x :=
    (hX x).mdifferentiableAt (by simp)
  have hY_md : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x :=
    (hY x).mdifferentiableAt (by simp)
  have hηX : (fun y : M ↦ η.1 y ![X y]) = 0 := funext fun y ↦ mem_horizontalDist.1 (hX_mem y).1
  have hηY : (fun y : M ↦ η.1 y ![Y y]) = 0 := funext fun y ↦ mem_horizontalDist.1 (hY_mem y).1
  have hmvf0 : ∀ v : TangentSpace I x, mvfderiv I (0 : M → ℝ) x v = 0 := fun v ↦ by
    rw [mvfderiv, show (0 : M → ℝ) = fun _ ↦ (0 : ℝ) from rfl, mfderiv_const]
    rfl
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [mem_horizontalDist]
    have h1 := SmoothForm.mextDeriv_apply_one (φ := η) hX_md hY_md
    have h0 : mextDeriv η.1 x ![X x, Y x] = 0 := mem_verticalDist.1 (hX_mem x).2 (Y x)
    rw [h0, hηX, hηY, hmvf0, hmvf0] at h1
    linarith
  · rw [mem_verticalDist]
    intro w
    let u : E := w
    let Z : (y : M) → TangentSpace I y := fun y ↦ (trivializationAt E (TangentSpace I) x).symm y u
    have hZ_md : MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x :=
      TangentBundle.mdifferentiableAt_trivializationAt_symm_apply x u
    have hZx : Z x = w := TangentBundle.trivializationAt_symm_apply_self x u
    have h2 := SmoothForm.mextDeriv_apply_two (φ := mextDerivₗ I 1 η) hX_md hY_md hZ_md
    have hdd : mextDeriv (mextDerivₗ I 1 η).1 x ![X x, Y x, Z x] = 0 := by
      rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv η]
      rfl
    have hYZ : (fun y : M ↦ (mextDerivₗ I 1 η).1 y ![Y y, Z y]) = 0 :=
      funext fun y ↦ by
        rw [mextDerivₗ_apply]
        exact mem_verticalDist.1 (hY_mem y).2 (Z y)
    have hXZ : (fun y : M ↦ (mextDerivₗ I 1 η).1 y ![X y, Z y]) = 0 :=
      funext fun y ↦ by
        rw [mextDerivₗ_apply]
        exact mem_verticalDist.1 (hX_mem y).2 (Z y)
    have hXY : (fun y : M ↦ (mextDerivₗ I 1 η).1 y ![X y, Y y]) = 0 :=
      funext fun y ↦ by
        rw [mextDerivₗ_apply]
        exact mem_verticalDist.1 (hX_mem y).2 (Y y)
    have htermY : (mextDerivₗ I 1 η).1 x ![VectorField.mlieBracket I X Z x, Y x] = 0 := by
      rw [mextDerivₗ_apply, mextDeriv_apply_swap, mem_verticalDist.1 (hY_mem x).2, neg_zero]
    have htermX : (mextDerivₗ I 1 η).1 x ![VectorField.mlieBracket I Y Z x, X x] = 0 := by
      rw [mextDerivₗ_apply, mextDeriv_apply_swap, mem_verticalDist.1 (hX_mem x).2, neg_zero]
    rw [hdd, hYZ, hXZ, hXY, hmvf0, hmvf0, hmvf0, htermY, htermX, hZx, mextDerivₗ_apply] at h2
    linarith

end Involutivity

end Papers.arxiv_2512_15389
