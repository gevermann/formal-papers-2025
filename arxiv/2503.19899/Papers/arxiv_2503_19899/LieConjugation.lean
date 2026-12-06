module
/- Source paper attribution (adapted work):
   Title: Observability on the classes of non-nilpotent solvable three-dimensional Lie groups
   Creators: Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   Source: arXiv:2503.19899v1 (2025-03-25), https://arxiv.org/abs/2503.19899
   Copyright: Copyright © 2025 Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2503_19899.LieObservability

/-!
# Kernel Invariance, $\pi$-Conjugation Invariance, and One-Dimensional Lie Group Benchmarks

This module formalizes Remark 2.5, Equation (2.1),
Proposition 2.6, and Corollary 2.7 of Ayala, Cavalheiro, and Santana
(`arXiv:2503.19899v1`), establishing invariance of local and global observability under equal
homomorphism kernels and under $\pi$-conjugation of linear flows, together with one-dimensional
benchmarks on `Multiplicative ℝ` modulo `ℤ` separating local observability from global
observability.

## Main declarations

* `LinearFlow.indistinguishableSubgroup_eq_of_ker_eq`,
  `LinearFlow.fixedSubgroup_inf_eq_of_ker_eq`,
  `LinearFlow.isObservable_ker_iff_of_ker_eq`,
  `LinearFlow.isLocallyObservable_ker_iff_of_ker_eq`: kernel invariance of observability.
* `IsPiConjugated`, `isPiConjugated_def`, `isPiConjugated_iff`, `isPiConjugated_iff_symm`,
  `IsPiConjugated.symm`, `map_indistinguishableSubgroup_ker_of_isPiConjugated`,
  `map_forwardIndistinguishableSubgroup_ker_of_isPiConjugated`,
  `map_fixedSubgroup_of_isPiConjugated`, `isObservable_ker_iff_of_isPiConjugated`,
  `isLocallyObservable_ker_iff_of_isPiConjugated`,
  `discreteTopology_indistinguishableSubgroup_ker_iff_of_isPiConjugated`,
  `fixedSubgroup_inf_ker_eq_bot_iff_of_isPiConjugated`: $\pi$-conjugation of linear flows
  and invariance of observability, discreteness of $I$, and triviality of
  $\mathrm{Fix}(\varphi) \cap K$.
* `RealLineLieGroup`, `integerLatticeSubgroup`,
  `isLocallyObservable_and_not_isObservable_trivial_integerLatticeSubgroup`,
  `realLineScalingFlow`, `isObservable_realLineScalingFlow_integerLatticeSubgroup`:
  one-dimensional Lie group benchmarks separating local and global observability.

## Source correspondence

* Section 2, Remark 2.5 (lines 224–227):
  `LinearFlow.isObservable_ker_iff_of_ker_eq`,
  `LinearFlow.isLocallyObservable_ker_iff_of_ker_eq`.
* Section 2, Equation (2.1), Proposition 2.6, and
  Corollary 2.7 (lines 229–291): `IsPiConjugated`, `isPiConjugated_iff_symm`,
  `map_indistinguishableSubgroup_ker_of_isPiConjugated`,
  `isObservable_ker_iff_of_isPiConjugated`,
  `isLocallyObservable_ker_iff_of_isPiConjugated`,
  `discreteTopology_indistinguishableSubgroup_ker_iff_of_isPiConjugated`,
  `fixedSubgroup_inf_ker_eq_bot_iff_of_isPiConjugated`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_19899

open Filter Function LieGroup Manifold MulOpposite Set
open scoped ContDiff Manifold Pointwise Topology

noncomputable section

/-! ### Kernel invariance and conjugation invariance -/

section ConjugationInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- Equal subgroups produce identical indistinguishability subgroups. -/
theorem LinearFlow.indistinguishableSubgroup_eq_of_ker_eq (φ : LinearFlow I G)
    {H₁ H₂ : Type*} [Group H₁] [Group H₂] (h₁ : G →* H₁) (h₂ : G →* H₂)
    (hker : h₁.ker = h₂.ker) :
    φ.indistinguishableSubgroup h₁.ker = φ.indistinguishableSubgroup h₂.ker := by rw [hker]

/-- Equal homomorphism kernels yield identical intersections with `Fix(φ)`. -/
theorem LinearFlow.fixedSubgroup_inf_eq_of_ker_eq (φ : LinearFlow I G)
    {H₁ H₂ : Type*} [Group H₁] [Group H₂] (h₁ : G →* H₁) (h₂ : G →* H₂)
    (hker : h₁.ker = h₂.ker) :
    φ.fixedSubgroup ⊓ h₁.ker = φ.fixedSubgroup ⊓ h₂.ker := by rw [hker]

/-- Two homomorphisms with the same kernel induce equivalent global observability problems. -/
theorem LinearFlow.isObservable_ker_iff_of_ker_eq (φ : LinearFlow I G)
    {H₁ H₂ : Type*} [Group H₁] [Group H₂] (h₁ : G →* H₁) (h₂ : G →* H₂)
    (hker : h₁.ker = h₂.ker) :
    φ.IsObservable h₁.ker ↔ φ.IsObservable h₂.ker := by rw [hker]

/-- Two homomorphisms with the same kernel induce equivalent local observability problems. -/
theorem LinearFlow.isLocallyObservable_ker_iff_of_ker_eq (φ : LinearFlow I G)
    {H₁ H₂ : Type*} [Group H₁] [Group H₂] (h₁ : G →* H₁) (h₂ : G →* H₂)
    (hker : h₁.ker = h₂.ker) :
    φ.IsLocallyObservable h₁.ker ↔ φ.IsLocallyObservable h₂.ker := by rw [hker]

/-- Two linear flows `φ` and `ψ` on `G` are `π`-conjugated by a topological group automorphism
`π : G ≃ₜ* G` if `π (φ t x) = ψ t (π x)` for every `t ∈ ℝ` and `x ∈ G`. -/
def IsPiConjugated (π : G ≃ₜ* G) (φ ψ : LinearFlow I G) : Prop :=
  ∀ (t : ℝ) (x : G), π (φ t x) = ψ t (π x)

theorem isPiConjugated_def (π : G ≃ₜ* G) (φ ψ : LinearFlow I G) :
    IsPiConjugated π φ ψ = ∀ (t : ℝ) (x : G), π (φ t x) = ψ t (π x) := by rfl

@[grind =]
theorem isPiConjugated_iff (π : G ≃ₜ* G) (φ ψ : LinearFlow I G) :
    IsPiConjugated π φ ψ ↔ ∀ (t : ℝ) (x : G), π (φ t x) = ψ t (π x) := Iff.rfl

/-- Symmetry of `π`-conjugation: `π ∘ φ_t = ψ_t ∘ π` is equivalent to
`φ_t ∘ π⁻¹ = π⁻¹ ∘ ψ_t`. -/
theorem isPiConjugated_iff_symm (π : G ≃ₜ* G) (φ ψ : LinearFlow I G) :
    IsPiConjugated π φ ψ ↔ ∀ (t : ℝ) (x : G), φ t (π.symm x) = π.symm (ψ t x) := by
  constructor
  · intro h t x
    apply π.injective
    rw [π.apply_symm_apply, h t (π.symm x), π.apply_symm_apply]
  · intro h t x
    have h1 := congrArg π (h t (π x))
    rwa [π.symm_apply_apply, π.apply_symm_apply] at h1

/-- If `φ` and `ψ` are `π`-conjugated, then `ψ` and `φ` are `π.symm`-conjugated. -/
theorem IsPiConjugated.symm {π : G ≃ₜ* G} {φ ψ : LinearFlow I G}
    (hconj : IsPiConjugated π φ ψ) : IsPiConjugated π.symm ψ φ :=
  fun t x ↦ ((isPiConjugated_iff_symm π φ ψ).mp hconj t x).symm

/-- A `π`-conjugation maps the indistinguishability subgroup of `φ` for `ker h` onto the
indistinguishability subgroup of `ψ` for `ker (h ∘ π⁻¹)`. -/
theorem map_indistinguishableSubgroup_ker_of_isPiConjugated
    (π : G ≃ₜ* G) {φ ψ : LinearFlow I G} (hconj : IsPiConjugated π φ ψ)
    {H' : Type*} [Group H'] (h : G →* H') :
    (φ.indistinguishableSubgroup h.ker).map π.toMonoidHom =
      ψ.indistinguishableSubgroup (h.comp π.symm.toMonoidHom).ker := by
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [LinearFlow.mem_indistinguishableSubgroup]
    intro t
    change h (π.symm (ψ t (π x))) = 1
    rw [← hconj t x, π.symm_apply_apply]
    exact (φ.mem_indistinguishableSubgroup _).mp hx t
  · intro hy
    refine ⟨π.symm y, (LinearFlow.mem_indistinguishableSubgroup _ _).mpr fun t ↦ ?_,
      π.apply_symm_apply y⟩
    have hyt : h (π.symm (ψ t y)) = 1 := (ψ.mem_indistinguishableSubgroup _).mp hy t
    change h (φ t (π.symm y)) = 1
    rwa [(isPiConjugated_iff_symm π φ ψ).mp hconj t y]

/-- A `π`-conjugation maps the forward indistinguishability subgroup of `φ` for `ker h` onto that
of `ψ` for `ker (h ∘ π⁻¹)`. -/
theorem map_forwardIndistinguishableSubgroup_ker_of_isPiConjugated
    (π : G ≃ₜ* G) {φ ψ : LinearFlow I G} (hconj : IsPiConjugated π φ ψ)
    {H' : Type*} [Group H'] (h : G →* H') :
    (φ.forwardIndistinguishableSubgroup h.ker).map π.toMonoidHom =
      ψ.forwardIndistinguishableSubgroup (h.comp π.symm.toMonoidHom).ker := by
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [LinearFlow.mem_forwardIndistinguishableSubgroup]
    intro t ht
    change h (π.symm (ψ t (π x))) = 1
    rw [← hconj t x, π.symm_apply_apply]
    exact (φ.mem_forwardIndistinguishableSubgroup _).mp hx t ht
  · intro hy
    refine ⟨π.symm y, (LinearFlow.mem_forwardIndistinguishableSubgroup _ _).mpr fun t ht ↦ ?_,
      π.apply_symm_apply y⟩
    have hyt : h (π.symm (ψ t y)) = 1 :=
      (ψ.mem_forwardIndistinguishableSubgroup _).mp hy t ht
    change h (φ t (π.symm y)) = 1
    rwa [(isPiConjugated_iff_symm π φ ψ).mp hconj t y]

/-- A `π`-conjugation maps `Fix(φ)` onto `Fix(ψ)`. -/
theorem map_fixedSubgroup_of_isPiConjugated
    (π : G ≃ₜ* G) {φ ψ : LinearFlow I G} (hconj : IsPiConjugated π φ ψ) :
    φ.fixedSubgroup.map π.toMonoidHom = ψ.fixedSubgroup := by
  ext y
  rw [Subgroup.mem_map]
  refine ⟨?_, fun hy ↦ ⟨π.symm y, (LinearFlow.mem_fixedSubgroup _).mpr fun t ↦ ?_,
    π.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [LinearFlow.mem_fixedSubgroup]
    intro t
    change ψ t (π x) = π x
    rw [← hconj t x, (φ.mem_fixedSubgroup).mp hx t]
  · rw [(isPiConjugated_iff_symm π φ ψ).mp hconj t y, (ψ.mem_fixedSubgroup).mp hy t]

/-- Under a `π`-conjugation between `φ` and `ψ`, `(φ, cosetProj (ker h))` is globally observable if
and only if `(ψ, cosetProj (ker (h ∘ π⁻¹)))` is globally observable. -/
theorem isObservable_ker_iff_of_isPiConjugated
    (π : G ≃ₜ* G) {φ ψ : LinearFlow I G} (hconj : IsPiConjugated π φ ψ)
    {H' : Type*} [Group H'] (h : G →* H') :
    φ.IsObservable h.ker ↔ ψ.IsObservable (h.comp π.symm.toMonoidHom).ker := by
  rw [φ.isObservable_iff_forwardIndistinguishableSubgroup_eq_bot,
    ψ.isObservable_iff_forwardIndistinguishableSubgroup_eq_bot,
    ← map_forwardIndistinguishableSubgroup_ker_of_isPiConjugated π hconj h]
  exact (Subgroup.map_eq_bot_iff_of_injective _ π.injective).symm

/-- Under a `π`-conjugation between `φ` and `ψ`, `(φ, cosetProj (ker h))` is locally observable if
and only if `(ψ, cosetProj (ker (h ∘ π⁻¹)))` is locally observable. -/
theorem isLocallyObservable_ker_iff_of_isPiConjugated
    (π : G ≃ₜ* G) {φ ψ : LinearFlow I G} (hconj : IsPiConjugated π φ ψ)
    {H' : Type*} [Group H'] (h : G →* H') :
    φ.IsLocallyObservable h.ker ↔ ψ.IsLocallyObservable (h.comp π.symm.toMonoidHom).ker := by
  have forward {π' : G ≃ₜ* G} {φ' ψ' : LinearFlow I G} (hc : IsPiConjugated π' φ' ψ')
      (f : G →* H') (hloc : φ'.IsLocallyObservable f.ker) :
      ψ'.IsLocallyObservable (f.comp π'.symm.toMonoidHom).ker := by
    rw [LinearFlow.isLocallyObservable_iff] at hloc ⊢
    intro y₁
    obtain ⟨U, hU, hsep⟩ := (φ'.isLocallyObservableAt_iff f.ker (π'.symm y₁)).mp
      (hloc (π'.symm y₁))
    refine (ψ'.isLocallyObservableAt_iff _ y₁).mpr ⟨π'.symm ⁻¹' U,
      π'.symm.continuous.continuousAt.preimage_mem_nhds hU, fun y₂ hy₂U hy₂ ↦ ?_⟩
    obtain ⟨t, ht, hnot⟩ := hsep (π'.symm y₂) hy₂U fun heq ↦ hy₂ (π'.symm.injective heq)
    refine ⟨t, ht, ?_⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    intro hmem
    apply hnot
    rw [MonoidHom.mem_ker, ← map_inv π'.symm, ← map_mul π'.symm,
      (isPiConjugated_iff_symm π' φ' ψ').mp hc t (y₁ * y₂⁻¹), ψ'.map_mul, ψ'.map_inv]
    rw [ψ'.map_mul, ψ'.map_inv] at hmem
    exact hmem
  refine ⟨forward hconj h, fun hψ ↦ ?_⟩
  have hback := forward hconj.symm (h.comp π.symm.toMonoidHom) hψ
  have hcomp : (h.comp π.symm.toMonoidHom).comp π.symm.symm.toMonoidHom = h := by
    ext g
    change h (π.symm (π g)) = h g
    rw [π.symm_apply_apply]
  rwa [hcomp] at hback

/-- Under a `π`-conjugation between `φ` and `ψ`, the indistinguishability subgroup `I₁` of `φ` for
`ker h` is discrete if and only if the indistinguishability subgroup `I₂` of `ψ` for
`ker (h ∘ π⁻¹)` is discrete. -/
theorem discreteTopology_indistinguishableSubgroup_ker_iff_of_isPiConjugated
    (π : G ≃ₜ* G) {φ ψ : LinearFlow I G} (hconj : IsPiConjugated π φ ψ)
    {H' : Type*} [Group H'] (h : G →* H') :
    DiscreteTopology (φ.indistinguishableSubgroup h.ker) ↔
      DiscreteTopology (ψ.indistinguishableSubgroup (h.comp π.symm.toMonoidHom).ker) := by
  have hmap := map_indistinguishableSubgroup_ker_of_isPiConjugated π hconj h
  have hto (x : φ.indistinguishableSubgroup h.ker) :
      π x.1 ∈ ψ.indistinguishableSubgroup (h.comp π.symm.toMonoidHom).ker := by
    rw [← hmap]
    exact Subgroup.mem_map_of_mem π.toMonoidHom x.2
  have hinv (y : ψ.indistinguishableSubgroup (h.comp π.symm.toMonoidHom).ker) :
      π.symm y.1 ∈ φ.indistinguishableSubgroup h.ker := by
    have hy : y.1 ∈ (φ.indistinguishableSubgroup h.ker).map π.toMonoidHom := hmap.symm ▸ y.2
    rcases Subgroup.mem_map.mp hy with ⟨x, hx, hxy⟩
    have hx' : x = π.symm y.1 := by
      change π x = y.1 at hxy
      rw [← hxy, π.symm_apply_apply]
    exact hx' ▸ hx
  let eHomeo : φ.indistinguishableSubgroup h.ker ≃ₜ
      ψ.indistinguishableSubgroup (h.comp π.symm.toMonoidHom).ker :=
    { toFun := fun x ↦ ⟨π x.1, hto x⟩
      invFun := fun y ↦ ⟨π.symm y.1, hinv y⟩
      left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1)
      continuous_toFun := Continuous.subtype_mk (π.continuous.comp continuous_subtype_val) hto
      continuous_invFun := Continuous.subtype_mk
        (π.symm.continuous.comp continuous_subtype_val) hinv }
  exact eHomeo.discreteTopology_iff

/-- Under a `π`-conjugation between `φ` and `ψ`, `Fix(φ) ∩ ker h = ⊥` holds if and only if
`Fix(ψ) ∩ ker (h ∘ π⁻¹) = ⊥`. -/
theorem fixedSubgroup_inf_ker_eq_bot_iff_of_isPiConjugated
    (π : G ≃ₜ* G) {φ ψ : LinearFlow I G} (hconj : IsPiConjugated π φ ψ)
    {H' : Type*} [Group H'] (h : G →* H') :
    φ.fixedSubgroup ⊓ h.ker = ⊥ ↔
      ψ.fixedSubgroup ⊓ (h.comp π.symm.toMonoidHom).ker = ⊥ := by
  have hmap : (φ.fixedSubgroup ⊓ h.ker).map π.toMonoidHom =
      ψ.fixedSubgroup ⊓ (h.comp π.symm.toMonoidHom).ker := by
    ext y
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, ⟨hfix, hker⟩, rfl⟩
      refine ⟨(ψ.mem_fixedSubgroup).mpr fun t ↦ ?_, ?_⟩
      · change ψ t (π x) = π x
        rw [← hconj t x, (φ.mem_fixedSubgroup).mp hfix t]
      · change h (π.symm (π x)) = 1
        rw [π.symm_apply_apply]
        exact hker
    · rintro ⟨hfix, hker⟩
      refine ⟨π.symm y, ⟨(φ.mem_fixedSubgroup).mpr fun t ↦ ?_, ?_⟩, π.apply_symm_apply y⟩
      · rw [(isPiConjugated_iff_symm π φ ψ).mp hconj t y, (ψ.mem_fixedSubgroup).mp hfix t]
      · exact hker
  rw [← hmap]
  exact (Subgroup.map_eq_bot_iff_of_injective _ π.injective).symm

end ConjugationInvariance

/-! ### One-dimensional Lie group benchmarks -/

section RealLineBenchmarks

/-- The additive real line packaged as a one-dimensional multiplicative smooth Lie group via
`Multiplicative ℝ`. -/
abbrev RealLineLieGroup : Type := Multiplicative ℝ

/-- The integer lattice `ℤ ⊂ ℝ` viewed as a multiplicative subgroup of `RealLineLieGroup`. -/
def integerLatticeSubgroup : Subgroup RealLineLieGroup :=
  AddSubgroup.toSubgroup (AddSubgroup.zmultiples (1 : ℝ))

@[simp, grind =]
theorem mem_integerLatticeSubgroup_iff (g : RealLineLieGroup) :
    g ∈ integerLatticeSubgroup ↔ g.toAdd ∈ AddSubgroup.zmultiples (1 : ℝ) := Iff.rfl

/-- `integerLatticeSubgroup` carries the discrete topology in `RealLineLieGroup`. -/
instance discreteTopology_integerLatticeSubgroup : DiscreteTopology integerLatticeSubgroup := by
  let e : integerLatticeSubgroup ≃ₜ AddSubgroup.zmultiples (1 : ℝ) :=
    { toFun := fun x ↦ ⟨x.1.toAdd, x.2⟩
      invFun := fun y ↦ ⟨Multiplicative.ofAdd y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (ofAdd_toAdd x.1)
      right_inv := fun y ↦ Subtype.ext (toAdd_ofAdd y.1)
      continuous_toFun := Continuous.subtype_mk
        (continuous_toAdd.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_ofAdd.comp continuous_subtype_val) _ }
  exact e.discreteTopology_iff.mpr inferInstance

/-- `integerLatticeSubgroup` is a closed subgroup of `RealLineLieGroup`. -/
theorem isClosed_integerLatticeSubgroup :
    IsClosed (integerLatticeSubgroup : Set RealLineLieGroup) :=
  Subgroup.isClosed_of_discreteTopology

/-- Under the stationary linear flow on `RealLineLieGroup` modulo the discrete subgroup `ℤ`,
the pair is locally observable everywhere (`DiscreteTopology I`), yet `Fix(φ) ∩ ℤ ≠ ⊥`, so the
pair is not globally observable. -/
theorem isLocallyObservable_and_not_isObservable_trivial_integerLatticeSubgroup :
    (LinearFlow.trivial 𝓘(ℝ, ℝ) RealLineLieGroup).IsLocallyObservable integerLatticeSubgroup ∧
      (LinearFlow.trivial 𝓘(ℝ, ℝ) RealLineLieGroup).fixedSubgroup ⊓ integerLatticeSubgroup ≠ ⊥ ∧
      ¬ (LinearFlow.trivial 𝓘(ℝ, ℝ) RealLineLieGroup).IsObservable integerLatticeSubgroup := by
  let φ := LinearFlow.trivial 𝓘(ℝ, ℝ) RealLineLieGroup
  have hIeq : φ.indistinguishableSubgroup integerLatticeSubgroup = integerLatticeSubgroup := by
    ext g
    simp [φ, LinearFlow.mem_indistinguishableSubgroup]
  have hdisc : DiscreteTopology (φ.indistinguishableSubgroup integerLatticeSubgroup) := by
    rw [hIeq]; infer_instance
  have hloc : φ.IsLocallyObservable integerLatticeSubgroup :=
    (φ.isLocallyObservable_iff_discreteTopology isClosed_integerLatticeSubgroup).mpr hdisc
  have hne : φ.fixedSubgroup ⊓ integerLatticeSubgroup ≠ ⊥ := fun hbot ↦ by
    have hmem : Multiplicative.ofAdd (1 : ℝ) ∈ φ.fixedSubgroup ⊓ integerLatticeSubgroup :=
      ⟨(φ.mem_fixedSubgroup).mpr fun _ ↦ LinearFlow.trivial_apply _ _,
        AddSubgroup.mem_zmultiples (1 : ℝ)⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact one_ne_zero (congrArg Multiplicative.toAdd hmem)
  have hnobs : ¬ φ.IsObservable integerLatticeSubgroup := fun hobs ↦
    hne ((φ.isObservable_iff_discreteTopology_and_fixedSubgroup_inf_eq_bot
      isClosed_integerLatticeSubgroup).mp hobs).2
  exact ⟨hloc, hne, hnobs⟩

/-- Exponential scaling flow `φ_t(x) = e^t x` on `RealLineLieGroup`. -/
def realLineScalingFlow : LinearFlow 𝓘(ℝ, ℝ) RealLineLieGroup where
  hom t :=
    { toFun := fun g ↦ Multiplicative.ofAdd (Real.exp t * g.toAdd)
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [toAdd_mul, mul_add, ofAdd_add] }
  hom_zero := by ext g; simp
  hom_add s t := by ext g; simp [Real.exp_add, mul_assoc]
  contMDiff_eval := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ ↦ Real.exp p.1 * p.2)
    have hexp : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ ↦ Real.exp p.1) :=
      (Real.contDiff_exp (n := ∞)).contMDiff.comp contMDiff_fst
    exact hexp.mul contMDiff_snd

@[simp, grind =]
theorem realLineScalingFlow_apply (t : ℝ) (g : RealLineLieGroup) :
    realLineScalingFlow t g = Multiplicative.ofAdd (Real.exp t * g.toAdd) := by
  rw [LinearFlow.apply_def]; rfl

/-- Under `realLineScalingFlow` modulo the discrete subgroup `ℤ`, the indistinguishability subgroup
is trivial (`= ⊥`), so `realLineScalingFlow` is globally observable modulo `ℤ`. -/
theorem isObservable_realLineScalingFlow_integerLatticeSubgroup :
    realLineScalingFlow.IsObservable integerLatticeSubgroup := by
  rw [realLineScalingFlow.isObservable_iff_indistinguishableSubgroup_eq_bot
    isClosed_integerLatticeSubgroup, Subgroup.eq_bot_iff_forall]
  intro g hg
  by_contra hg1
  have hx0 : g.toAdd ≠ 0 := fun h0 ↦ hg1 (Multiplicative.toAdd.injective h0)
  have hpos : 0 < |g.toAdd| := abs_pos.mpr hx0
  let t : ℝ := Real.log ((2 : ℝ)⁻¹ / |g.toAdd|)
  have hexp : Real.exp t = (2 : ℝ)⁻¹ / |g.toAdd| := Real.exp_log (div_pos (by norm_num) hpos)
  have hgt := (realLineScalingFlow.mem_indistinguishableSubgroup integerLatticeSubgroup).mp hg t
  rw [mem_integerLatticeSubgroup_iff, realLineScalingFlow_apply, toAdd_ofAdd, hexp] at hgt
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hgt
  have hcalc : |((2 : ℝ)⁻¹ / |g.toAdd|) * g.toAdd| = (2 : ℝ)⁻¹ := by
    rw [abs_mul, abs_of_pos (div_pos (by norm_num) hpos), div_mul_cancel₀ _ hpos.ne']
  have hkeq : (k : ℝ) = ((2 : ℝ)⁻¹ / |g.toAdd|) * g.toAdd := by simpa using hk
  have habs : |(k : ℝ)| = (2 : ℝ)⁻¹ := by rw [hkeq, hcalc]
  rcases le_or_gt k 0 with hk0 | hk0
  · rcases eq_or_lt_of_le hk0 with rfl | hlt
    · simp at habs
    · have hcast : (1 : ℝ) ≤ (-k : ℤ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -k)
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by simpa [abs_of_neg (Int.cast_lt_zero.mpr hlt)] using hcast
      linarith
  · have hcast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
    linarith [hcast.trans (le_abs_self (k : ℝ))]

end RealLineBenchmarks

end
end Papers.arxiv_2503_19899
