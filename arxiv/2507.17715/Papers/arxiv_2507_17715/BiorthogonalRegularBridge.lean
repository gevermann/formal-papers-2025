module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Canonical completion and
   duality for cylindric ortholattices and cylindric Boolean algebras", arXiv:2507.17715 (v1),
   https://arxiv.org/abs/2507.17715. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17715.TopologicalRepresentation
public import Papers.arxiv_2507_17715.CylindricBooleanDuality

/-!
# Bridge Between Biorthogonally Closed and Regular Open Subsets of Proper-Filter Spectra

This module formalizes the order-theoretic characterization of specialization-regular open sets on
the proper-filter spectrum $\mathfrak{F}(A)$, proves the Bezhanishvili–Holliday identity
$\mathcal{B}(\mathfrak{F}(A)) = \mathcal{REG}(\mathfrak{F}(A))$ for distributive ortholattices and
Boolean algebras, establishes the homeomorphic, order-theoretic, and cylindric comparison between
`OrthoProperFilter A` and `BoolProperFilter A` together with their canonical completions and
clopen dual algebras, and proves sharpness of distributivity on the 6-element modular ortholattice
$\mathrm{MO}_2$, corresponding to the concluding duality bridge of Joseph McDonald, *Canonical
completion and duality for cylindric ortholattices and cylindric Boolean algebras*
(`arXiv:2507.17715v1`), formalized under standard Lean axioms.

## Main declarations

- `OrthoProperFilter.mem_specInt_iff`, `OrthoProperFilter.mem_specCl_iff`,
  `OrthoProperFilter.mem_specCompl_iff`, `OrthoProperFilter.isSpecRegularOpen_iff_forall_le`,
  `OrthoProperFilter.orthCompl_subset_specCompl`: upset characterizations of `specInt`, `specCl`,
  `specCompl`, and `IsSpecRegularOpen` under filter inclusion, and $U^\perp \subseteq U^*$.
- `OrthoProperFilter.orthCompl_eq_specCompl_of_isUpperSet_of_distrib`,
  `OrthoProperFilter.isBiorthoClosed_iff_isSpecRegularOpen_of_distrib`,
  `OrthoProperFilter.setOf_isBiorthoClosed_eq_setOf_isSpecRegularOpen_of_distrib`,
  `OrthoProperFilter.isCoBiortho_iff_isCoReg_of_distrib`,
  `OrthoProperFilter.setOf_isCoBiortho_eq_setOf_isCoReg_of_distrib`: equality
  $\mathcal{B}(\mathfrak{F}(A)) = \mathcal{REG}(\mathfrak{F}(A))$ and
  $\mathcal{COB}(\mathfrak{F}(A)) = \mathcal{COREG}(\mathfrak{F}(A))$ under distributivity, plus
  Boolean algebra specializations.
- `OrthoProperFilter.homeomorphBoolProperFilter`,
  `OrthoProperFilter.biorthoClosedOrderIsoSpecRegOpen`,
  `OrthoProperFilter.coBiorthoOrderIsoCoReg`,
  `OrthoProperFilter.biorthoClosedCylindricEquivSpecRegOpen`,
  `OrthoProperFilter.coBiorthoCylindricEquivCoReg`: topological, canonical-completion, and
  cylindric bridges between `OrthoProperFilter A` and `BoolProperFilter A`.
- `mo2_exists_isCoReg_not_isBiorthoClosed`,
  `mo2_setOf_isBiorthoClosed_ne_setOf_isSpecRegularOpen`: sharpness counterexample on `MO2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.17715v1`, Section 7,
`\label{reg is biortho}` and concluding duality comparison, lines 737–744):
`OrthoProperFilter.mem_specInt_iff`, `OrthoProperFilter.mem_specCl_iff`,
`OrthoProperFilter.mem_specCompl_iff`, `OrthoProperFilter.isSpecRegularOpen_iff_forall_le`,
`OrthoProperFilter.orthCompl_subset_specCompl`,
`OrthoProperFilter.orthCompl_eq_specCompl_of_isUpperSet_of_distrib`,
`OrthoProperFilter.isBiorthoClosed_iff_isSpecRegularOpen_of_distrib`,
`OrthoProperFilter.setOf_isBiorthoClosed_eq_setOf_isSpecRegularOpen_of_distrib`,
`OrthoProperFilter.isCoBiortho_iff_isCoReg_of_distrib`,
`OrthoProperFilter.setOf_isCoBiortho_eq_setOf_isCoReg_of_distrib`,
`OrthoProperFilter.isBiorthoClosed_iff_isSpecRegularOpen`,
`OrthoProperFilter.setOf_isBiorthoClosed_eq_setOf_isSpecRegularOpen`,
`OrthoProperFilter.isCoBiortho_iff_isCoReg`, `OrthoProperFilter.homeomorphBoolProperFilter`,
`OrthoProperFilter.biorthoClosedOrderIsoSpecRegOpen`, `OrthoProperFilter.coBiorthoOrderIsoCoReg`,
`OrthoProperFilter.biorthoClosedCylindricEquivSpecRegOpen`,
`OrthoProperFilter.coBiorthoCylindricEquivCoReg`, `mo2_exists_isCoReg_not_isBiorthoClosed`.

-/

@[expose] public section

namespace Papers.arxiv_2507_17715

open TopologicalSpace MonadicOrtholattice DiagFreeCylindricOrtholattice CylindricOrtholattice
open scoped SetRel

namespace OrthoProperFilter

/-! ### Order-upset characterization of specialization operators on `OrthoProperFilter A` -/

section BoundedLatticeUpset
variable {A : Type*} [Lattice A] [BoundedOrder A]

/-- On `OrthoProperFilter A`, specialization interior `specInt U` consists of those proper filters
all of whose filter extensions belong to `U`. -/
theorem mem_specInt_iff {U : Set (OrthoProperFilter A)} {x : OrthoProperFilter A} :
    x ∈ specInt U ↔ ∀ y : OrthoProperFilter A, x ≤ y → y ∈ U := by
  simp only [TopologicalSpace.mem_specInt_iff, specializes_iff_ge]
/-- On `OrthoProperFilter A`, specialization closure `specCl U` consists of those proper filters
admitting a filter extension in `U`. -/
theorem mem_specCl_iff {U : Set (OrthoProperFilter A)} {x : OrthoProperFilter A} :
    x ∈ specCl U ↔ ∃ y : OrthoProperFilter A, x ≤ y ∧ y ∈ U := by
  simp only [TopologicalSpace.mem_specCl_iff, specializes_iff_ge]
/-- On `OrthoProperFilter A`, specialization pseudocomplement `specCompl U` consists of those
proper filters having no filter extension in `U`. -/
theorem mem_specCompl_iff {U : Set (OrthoProperFilter A)} {x : OrthoProperFilter A} :
    x ∈ specCompl U ↔ ∀ y : OrthoProperFilter A, x ≤ y → y ∉ U := by
  simp only [TopologicalSpace.mem_specCompl_iff, specializes_iff_ge]
/-- Double specialization pseudocomplement on `OrthoProperFilter A` is characterized purely by
cofinal filter inclusion: every extension `y ≥ x` extends further to some `z ∈ U`. -/
theorem mem_specCompl_specCompl_iff {U : Set (OrthoProperFilter A)} {x : OrthoProperFilter A} :
    x ∈ specCompl (specCompl U) ↔
      ∀ y : OrthoProperFilter A, x ≤ y → ∃ z : OrthoProperFilter A, y ≤ z ∧ z ∈ U := by
  simp only [mem_specCompl_iff, not_forall, Classical.not_not, exists_prop]
/-- On `OrthoProperFilter A`, `IsSpecRegularOpen U` coincides with the order-theoretic regular
upset condition defined with respect to filter inclusion. -/
theorem isSpecRegularOpen_iff_forall_le {U : Set (OrthoProperFilter A)} :
    IsSpecRegularOpen U ↔
      {x : OrthoProperFilter A |
        ∀ y : OrthoProperFilter A, x ≤ y → ∃ z : OrthoProperFilter A, y ≤ z ∧ z ∈ U} = U := by
  rw [isSpecRegularOpen_iff]
  exact ⟨fun h ↦ (Set.ext fun _ ↦ mem_specCompl_specCompl_iff).symm.trans h,
    fun h ↦ (Set.ext fun _ ↦ mem_specCompl_specCompl_iff).trans h⟩
/-- Every `specCompl U` is an upper set on `OrthoProperFilter A` under filter inclusion. -/
theorem isUpperSet_specCompl (U : Set (OrthoProperFilter A)) : IsUpperSet (specCompl U) :=
  fun _ _ hxy hx ↦ mem_specCompl_of_specializes (specializes_iff_ge.mpr hxy) hx
/-- Every specialization-regular open subset of `OrthoProperFilter A` is an upper set under filter
inclusion. -/
theorem isUpperSet_of_isSpecRegularOpen {U : Set (OrthoProperFilter A)}
    (hU : IsSpecRegularOpen U) : IsUpperSet U :=
  fun _ _ hxy hx ↦ hU.mem_of_specializes (specializes_iff_ge.mpr hxy) hx
end BoundedLatticeUpset

section GeneralOrtholatticeInclusion
variable {A : Type*} [Ortholattice A]

/-- Every orthogonal complement `Orthoframe.orthCompl U` on `OrthoProperFilter A` is an upper set
under filter inclusion. -/
theorem isUpperSet_orthCompl (U : Set (OrthoProperFilter A)) :
    IsUpperSet (Orthoframe.orthCompl U) :=
  fun _ _ hxy hx z hz ↦ let ⟨a, hax, hacz⟩ := hx z hz; ⟨a, hxy hax, hacz⟩
/-- Every biorthogonally closed subset of `OrthoProperFilter A` is an upper set under filter
inclusion. -/
theorem isUpperSet_of_isBiorthoClosed {U : Set (OrthoProperFilter A)}
    (hU : Orthoframe.IsBiorthoClosed U) : IsUpperSet U :=
  fun _ _ hxy hx ↦ mem_of_le_of_isBiorthoClosed hU hx hxy
/-- For every ortholattice `A` and every subset `U` of `OrthoProperFilter A`, the orthogonal
complement `Orthoframe.orthCompl U` is contained in `specCompl U`. -/
theorem orthCompl_subset_specCompl (U : Set (OrthoProperFilter A)) :
    Orthoframe.orthCompl U ⊆ specCompl U := fun x hx ↦
  mem_specCompl_iff.mpr fun y hxy hyU ↦ by
    obtain ⟨a, hax, hacy⟩ := hx y hyU
    exact y.bot_notMem (Ortholattice.inf_compl_eq_bot a ▸ y.inf_mem (hxy hax) hacy)
end GeneralOrtholatticeInclusion

/-! ### Equality of biorthogonally closed and regular open sets under distributivity -/

section DistributiveOrtholatticeBridge
variable {A : Type*} [Ortholattice A]

/-- On `OrthoProperFilter A` for a distributive ortholattice `A`, the orthogonal complement
`Orthoframe.orthCompl U` and specialization pseudocomplement `specCompl U` coincide for every
upper set `U`. -/
theorem orthCompl_eq_specCompl_of_isUpperSet_of_distrib
    (hdist : ∀ x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z))
    {U : Set (OrthoProperFilter A)} (hU : IsUpperSet U) :
    Orthoframe.orthCompl U = specCompl U := by
  refine Set.Subset.antisymm (orthCompl_subset_specCompl U) fun x hx z hzU ↦ ?_
  by_contra hnperp
  have hne_bot : ∀ {a b : A}, a ∈ x → b ∈ z → a ⊓ b ≠ ⊥ := fun {a b} hax hbz hab ↦ by
    have hb : b = (b ⊓ a) ⊔ (b ⊓ aᶜ) := by
      calc b = b ⊓ ⊤ := (inf_top_eq b).symm
        _ = b ⊓ (a ⊔ aᶜ) := by rw [Ortholattice.sup_compl_eq_top]
        _ = (b ⊓ a) ⊔ (b ⊓ aᶜ) := hdist b a aᶜ
    have hble : b ≤ aᶜ := by rw [hb, inf_comm b a, hab, bot_sup_eq]; exact inf_le_right
    exact hnperp ⟨a, hax, z.mem_of_le hble hbz⟩
  let y : OrthoProperFilter A := mk ((Order.IsPFilter.of_def
    (F := {c : A | ∃ a ∈ x, ∃ b ∈ z, a ⊓ b ≤ c}) ⟨⊤, ⊤, x.top_mem, ⊤, z.top_mem, le_top⟩
    (fun c₁ ⟨a₁, ha₁, b₁, hb₁, hc₁⟩ c₂ ⟨a₂, ha₂, b₂, hb₂, hc₂⟩ ↦
      ⟨c₁ ⊓ c₂, ⟨a₁ ⊓ a₂, x.inf_mem ha₁ ha₂, b₁ ⊓ b₂, z.inf_mem hb₁ hb₂,
        le_inf ((inf_le_inf inf_le_left inf_le_left).trans hc₁)
          ((inf_le_inf inf_le_right inf_le_right).trans hc₂)⟩, inf_le_left, inf_le_right⟩)
    (fun hcd ⟨a, ha, b, hb, hc⟩ ↦ ⟨a, ha, b, hb, hc.trans hcd⟩)).toPFilter)
    (Order.PFilter.isProper_of_notMem (x := ⊥) fun ⟨a, ha, b, hb, hbot⟩ ↦
      hne_bot ha hb (le_bot_iff.mp hbot))
  exact mem_specCompl_iff.mp hx y (fun a ha ↦ ⟨a, ha, ⊤, z.top_mem, by simp⟩)
    (hU (fun b hb ↦ ⟨⊤, x.top_mem, b, hb, by simp⟩) hzU)

/-- For a distributive ortholattice `A`, a subset of `OrthoProperFilter A` is biorthogonally
closed if and only if it is specialization-regular open. -/
theorem isBiorthoClosed_iff_isSpecRegularOpen_of_distrib
    (hdist : ∀ x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) {U : Set (OrthoProperFilter A)} :
    Orthoframe.IsBiorthoClosed U ↔ IsSpecRegularOpen U := by
  refine ⟨fun hU ↦ isSpecRegularOpen_iff.mpr ?_, fun hU ↦ Orthoframe.isBiorthoClosed_iff.mpr ?_⟩
  · rw [← orthCompl_eq_specCompl_of_isUpperSet_of_distrib hdist (isUpperSet_specCompl U),
      ← orthCompl_eq_specCompl_of_isUpperSet_of_distrib hdist (isUpperSet_of_isBiorthoClosed hU)]
    exact hU
  · rw [orthCompl_eq_specCompl_of_isUpperSet_of_distrib hdist
        (isUpperSet_of_isSpecRegularOpen hU),
      orthCompl_eq_specCompl_of_isUpperSet_of_distrib hdist (isUpperSet_specCompl U)]
    exact isSpecRegularOpen_iff.mp hU
/-- For a distributive ortholattice `A`, the family $\mathcal{B}(\mathfrak{F}(A))$ of
biorthogonally closed subsets equals $\mathcal{REG}(\mathfrak{F}(A))$. -/
theorem setOf_isBiorthoClosed_eq_setOf_isSpecRegularOpen_of_distrib
    (hdist : ∀ x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) :
    {U : Set (OrthoProperFilter A) | Orthoframe.IsBiorthoClosed U} =
      {U : Set (OrthoProperFilter A) | IsSpecRegularOpen U} :=
  Set.ext fun _ ↦ isBiorthoClosed_iff_isSpecRegularOpen_of_distrib hdist
/-- For a distributive ortholattice `A`, `IsCoBiortho U` and `IsCoReg U` coincide on
`OrthoProperFilter A`. -/
theorem isCoBiortho_iff_isCoReg_of_distrib
    (hdist : ∀ x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) {U : Set (OrthoProperFilter A)} :
    IsCoBiortho U ↔ IsCoReg U := by
  rw [isCoBiortho_iff, isCoReg_iff, isBiorthoClosed_iff_isSpecRegularOpen_of_distrib hdist]
/-- For a distributive ortholattice `A`, $\mathcal{COB}(\mathfrak{F}(A))$ and
$\mathcal{COREG}(\mathfrak{F}(A))$ coincide as set families on `OrthoProperFilter A`. -/
theorem setOf_isCoBiortho_eq_setOf_isCoReg_of_distrib
    (hdist : ∀ x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) :
    {U : Set (OrthoProperFilter A) | IsCoBiortho U} =
      {U : Set (OrthoProperFilter A) | IsCoReg U} :=
  Set.ext fun _ ↦ isCoBiortho_iff_isCoReg_of_distrib hdist
end DistributiveOrtholatticeBridge

/-! ### Boolean algebra specializations and spectrum comparison with `BoolProperFilter` -/

section BooleanAlgebraBridge
variable {A : Type*} [BooleanAlgebra A]

/-- On `OrthoProperFilter A` for a Boolean algebra `A`, `Orthoframe.orthCompl U` equals
`specCompl U` for every upper set `U`. -/
theorem orthCompl_eq_specCompl_of_isUpperSet {U : Set (OrthoProperFilter A)}
    (hU : IsUpperSet U) : Orthoframe.orthCompl U = specCompl U :=
  orthCompl_eq_specCompl_of_isUpperSet_of_distrib inf_sup_left hU
/-- On `OrthoProperFilter A` for a Boolean algebra `A`, biorthogonal closure fixed points coincide
with specialization-regular open subsets. -/
theorem isBiorthoClosed_iff_isSpecRegularOpen {U : Set (OrthoProperFilter A)} :
    Orthoframe.IsBiorthoClosed U ↔ IsSpecRegularOpen U :=
  isBiorthoClosed_iff_isSpecRegularOpen_of_distrib inf_sup_left
variable (A) in
/-- On `OrthoProperFilter A` for a Boolean algebra `A`,
$\mathcal{B}(\mathfrak{F}(A)) = \mathcal{REG}(\mathfrak{F}(A))$. -/
theorem setOf_isBiorthoClosed_eq_setOf_isSpecRegularOpen :
    {U : Set (OrthoProperFilter A) | Orthoframe.IsBiorthoClosed U} =
      {U : Set (OrthoProperFilter A) | IsSpecRegularOpen U} :=
  setOf_isBiorthoClosed_eq_setOf_isSpecRegularOpen_of_distrib inf_sup_left
/-- On `OrthoProperFilter A` for a Boolean algebra `A`, `IsCoBiortho U` and `IsCoReg U`
coincide. -/
theorem isCoBiortho_iff_isCoReg {U : Set (OrthoProperFilter A)} : IsCoBiortho U ↔ IsCoReg U :=
  isCoBiortho_iff_isCoReg_of_distrib inf_sup_left
variable (A) in
/-- On `OrthoProperFilter A` for a Boolean algebra `A`,
$\mathcal{COB}(\mathfrak{F}(A)) = \mathcal{COREG}(\mathfrak{F}(A))$. -/
theorem setOf_isCoBiortho_eq_setOf_isCoReg :
    {U : Set (OrthoProperFilter A) | IsCoBiortho U} =
      {U : Set (OrthoProperFilter A) | IsCoReg U} :=
  setOf_isCoBiortho_eq_setOf_isCoReg_of_distrib inf_sup_left

variable (A) in
/-- Canonical homeomorphism `OrthoProperFilter A ≃ₜ BoolProperFilter A` extending
`OrthoProperFilter.orderIsoBoolProperFilter` for any Boolean algebra `A`. -/
def homeomorphBoolProperFilter : OrthoProperFilter A ≃ₜ BoolProperFilter A where
  toEquiv := (orderIsoBoolProperFilter A).toEquiv
  continuous_toFun := continuous_generateFrom_iff.mpr fun _ ⟨a, ha⟩ ↦ ha ▸ isOpen_basicSet a
  continuous_invFun := continuous_generateFrom_iff.mpr fun _ ⟨a, ha⟩ ↦
    ha ▸ BoolProperFilter.isOpen_basicOpen a
@[simp, grind =] lemma homeomorphBoolProperFilter_apply (F : OrthoProperFilter A) :
    homeomorphBoolProperFilter A F = orderIsoBoolProperFilter A F := rfl
@[simp, grind =] lemma homeomorphBoolProperFilter_symm_apply (F : BoolProperFilter A) :
    (homeomorphBoolProperFilter A).symm F = (orderIsoBoolProperFilter A).symm F := rfl
@[simp] lemma preimage_homeomorphBoolProperFilter_basicOpen (a : A) :
    homeomorphBoolProperFilter A ⁻¹' BoolProperFilter.basicOpen a = basicSet a := rfl
@[simp] lemma preimage_homeomorphBoolProperFilter_symm_basicSet (a : A) :
    (homeomorphBoolProperFilter A).symm ⁻¹' basicSet a = BoolProperFilter.basicOpen a := rfl

private lemma homeomorph_preimage_specCompl {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (V : Set Y) : e ⁻¹' specCompl V = specCompl (e ⁻¹' V) :=
  Set.ext fun _ ↦ ⟨fun h y hyx ↦ h (e y) (hyx.map e.continuous),
    fun h y hy ↦ by simpa using h (e.symm y) (by simpa using hy.map e.symm.continuous)⟩
/-- `homeomorphBoolProperFilter` intertwines `specCompl` under preimages. -/
theorem preimage_homeomorphBoolProperFilter_specCompl (V : Set (BoolProperFilter A)) :
    homeomorphBoolProperFilter A ⁻¹' specCompl V =
      specCompl (homeomorphBoolProperFilter A ⁻¹' V) :=
  homeomorph_preimage_specCompl (homeomorphBoolProperFilter A) V
/-- `(homeomorphBoolProperFilter A).symm` intertwines `specCompl` under preimages. -/
theorem preimage_homeomorphBoolProperFilter_symm_specCompl (U : Set (OrthoProperFilter A)) :
    (homeomorphBoolProperFilter A).symm ⁻¹' specCompl U =
      specCompl ((homeomorphBoolProperFilter A).symm ⁻¹' U) :=
  homeomorph_preimage_specCompl (homeomorphBoolProperFilter A).symm U
/-- Preimage of a biorthogonally closed set along `(homeomorphBoolProperFilter A).symm` is
specialization-regular open in `BoolProperFilter A`. -/
theorem isSpecRegularOpen_preimage_homeomorphBoolProperFilter_symm
    {U : Set (OrthoProperFilter A)} (hU : Orthoframe.IsBiorthoClosed U) :
    IsSpecRegularOpen ((homeomorphBoolProperFilter A).symm ⁻¹' U) := by
  rw [isSpecRegularOpen_iff, ← preimage_homeomorphBoolProperFilter_symm_specCompl,
    ← preimage_homeomorphBoolProperFilter_symm_specCompl,
    isSpecRegularOpen_iff.mp (isBiorthoClosed_iff_isSpecRegularOpen.mp hU)]
/-- Preimage of a specialization-regular open set along `homeomorphBoolProperFilter A` is
biorthogonally closed in `OrthoProperFilter A`. -/
theorem isBiorthoClosed_preimage_homeomorphBoolProperFilter
    {V : Set (BoolProperFilter A)} (hV : IsSpecRegularOpen V) :
    Orthoframe.IsBiorthoClosed (homeomorphBoolProperFilter A ⁻¹' V) :=
  isBiorthoClosed_iff_isSpecRegularOpen.mpr <| by
    rw [isSpecRegularOpen_iff, ← preimage_homeomorphBoolProperFilter_specCompl,
      ← preimage_homeomorphBoolProperFilter_specCompl, isSpecRegularOpen_iff.mp hV]

variable (A) in
/-- Canonical order isomorphism between `BiorthoClosed (OrthoProperFilter A)` and
`SpecRegOpen (BoolProperFilter A)` induced by `homeomorphBoolProperFilter A`. -/
def biorthoClosedOrderIsoSpecRegOpen :
    BiorthoClosed (OrthoProperFilter A) ≃o SpecRegOpen (BoolProperFilter A) where
  toFun U := SpecRegOpen.mk ((homeomorphBoolProperFilter A).symm ⁻¹' (U : Set _))
    (isSpecRegularOpen_preimage_homeomorphBoolProperFilter_symm U.isBiorthoClosed)
  invFun V := BiorthoClosed.mk (homeomorphBoolProperFilter A ⁻¹' (V : Set _))
    (isBiorthoClosed_preimage_homeomorphBoolProperFilter V.isSpecRegularOpen)
  left_inv _ := SetLike.ext fun _ ↦ Iff.rfl; right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := ⟨fun h _ hFU ↦ h hFU, fun h _ hFU ↦ h hFU⟩
@[simp, grind =] lemma coe_biorthoClosedOrderIsoSpecRegOpen
    (U : BiorthoClosed (OrthoProperFilter A)) :
    (biorthoClosedOrderIsoSpecRegOpen A U : Set (BoolProperFilter A)) =
      (homeomorphBoolProperFilter A).symm ⁻¹' (U : Set (OrthoProperFilter A)) := rfl
@[simp, grind =] lemma mem_biorthoClosedOrderIsoSpecRegOpen_iff
    {U : BiorthoClosed (OrthoProperFilter A)} {F : BoolProperFilter A} :
    F ∈ biorthoClosedOrderIsoSpecRegOpen A U ↔
      (homeomorphBoolProperFilter A).symm F ∈ U := Iff.rfl
@[simp, grind =] lemma coe_biorthoClosedOrderIsoSpecRegOpen_symm
    (V : SpecRegOpen (BoolProperFilter A)) :
    ((biorthoClosedOrderIsoSpecRegOpen A).symm V : Set (OrthoProperFilter A)) =
      homeomorphBoolProperFilter A ⁻¹' (V : Set (BoolProperFilter A)) := rfl
/-- `biorthoClosedOrderIsoSpecRegOpen A` intertwines orthocomplementation with Boolean
complementation on `SpecRegOpen (BoolProperFilter A)`. -/
@[simp] theorem biorthoClosedOrderIsoSpecRegOpen_compl
    (U : BiorthoClosed (OrthoProperFilter A)) :
    biorthoClosedOrderIsoSpecRegOpen A Uᶜ = (biorthoClosedOrderIsoSpecRegOpen A U)ᶜ :=
  SetLike.ext' <| by
    rw [coe_biorthoClosedOrderIsoSpecRegOpen, BiorthoClosed.coe_compl,
      orthCompl_eq_specCompl_of_isUpperSet (isUpperSet_of_isBiorthoClosed U.isBiorthoClosed),
      preimage_homeomorphBoolProperFilter_symm_specCompl, SpecRegOpen.coe_compl,
      coe_biorthoClosedOrderIsoSpecRegOpen]

variable (A) in
/-- Canonical order isomorphism `CoBiortho (OrthoProperFilter A) ≃o CoReg (BoolProperFilter A)`
induced by `homeomorphBoolProperFilter A`. -/
def coBiorthoOrderIsoCoReg :
    CoBiortho (OrthoProperFilter A) ≃o CoReg (BoolProperFilter A) where
  toFun U := CoReg.mk ((homeomorphBoolProperFilter A).symm ⁻¹' (U : Set _))
    ⟨by simpa only [Homeomorph.preimage_symm] using
        U.isCompact.image (homeomorphBoolProperFilter A).continuous,
      U.isOpen.preimage (homeomorphBoolProperFilter A).symm.continuous,
      isSpecRegularOpen_preimage_homeomorphBoolProperFilter_symm U.isBiorthoClosed⟩
  invFun V := CoBiortho.mk (homeomorphBoolProperFilter A ⁻¹' (V : Set _))
    ⟨by simpa only [← Homeomorph.image_symm] using
        V.isCompact.image (homeomorphBoolProperFilter A).symm.continuous,
      V.isOpen.preimage (homeomorphBoolProperFilter A).continuous,
      isBiorthoClosed_preimage_homeomorphBoolProperFilter V.isSpecRegularOpen⟩
  left_inv _ := SetLike.ext fun _ ↦ Iff.rfl; right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := ⟨fun h _ hFU ↦ h hFU, fun h _ hFU ↦ h hFU⟩
@[simp, grind =] lemma coe_coBiorthoOrderIsoCoReg (U : CoBiortho (OrthoProperFilter A)) :
    (coBiorthoOrderIsoCoReg A U : Set (BoolProperFilter A)) =
      (homeomorphBoolProperFilter A).symm ⁻¹' (U : Set (OrthoProperFilter A)) := rfl
@[simp, grind =] lemma mem_coBiorthoOrderIsoCoReg_iff
    {U : CoBiortho (OrthoProperFilter A)} {F : BoolProperFilter A} :
    F ∈ coBiorthoOrderIsoCoReg A U ↔ (homeomorphBoolProperFilter A).symm F ∈ U := Iff.rfl
/-- `coBiorthoOrderIsoCoReg A` preserves orthocomplementation. -/
@[simp] theorem coBiorthoOrderIsoCoReg_compl (U : CoBiortho (OrthoProperFilter A)) :
    coBiorthoOrderIsoCoReg A Uᶜ = (coBiorthoOrderIsoCoReg A U)ᶜ :=
  SetLike.ext' <| by
    change (homeomorphBoolProperFilter A).symm ⁻¹' Orthoframe.orthCompl (U : Set _) =
      specCompl ((homeomorphBoolProperFilter A).symm ⁻¹' (U : Set _))
    rw [orthCompl_eq_specCompl_of_isUpperSet (isUpperSet_of_isBiorthoClosed U.isBiorthoClosed),
      preimage_homeomorphBoolProperFilter_symm_specCompl]
/-- `coBiorthoOrderIsoCoReg A` commutes with `basicSetOrderIso` and
`BoolProperFilter.basicOpenOrderIso`. -/
@[simp] theorem coBiorthoOrderIsoCoReg_basicSetOrderIso (a : A) :
    coBiorthoOrderIsoCoReg A (basicSetOrderIso a) = BoolProperFilter.basicOpenOrderIso a :=
  SetLike.ext' rfl
end BooleanAlgebraBridge

/-! ### Cylindric completion and representation bridge for `CylindricBooleanAlgebra` -/

section CylindricBooleanBridge
variable {I A : Type*} [CylindricBooleanAlgebra I A]

/-- `biorthoClosedOrderIsoSpecRegOpen A` intertwines `cylExists i` on
`BiorthoClosed (OrthoProperFilter A)` with `cylOp i` on `SpecRegOpen (BoolProperFilter A)`. -/
@[simp] theorem biorthoClosedOrderIsoSpecRegOpen_cylExists (i : I)
    (U : BiorthoClosed (OrthoProperFilter A)) :
    biorthoClosedOrderIsoSpecRegOpen A (cylExists (I := I) i U) =
      cylOp i (biorthoClosedOrderIsoSpecRegOpen A U) := by
  refine specRegOpenOrderIsoUltrafilterSet.injective ?_
  change specRegOpenOrderIsoUltrafilterSet
      (biorthoClosedOrderIsoSpecRegOpen A (cylExists (I := I) i U)) =
    specRegOpenOrderIsoUltrafilterSet (specRegOpenCylOp i (biorthoClosedOrderIsoSpecRegOpen A U))
  rw [BoolUltrafilter.specRegOpenOrderIsoUltrafilterSet_specRegOpenCylOp]
  ext M; rw [mem_specRegOpenOrderIsoUltrafilterSet_iff, SetRel.mem_image]
  have hImgUpper : IsUpperSet ((filterCylRel (I := I) i).image (U : Set (OrthoProperFilter A))) :=
    fun y z hyz ⟨x, hxU, hxy⟩ ↦ ⟨x, hxU, fun a hax ↦ hyz (hxy a hax)⟩
  have hLHS : (M : BoolProperFilter A) ∈
        biorthoClosedOrderIsoSpecRegOpen A (cylExists (I := I) i U) ↔
      (homeomorphBoolProperFilter A).symm (M : BoolProperFilter A) ∈
        (filterCylRel (I := I) i).image (U : Set (OrthoProperFilter A)) := by
    rw [← SetLike.mem_coe, coe_biorthoClosedOrderIsoSpecRegOpen, Set.mem_preimage,
      BiorthoClosed.coe_cylExists, orthoRel_eq_filterCylRel,
      orthCompl_eq_specCompl_of_isUpperSet hImgUpper,
      orthCompl_eq_specCompl_of_isUpperSet (isUpperSet_specCompl _),
      ← Set.mem_preimage, preimage_homeomorphBoolProperFilter_symm_specCompl,
      preimage_homeomorphBoolProperFilter_symm_specCompl, M.mem_specCompl_specCompl_iff]
    rfl
  rw [hLHS, SetRel.mem_image]
  refine ⟨fun ⟨x, hxU, hxM⟩ ↦ ?_, fun ⟨N, hNU, hNM⟩ ↦ ?_⟩
  · have htopM : cylOp i (⊤ : A) ∈ (M : BoolProperFilter A) := by
      simpa only [cylOp_top] using (M : BoolProperFilter A).top_mem
    let Fp : Order.PFilter A := (Order.IsPFilter.of_def
      (F := {w : A | ∃ a ∈ x, ∃ b : A, cylOp i b ∈ (M : BoolProperFilter A) ∧ a ⊓ cylOp i b ≤ w})
      ⟨⊤, ⊤, x.top_mem, ⊤, htopM, le_top⟩
      (fun w₁ ⟨a₁, ha₁, b₁, hb₁, hw₁⟩ w₂ ⟨a₂, ha₂, b₂, hb₂, hw₂⟩ ↦ by
        have hmul : cylOp i (b₂ ⊓ cylOp i b₁) = cylOp i b₂ ⊓ cylOp i b₁ := cylOp_inf_cylOp i b₂ b₁
        refine ⟨w₁ ⊓ w₂, ⟨a₁ ⊓ a₂, x.inf_mem ha₁ ha₂, b₂ ⊓ cylOp i b₁,
          hmul ▸ (M : BoolProperFilter A).inf_mem hb₂ hb₁, ?_⟩, inf_le_left, inf_le_right⟩
        rw [hmul]
        exact le_inf ((inf_le_inf inf_le_left inf_le_right).trans hw₁)
          ((inf_le_inf inf_le_right inf_le_left).trans hw₂))
      (fun hle ⟨a, ha, b, hb, hw⟩ ↦ ⟨a, ha, b, hb, hw.trans hle⟩)).toPFilter
    have hFp : Fp.IsProper := Order.PFilter.isProper_of_notMem (x := ⊥) fun ⟨a, ha, b, hb, hle⟩ ↦
      (M : BoolProperFilter A).bot_notMem <|
        (show cylOp i a ⊓ cylOp i b = ⊥ by rw [← cylOp_inf_cylOp, le_bot_iff.mp hle, cylOp_bot]) ▸
          (M : BoolProperFilter A).inf_mem (hxM a ha) hb
    obtain ⟨N, hFpN⟩ := exists_boolUltrafilter_ge (BoolProperFilter.mk Fp hFp)
    have hxN : x ≤ (homeomorphBoolProperFilter A).symm (N : BoolProperFilter A) := fun a ha ↦
      hFpN ⟨a, ha, ⊤, htopM, by simp⟩
    refine ⟨N, ?_, BoolUltrafilter.mem_cylRel_iff.mpr
      (BoolProperFilter.cylFilterRel_iff_forall_cylOp.mpr fun c ↦ ⟨fun hcN ↦ ?_, fun hcM ↦
        hFpN ⟨⊤, x.top_mem, c, hcM, by simp⟩⟩)⟩
    · rw [mem_specRegOpenOrderIsoUltrafilterSet_iff, mem_biorthoClosedOrderIsoSpecRegOpen_iff]
      exact isUpperSet_of_isBiorthoClosed U.isBiorthoClosed hxN hxU
    · by_contra hcM
      have hfixed : cylOp i (cylOp i c)ᶜ = (cylOp i c)ᶜ :=
        @existsOp_compl A (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) c
      have hcomplM : cylOp i (cylOp i c)ᶜ ∈ (M : BoolProperFilter A) :=
        hfixed.symm ▸ M.isBoolUltrafilter.compl_mem_iff_notMem.mpr hcM
      have hcomplN : (cylOp i c)ᶜ ∈ (N : BoolProperFilter A) :=
        hfixed ▸ hFpN ⟨⊤, x.top_mem, (cylOp i c)ᶜ, hcomplM, by simp⟩
      exact (N : BoolProperFilter A).bot_notMem
        (inf_compl_eq_bot (a := cylOp i c) ▸ (N : BoolProperFilter A).inf_mem hcN hcomplN)
  · rw [mem_specRegOpenOrderIsoUltrafilterSet_iff,
      mem_biorthoClosedOrderIsoSpecRegOpen_iff] at hNU
    exact ⟨(homeomorphBoolProperFilter A).symm (N : BoolProperFilter A), hNU, fun a ha ↦
      (BoolProperFilter.cylFilterRel_iff_forall_cylOp.mp hNM a).mp
        ((N : BoolProperFilter A).mem_of_le (le_cylOp i a) ha)⟩

variable (I A) in
/-- Cylindric isomorphism $\mathcal{B}(\mathfrak{F}(A)) \simeq \mathcal{REG}(\mathfrak{F}(A))$
between the Goldblatt orthoframe canonical completion and the specialization-regular open
canonical completion of an `I`-dimensional cylindric Boolean algebra `A`. -/
def biorthoClosedCylindricEquivSpecRegOpen :
    CylindricOrtholatticeEquiv I (BiorthoClosed (OrthoProperFilter A))
      (SpecRegOpen (BoolProperFilter A)) where
  toRelIso := biorthoClosedOrderIsoSpecRegOpen A
  map_compl' := biorthoClosedOrderIsoSpecRegOpen_compl
  map_cylExists' := biorthoClosedOrderIsoSpecRegOpen_cylExists
  map_cylDiag' _ _ := SetLike.ext' rfl
/-- `biorthoClosedCylindricEquivSpecRegOpen` commutes with the canonical completion embeddings of
`A` into `BiorthoClosed (OrthoProperFilter A)` and `SpecRegOpen (BoolProperFilter A)`. -/
@[simp] theorem biorthoClosedCylindricEquivSpecRegOpen_canonicalCompletion (a : A) :
    biorthoClosedCylindricEquivSpecRegOpen I A (canonicalCompletionCylOrthoHom (I := I) a) =
      canonicalCompletionCylindricHom (I := I) a := SetLike.ext' rfl

variable (I A) in
/-- Cylindric isomorphism
$\mathcal{COB}(\mathcal{S}_0(A)) \simeq \mathcal{COREG}(\mathcal{F}_0(A))$ identifying the dual
cylindric ortholattice of `OrthoProperFilter A` with the dual cylindric Boolean algebra of
`BoolProperFilter A` for any `I`-dimensional cylindric Boolean algebra `A`. -/
noncomputable def coBiorthoCylindricEquivCoReg :
    CylindricOrtholatticeEquiv I (CoBiortho (OrthoProperFilter A))
      (CoReg (BoolProperFilter A)) where
  toRelIso := coBiorthoOrderIsoCoReg A
  map_compl' := coBiorthoOrderIsoCoReg_compl
  map_cylExists' i U := by
    obtain ⟨a, ha⟩ := exists_basicSet_eq_of_isCoBiortho U.isCoBiortho
    have hU : U = basicSetCylindricEquiv (I := I) a := SetLike.ext' ha.symm
    rw [hU, ← (basicSetCylindricEquiv (I := I)).map_cylExists i a]
    change coBiorthoOrderIsoCoReg A (basicSetOrderIso (cylOp i a)) =
      cylOp i (coBiorthoOrderIsoCoReg A (basicSetOrderIso a))
    rw [coBiorthoOrderIsoCoReg_basicSetOrderIso, coBiorthoOrderIsoCoReg_basicSetOrderIso]
    exact (BoolProperFilter.basicOpenCylindricEquiv (I := I)).map_cylOp i a
  map_cylDiag' _ _ := SetLike.ext' rfl
/-- `coBiorthoCylindricEquivCoReg` commutes with the topological representation isomorphisms
`basicSetCylindricEquiv` and `cylindricBooleanRepresentationEquiv`. -/
@[simp] theorem coBiorthoCylindricEquivCoReg_basicSetCylindricEquiv (a : A) :
    coBiorthoCylindricEquivCoReg I A (basicSetCylindricEquiv (I := I) a) =
      cylindricBooleanRepresentationEquiv I A a := SetLike.ext' rfl
end CylindricBooleanBridge
end OrthoProperFilter

/-! ### Sharpness of distributivity on the non-distributive modular ortholattice `MO2` -/

section MO2Sharpness
private lemma mo2_top_ne_bot : (MO2.top : MO2) ≠ ⊥ := by decide
private lemma mo2_p_ne_bot : (MO2.p : MO2) ≠ ⊥ := by decide
private lemma mo2_pCompl_ne_bot : (MO2.pCompl : MO2) ≠ ⊥ := by decide

private lemma mo2_principal_top_le (F : OrthoProperFilter MO2) :
    OrthoProperFilter.principal mo2_top_ne_bot ≤ F :=
  fun _ hx ↦ F.mem_of_le ((OrthoProperFilter.mem_principal_iff mo2_top_ne_bot).mp hx) F.top_mem

private lemma mo2_eq_principal_of_atom_mem {F : OrthoProperFilter MO2} {a : MO2} (ha : a ≠ ⊥)
    (hatom : a = .p ∨ a = .pCompl ∨ a = .q ∨ a = .qCompl) (haF : a ∈ F) :
    F = OrthoProperFilter.principal ha := by
  ext x; rw [OrthoProperFilter.mem_principal_iff ha]
  refine ⟨fun hxF ↦ ?_, fun hax ↦ F.mem_of_le hax haF⟩
  by_contra hnle
  have hinf : a ⊓ x = ⊥ := by
    rcases hatom with rfl | rfl | rfl | rfl <;> cases x <;> first | rfl | contradiction
  exact F.bot_notMem (hinf ▸ F.inf_mem haF hxF)

private lemma mo2_properFilter_eq_top_or_atom (F : OrthoProperFilter MO2) :
    F = OrthoProperFilter.principal mo2_top_ne_bot ∨
      ∃ (a : MO2) (ha : a ≠ ⊥),
        (a = .p ∨ a = .pCompl ∨ a = .q ∨ a = .qCompl) ∧ F = OrthoProperFilter.principal ha := by
  if h : ∃ a : MO2, (a = .p ∨ a = .pCompl ∨ a = .q ∨ a = .qCompl) ∧ a ∈ F then
    rcases h with ⟨a, hatom, haF⟩
    have ha : a ≠ ⊥ := by rcases hatom with rfl | rfl | rfl | rfl <;> decide
    exact Or.inr ⟨a, ha, hatom, mo2_eq_principal_of_atom_mem ha hatom haF⟩
  else
    push Not at h
    refine Or.inl (OrthoProperFilter.ext fun x ↦ ?_)
    rw [OrthoProperFilter.mem_principal_iff mo2_top_ne_bot]
    have hbot : MO2.bot ∉ F := F.bot_notMem; have htop : MO2.top ∈ F := F.top_mem
    have hp := h .p (by simp); have hpc := h .pCompl (by simp)
    have hq := h .q (by simp); have hqc := h .qCompl (by simp)
    cases x <;> simp_all [show ∀ y : MO2, MO2.top ≤ y ↔ y = MO2.top by decide]

private lemma mo2_specCompl_pair {a b : MO2}
    (hab : (a = .p ∧ b = .q) ∨ (a = .pCompl ∧ b = .qCompl)) :
    specCompl (OrthoProperFilter.basicSet a ∪ OrthoProperFilter.basicSet b) =
      OrthoProperFilter.basicSet aᶜ ∪ OrthoProperFilter.basicSet bᶜ := by
  ext F; rw [OrthoProperFilter.mem_specCompl_iff]
  refine ⟨fun h ↦ ?_, fun hF G hFG hGU ↦ ?_⟩
  · rcases mo2_properFilter_eq_top_or_atom F with rfl | ⟨c, hc, hcatom, rfl⟩
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (h (OrthoProperFilter.principal mo2_p_ne_bot) (mo2_principal_top_le _)
          (Or.inl ((OrthoProperFilter.mem_principal_iff mo2_p_ne_bot).mpr le_rfl)))
      · exact False.elim (h (OrthoProperFilter.principal mo2_pCompl_ne_bot)
          (mo2_principal_top_le _)
          (Or.inl ((OrthoProperFilter.mem_principal_iff mo2_pCompl_ne_bot).mpr le_rfl)))
    · rcases hcatom with rfl | rfl | rfl | rfl <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals first
        | exact False.elim (h _ le_rfl (by
            simp only [Set.mem_union, OrthoProperFilter.mem_basicSet_iff,
              OrthoProperFilter.mem_principal_iff]; decide))
        | (simp only [Set.mem_union, OrthoProperFilter.mem_basicSet_iff,
            OrthoProperFilter.mem_principal_iff]; decide)
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hF with haF | hbF <;>
      rcases hGU with haG | hbG <;> exact G.bot_notMem (G.inf_mem (hFG ‹_›) ‹_›)

/-- Sharpness of distributivity: on the proper-filter spectrum `OrthoProperFilter MO2` of the
6-element non-distributive modular ortholattice `MO2`, the subset
`U = basicSet MO2.p ∪ basicSet MO2.q` is compact, open, and specialization-regular open (`IsCoReg`
and `IsSpecRegularOpen`), yet fails to be biorthogonally closed (`¬ IsBiorthoClosed U` and
`¬ IsCoBiortho U`). -/
theorem mo2_exists_isCoReg_not_isBiorthoClosed :
    ∃ U : Set (OrthoProperFilter MO2),
      IsCoReg U ∧ IsSpecRegularOpen U ∧ ¬ Orthoframe.IsBiorthoClosed U ∧ ¬ IsCoBiortho U := by
  let U : Set (OrthoProperFilter MO2) :=
    OrthoProperFilter.basicSet MO2.p ∪ OrthoProperFilter.basicSet MO2.q
  have hSpecReg : IsSpecRegularOpen U := by
    rw [isSpecRegularOpen_iff]; dsimp only [U]
    rw [mo2_specCompl_pair (Or.inl ⟨rfl, rfl⟩)]
    change specCompl (OrthoProperFilter.basicSet MO2.pCompl ∪
      OrthoProperFilter.basicSet MO2.qCompl) = _
    rw [mo2_specCompl_pair (Or.inr ⟨rfl, rfl⟩)]; rfl
  have hCoReg : IsCoReg U :=
    ⟨(OrthoProperFilter.isCompact_basicSet MO2.p).union
        (OrthoProperFilter.isCompact_basicSet MO2.q),
      (OrthoProperFilter.isOpen_basicSet MO2.p).union (OrthoProperFilter.isOpen_basicSet MO2.q),
      hSpecReg⟩
  have hNotBiortho : ¬ Orthoframe.IsBiorthoClosed U := fun hB ↦ by
    have horth : Orthoframe.orthCompl U = ∅ := by
      rw [Orthoframe.orthCompl_union, OrthoProperFilter.orthCompl_basicSet,
        OrthoProperFilter.orthCompl_basicSet, ← OrthoProperFilter.basicSet_inf]
      exact OrthoProperFilter.basicSet_bot
    have huniv : U = Set.univ := by rw [← hB, horth, Orthoframe.orthCompl_empty]
    have htopMem : OrthoProperFilter.principal mo2_top_ne_bot ∈ U := huniv ▸ trivial
    rcases htopMem with hp | hq <;>
      exact absurd ((OrthoProperFilter.mem_principal_iff mo2_top_ne_bot).mp ‹_›) (by decide)
  exact ⟨U, hCoReg, hSpecReg, hNotBiortho, fun hCoB ↦ hNotBiortho hCoB.2.2⟩

/-- On `OrthoProperFilter MO2`, $\mathcal{B}(\mathfrak{F}(\mathrm{MO}_2)) \neq
\mathcal{REG}(\mathfrak{F}(\mathrm{MO}_2))$ and $\mathcal{COB}(\mathfrak{F}(\mathrm{MO}_2)) \neq
\mathcal{COREG}(\mathfrak{F}(\mathrm{MO}_2))$. -/
theorem mo2_setOf_isBiorthoClosed_ne_setOf_isSpecRegularOpen :
    {U : Set (OrthoProperFilter MO2) | Orthoframe.IsBiorthoClosed U} ≠
      {U : Set (OrthoProperFilter MO2) | IsSpecRegularOpen U} ∧
    {U : Set (OrthoProperFilter MO2) | IsCoBiortho U} ≠
      {U : Set (OrthoProperFilter MO2) | IsCoReg U} := by
  obtain ⟨U, hCoReg, hSpecReg, hNotBiortho, hNotCoB⟩ := mo2_exists_isCoReg_not_isBiorthoClosed
  exact ⟨fun hEq ↦ hNotBiortho ((Set.ext_iff.mp hEq U).mpr hSpecReg),
    fun hEq ↦ hNotCoB ((Set.ext_iff.mp hEq U).mpr hCoReg)⟩
end MO2Sharpness

end Papers.arxiv_2507_17715
