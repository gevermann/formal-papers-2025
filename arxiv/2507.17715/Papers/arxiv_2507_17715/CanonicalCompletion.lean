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

public import Papers.arxiv_2507_17715.Orthoframe
public import Papers.arxiv_2507_17715.SubbaseCompactness

/-!
# Goldblatt Orthoframes and Canonical Completion of Cylindric Ortholattices

This module formalizes the Goldblatt proper-filter frame $X_A$, its complete biorthogonal algebra
$\mathcal{B}(X_A)$, the canonical completion theorem for ortholattices and `I`-dimensional
cylindric ortholattices, closure of the variety of `I`-dimensional cylindric ortholattices under
canonical completions, and the upper/lower canonical extension formulas from Section 3 of Joseph
McDonald, *Canonical completion and duality for cylindric ortholattices and cylindric Boolean
algebras* (`arXiv:2507.17715v1`), formalized under standard Lean axioms.

## Main declarations

- `OrthoProperFilter.filterPerp`, `OrthoProperFilter.instOrthoframe`,
  `OrthoProperFilter.orthCompl_basicSet`, `OrthoProperFilter.isBiorthoClosed_basicSet`,
  `OrthoProperFilter.mem_of_le_of_isBiorthoClosed`, `OrthoProperFilter.filterMonadicRel`,
  `OrthoProperFilter.qExistsGeneratedFilter`, `OrthoProperFilter.instMonadicOrthoframe`,
  `OrthoProperFilter.image_filterMonadicRel_basicSet`: Goldblatt orthoframes and monadic frames.
- `OrthoProperFilter.filterCylRel`, `OrthoProperFilter.filterCylRel_comm`,
  `OrthoProperFilter.instDiagFreeCylindricOrthoframe`, `OrthoProperFilter.filterCylDiag`,
  `OrthoProperFilter.instCylindricOrthoframe`: Goldblatt `I`-dimensional cylindric orthoframes.
- `OrthoProperFilter.canonicalCompletionOrthoHom`,
  `OrthoProperFilter.isCanonicalCompletion_canonicalCompletionOrthoHom`,
  `OrthoProperFilter.canonicalCompletionCylOrthoHom`,
  `OrthoProperFilter.isCanonicalCompletion_canonicalCompletionCylOrthoHom`,
  `CylindricOrtholattice.ofIsCanonicalCompletion`,
  `exists_completeCylindricOrtholattice_isCanonicalCompletion`: canonical completion & closure.
- `IsClosedCompletionElem`, `upperCanonicalCompl`, `lowerCanonicalExists`,
  `OrthoProperFilter.upperCanonicalCompl_eq_compl`,
  `OrthoProperFilter.lowerCanonicalExists_eq_cylExists`: canonical extension formulas.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.17715v1`, Section 3):

- `\label{spectrum}`, `\label{lemma 3.3}`, `\label{lemma 3.4}` (lines 224–284):
  `OrthoProperFilter.filterPerp`, `OrthoProperFilter.filterCylRel`,
  `OrthoProperFilter.filterCylDiag`, `OrthoProperFilter.instCylindricOrthoframe`.
- `\label{embedding}`, `\label{canonical completion}`, and variety-closure corollary
  (lines 286–306): `OrthoProperFilter.canonicalCompletionCylOrthoHom`,
  `OrthoProperFilter.isCanonicalCompletion_canonicalCompletionCylOrthoHom`,
  `CylindricOrtholattice.ofIsCanonicalCompletion`,
  `exists_completeCylindricOrtholattice_isCanonicalCompletion`.
- Remark on closed elements and upper/lower canonical extensions (lines 307–311):
  `IsClosedCompletionElem`, `upperCanonicalCompl`, `lowerCanonicalExists`,
  `OrthoProperFilter.upperCanonicalCompl_eq_compl`,
  `OrthoProperFilter.lowerCanonicalExists_eq_cylExists`.

-/

@[expose] public section

namespace Papers.arxiv_2507_17715

open scoped SetRel
open MonadicOrtholattice DiagFreeCylindricOrtholattice CylindricOrtholattice
  DiagFreeCylindricOrthoframe CylindricOrthoframe

universe u v

namespace BiorthoClosed
/-- In any monadic orthoframe `X`, `qExists` on `BiorthoClosed X` commutes with `iSup`. -/
theorem qExists_iSup {X : Type*} [MonadicOrthoframe X] {ι : Sort*} (f : ι → BiorthoClosed X) :
    qExists (⨆ j, f j) = ⨆ j, qExists (f j) :=
  SetLike.coe_injective <| by
    rw [coe_qExists, coe_iSup, MonadicOrthoframe.biorthoClosure_image_biorthoClosure,
      SetRel.image_iUnion, coe_iSup]
    simp only [coe_qExists]; refine congrArg Orthoframe.orthCompl ?_
    rw [Orthoframe.orthCompl_iUnion, Orthoframe.orthCompl_iUnion]
    simp_rw [Orthoframe.orthCompl_orthCompl_orthCompl]

/-- In any diagonal-free cylindric orthoframe `X`, `cylExists i` commutes with `iSup`. -/
theorem cylExists_iSup {I X : Type*} [DiagFreeCylindricOrthoframe I X] (i : I) {ι : Sort*}
    (f : ι → BiorthoClosed X) : cylExists i (⨆ j, f j) = ⨆ j, cylExists i (f j) :=
  @qExists_iSup X (DiagFreeCylindricOrthoframe.monadicOrthoframe i) ι f
end BiorthoClosed

namespace OrthoProperFilter

/-! ### Goldblatt orthoframe on `OrthoProperFilter A` -/

section GoldblattOrthoframe
variable {A : Type*} [Ortholattice A]

/-- Goldblatt orthogonality relation on `OrthoProperFilter A`: `∃ a ∈ x, aᶜ ∈ y`. -/
def filterPerp : SetRel (OrthoProperFilter A) (OrthoProperFilter A) := {p | ∃ a ∈ p.1, aᶜ ∈ p.2}
/-- Definitional unfolding of `OrthoProperFilter.filterPerp`. -/
lemma filterPerp_def :
    filterPerp (A := A) = {p : OrthoProperFilter A × OrthoProperFilter A | ∃ a ∈ p.1, aᶜ ∈ p.2} :=
  rfl
/-- Membership characterization for `OrthoProperFilter.filterPerp`. -/
@[simp, grind =] lemma mem_filterPerp_iff {x y : OrthoProperFilter A} :
    x ~[filterPerp] y ↔ ∃ a ∈ x, aᶜ ∈ y := Iff.rfl

/-- Goldblatt's orthoframe structure on the proper-filter spectrum `OrthoProperFilter A`. -/
instance instOrthoframe : Orthoframe (OrthoProperFilter A) where
  perp := filterPerp
  isIrrefl_perp := ⟨fun x ⟨a, ha, hac⟩ ↦
    x.bot_notMem (Ortholattice.inf_compl_eq_bot a ▸ x.inf_mem ha hac)⟩
  isSymm_perp := ⟨fun _ _ ⟨a, ha, hac⟩ ↦ ⟨aᶜ, hac, (Ortholattice.compl_compl a).symm ▸ ha⟩⟩

/-- `Orthoframe.perp` on `OrthoProperFilter A` is `OrthoProperFilter.filterPerp`. -/
lemma perp_eq_filterPerp :
    (Orthoframe.perp : SetRel (OrthoProperFilter A) (OrthoProperFilter A)) = filterPerp := rfl
/-- Pointwise characterization of `Orthoframe.perp` on `OrthoProperFilter A`. -/
@[simp] lemma perp_iff {x y : OrthoProperFilter A} :
    x ~[Orthoframe.perp] y ↔ ∃ a ∈ x, aᶜ ∈ y := Iff.rfl

/-- Orthogonal polarity of `basicSet a` equals `basicSet aᶜ`. -/
@[simp] theorem orthCompl_basicSet (a : A) :
    Orthoframe.orthCompl (basicSet a) = basicSet aᶜ := by
  ext x; simp only [Orthoframe.mem_orthCompl_iff, mem_basicSet_iff, perp_iff]
  refine ⟨fun h ↦ ?_, fun hac _ hay ↦ ⟨aᶜ, hac, (Ortholattice.compl_compl a).symm ▸ hay⟩⟩
  by_cases ha : a = ⊥
  · subst ha; rw [Ortholattice.compl_bot]; exact x.top_mem
  · obtain ⟨b, hbx, hbcy⟩ := h (principal ha) ((mem_principal_iff ha).mpr le_rfl)
    exact x.mem_of_le (Ortholattice.le_compl_iff_le_compl.mp ((mem_principal_iff ha).mp hbcy)) hbx

/-- Every basic evaluation set `basicSet a` is biorthogonally closed in `OrthoProperFilter A`. -/
theorem isBiorthoClosed_basicSet (a : A) : Orthoframe.IsBiorthoClosed (basicSet a) := by
  rw [Orthoframe.isBiorthoClosed_iff, orthCompl_basicSet, orthCompl_basicSet,
    Ortholattice.compl_compl]

/-- Non-orthogonality is downward closed in the left filter argument. -/
theorem not_perp_of_le {x y z : OrthoProperFilter A} (hxy : x ≤ y)
    (hyz : ¬ y ~[Orthoframe.perp] z) : ¬ x ~[Orthoframe.perp] z :=
  fun ⟨a, hax, hacz⟩ ↦ hyz ⟨a, hxy hax, hacz⟩

/-- Every biorthogonally closed subset of `OrthoProperFilter A` is upward closed. -/
theorem mem_of_le_of_isBiorthoClosed {U : Set (OrthoProperFilter A)}
    (hU : Orthoframe.IsBiorthoClosed U) {x y : OrthoProperFilter A} (hx : x ∈ U) (hxy : x ≤ y) :
    y ∈ U := by
  rw [← hU] at hx ⊢
  exact fun z hz ↦ let ⟨a, hax, hacz⟩ := hx z hz; ⟨a, hxy hax, hacz⟩

/-- Biorthogonal closure of `basicSet a ∪ basicSet b` equals `basicSet (a ⊔ b)`. -/
theorem biorthoClosure_basicSet_union (a b : A) :
    Orthoframe.orthCompl (Orthoframe.orthCompl (basicSet a ∪ basicSet b)) = basicSet (a ⊔ b) := by
  rw [Orthoframe.orthCompl_union, orthCompl_basicSet, orthCompl_basicSet, ← basicSet_inf,
    ← Ortholattice.compl_sup, orthCompl_basicSet, Ortholattice.compl_compl]
end GoldblattOrthoframe

/-! ### Monadic Goldblatt frame -/

section MonadicGoldblattFrame
variable {A : Type*} [MonadicOrtholattice A]

/-- Accessibility relation on `OrthoProperFilter A` induced by `qExists`. -/
def filterMonadicRel : SetRel (OrthoProperFilter A) (OrthoProperFilter A) :=
  {p | ∀ a ∈ p.1, qExists a ∈ p.2}
/-- Definitional unfolding of `OrthoProperFilter.filterMonadicRel`. -/
lemma filterMonadicRel_def :
    filterMonadicRel (A := A) =
      {p : OrthoProperFilter A × OrthoProperFilter A | ∀ a ∈ p.1, qExists a ∈ p.2} := rfl
/-- Membership characterization for `OrthoProperFilter.filterMonadicRel`. -/
@[simp, grind =] lemma mem_filterMonadicRel_iff {x y : OrthoProperFilter A} :
    x ~[filterMonadicRel] y ↔ ∀ a ∈ x, qExists a ∈ y := Iff.rfl

/-- Proper filter generated by `{qExists a | a ∈ x}` for `x : OrthoProperFilter A`. -/
def qExistsGeneratedFilter (x : OrthoProperFilter A) : OrthoProperFilter A :=
  mk ((Order.IsPFilter.of_def (F := {b : A | ∃ a ∈ x, qExists a ≤ b}) ⟨⊤, ⊤, x.top_mem, le_top⟩
    (fun b₁ ⟨a₁, ha₁, h₁⟩ b₂ ⟨a₂, ha₂, h₂⟩ ↦
      ⟨b₁ ⊓ b₂, ⟨a₁ ⊓ a₂, x.inf_mem ha₁ ha₂,
        le_inf ((qExists_mono inf_le_left).trans h₁) ((qExists_mono inf_le_right).trans h₂)⟩,
        inf_le_left, inf_le_right⟩)
    (fun hab ⟨a, ha, h⟩ ↦ ⟨a, ha, h.trans hab⟩)).toPFilter)
    (Order.PFilter.isProper_iff_bot_notMem.mpr fun ⟨_, hax, hbot⟩ ↦
      x.bot_notMem (qExists_eq_bot_iff.mp (le_bot_iff.mp hbot) ▸ hax))
/-- Membership characterization for `OrthoProperFilter.qExistsGeneratedFilter`. -/
@[simp, grind =] lemma mem_qExistsGeneratedFilter_iff {x : OrthoProperFilter A} {b : A} :
    b ∈ qExistsGeneratedFilter x ↔ ∃ a ∈ x, qExists a ≤ b := Iff.rfl
/-- Every proper filter relates to its `qExists`-generated proper filter under `filterMonadicRel`.
-/
theorem rel_qExistsGeneratedFilter (x : OrthoProperFilter A) :
    x ~[filterMonadicRel] qExistsGeneratedFilter x := fun a hax ↦ ⟨a, hax, le_rfl⟩
/-- `qExistsGeneratedFilter x` is the least proper filter accessible from `x` via
`filterMonadicRel`. -/
theorem qExistsGeneratedFilter_le_iff {x v : OrthoProperFilter A} :
    qExistsGeneratedFilter x ≤ v ↔ x ~[filterMonadicRel] v :=
  ⟨fun h _ hax ↦ h (rel_qExistsGeneratedFilter x _ hax),
    fun h _ ⟨_, hax, hab⟩ ↦ v.mem_of_le hab (h _ hax)⟩

/-- Intersection representation `qExistsGeneratedFilter x = ⋂ {v | qExists[x] ⊆ v}`. -/
theorem coe_qExistsGeneratedFilter_eq_biInter (x : OrthoProperFilter A) :
    (qExistsGeneratedFilter x : Set A) =
      ⋂ (v : OrthoProperFilter A) (_ : x ~[filterMonadicRel] v), (v : Set A) := by
  ext b; simp only [SetLike.mem_coe, Set.mem_iInter]
  exact ⟨fun hb v hxv ↦ qExistsGeneratedFilter_le_iff.mpr hxv hb,
    fun h ↦ h (qExistsGeneratedFilter x) (rel_qExistsGeneratedFilter x)⟩

/-- `OrthoProperFilter.filterMonadicRel` satisfies `IsMonadicOrthoframeRel`. -/
theorem isMonadicOrthoframeRel_filterMonadicRel :
    IsMonadicOrthoframeRel (filterMonadicRel (A := A)) := by
  refine ⟨⟨fun x a ha ↦ x.mem_of_le (le_qExists a) ha⟩,
    ⟨fun _ _ _ hxy hyz a ha ↦ by simpa only [qExists_idem] using hyz (qExists a) (hxy a ha)⟩,
    fun x z ⟨w, hw, hwz⟩ u ⟨x', hxu_eq, hxu⟩ ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hxu_eq; subst x'
  obtain ⟨b, hbw, c, hcx, hcb⟩ :=
    hw (qExistsGeneratedFilter x) ⟨x, rfl, rel_qExistsGeneratedFilter x⟩
  have hqb : qExists b ≤ (qExists c)ᶜ := by
    simpa only [qExists_compl_qExists] using
      qExists_mono (Ortholattice.le_compl_iff_le_compl.mp hcb)
  exact ⟨(qExists c)ᶜ, z.mem_of_le hqb (hwz b hbw),
    (Ortholattice.compl_compl (qExists c)).symm ▸ hxu c hcx⟩

/-- Monadic Goldblatt orthoframe structure on `OrthoProperFilter A`. -/
instance instMonadicOrthoframe : MonadicOrthoframe (OrthoProperFilter A) where
  rel := filterMonadicRel
  isMonadicOrthoframeRel := isMonadicOrthoframeRel_filterMonadicRel
/-- `MonadicOrthoframe.rel` on `OrthoProperFilter A` is `OrthoProperFilter.filterMonadicRel`. -/
lemma rel_eq_filterMonadicRel :
    (MonadicOrthoframe.rel : SetRel (OrthoProperFilter A) (OrthoProperFilter A)) =
      filterMonadicRel := rfl

/-- Relational image of `basicSet a` along `filterMonadicRel` equals `basicSet (qExists a)`. -/
@[simp] theorem image_filterMonadicRel_basicSet (a : A) :
    (filterMonadicRel (A := A)).image (basicSet a) = basicSet (qExists a) := by
  ext y; simp only [SetRel.mem_image, mem_basicSet_iff, mem_filterMonadicRel_iff]
  refine ⟨fun ⟨x, hax, hxy⟩ ↦ hxy a hax, fun hqa ↦ ?_⟩
  have ha : a ≠ ⊥ := fun h ↦ y.bot_notMem (by simp [h] at hqa)
  exact ⟨principal ha, (mem_principal_iff ha).mpr le_rfl,
    fun b hb ↦ y.mem_of_le (qExists_mono ((mem_principal_iff ha).mp hb)) hqa⟩
end MonadicGoldblattFrame

/-! ### Diagonal-free and full cylindric Goldblatt frame -/

section CylindricGoldblattFrame

/-- Coordinate accessibility relation `R_i` on `OrthoProperFilter A` induced by `cylExists i`. -/
def filterCylRel {I A : Type*} [DiagFreeCylindricOrtholattice I A] (i : I) :
    SetRel (OrthoProperFilter A) (OrthoProperFilter A) := {p | ∀ a ∈ p.1, cylExists i a ∈ p.2}
/-- Definitional unfolding of `OrthoProperFilter.filterCylRel`. -/
lemma filterCylRel_def {I A : Type*} [DiagFreeCylindricOrtholattice I A] (i : I) :
    filterCylRel (A := A) i =
      {p : OrthoProperFilter A × OrthoProperFilter A | ∀ a ∈ p.1, cylExists i a ∈ p.2} := rfl
/-- Membership characterization for `OrthoProperFilter.filterCylRel`. -/
@[simp, grind =] lemma mem_filterCylRel_iff {I A : Type*} [DiagFreeCylindricOrtholattice I A]
    {i : I} {x y : OrthoProperFilter A} :
    x ~[filterCylRel i] y ↔ ∀ a ∈ x, cylExists i a ∈ y := Iff.rfl

private lemma filterCylRel_comp_subset {I A : Type*} [DiagFreeCylindricOrtholattice I A]
    (i k : I) : filterCylRel (A := A) i ○ filterCylRel k ⊆ filterCylRel k ○ filterCylRel i := by
  rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
  let w : OrthoProperFilter A :=
    @qExistsGeneratedFilter A (DiagFreeCylindricOrtholattice.monadicOrtholattice k) x
  refine ⟨w, fun c hcx ↦ @rel_qExistsGeneratedFilter A
    (DiagFreeCylindricOrtholattice.monadicOrtholattice k) x c hcx, fun b ⟨c, hcx, hcb⟩ ↦ ?_⟩
  have hcz : cylExists i (cylExists k c) ∈ z := by
    rw [cylExists_comm i k c]; exact hyz (cylExists i c) (hxy c hcx)
  exact z.mem_of_le (cylExists_mono i hcb) hcz

/-- Coordinate relations `filterCylRel i` and `filterCylRel k` commute under composition. -/
theorem filterCylRel_comm {I A : Type*} [DiagFreeCylindricOrtholattice I A] (i k : I) :
    filterCylRel (A := A) i ○ filterCylRel k = filterCylRel k ○ filterCylRel i :=
  Set.Subset.antisymm (filterCylRel_comp_subset i k) (filterCylRel_comp_subset k i)

/-- Goldblatt diagonal-free cylindric orthoframe structure on `OrthoProperFilter A`. -/
instance instDiagFreeCylindricOrthoframe {I A : Type*} [DiagFreeCylindricOrtholattice I A] :
    DiagFreeCylindricOrthoframe I (OrthoProperFilter A) where
  orthoRel := filterCylRel
  isMonadicOrthoframeRel i := @isMonadicOrthoframeRel_filterMonadicRel A
    (DiagFreeCylindricOrtholattice.monadicOrtholattice i)
  orthoRel_comm := filterCylRel_comm

/-- `DiagFreeCylindricOrthoframe.orthoRel i` on `OrthoProperFilter A` is `filterCylRel i`. -/
lemma orthoRel_eq_filterCylRel {I A : Type*} [DiagFreeCylindricOrtholattice I A] (i : I) :
    (orthoRel (I := I) (X := OrthoProperFilter A) i) = filterCylRel i := rfl
/-- Relational image of `basicSet a` along `filterCylRel i` equals `basicSet (cylExists i a)`. -/
@[simp] theorem image_filterCylRel_basicSet {I A : Type*} [DiagFreeCylindricOrtholattice I A]
    (i : I) (a : A) : (filterCylRel (A := A) i).image (basicSet a) = basicSet (cylExists i a) :=
  @image_filterMonadicRel_basicSet A (DiagFreeCylindricOrtholattice.monadicOrtholattice i) a

/-- Diagonal subset `Δ_{i,k} = basicSet (cylDiag i k)` on `OrthoProperFilter A`. -/
def filterCylDiag {I A : Type*} [CylindricOrtholattice I A] (i k : I) :
    Set (OrthoProperFilter A) := basicSet (cylDiag i k)
/-- Definitional unfolding of `OrthoProperFilter.filterCylDiag`. -/
lemma filterCylDiag_def {I A : Type*} [CylindricOrtholattice I A] (i k : I) :
    filterCylDiag (A := A) i k = basicSet (cylDiag i k) := rfl
/-- Membership characterization for `OrthoProperFilter.filterCylDiag`. -/
@[simp, grind =] lemma mem_filterCylDiag_iff {I A : Type*} [CylindricOrtholattice I A] {i k : I}
    {x : OrthoProperFilter A} : x ∈ filterCylDiag i k ↔ cylDiag i k ∈ x := Iff.rfl

/-- Goldblatt `I`-dimensional cylindric orthoframe structure on `OrthoProperFilter A`. -/
instance instCylindricOrthoframe {I A : Type*} [CylindricOrtholattice I A] :
    CylindricOrthoframe I (OrthoProperFilter A) where
  orthoDiag := filterCylDiag
  orthoDiag_symm i k := by simp only [filterCylDiag_def, cylDiag_symm]
  isBiorthoClosed_orthoDiag i k := isBiorthoClosed_basicSet (cylDiag i k)
  orthoDiag_self i := by rw [filterCylDiag_def, cylDiag_self, basicSet_top]
  image_orthoDiag_inter_orthoDiag {_ _ _} hik hlk := by
    change (filterCylRel _).image (basicSet (cylDiag _ _) ∩ basicSet (cylDiag _ _)) =
      basicSet (cylDiag _ _)
    rw [← basicSet_inf, image_filterCylRel_basicSet, cylExists_cylDiag_inf_cylDiag hik hlk]

/-- `CylindricOrthoframe.orthoDiag i k` on `OrthoProperFilter A` is `filterCylDiag i k`. -/
lemma orthoDiag_eq_filterCylDiag {I A : Type*} [CylindricOrtholattice I A] (i k : I) :
    (orthoDiag (I := I) (X := OrthoProperFilter A) i k) = filterCylDiag i k := rfl
end CylindricGoldblattFrame

/-! ### Canonical completion embedding of ortholattices and cylindric ortholattices -/

section CanonicalCompletionEmbedding

private def generatedProperFilter {L : Type*} [Lattice L] [BoundedOrder L] (S : Set L)
    (hS : ∀ S' : Finset L, (↑S' : Set L) ⊆ S → S'.inf id ≠ ⊥) : OrthoProperFilter L :=
  mk ((Order.IsPFilter.of_def
    (F := {u : L | ∃ S' : Finset L, (↑S' : Set L) ⊆ S ∧ S'.inf id ≤ u}) ⟨⊤, ∅, by simp, by simp⟩
    (fun u₁ ⟨S₁, hS₁, hu₁⟩ u₂ ⟨S₂, hS₂, hu₂⟩ ↦ by
      classical
      exact ⟨u₁ ⊓ u₂, ⟨S₁ ∪ S₂, (Finset.coe_union S₁ S₂) ▸ Set.union_subset hS₁ hS₂, by
        rw [Finset.inf_union]; exact inf_le_inf hu₁ hu₂⟩, inf_le_left, inf_le_right⟩)
    (fun hle ⟨S', hS', hu⟩ ↦ ⟨S', hS', hu.trans hle⟩)).toPFilter)
    (Order.PFilter.isProper_iff_bot_notMem.mpr fun ⟨S', hS', hle⟩ ↦ hS S' hS' (le_bot_iff.mp hle))

private lemma subset_generatedProperFilter {L : Type*} [Lattice L] [BoundedOrder L] {S : Set L}
    (hS : ∀ S' : Finset L, (↑S' : Set L) ⊆ S → S'.inf id ≠ ⊥) :
    S ⊆ (generatedProperFilter S hS : Set L) := fun a ha ↦ ⟨{a}, by simpa using ha, by simp⟩

private lemma map_finset_inf_eq {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (S' : Finset L) : e (S'.inf id) = ⨅ a ∈ S', e a := by
  classical
  induction S' using Finset.induction_on with
  | empty => simp
  | insert x s _ ih => rw [Finset.inf_insert, map_inf, ih, Finset.iInf_insert]; rfl

private lemma map_finset_sup_eq {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (T' : Finset L) : e (T'.sup id) = ⨆ b ∈ T', e b := by
  classical
  induction T' using Finset.induction_on with
  | empty => simp
  | insert x s _ ih => rw [Finset.sup_insert, map_sup, ih, Finset.iSup_insert]; rfl

/-- Evaluation bounded-lattice embedding `a ↦ basicSet a` into
`BiorthoClosed (OrthoProperFilter A)`. -/
def canonicalCompletionOrthoHom {A : Type*} [Ortholattice A] :
    BoundedLatticeHom A (BiorthoClosed (OrthoProperFilter A)) where
  toFun a := BiorthoClosed.mk (basicSet a) (isBiorthoClosed_basicSet a)
  map_sup' a b := SetLike.coe_injective (biorthoClosure_basicSet_union a b).symm
  map_inf' a b := SetLike.coe_injective (basicSet_inf a b)
  map_top' := SetLike.coe_injective basicSet_top
  map_bot' := SetLike.coe_injective basicSet_bot

/-- Underlying set of `canonicalCompletionOrthoHom a` is `basicSet a`. -/
@[simp, grind =] lemma coe_canonicalCompletionOrthoHom_apply {A : Type*} [Ortholattice A]
    (a : A) : (canonicalCompletionOrthoHom a : Set (OrthoProperFilter A)) = basicSet a := rfl
/-- Membership characterization for `canonicalCompletionOrthoHom a`. -/
@[simp, grind =] lemma mem_canonicalCompletionOrthoHom_iff {A : Type*} [Ortholattice A] {a : A}
    {x : OrthoProperFilter A} : x ∈ canonicalCompletionOrthoHom a ↔ a ∈ x := Iff.rfl
/-- `canonicalCompletionOrthoHom` preserves orthocomplementation. -/
@[simp, grind =] theorem canonicalCompletionOrthoHom_compl {A : Type*} [Ortholattice A] (a : A) :
    canonicalCompletionOrthoHom aᶜ = (canonicalCompletionOrthoHom a)ᶜ :=
  SetLike.coe_injective (orthCompl_basicSet a).symm
/-- `canonicalCompletionOrthoHom` is injective. -/
theorem canonicalCompletionOrthoHom_injective {A : Type*} [Ortholattice A] :
    Function.Injective (canonicalCompletionOrthoHom (A := A)) :=
  fun _ _ h ↦ basicSet_injective (congrArg SetLike.coe h)
/-- `canonicalCompletionOrthoHom` reflects and preserves the lattice order. -/
@[simp] theorem canonicalCompletionOrthoHom_le_iff {A : Type*} [Ortholattice A] {a b : A} :
    canonicalCompletionOrthoHom a ≤ canonicalCompletionOrthoHom b ↔ a ≤ b :=
  basicSet_subset_basicSet_iff
/-- `canonicalCompletionOrthoHom` commutes with `qExists` on any monadic ortholattice. -/
@[simp] theorem canonicalCompletionOrthoHom_qExists {A : Type*} [MonadicOrtholattice A] (a : A) :
    canonicalCompletionOrthoHom (qExists a) = qExists (canonicalCompletionOrthoHom a) :=
  SetLike.coe_injective <| by
    rw [coe_canonicalCompletionOrthoHom_apply, BiorthoClosed.coe_qExists, rel_eq_filterMonadicRel,
      coe_canonicalCompletionOrthoHom_apply, image_filterMonadicRel_basicSet,
      isBiorthoClosed_basicSet]

private lemma isJoinOfMeetsDense_canonicalCompletionOrthoHom {A : Type*} [Ortholattice A] :
    IsJoinOfMeetsDense (canonicalCompletionOrthoHom (A := A)) := fun U ↦ by
  refine ⟨SetLike.coe '' (U : Set (OrthoProperFilter A)), le_antisymm ?_ ?_⟩
  · intro x hxU
    have hxmem : x ∈ (⨅ a ∈ (x : Set A), canonicalCompletionOrthoHom a) := by
      simp only [BiorthoClosed.mem_iInf_iff, SetLike.mem_coe, mem_canonicalCompletionOrthoHom_iff]
      exact fun _ ha ↦ ha
    have hle : (⨅ a ∈ (x : Set A), canonicalCompletionOrthoHom a) ≤
        ⨆ T ∈ SetLike.coe '' (U : Set (OrthoProperFilter A)),
          ⨅ a ∈ T, canonicalCompletionOrthoHom a :=
      le_iSup₂_of_le (x : Set A) (Set.mem_image_of_mem SetLike.coe hxU) le_rfl
    exact hle hxmem
  · refine iSup₂_le ?_; rintro _ ⟨x, hxU, rfl⟩ y hy
    simp only [BiorthoClosed.mem_iInf_iff, SetLike.mem_coe,
      mem_canonicalCompletionOrthoHom_iff] at hy
    exact mem_of_le_of_isBiorthoClosed U.isBiorthoClosed hxU hy

private lemma isMeetOfJoinsDense_canonicalCompletionOrthoHom {A : Type*} [Ortholattice A] :
    IsMeetOfJoinsDense (canonicalCompletionOrthoHom (A := A)) := fun U ↦ by
  obtain ⟨𝒮, hUc⟩ := isJoinOfMeetsDense_canonicalCompletionOrthoHom Uᶜ
  refine ⟨(Set.image (Compl.compl : A → A)) '' 𝒮, ?_⟩
  have hU : U = ⨅ T ∈ 𝒮, ⨆ a ∈ T, canonicalCompletionOrthoHom aᶜ := by
    calc U = Uᶜᶜ := (Ortholattice.compl_compl U).symm
      _ = (⨆ T ∈ 𝒮, ⨅ a ∈ T, canonicalCompletionOrthoHom a)ᶜ := by rw [hUc]
      _ = ⨅ T ∈ 𝒮, ⨆ a ∈ T, canonicalCompletionOrthoHom aᶜ := by
        simp only [BiorthoClosed.compl_iSup, BiorthoClosed.compl_iInf,
          ← canonicalCompletionOrthoHom_compl]
  rw [hU]
  refine le_antisymm (le_iInf₂ ?_) (le_iInf₂ fun T hT ↦ ?_)
  · rintro _ ⟨T, hT, rfl⟩
    exact iInf₂_le_of_le T hT
      (iSup₂_le fun a ha ↦ le_iSup₂_of_le aᶜ (Set.mem_image_of_mem _ ha) le_rfl)
  · refine iInf₂_le_of_le (Compl.compl '' T) (Set.mem_image_of_mem _ hT) (iSup₂_le ?_)
    rintro _ ⟨a, ha, rfl⟩; exact le_iSup₂_of_le a ha le_rfl

private lemma isCompactLatticeEmbedding_canonicalCompletionOrthoHom {A : Type*} [Ortholattice A] :
    IsCompactLatticeEmbedding (canonicalCompletionOrthoHom (A := A)) := fun S T hST ↦ by
  by_cases hSbot : ∃ S' : Finset A, (↑S' : Set A) ⊆ S ∧ S'.inf id = ⊥
  · obtain ⟨S', hS', hbot⟩ := hSbot
    refine ⟨S', ∅, hS', by simp, ?_⟩
    rw [← map_finset_inf_eq canonicalCompletionOrthoHom S',
      ← map_finset_sup_eq canonicalCompletionOrthoHom ∅, hbot]
    exact OrderHomClass.mono canonicalCompletionOrthoHom bot_le
  by_cases hTbot : ∃ T' : Finset A, (↑T' : Set A) ⊆ T ∧ (T'.sup id)ᶜ = ⊥
  · obtain ⟨T', hT', htop⟩ := hTbot
    refine ⟨∅, T', by simp, hT', ?_⟩
    rw [← map_finset_inf_eq canonicalCompletionOrthoHom ∅,
      ← map_finset_sup_eq canonicalCompletionOrthoHom T', Ortholattice.compl_eq_bot.mp htop]
    exact OrderHomClass.mono canonicalCompletionOrthoHom le_top
  push Not at hSbot hTbot
  let x₀ : OrthoProperFilter A := generatedProperFilter S hSbot
  let y₀ : OrthoProperFilter A := mk ((Order.IsPFilter.of_def
    (F := {v : A | ∃ T' : Finset A, (↑T' : Set A) ⊆ T ∧ (T'.sup id)ᶜ ≤ v}) ⟨⊤, ∅, by simp, le_top⟩
    (fun v₁ ⟨T₁, hT₁, hv₁⟩ v₂ ⟨T₂, hT₂, hv₂⟩ ↦ by
      classical
      refine ⟨v₁ ⊓ v₂, ⟨T₁ ∪ T₂, (Finset.coe_union T₁ T₂) ▸ Set.union_subset hT₁ hT₂, ?_⟩,
        inf_le_left, inf_le_right⟩
      rw [Finset.sup_union, Ortholattice.compl_sup]; exact inf_le_inf hv₁ hv₂)
    (fun hle ⟨T', hT', hv⟩ ↦ ⟨T', hT', hv.trans hle⟩)).toPFilter)
    (Order.PFilter.isProper_iff_bot_notMem.mpr fun ⟨T', hT', hle⟩ ↦
      hTbot T' hT' (le_bot_iff.mp hle))
  have hx₀ : x₀ ∈ (⨅ a ∈ S, canonicalCompletionOrthoHom a) := by
    simp only [BiorthoClosed.mem_iInf_iff, mem_canonicalCompletionOrthoHom_iff]
    exact fun a ha ↦ subset_generatedProperFilter hSbot ha
  have hy₀ : y₀ ∈ (⨆ b ∈ T, canonicalCompletionOrthoHom b)ᶜ := by
    simp only [BiorthoClosed.compl_iSup, ← canonicalCompletionOrthoHom_compl,
      BiorthoClosed.mem_iInf_iff, mem_canonicalCompletionOrthoHom_iff]
    exact fun b hb ↦ ⟨{b}, by simpa using hb, by simp⟩
  obtain ⟨c, ⟨T', hT', hcT⟩, S', hS', hcS⟩ := BiorthoClosed.mem_compl_iff.mp hy₀ x₀ (hST hx₀)
  refine ⟨S', T', hS', hT', ?_⟩
  rw [← map_finset_inf_eq canonicalCompletionOrthoHom S',
    ← map_finset_sup_eq canonicalCompletionOrthoHom T']
  exact OrderHomClass.mono canonicalCompletionOrthoHom
    (hcS.trans (Ortholattice.compl_le_iff_compl_le.mp hcT))

/-- For any ortholattice `A`, `canonicalCompletionOrthoHom` into
`BiorthoClosed (OrthoProperFilter A)` is a canonical completion of `A`. -/
theorem isCanonicalCompletion_canonicalCompletionOrthoHom {A : Type*} [Ortholattice A] :
    IsCanonicalCompletion (canonicalCompletionOrthoHom (A := A)) :=
  ⟨canonicalCompletionOrthoHom_injective,
    ⟨isJoinOfMeetsDense_canonicalCompletionOrthoHom,
      isMeetOfJoinsDense_canonicalCompletionOrthoHom⟩,
    isCompactLatticeEmbedding_canonicalCompletionOrthoHom⟩

/-- Homomorphic embedding `a ↦ basicSet a` of an `I`-dimensional cylindric ortholattice `A` into
`BiorthoClosed (OrthoProperFilter A)`. -/
def canonicalCompletionCylOrthoHom {I A : Type*} [CylindricOrtholattice I A] :
    CylindricOrtholatticeHom I A (BiorthoClosed (OrthoProperFilter A)) where
  toBoundedLatticeHom := canonicalCompletionOrthoHom
  map_compl' := canonicalCompletionOrthoHom_compl
  map_cylExists' i a :=
    @canonicalCompletionOrthoHom_qExists A (DiagFreeCylindricOrtholattice.monadicOrtholattice i) a
  map_cylDiag' _ _ := rfl

/-- Underlying set of `canonicalCompletionCylOrthoHom a` is `basicSet a`. -/
@[simp, grind =] lemma coe_canonicalCompletionCylOrthoHom_apply {I A : Type*}
    [CylindricOrtholattice I A] (a : A) :
    (canonicalCompletionCylOrthoHom (I := I) a : Set (OrthoProperFilter A)) = basicSet a := rfl
/-- Membership characterization for `canonicalCompletionCylOrthoHom a`. -/
@[simp, grind =] lemma mem_canonicalCompletionCylOrthoHom_iff {I A : Type*}
    [CylindricOrtholattice I A] {a : A} {x : OrthoProperFilter A} :
    x ∈ canonicalCompletionCylOrthoHom (I := I) a ↔ a ∈ x := Iff.rfl
/-- `canonicalCompletionCylOrthoHom` is injective. -/
theorem canonicalCompletionCylOrthoHom_injective {I A : Type*} [CylindricOrtholattice I A] :
    Function.Injective (canonicalCompletionCylOrthoHom (I := I) (A := A)) :=
  canonicalCompletionOrthoHom_injective
/-- `canonicalCompletionCylOrthoHom` reflects and preserves the lattice order. -/
@[simp] theorem canonicalCompletionCylOrthoHom_le_iff {I A : Type*} [CylindricOrtholattice I A]
    {a b : A} :
    canonicalCompletionCylOrthoHom (I := I) a ≤ canonicalCompletionCylOrthoHom (I := I) b ↔
      a ≤ b := basicSet_subset_basicSet_iff

/-- For every `I`-dimensional cylindric ortholattice `A`, `canonicalCompletionCylOrthoHom` is a
canonical completion of `A`. -/
theorem isCanonicalCompletion_canonicalCompletionCylOrthoHom {I A : Type*}
    [CylindricOrtholattice I A] :
    IsCanonicalCompletion
      (canonicalCompletionCylOrthoHom (I := I) (A := A)).toBoundedLatticeHom :=
  isCanonicalCompletion_canonicalCompletionOrthoHom
end CanonicalCompletionEmbedding
end OrthoProperFilter

/-! ### Variety closure of cylindric ortholattices under canonical completions -/

namespace CylindricOrtholattice

/-- Transport the complete `CylindricOrtholattice` structure of
`BiorthoClosed (OrthoProperFilter A)` along `IsCanonicalCompletion.uniqueOrderIso` to any
canonical completion `(C, e)`, sharing `C`'s `Lattice` and `BoundedOrder` definitionally. -/
@[instance_reducible]
noncomputable def ofIsCanonicalCompletion {I A C : Type*} [CylindricOrtholattice I A]
    [CompleteLattice C] {e : BoundedLatticeHom A C} (he : IsCanonicalCompletion e) :
    CylindricOrtholattice I C :=
  let φ := OrthoProperFilter.isCanonicalCompletion_canonicalCompletionOrthoHom.uniqueOrderIso he
  { toLattice := inferInstance, toBoundedOrder := inferInstance, compl c := φ (φ.symm c)ᶜ
    compl_compl c := by
      simp only [OrderIso.symm_apply_apply, Ortholattice.compl_compl, OrderIso.apply_symm_apply]
    compl_anti h := φ.monotone (Ortholattice.compl_anti (φ.symm.monotone h))
    inf_compl_eq_bot c := by
      change c ⊓ φ (φ.symm c)ᶜ = ⊥; nth_rw 1 [← φ.apply_symm_apply c]
      rw [← map_inf, Ortholattice.inf_compl_eq_bot, map_bot]
    sup_compl_eq_top c := by
      change c ⊔ φ (φ.symm c)ᶜ = ⊤; nth_rw 1 [← φ.apply_symm_apply c]
      rw [← map_sup, Ortholattice.sup_compl_eq_top, map_top]
    cylExists i c := φ (cylExists i (φ.symm c))
    cylExists_sup _ _ _ := by rw [map_sup, cylExists_sup, map_sup]
    cylExists_bot _ := by rw [map_bot, cylExists_bot, map_bot]
    cylExists_idem _ _ := by rw [OrderIso.symm_apply_apply, cylExists_idem]
    le_cylExists i c := by
      simpa only [OrderIso.apply_symm_apply] using φ.monotone (le_cylExists i (φ.symm c))
    cylExists_compl_cylExists _ _ := by
      simp only [OrderIso.symm_apply_apply, cylExists_compl_cylExists]
    cylExists_comm i k _ := by simp only [OrderIso.symm_apply_apply, cylExists_comm i k]
    cylDiag i k := φ (cylDiag i k), cylDiag_symm i k := congrArg φ (cylDiag_symm i k)
    cylDiag_self _ := by rw [cylDiag_self, map_top]
    cylExists_cylDiag_inf_cylDiag {_ _ _} hik hlk := by
      rw [← map_inf, OrderIso.symm_apply_apply, cylExists_cylDiag_inf_cylDiag hik hlk] }

/-- Canonical `CylindricOrtholatticeEquiv` between `BiorthoClosed (OrthoProperFilter A)` and any
canonical completion `(C, e)` equipped with `CylindricOrtholattice.ofIsCanonicalCompletion he`. -/
noncomputable def equivBiorthoClosedOfIsCanonicalCompletion {I A C : Type*}
    [CylindricOrtholattice I A] [CompleteLattice C] {e : BoundedLatticeHom A C}
    (he : IsCanonicalCompletion e) :
    @CylindricOrtholatticeEquiv I (BiorthoClosed (OrthoProperFilter A)) C _
      (ofIsCanonicalCompletion he) :=
  let φ := OrthoProperFilter.isCanonicalCompletion_canonicalCompletionOrthoHom.uniqueOrderIso he
  @CylindricOrtholatticeEquiv.mk I (BiorthoClosed (OrthoProperFilter A)) C _
    (ofIsCanonicalCompletion he) φ
    (fun U ↦ by change φ Uᶜ = φ (φ.symm (φ U))ᶜ; rw [OrderIso.symm_apply_apply])
    (fun i U ↦ by
      change φ (cylExists i U) = φ (cylExists i (φ.symm (φ U))); rw [OrderIso.symm_apply_apply])
    (fun _ _ ↦ rfl)

/-- Upgrade any canonical-completion embedding `e : BoundedLatticeHom A C` of an `I`-dimensional
cylindric ortholattice `A` to a `CylindricOrtholatticeHom` into `(C, ofIsCanonicalCompletion he)`.
-/
noncomputable def homOfIsCanonicalCompletion {I A C : Type*} [CylindricOrtholattice I A]
    [CompleteLattice C] {e : BoundedLatticeHom A C} (he : IsCanonicalCompletion e) :
    @CylindricOrtholatticeHom I A C _ (ofIsCanonicalCompletion he) :=
  let _ : CylindricOrtholattice I C := ofIsCanonicalCompletion he
  let ψ := equivBiorthoClosedOfIsCanonicalCompletion he
  have he₀ := OrthoProperFilter.isCanonicalCompletion_canonicalCompletionOrthoHom (A := A)
  have hcomp : ∀ a : A, ψ (OrthoProperFilter.canonicalCompletionCylOrthoHom (I := I) a) = e a :=
    he₀.uniqueOrderIso_apply_coe he
  @CylindricOrtholatticeHom.mk I A C _ (ofIsCanonicalCompletion he) e
    (fun a ↦ by
      change e aᶜ = (e a)ᶜ; rw [← hcomp aᶜ, ← hcomp a, CylindricOrtholatticeHom.map_compl,
        CylindricOrtholatticeEquiv.map_compl])
    (fun i a ↦ by
      change e (cylExists i a) = cylExists i (e a)
      rw [← hcomp (cylExists i a), ← hcomp a, CylindricOrtholatticeHom.map_cylExists,
        CylindricOrtholatticeEquiv.map_cylExists])
    (fun i k ↦ by
      change e (cylDiag i k) = cylDiag i k
      rw [← hcomp (cylDiag i k), CylindricOrtholatticeHom.map_cylDiag,
        CylindricOrtholatticeEquiv.map_cylDiag])
end CylindricOrtholattice

/-- Every canonical completion `(C, e)` of an `I`-dimensional cylindric ortholattice `A` admits a
compatible `CylindricOrtholattice I C` structure making `e` a cylindric ortholattice homomorphism.
-/
theorem exists_cylindricOrtholattice_of_isCanonicalCompletion {I A C : Type*}
    [CylindricOrtholattice I A] [CompleteLattice C] {e : BoundedLatticeHom A C}
    (he : IsCanonicalCompletion e) :
    ∃ (instCOL : CylindricOrtholattice I C) (f : @CylindricOrtholatticeHom I A C _ instCOL),
      instCOL.toLattice = (inferInstance : Lattice C) ∧
        instCOL.toBoundedOrder ≍ (inferInstance : BoundedOrder C) ∧ (f : A → C) = e :=
  ⟨CylindricOrtholattice.ofIsCanonicalCompletion he,
    CylindricOrtholattice.homOfIsCanonicalCompletion he, rfl, HEq.rfl, rfl⟩

/-- The variety of `I`-dimensional cylindric ortholattices is closed under canonical completions:
every `I`-dimensional cylindric ortholattice `A` admits a complete `I`-dimensional cylindric
ortholattice `C` and an embedding `e : A → C` forming a canonical completion of `A`. -/
theorem exists_completeCylindricOrtholattice_isCanonicalCompletion (I : Type v) (A : Type u)
    [CylindricOrtholattice I A] :
    ∃ (C : Type u) (instCL : CompleteLattice C) (instCOL : CylindricOrtholattice I C)
      (e : @CylindricOrtholatticeHom I A C _ instCOL)
      (e₀ : @BoundedLatticeHom A C _ instCL.toLattice _ instCL.toBoundedOrder),
      instCOL.toLattice = instCL.toLattice ∧ instCOL.toBoundedOrder ≍ instCL.toBoundedOrder ∧
        (e : A → C) = e₀ ∧ @IsCanonicalCompletion A C _ _ instCL e₀ :=
  ⟨BiorthoClosed (OrthoProperFilter A), inferInstance, inferInstance,
    OrthoProperFilter.canonicalCompletionCylOrthoHom,
    OrthoProperFilter.canonicalCompletionOrthoHom, rfl, HEq.rfl, rfl,
    OrthoProperFilter.isCanonicalCompletion_canonicalCompletionOrthoHom⟩

/-! ### Closed completion elements and upper/lower canonical extension formulas -/

/-- An element `c : C` is a *closed* element (`c ∈ 𝓚`) relative to `e : A → C` if `c` is an
infimum of elements in `e '' S` for some `S ⊆ A`. -/
def IsClosedCompletionElem {A C : Type*} [CompleteLattice C] (e : A → C) (c : C) : Prop :=
  ∃ S : Set A, c = ⨅ a ∈ S, e a
/-- Definitional unfolding of `IsClosedCompletionElem`. -/
lemma isClosedCompletionElem_def {A C : Type*} [CompleteLattice C] (e : A → C) (c : C) :
    IsClosedCompletionElem e c = ∃ S : Set A, c = ⨅ a ∈ S, e a := rfl
/-- Logical characterization of `IsClosedCompletionElem`. -/
@[simp, grind =] lemma isClosedCompletionElem_iff {A C : Type*} [CompleteLattice C] {e : A → C}
    {c : C} : IsClosedCompletionElem e c ↔ ∃ S : Set A, c = ⨅ a ∈ S, e a := Iff.rfl

/-- Every closed element `c` relative to `e : A → C` equals the infimum of all `e b` above `c`. -/
theorem IsClosedCompletionElem.eq_iInf_ge {A C : Type*} [CompleteLattice C] {e : A → C} {c : C}
    (hc : IsClosedCompletionElem e c) : (⨅ (b : A) (_ : c ≤ e b), e b) = c := by
  refine le_antisymm ?_ (le_iInf₂ fun _ hb ↦ hb)
  obtain ⟨S, rfl⟩ := hc; exact le_iInf₂ fun a ha ↦ iInf₂_le a (iInf₂_le a ha)

/-- Under `IsJoinOfMeetsDense e`, every `a : C` equals the join of all closed elements below `a`.
-/
theorem IsJoinOfMeetsDense.iSup_isClosedCompletionElem {A C : Type*} [CompleteLattice C]
    {e : A → C} (hd : IsJoinOfMeetsDense e) (a : C) :
    (⨆ (c : C) (_ : c ≤ a) (_ : IsClosedCompletionElem e c), c) = a := by
  refine le_antisymm (iSup₂_le fun _ hc ↦ iSup_le fun _ ↦ hc) ?_
  conv_lhs => rw [hd.eq_iSup_iInf a]
  exact iSup₂_le fun S hS ↦ le_iSup₂_of_le (⨅ b ∈ S, e b) hS (le_iSup_of_le ⟨S, rfl⟩ le_rfl)

/-- Upper canonical extension `a^{⊥^σ} = ⨅_{c ≤ a, c ∈ 𝓚} ⨆_{c ≤ e b} e bᶜ` of complementation. -/
noncomputable def upperCanonicalCompl {A C : Type*} [Ortholattice A] [CompleteLattice C]
    (e : A → C) (a : C) : C :=
  ⨅ (c : C) (_ : c ≤ a) (_ : IsClosedCompletionElem e c), ⨆ (b : A) (_ : c ≤ e b), e bᶜ
/-- Unapplied definitional equality for `upperCanonicalCompl`. -/
lemma upperCanonicalCompl_def {A C : Type*} [Ortholattice A] [CompleteLattice C] (e : A → C) :
    upperCanonicalCompl e = fun a : C ↦
      ⨅ (c : C) (_ : c ≤ a) (_ : IsClosedCompletionElem e c), ⨆ (b : A) (_ : c ≤ e b), e bᶜ := rfl
/-- Pointwise formula for `upperCanonicalCompl`. -/
@[simp, grind =] lemma upperCanonicalCompl_apply {A C : Type*} [Ortholattice A]
    [CompleteLattice C] (e : A → C) (a : C) :
    upperCanonicalCompl e a =
      ⨅ (c : C) (_ : c ≤ a) (_ : IsClosedCompletionElem e c), ⨆ (b : A) (_ : c ≤ e b), e bᶜ := rfl

/-- Lower canonical extension `f^σ(a) = ⨆_{c ≤ a, c ∈ 𝓚} ⨅_{c ≤ e b} e (f b)` of `f : A → A`. -/
noncomputable def lowerCanonicalExists {A C : Type*} [CompleteLattice C] (e : A → C) (f : A → A)
    (a : C) : C :=
  ⨆ (c : C) (_ : c ≤ a) (_ : IsClosedCompletionElem e c), ⨅ (b : A) (_ : c ≤ e b), e (f b)
/-- Unapplied definitional equality for `lowerCanonicalExists`. -/
lemma lowerCanonicalExists_def {A C : Type*} [CompleteLattice C] (e : A → C) (f : A → A) :
    lowerCanonicalExists e f = fun a : C ↦
      ⨆ (c : C) (_ : c ≤ a) (_ : IsClosedCompletionElem e c), ⨅ (b : A) (_ : c ≤ e b), e (f b) :=
  rfl
/-- Pointwise formula for `lowerCanonicalExists`. -/
@[simp, grind =] lemma lowerCanonicalExists_apply {A C : Type*} [CompleteLattice C] (e : A → C)
    (f : A → A) (a : C) :
    lowerCanonicalExists e f a =
      ⨆ (c : C) (_ : c ≤ a) (_ : IsClosedCompletionElem e c), ⨅ (b : A) (_ : c ≤ e b), e (f b) :=
  rfl

namespace OrthoProperFilter

/-- On `BiorthoClosed (OrthoProperFilter A)`, `upperCanonicalCompl` coincides with `Uᶜ`. -/
theorem upperCanonicalCompl_eq_compl {A : Type*} [Ortholattice A]
    (U : BiorthoClosed (OrthoProperFilter A)) :
    upperCanonicalCompl (canonicalCompletionOrthoHom (A := A)) U = Uᶜ := by
  have hd := isCanonicalCompletion_canonicalCompletionOrthoHom (A := A) |>.isJoinOfMeetsDense
  rw [upperCanonicalCompl_apply]
  have hclosed : ∀ c : BiorthoClosed (OrthoProperFilter A),
      IsClosedCompletionElem (canonicalCompletionOrthoHom (A := A)) c →
        (⨆ (b : A) (_ : c ≤ canonicalCompletionOrthoHom b),
          canonicalCompletionOrthoHom bᶜ) = cᶜ := fun c hc ↦ by
    simp_rw [canonicalCompletionOrthoHom_compl, ← BiorthoClosed.compl_iInf]; rw [hc.eq_iInf_ge]
  refine (iInf_congr fun c ↦ iInf_congr fun _ ↦ iInf_congr fun hc ↦ hclosed c hc).trans ?_
  simp_rw [← BiorthoClosed.compl_iSup]
  exact congrArg Compl.compl (hd.iSup_isClosedCompletionElem U)

/-- On `BiorthoClosed (OrthoProperFilter A)` for a monadic ortholattice `A`, the lower canonical
extension `lowerCanonicalExists` of `qExists` coincides with `qExists`. -/
theorem lowerCanonicalExists_eq_qExists {A : Type*} [MonadicOrtholattice A]
    (U : BiorthoClosed (OrthoProperFilter A)) :
    lowerCanonicalExists (canonicalCompletionOrthoHom (A := A)) qExists U = qExists U := by
  have hd := isCanonicalCompletion_canonicalCompletionOrthoHom (A := A) |>.isJoinOfMeetsDense
  rw [lowerCanonicalExists_apply]
  have hclosed : ∀ c : BiorthoClosed (OrthoProperFilter A),
      IsClosedCompletionElem (canonicalCompletionOrthoHom (A := A)) c →
        (⨅ (b : A) (_ : c ≤ canonicalCompletionOrthoHom b),
          canonicalCompletionOrthoHom (qExists b)) = qExists c := by
    intro c ⟨S, hcS⟩
    refine le_antisymm ?_ (le_iInf₂ fun b hcb ↦ by
      rw [canonicalCompletionOrthoHom_qExists]; exact qExists_mono hcb)
    intro y hy
    simp only [BiorthoClosed.mem_iInf_iff, mem_canonicalCompletionOrthoHom_iff] at hy
    by_cases hSbot : ∃ S' : Finset A, (↑S' : Set A) ⊆ S ∧ S'.inf id = ⊥
    · obtain ⟨S', hS', hbot⟩ := hSbot
      have hcbot : c ≤ canonicalCompletionOrthoHom ⊥ := by
        rw [hcS, ← hbot, map_finset_inf_eq canonicalCompletionOrthoHom S']; exact biInf_mono hS'
      have hybot := hy ⊥ hcbot; rw [qExists_bot] at hybot; exact False.elim (y.bot_notMem hybot)
    · push Not at hSbot
      let x₀ : OrthoProperFilter A := generatedProperFilter S hSbot
      have hx₀c : x₀ ∈ c := by
        rw [hcS]; simp only [BiorthoClosed.mem_iInf_iff, mem_canonicalCompletionOrthoHom_iff]
        exact fun a ha ↦ subset_generatedProperFilter hSbot ha
      have hx₀y : x₀ ~[filterMonadicRel] y := fun b ⟨S', hS', hinf⟩ ↦ hy b <| by
        rw [hcS]
        exact (biInf_mono hS').trans
          ((map_finset_inf_eq canonicalCompletionOrthoHom S').symm.le.trans
            (OrderHomClass.mono canonicalCompletionOrthoHom hinf))
      exact Orthoframe.subset_orthCompl_orthCompl _ ⟨x₀, hx₀c, hx₀y⟩
  refine (iSup_congr fun c ↦ iSup_congr fun _ ↦ iSup_congr fun hc ↦ hclosed c hc).trans ?_
  simp_rw [← BiorthoClosed.qExists_iSup]
  exact congrArg qExists (hd.iSup_isClosedCompletionElem U)

/-- On `BiorthoClosed (OrthoProperFilter A)` for a diagonal-free cylindric ortholattice `A`,
`lowerCanonicalExists` of `cylExists i` coincides with `cylExists i`. -/
theorem lowerCanonicalExists_eq_cylExists {I A : Type*} [DiagFreeCylindricOrtholattice I A]
    (i : I) (U : BiorthoClosed (OrthoProperFilter A)) :
    lowerCanonicalExists (canonicalCompletionOrthoHom (A := A)) (cylExists i) U =
      cylExists i U :=
  @lowerCanonicalExists_eq_qExists A (DiagFreeCylindricOrtholattice.monadicOrtholattice i) U

section ConcreteWitness
attribute [local instance] setCylindricBooleanAlgebra

/-- Intended-domain witness confirming that `BiorthoClosed (OrthoProperFilter (MOL12 × Set _))` is
a complete non-distributive 2-dimensional cylindric ortholattice with distinct cylindrifications
and `⊥ < cylDiag 0 1 < ⊤`. -/
theorem mol12ProdSetFin2_canonicalCompletion_witness :
    let A := MOL12 × Set (Fin 2 → Bool)
    let C := BiorthoClosed (OrthoProperFilter A)
    (¬ ∀ U V W : C, U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W)) ∧
      (cylExists (I := Fin 2) (A := C) 0 ≠ cylExists (I := Fin 2) (A := C) 1) ∧
      (⊥ < (cylDiag (0 : Fin 2) (1 : Fin 2) : C) ∧
        (cylDiag (0 : Fin 2) (1 : Fin 2) : C) < ⊤) := by
  let A := MOL12 × Set (Fin 2 → Bool)
  let φ := canonicalCompletionCylOrthoHom (I := Fin 2) (A := A)
  have hinj := canonicalCompletionCylOrthoHom_injective (I := Fin 2) (A := A)
  obtain ⟨hndist, _, _, hcyl, hd_bot, hd_top⟩ := mol12ProdSetFin2_witness
  refine ⟨fun hdist ↦ hndist fun x y z ↦ hinj ?_,
    fun hEq ↦ hcyl (funext fun x ↦ hinj ?_),
    lt_of_le_of_ne bot_le fun hbot ↦ hd_bot.ne (hinj ?_),
    lt_of_le_of_ne le_top fun htop ↦ hd_top.ne (hinj ?_)⟩
  · simpa only [map_inf, map_sup] using hdist (φ x) (φ y) (φ z)
  · simpa only [CylindricOrtholatticeHom.map_cylExists] using congrFun hEq (φ x)
  · rw [map_bot, CylindricOrtholatticeHom.map_cylDiag, hbot]
  · rw [map_top, CylindricOrtholatticeHom.map_cylDiag, htop]
end ConcreteWitness

end OrthoProperFilter

end Papers.arxiv_2507_17715
