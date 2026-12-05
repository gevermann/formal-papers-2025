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

public import PaperLib.Topology.Spectral.UpperVietoris
public import Mathlib.Topology.Spectral.Hom
public import Papers.arxiv_2507_17715.Orthoframe
public import Papers.arxiv_2507_17715.SubbaseCompactness

/-!
# Monadic and Cylindric Upper Vietoris Orthospaces

This module formalizes compact open biorthogonally closed subsets $\mathcal{COB}(X)$, upper
Vietoris orthospaces (`UVOSpace`), monadic upper Vietoris orthospaces (`MonadicUVOSpace`), their
spectrality, coherence, sobriety, and specialization-order properties, diagonal-free and full
`I`-dimensional cylindric UVO-spaces (`DiagFreeCylindricUVOSpace`, `CylindricUVOSpace`), and the
dual `I`-dimensional cylindric ortholattice $\mathcal{A}_0(X) = \mathcal{COB}(X)$ from Sections 4
and 5 of Joseph McDonald, *Canonical completion and duality for cylindric ortholattices and
cylindric Boolean algebras* (`arXiv:2507.17715v1`), formalized under standard Lean axioms.

The source paper defines the specialization order $x \leqslant y$ on a topological space $X$ by
requiring every open neighborhood of $x$ to contain $y$, which coincides with Mathlib's
specialization relation `y ⤳ x` (`Specializes y x`).

## Main declarations

- `IsCoBiortho`, `CoBiortho`, `CoBiortho.toCompactOpens`, `CoBiortho.toBiorthoClosed`: compact
  open biorthogonally closed subsets $\mathcal{COB}(X)$ of a topological orthoframe.
- `UVOSpace`, `CoBiortho.instOrtholattice`, `coBiorthoFilterAt`,
  `UVOSpace.exists_coBiorthoFilterAt_eq`, `UVOSpace.coBiorthoFilterAt_injective`,
  `UVOSpace.existsUnique_coBiorthoFilterAt_eq`: upper Vietoris orthospaces, the ortholattice
  $\mathcal{COB}(X)$, and point proper filters $\mathcal{COB}_X(x)$.
- `MonadicUVOSpace`, `CoBiortho.instMonadicOrtholattice`, `existsRelImageCoBiortho`,
  `MonadicUVOSpace.not_rel_iff_exists_coBiortho`: monadic UVO-spaces and the monadic ortholattice
  structure on $\mathcal{COB}(X)$.
- `UVOSpace.instCompactSpace`, `UVOSpace.instPrespectralSpace`,
  `UVOSpace.instQuasiSeparatedSpace`, `UVOSpace.isCoherentSpace`, `UVOSpace.instQuasiSober`,
  `UVOSpace.instSpectralSpace`, `MonadicUVOSpace.spectralSpace`,
  `UVOSpace.compactOpensProperFilterAt`,
  `UVOSpace.existsUnique_compactOpensProperFilterAt_eq_of_isPrimeFilter`,
  `UVOSpace.existsUnique_compactOpensProperFilterAt_eq_of_isCompletelyPrime`,
  `isSpectralMap_iff_preimage_isCompact_isOpen`: unconditional spectrality, coherence, and
  compact-open filter sobriety of UVO-spaces and monadic UVO-spaces.
- `UVOSpace.specializes_antisymm`, `UVOSpace.mem_of_specializes_of_isBiorthoClosed`,
  `UVOSpace.exists_coBiortho_mem_notMem_of_not_specializes`,
  `UVOSpace.specializes_iff_coBiorthoFilterAt_le`,
  `MonadicUVOSpace.existsRelImageCoBiortho_subset_of_rel`,
  `MonadicUVOSpace.rel_iff_existsRelImageCoBiortho_subset`: specialization-order antisymmetry,
  basis separation, upward closure of biorthogonally closed sets, and relational filter inclusion.
- `DiagFreeCylindricUVOSpace`, `DiagFreeCylindricUVOSpace.monadicUVOSpace`, `CylindricUVOSpace`,
  `CylindricUVOSpace.diagCoBiortho`, `CoBiortho.instDiagFreeCylindricOrtholattice`,
  `CoBiortho.instCylindricOrtholattice`: diagonal-free and full `I`-dimensional cylindric
  UVO-spaces and their dual cylindric ortholattice $\mathcal{A}_0(X)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.17715v1`):

- Section 4, `\label{muvo}` (lines 316–333): `IsCoBiortho`, `CoBiortho`, `UVOSpace`,
  `CoBiortho.instOrtholattice`, `coBiorthoFilterAt`, `MonadicUVOSpace`,
  `CoBiortho.instMonadicOrtholattice`, `existsRelImageCoBiortho`,
  `MonadicUVOSpace.not_rel_iff_exists_coBiortho`.
- Section 4, spectrality and `\label{muvo is spectral}` (lines 335–351):
  `UVOSpace.instCompactSpace`, `UVOSpace.instPrespectralSpace`,
  `UVOSpace.instQuasiSeparatedSpace`, `UVOSpace.isCoherentSpace`, `UVOSpace.instQuasiSober`,
  `UVOSpace.instSpectralSpace`, `MonadicUVOSpace.spectralSpace`,
  `UVOSpace.compactOpensProperFilterAt`,
  `UVOSpace.existsUnique_compactOpensProperFilterAt_eq_of_isPrimeFilter`,
  `UVOSpace.existsUnique_compactOpensProperFilterAt_eq_of_isCompletelyPrime`.
- Section 4, `\label{muvo lemma}` (lines 353–369): `UVOSpace.specializes_antisymm`,
  `UVOSpace.mem_of_specializes_of_isBiorthoClosed`,
  `UVOSpace.exists_coBiortho_mem_notMem_of_not_specializes`,
  `UVOSpace.specializes_iff_coBiorthoFilterAt_le`,
  `MonadicUVOSpace.existsRelImageCoBiortho_subset_of_rel`,
  `MonadicUVOSpace.rel_iff_existsRelImageCoBiortho_subset`.
- Section 4, `\label{cuvo}` (lines 372–383): `DiagFreeCylindricUVOSpace`,
  `DiagFreeCylindricUVOSpace.monadicUVOSpace`, `CylindricUVOSpace`,
  `CylindricUVOSpace.isCoBiortho_orthoDiag`, `CylindricUVOSpace.diagCoBiortho`.
- Section 5, `\label{space to algebra}` (lines 444–449) and Section 6, spectral maps (line 491):
  `CoBiortho.instDiagFreeCylindricOrtholattice`, `CoBiortho.instCylindricOrtholattice`,
  `isSpectralMap_iff_preimage_isCompact_isOpen`.

-/

@[expose] public section

namespace Papers.arxiv_2507_17715

open scoped SetRel
open MonadicOrtholattice DiagFreeCylindricOrtholattice CylindricOrtholattice
open DiagFreeCylindricOrthoframe CylindricOrthoframe

/-! ### Compact open biorthogonally closed subsets $\mathcal{COB}(X)$ -/

/-- A subset $U \subseteq X$ of a topological orthoframe is compact open biorthogonally closed
(`IsCoBiortho`) if $U$ is quasi-compact, open, and biorthogonally closed ($U^{\perp\perp} = U$).
-/
def IsCoBiortho {X : Type*} [TopologicalSpace X] [Orthoframe X] (U : Set X) : Prop :=
  IsCompact U ∧ IsOpen U ∧ Orthoframe.IsBiorthoClosed U
lemma isCoBiortho_def {X : Type*} [TopologicalSpace X] [Orthoframe X] (U : Set X) :
    IsCoBiortho U = (IsCompact U ∧ IsOpen U ∧ Orthoframe.IsBiorthoClosed U) := rfl
@[grind =] lemma isCoBiortho_iff {X : Type*} [TopologicalSpace X] [Orthoframe X] {U : Set X} :
    IsCoBiortho U ↔ IsCompact U ∧ IsOpen U ∧ Orthoframe.IsBiorthoClosed U := Iff.rfl
/-- The empty subset $\emptyset \subseteq X$ satisfies `IsCoBiortho` in every topological
orthoframe. -/
theorem isCoBiortho_empty {X : Type*} [TopologicalSpace X] [Orthoframe X] :
    IsCoBiortho (∅ : Set X) :=
  ⟨isCompact_empty, isOpen_empty, Orthoframe.isBiorthoClosed_empty⟩

/-- The bundled collection $\mathcal{COB}(X)$ of compact open biorthogonally closed subsets of a
topological orthoframe `X`. -/
def CoBiortho (X : Type*) [TopologicalSpace X] [Orthoframe X] : Type _ :=
  {U : Set X // IsCoBiortho U}

namespace CoBiortho
section Orthoframe
variable {X : Type*} [TopologicalSpace X] [Orthoframe X]
/-- `SetLike` instance viewing an element of `CoBiortho X` as a subset of `X`. -/
instance instSetLike : SetLike (CoBiortho X) X where
  coe U := U.1; coe_injective _ _ h := Subtype.ext h
/-- Construct an element of `CoBiortho X` from `U : Set X` and `IsCoBiortho U`. -/
def mk (U : Set X) (hU : IsCoBiortho U) : CoBiortho X := ⟨U, hU⟩
lemma mk_def (U : Set X) (hU : IsCoBiortho U) : mk U hU = ⟨U, hU⟩ := rfl
/-- Pointwise extensionality for `CoBiortho X`. -/
@[ext] theorem ext {U V : CoBiortho X} (h : ∀ x : X, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h
@[simp, grind =] lemma coe_mk (U : Set X) (hU : IsCoBiortho U) : (mk U hU : Set X) = U := rfl
@[simp, grind =] lemma mem_mk (U : Set X) (hU : IsCoBiortho U) (x : X) :
    x ∈ mk U hU ↔ x ∈ U := Iff.rfl
/-- Every element of `CoBiortho X` satisfies `IsCoBiortho`. -/
theorem isCoBiortho (U : CoBiortho X) : IsCoBiortho (U : Set X) := U.2
/-- Every element of `CoBiortho X` is quasi-compact. -/
theorem isCompact (U : CoBiortho X) : IsCompact (U : Set X) := U.2.1
/-- Every element of `CoBiortho X` is open. -/
theorem isOpen (U : CoBiortho X) : IsOpen (U : Set X) := U.2.2.1
/-- Every element of `CoBiortho X` is biorthogonally closed. -/
theorem isBiorthoClosed (U : CoBiortho X) : Orthoframe.IsBiorthoClosed (U : Set X) := U.2.2.2
/-- Double orthogonal complementation fixes the underlying set of every `U : CoBiortho X`. -/
@[simp, grind =] theorem orthCompl_orthCompl_coe (U : CoBiortho X) :
    Orthoframe.orthCompl (Orthoframe.orthCompl (U : Set X)) = (U : Set X) := U.2.2.2
/-- Inclusion partial order on `CoBiortho X`. -/
instance instPartialOrder : PartialOrder (CoBiortho X) := PartialOrder.ofSetLike (CoBiortho X)
/-- Bottom element $\emptyset$ of `CoBiortho X`. -/
instance instOrderBot : OrderBot (CoBiortho X) where
  bot := mk ∅ isCoBiortho_empty; bot_le _ := Set.empty_subset _
@[simp, grind =] lemma coe_bot : ((⊥ : CoBiortho X) : Set X) = (∅ : Set X) := rfl
@[simp] lemma notMem_bot (x : X) : x ∉ (⊥ : CoBiortho X) := Set.notMem_empty x
/-- Canonical inclusion of `CoBiortho X` into `TopologicalSpace.CompactOpens X`. -/
def toCompactOpens (U : CoBiortho X) : TopologicalSpace.CompactOpens X :=
  ⟨⟨(U : Set X), U.isCompact⟩, U.isOpen⟩
lemma toCompactOpens_def (U : CoBiortho X) :
    U.toCompactOpens = ⟨⟨(U : Set X), U.isCompact⟩, U.isOpen⟩ := rfl
@[simp, grind =] lemma coe_toCompactOpens (U : CoBiortho X) :
    (U.toCompactOpens : Set X) = (U : Set X) := rfl
/-- `CoBiortho.toCompactOpens` is injective. -/
theorem toCompactOpens_injective : Function.Injective (toCompactOpens (X := X)) :=
  fun _ _ h ↦ ext fun x ↦ SetLike.ext_iff.mp h x
/-- Canonical inclusion of `CoBiortho X` into `BiorthoClosed X`. -/
def toBiorthoClosed (U : CoBiortho X) : BiorthoClosed X :=
  BiorthoClosed.mk (U : Set X) U.isBiorthoClosed
lemma toBiorthoClosed_def (U : CoBiortho X) :
    U.toBiorthoClosed = BiorthoClosed.mk (U : Set X) U.isBiorthoClosed := rfl
@[simp, grind =] lemma coe_toBiorthoClosed (U : CoBiortho X) :
    (U.toBiorthoClosed : Set X) = (U : Set X) := rfl
@[simp] lemma mem_toBiorthoClosed_iff {U : CoBiortho X} {x : X} :
    x ∈ U.toBiorthoClosed ↔ x ∈ U := Iff.rfl
/-- `CoBiortho.toBiorthoClosed` is injective. -/
theorem toBiorthoClosed_injective : Function.Injective (toBiorthoClosed (X := X)) :=
  fun _ _ h ↦ ext fun x ↦ SetLike.ext_iff.mp h x
/-- `CoBiortho.toBiorthoClosed` preserves `⊥`. -/
@[simp] theorem toBiorthoClosed_bot : (⊥ : CoBiortho X).toBiorthoClosed = ⊥ := rfl
end Orthoframe
end CoBiortho

/-! ### Upper Vietoris orthospaces (`UVOSpace`) and $\mathcal{COB}(X)$ ortholattice -/

/-- An *upper Vietoris orthospace* (`UVOSpace`) is a $T_0$ topological orthoframe `X` in which
$\mathcal{COB}(X)$ forms a topological basis closed under $\cap$ and $(\cdot)^\perp$, every proper
order filter in $\mathcal{COB}(X)$ equals $\{U \in \mathcal{COB}(X) \mid x \in U\}$ for some
$x \in X$, and orthogonal points are separated by $\mathcal{COB}(X)$ and its orthogonal
complements. -/
class UVOSpace (X : Type*) [TopologicalSpace X] extends Orthoframe X, T0Space X where
  /-- Compact open biorthogonally closed subsets form a topological basis for `X`. -/
  isTopologicalBasis_isCoBiortho : TopologicalSpace.IsTopologicalBasis {U : Set X | IsCoBiortho U}
  /-- Binary intersections preserve `IsCoBiortho`. -/
  inter_isCoBiortho : ∀ ⦃U V : Set X⦄, IsCoBiortho U → IsCoBiortho V → IsCoBiortho (U ∩ V)
  /-- Orthogonal polarity `Orthoframe.orthCompl` preserves `IsCoBiortho`. -/
  orthCompl_isCoBiortho : ∀ ⦃U : Set X⦄, IsCoBiortho U → IsCoBiortho (Orthoframe.orthCompl U)
  /-- Every proper filter in `CoBiortho X` is the neighborhood filter of some point `x : X`. -/
  exists_point_of_properFilter :
    ∀ ⦃F : Order.PFilter (CoBiortho X)⦄, F.IsProper →
      ∃ x : X, (F : Set (CoBiortho X)) = {U : CoBiortho X | x ∈ U}
  /-- Orthogonal points are separated by `U ∈ CoBiortho X` and `Orthoframe.orthCompl U`. -/
  exists_coBiortho_of_perp :
    ∀ ⦃x y : X⦄, x ~[Orthoframe.perp] y →
      ∃ U : Set X, IsCoBiortho U ∧ x ∈ U ∧ y ∈ Orthoframe.orthCompl U

/-- Extensionality for `UVOSpace` structures over a fixed topology on `X`. -/
@[ext] theorem UVOSpace.ext {X : Type*} [TopologicalSpace X] {inst₁ inst₂ : UVOSpace X}
    (h : ∀ x y : X,
      x ~[@Orthoframe.perp X inst₁.toOrthoframe] y ↔
        x ~[@Orthoframe.perp X inst₂.toOrthoframe] y) : inst₁ = inst₂ := by
  have hO : inst₁.toOrthoframe = inst₂.toOrthoframe := Orthoframe.ext h
  cases inst₁; cases inst₂; change _ = _ at hO; subst hO; rfl

/-- In any `UVOSpace`, `Set.univ` belongs to `IsCoBiortho` as $\emptyset^\perp$. -/
theorem isCoBiortho_univ {X : Type*} [TopologicalSpace X] [UVOSpace X] :
    IsCoBiortho (Set.univ : Set X) :=
  Orthoframe.orthCompl_empty (X := X) ▸ UVOSpace.orthCompl_isCoBiortho isCoBiortho_empty

/-- In any `UVOSpace`, biorthogonal closure of binary unions $(U \cup V)^{\perp\perp}$ preserves
`IsCoBiortho`. -/
theorem isCoBiortho_biorthoClosure_union {X : Type*} [TopologicalSpace X] [UVOSpace X]
    {U V : Set X} (hU : IsCoBiortho U) (hV : IsCoBiortho V) :
    IsCoBiortho (Orthoframe.orthCompl (Orthoframe.orthCompl (U ∪ V))) := by
  rw [Orthoframe.orthCompl_union]
  exact UVOSpace.orthCompl_isCoBiortho
    (UVOSpace.inter_isCoBiortho
      (UVOSpace.orthCompl_isCoBiortho hU) (UVOSpace.orthCompl_isCoBiortho hV))

namespace CoBiortho
section UVOSpace
variable {X : Type*} [TopologicalSpace X] [UVOSpace X]
/-- Ortholattice structure on `CoBiortho X` for a `UVOSpace` `X`, with $\bot = \emptyset$,
$\top = X$, $U \sqcap V = U \cap V$, $U \sqcup V = (U \cup V)^{\perp\perp}$, and
$U^c = U^\perp$. -/
instance instOrtholattice : Ortholattice (CoBiortho X) where
  __ := instPartialOrder; __ := instOrderBot
  top := mk Set.univ isCoBiortho_univ; le_top _ := Set.subset_univ _
  inf U V := mk ((U : Set X) ∩ (V : Set X))
    (UVOSpace.inter_isCoBiortho U.isCoBiortho V.isCoBiortho)
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sup U V := mk (Orthoframe.orthCompl (Orthoframe.orthCompl ((U : Set X) ∪ (V : Set X))))
    (isCoBiortho_biorthoClosure_union U.isCoBiortho V.isCoBiortho)
  le_sup_left _ _ := Set.subset_union_left.trans (Orthoframe.subset_orthCompl_orthCompl _)
  le_sup_right _ _ := Set.subset_union_right.trans (Orthoframe.subset_orthCompl_orthCompl _)
  sup_le _ _ W hUW hVW :=
    W.isBiorthoClosed.orthCompl_orthCompl_subset_iff.mpr (Set.union_subset hUW hVW)
  compl U := mk (Orthoframe.orthCompl (U : Set X)) (UVOSpace.orthCompl_isCoBiortho U.isCoBiortho)
  compl_compl U := SetLike.coe_injective U.isBiorthoClosed
  compl_anti h := Orthoframe.orthCompl_anti h
  inf_compl_eq_bot U := SetLike.coe_injective (Orthoframe.inter_orthCompl_self (U : Set X))
  sup_compl_eq_top U := SetLike.coe_injective <| by
    change Orthoframe.orthCompl
      (Orthoframe.orthCompl ((U : Set X) ∪ Orthoframe.orthCompl (U : Set X))) = Set.univ
    rw [Orthoframe.orthCompl_union_orthCompl, Orthoframe.orthCompl_empty]

@[simp, grind =] lemma coe_top : ((⊤ : CoBiortho X) : Set X) = (Set.univ : Set X) := rfl
@[simp, grind =] lemma coe_inf (U V : CoBiortho X) :
    ((U ⊓ V : CoBiortho X) : Set X) = (U : Set X) ∩ (V : Set X) := rfl
@[simp, grind =] lemma coe_sup (U V : CoBiortho X) :
    ((U ⊔ V : CoBiortho X) : Set X) =
      Orthoframe.orthCompl (Orthoframe.orthCompl ((U : Set X) ∪ (V : Set X))) := rfl
@[simp, grind =] lemma coe_compl (U : CoBiortho X) :
    ((Uᶜ : CoBiortho X) : Set X) = Orthoframe.orthCompl (U : Set X) := rfl
@[simp] lemma mem_top_iff (x : X) : x ∈ (⊤ : CoBiortho X) ↔ True := Iff.rfl
@[simp] lemma mem_inf_iff {U V : CoBiortho X} {x : X} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
@[simp] lemma mem_compl_iff {U : CoBiortho X} {x : X} :
    x ∈ Uᶜ ↔ ∀ y ∈ U, x ~[Orthoframe.perp] y := Iff.rfl
/-- `CoBiortho.toBiorthoClosed` preserves `⊤`. -/
@[simp] theorem toBiorthoClosed_top : (⊤ : CoBiortho X).toBiorthoClosed = ⊤ := rfl
/-- `CoBiortho.toBiorthoClosed` preserves binary meets `⊓`. -/
@[simp] theorem toBiorthoClosed_inf (U V : CoBiortho X) :
    (U ⊓ V).toBiorthoClosed = U.toBiorthoClosed ⊓ V.toBiorthoClosed := rfl
/-- `CoBiortho.toBiorthoClosed` preserves binary joins `⊔`. -/
@[simp] theorem toBiorthoClosed_sup (U V : CoBiortho X) :
    (U ⊔ V).toBiorthoClosed = U.toBiorthoClosed ⊔ V.toBiorthoClosed := rfl
/-- `CoBiortho.toBiorthoClosed` preserves orthocomplements `ᶜ`. -/
@[simp] theorem toBiorthoClosed_compl (U : CoBiortho X) :
    Uᶜ.toBiorthoClosed = U.toBiorthoClosedᶜ := rfl
end UVOSpace
end CoBiortho

/-- The point proper filter $\mathcal{COB}_X(x) = \{U \in \mathcal{COB}(X) \mid x \in U\}$ of a
point `x : X` in an upper Vietoris orthospace. -/
def coBiorthoFilterAt {X : Type*} [TopologicalSpace X] [UVOSpace X] (x : X) :
    OrthoProperFilter (CoBiortho X) :=
  OrthoProperFilter.mk
    ((Order.IsPFilter.of_def (F := {U : CoBiortho X | x ∈ U}) ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩)
      (fun hUV hxU ↦ hUV hxU)).toPFilter)
    (Order.PFilter.isProper_of_notMem (x := (⊥ : CoBiortho X)) (CoBiortho.notMem_bot x))
@[simp, grind =] lemma mem_coBiorthoFilterAt_iff {X : Type*} [TopologicalSpace X] [UVOSpace X]
    {x : X} {U : CoBiortho X} : U ∈ coBiorthoFilterAt x ↔ x ∈ U := Iff.rfl
@[simp] lemma coe_coBiorthoFilterAt {X : Type*} [TopologicalSpace X] [UVOSpace X] (x : X) :
    (coBiorthoFilterAt x : Set (CoBiortho X)) = {U : CoBiortho X | x ∈ U} := rfl

namespace UVOSpace
variable {X : Type*} [TopologicalSpace X] [UVOSpace X]
/-- Every proper filter in `CoBiortho X` equals `coBiorthoFilterAt x` for some point `x : X`. -/
theorem exists_coBiorthoFilterAt_eq (F : OrthoProperFilter (CoBiortho X)) :
    ∃ x : X, F = coBiorthoFilterAt x :=
  let ⟨x, hx⟩ := UVOSpace.exists_point_of_properFilter F.isProper; ⟨x, SetLike.ext' hx⟩

/-- On any `UVOSpace`, `coBiorthoFilterAt` is injective. -/
theorem coBiorthoFilterAt_injective : Function.Injective (coBiorthoFilterAt (X := X)) := by
  intro x y hxy
  have hle : ∀ {a b : X}, coBiorthoFilterAt a ≤ coBiorthoFilterAt b → b ⤳ a :=
    fun hab ↦ specializes_iff_forall_open.mpr fun W hW haW ↦ by
      obtain ⟨U, hU, haU, hUW⟩ :=
        UVOSpace.isTopologicalBasis_isCoBiortho.exists_subset_of_mem_open haW hW
      have hbU : CoBiortho.mk U hU ∈ coBiorthoFilterAt _ :=
        hab (mem_coBiorthoFilterAt_iff.mpr haU)
      exact hUW hbU
  exact ((hle hxy.ge).antisymm (hle hxy.le)).eq

/-- Every proper filter in `CoBiortho X` equals `coBiorthoFilterAt x` for a unique `x : X`. -/
theorem existsUnique_coBiorthoFilterAt_eq (F : OrthoProperFilter (CoBiortho X)) :
    ∃! x : X, F = coBiorthoFilterAt x := by
  obtain ⟨x, rfl⟩ := exists_coBiorthoFilterAt_eq F
  exact ⟨x, rfl, fun _ hy ↦ coBiorthoFilterAt_injective hy.symm⟩
end UVOSpace

/-! ### Monadic UVO-spaces (`MonadicUVOSpace`) and monadic ortholattice structure -/

/-- A *monadic upper Vietoris orthospace* (`MonadicUVOSpace`) is a topological space `X` that is
both a `MonadicOrthoframe` and a `UVOSpace`, whose accessibility relation `rel` preserves
`IsCoBiortho` under relational direct images and separates non-related pairs `(x, y)` via
relational images of `CoBiortho X` neighborhoods of `x`. -/
class MonadicUVOSpace (X : Type*) [TopologicalSpace X] extends
    UVOSpace X, MonadicOrthoframe X where
  /-- Direct relational image along `MonadicOrthoframe.rel` preserves `IsCoBiortho`. -/
  image_isCoBiortho : ∀ ⦃U : Set X⦄, IsCoBiortho U → IsCoBiortho (MonadicOrthoframe.rel.image U)
  /-- Whenever `¬ x ~[MonadicOrthoframe.rel] y`, some `V : CoBiortho X` containing `x` excludes
  `y` from the biorthogonal closure of `MonadicOrthoframe.rel.image V`. -/
  exists_coBiortho_of_not_rel :
    ∀ ⦃x y : X⦄, ¬ x ~[MonadicOrthoframe.rel] y →
      ∃ V : CoBiortho X, x ∈ V ∧
        y ∉ Orthoframe.orthCompl (Orthoframe.orthCompl (MonadicOrthoframe.rel.image (V : Set X)))

/-- Extensionality for `MonadicUVOSpace` structures over a fixed topology on `X`. -/
@[ext] theorem MonadicUVOSpace.ext {X : Type*} [TopologicalSpace X]
    {inst₁ inst₂ : MonadicUVOSpace X}
    (hperp : ∀ x y : X,
      x ~[@Orthoframe.perp X inst₁.toOrthoframe] y ↔
        x ~[@Orthoframe.perp X inst₂.toOrthoframe] y)
    (hrel : ∀ x y : X,
      x ~[@MonadicOrthoframe.rel X inst₁.toMonadicOrthoframe] y ↔
        x ~[@MonadicOrthoframe.rel X inst₂.toMonadicOrthoframe] y) : inst₁ = inst₂ := by
  have hUV : inst₁.toUVOSpace = inst₂.toUVOSpace := UVOSpace.ext hperp
  have hR : inst₁.rel = inst₂.rel := Set.ext fun ⟨x, y⟩ ↦ hrel x y
  cases inst₁; cases inst₂; change _ = _ at hUV hR; subst hUV; subst hR; rfl

namespace CoBiortho
section MonadicUVOSpace
variable {X : Type*} [TopologicalSpace X] [MonadicUVOSpace X]

private lemma toBiorthoClosed_mk_image (U : CoBiortho X) :
    (mk (MonadicOrthoframe.rel.image (U : Set X))
      (MonadicUVOSpace.image_isCoBiortho U.isCoBiortho)).toBiorthoClosed =
      qExists U.toBiorthoClosed :=
  SetLike.coe_injective (MonadicUVOSpace.image_isCoBiortho U.isCoBiortho).2.2.symm

/-- Monadic ortholattice structure on `CoBiortho X` for a `MonadicUVOSpace` `X`, with existential
quantifier $\exists_R U = R[U] = (R[U])^{\perp\perp}$. -/
instance instMonadicOrtholattice : MonadicOrtholattice (CoBiortho X) where
  qExists U := mk (MonadicOrthoframe.rel.image (U : Set X))
    (MonadicUVOSpace.image_isCoBiortho U.isCoBiortho)
  qExists_sup U V := toBiorthoClosed_injective <| by
    rw [toBiorthoClosed_mk_image, toBiorthoClosed_sup, qExists_sup, ← toBiorthoClosed_mk_image,
      ← toBiorthoClosed_mk_image, toBiorthoClosed_sup]
  qExists_bot := toBiorthoClosed_injective <| by
    rw [toBiorthoClosed_mk_image, toBiorthoClosed_bot, qExists_bot]
  qExists_idem U := toBiorthoClosed_injective <| by
    rw [toBiorthoClosed_mk_image, toBiorthoClosed_mk_image, qExists_idem]
  le_qExists U := MonadicOrthoframe.rel.self_subset_image (U : Set X)
  qExists_compl_qExists U := toBiorthoClosed_injective <| by
    rw [toBiorthoClosed_mk_image, toBiorthoClosed_compl, toBiorthoClosed_mk_image,
      qExists_compl_qExists]

@[simp, grind =] theorem coe_qExists (U : CoBiortho X) :
    ((qExists U : CoBiortho X) : Set X) = MonadicOrthoframe.rel.image (U : Set X) := rfl
/-- `CoBiortho.toBiorthoClosed` intertwines `MonadicOrtholattice.qExists`. -/
@[simp] theorem toBiorthoClosed_qExists (U : CoBiortho X) :
    (qExists U).toBiorthoClosed = qExists U.toBiorthoClosed :=
  toBiorthoClosed_mk_image U
end MonadicUVOSpace
end CoBiortho

/-- The image $\exists_R[\mathcal{COB}_X(x)] = \{\exists_R V \mid V \in \mathcal{COB}_X(x)\}$ of
the point filter `coBiorthoFilterAt x` under `qExists` in a `MonadicUVOSpace`. -/
def existsRelImageCoBiortho {X : Type*} [TopologicalSpace X] [MonadicUVOSpace X] (x : X) :
    Set (CoBiortho X) :=
  qExists '' (coBiorthoFilterAt x : Set (CoBiortho X))
lemma existsRelImageCoBiortho_def {X : Type*} [TopologicalSpace X] [MonadicUVOSpace X] (x : X) :
    existsRelImageCoBiortho x = qExists '' (coBiorthoFilterAt x : Set (CoBiortho X)) := rfl
@[simp, grind =] lemma mem_existsRelImageCoBiortho_iff {X : Type*} [TopologicalSpace X]
    [MonadicUVOSpace X] {x : X} {U : CoBiortho X} :
    U ∈ existsRelImageCoBiortho x ↔ ∃ V : CoBiortho X, x ∈ V ∧ qExists V = U := by
  simp [existsRelImageCoBiortho]

/-- Characterization of non-accessibility $\neg(x R y)$ in a `MonadicUVOSpace`: `¬ x ~[rel] y`
holds if and only if there exists `U : CoBiortho X` of the form `U = qExists V` with
`V ∈ coBiorthoFilterAt x` and `y ∉ U`. -/
theorem MonadicUVOSpace.not_rel_iff_exists_coBiortho {X : Type*} [TopologicalSpace X]
    [MonadicUVOSpace X] {x y : X} :
    ¬ x ~[MonadicOrthoframe.rel] y ↔
      ∃ U : CoBiortho X, (∃ V ∈ coBiorthoFilterAt x, U = qExists V) ∧ y ∉ U := by
  refine ⟨fun hnot ↦ ?_, fun ⟨U, ⟨V, hxV, hUV⟩, hyU⟩ hrel ↦ ?_⟩
  · obtain ⟨V, hxV, hy⟩ := MonadicUVOSpace.exists_coBiortho_of_not_rel hnot
    refine ⟨qExists V, ⟨V, hxV, rfl⟩, fun hyQ ↦ hy ?_⟩
    rw [(MonadicUVOSpace.image_isCoBiortho V.isCoBiortho).2.2]; exact hyQ
  · rw [hUV] at hyU; exact hyU ⟨x, hxV, hrel⟩

/-! ### Spectrality, coherence, and compact-open filter sobriety -/

namespace UVOSpace
variable {X : Type*} [TopologicalSpace X] [UVOSpace X]

/-- Every quasi-compact open subset of a `UVOSpace` is a finite union of `CoBiortho X` opens. -/
theorem exists_finset_coBiortho_eq_of_isCompact_isOpen {U : Set X}
    (hUc : IsCompact U) (hUo : IsOpen U) :
    ∃ s : Finset (CoBiortho X), U = ⋃ W ∈ s, (W : Set X) := by
  classical
  let Sub : Type _ := {W : CoBiortho X // (W : Set X) ⊆ U}
  have hcov : U ⊆ ⋃ w : Sub, (w.1 : Set X) := fun x hx ↦ by
    obtain ⟨W, hW, hxW, hWU⟩ :=
      UVOSpace.isTopologicalBasis_isCoBiortho.exists_subset_of_mem_open hx hUo
    exact Set.mem_iUnion.mpr ⟨⟨CoBiortho.mk W hW, hWU⟩, hxW⟩
  obtain ⟨t, ht⟩ :=
    hUc.elim_finite_subcover (fun w : Sub ↦ (w.1 : Set X)) (fun w ↦ w.1.isOpen) hcov
  refine ⟨t.image Subtype.val, Set.Subset.antisymm (ht.trans fun x hx ↦ ?_) ?_⟩
  · rcases Set.mem_iUnion₂.mp hx with ⟨w, hwt, hxw⟩
    exact Set.mem_iUnion₂.mpr ⟨w.1, Finset.mem_image_of_mem _ hwt, hxw⟩
  · refine Set.iUnion₂_subset fun W hW ↦ ?_
    rcases Finset.mem_image.mp hW with ⟨w, _, rfl⟩; exact w.2

/-- Every upper Vietoris orthospace is quasi-compact. -/
instance (priority := 100) instCompactSpace : CompactSpace X := ⟨isCoBiortho_univ.1⟩
/-- Every upper Vietoris orthospace is prespectral. -/
instance (priority := 100) instPrespectralSpace : PrespectralSpace X :=
  .of_isTopologicalBasis UVOSpace.isTopologicalBasis_isCoBiortho fun _ hU ↦ hU.1

/-- Every upper Vietoris orthospace is quasi-separated. -/
instance (priority := 100) instQuasiSeparatedSpace : QuasiSeparatedSpace X where
  inter_isCompact U V hUo hUc hVo hVc := by
    obtain ⟨s, rfl⟩ := exists_finset_coBiortho_eq_of_isCompact_isOpen hUc hUo
    obtain ⟨t, rfl⟩ := exists_finset_coBiortho_eq_of_isCompact_isOpen hVc hVo
    have hEq : (⋃ A ∈ s, (A : Set X)) ∩ (⋃ B ∈ t, (B : Set X)) =
        ⋃ A ∈ s, ⋃ B ∈ t, ((A ⊓ B : CoBiortho X) : Set X) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, CoBiortho.coe_inf]
      exact ⟨fun ⟨⟨A, hAs, hxA⟩, ⟨B, hBt, hxB⟩⟩ ↦ ⟨A, hAs, B, hBt, hxA, hxB⟩,
        fun ⟨A, hAs, B, hBt, hxA, hxB⟩ ↦ ⟨⟨A, hAs, hxA⟩, ⟨B, hBt, hxB⟩⟩⟩
    rw [hEq]
    exact s.finite_toSet.isCompact_biUnion fun A _ ↦
      t.finite_toSet.isCompact_biUnion fun B _ ↦ (A ⊓ B).isCompact

/-- Distributive lattice structure on `TopologicalSpace.CompactOpens X` for any `UVOSpace` `X`. -/
instance (priority := 100) instDistribLatticeCompactOpens :
    DistribLattice (TopologicalSpace.CompactOpens X) where
  __ := (inferInstance : SemilatticeSup (TopologicalSpace.CompactOpens X))
  __ := (inferInstance : SemilatticeInf (TopologicalSpace.CompactOpens X))
  le_sup_inf _ _ _ _ h := h.1.elim Or.inl fun hy ↦ h.2.elim Or.inl fun hz ↦ Or.inr ⟨hy, hz⟩

/-- Every upper Vietoris orthospace is a coherent topological space. -/
theorem isCoherentSpace : IsCoherentSpace X :=
  isCoherentSpace_iff_prespectralSpace_and_quasiSeparatedSpace.mpr ⟨inferInstance, inferInstance⟩

/-- Every upper Vietoris orthospace is quasi-sober. -/
instance (priority := 100) instQuasiSober : QuasiSober X where
  sober {S} hSirr hScl := by
    let F : Order.PFilter (CoBiortho X) :=
      (Order.IsPFilter.of_def (F := {U : CoBiortho X | (S ∩ (U : Set X)).Nonempty})
        ⟨⊤, by
          simpa only [Set.mem_ofPred_eq, CoBiortho.coe_top, Set.inter_univ] using hSirr.nonempty⟩
        (fun U hU V hV ↦ ⟨U ⊓ V,
          hSirr.isPreirreducible (U : Set X) (V : Set X) U.isOpen V.isOpen hU hV,
          inf_le_left, inf_le_right⟩)
        (fun hUV hU ↦ hU.mono (Set.inter_subset_inter_right S hUV))).toPFilter
    have hMemF : ∀ U : CoBiortho X, U ∈ F ↔ (S ∩ (U : Set X)).Nonempty := fun _ ↦ Iff.rfl
    have hProper : F.IsProper :=
      Order.PFilter.isProper_of_notMem (F := F) (x := ⊥) (by simp [hMemF])
    obtain ⟨x, hx⟩ := exists_coBiorthoFilterAt_eq (OrthoProperFilter.mk F hProper)
    have hMem : ∀ U : CoBiortho X, (S ∩ (U : Set X)).Nonempty ↔ x ∈ U := fun U ↦ by
      simpa only [OrthoProperFilter.mem_mk, hMemF, mem_coBiorthoFilterAt_iff] using
        SetLike.ext_iff.mp hx U
    have hxS : x ∈ S := by
      by_contra hxnot
      obtain ⟨U, hU, hxU, hUS⟩ :=
        UVOSpace.isTopologicalBasis_isCoBiortho.exists_subset_of_mem_open hxnot hScl.isOpen_compl
      obtain ⟨y, hyS, hyU⟩ := (hMem (CoBiortho.mk U hU)).mpr hxU
      exact hUS hyU hyS
    refine ⟨x, Set.Subset.antisymm
      (hScl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hxS)) (fun y hyS ↦ ?_)⟩
    by_contra hynot
    obtain ⟨U, hU, hyU, hUcl⟩ :=
      UVOSpace.isTopologicalBasis_isCoBiortho.exists_subset_of_mem_open hynot
        isClosed_closure.isOpen_compl
    exact hUcl ((hMem (CoBiortho.mk U hU)).mp ⟨y, hyS, hyU⟩)
      (subset_closure (Set.mem_singleton x))

/-- Every upper Vietoris orthospace is a spectral space. -/
instance (priority := 100) instSpectralSpace : SpectralSpace X where

/-- The proper filter $\mathcal{CO}_X(x) = \{U \in \mathcal{CO}(X) \mid x \in U\}$ of
quasi-compact open neighborhoods of `x` in a `UVOSpace` `X`. -/
def compactOpensProperFilterAt (x : X) : OrthoProperFilter (TopologicalSpace.CompactOpens X) :=
  OrthoProperFilter.mk
    ((Order.IsPFilter.of_def (F := {U : TopologicalSpace.CompactOpens X | x ∈ (U : Set X)})
      ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩)
      (fun hUV hxU ↦ hUV hxU)).toPFilter)
    (Order.PFilter.isProper_of_notMem (x := (⊥ : TopologicalSpace.CompactOpens X))
      (Set.notMem_empty x))
@[simp, grind =] lemma mem_compactOpensProperFilterAt_iff {x : X}
    {U : TopologicalSpace.CompactOpens X} :
    U ∈ compactOpensProperFilterAt x ↔ x ∈ (U : Set X) := Iff.rfl

/-- Compact-open prime-filter sobriety of a `UVOSpace`: every prime proper filter in
`TopologicalSpace.CompactOpens X` equals `compactOpensProperFilterAt x` for a unique `x : X`. -/
theorem existsUnique_compactOpensProperFilterAt_eq_of_isPrimeFilter
    {P : OrthoProperFilter (TopologicalSpace.CompactOpens X)} (hP : P.IsPrimeFilter) :
    ∃! x : X, P = compactOpensProperFilterAt x := by
  have htop : (⊤ : CoBiortho X).toCompactOpens = ⊤ := TopologicalSpace.CompactOpens.ext rfl
  have hbot : (⊥ : CoBiortho X).toCompactOpens = ⊥ := TopologicalSpace.CompactOpens.ext rfl
  have hinf : ∀ U V : CoBiortho X,
      (U ⊓ V).toCompactOpens = U.toCompactOpens ⊓ V.toCompactOpens :=
    fun _ _ ↦ TopologicalSpace.CompactOpens.ext rfl
  let F : Order.PFilter (CoBiortho X) :=
    (Order.IsPFilter.of_def (F := {W : CoBiortho X | W.toCompactOpens ∈ P})
      ⟨⊤, show (⊤ : CoBiortho X).toCompactOpens ∈ P by rw [htop]; exact P.top_mem⟩
      (fun U hU V hV ↦ ⟨U ⊓ V,
        show (U ⊓ V).toCompactOpens ∈ P by rw [hinf]; exact P.inf_mem hU hV,
        inf_le_left, inf_le_right⟩)
      (fun hUV hU ↦ P.mem_of_le hUV hU)).toPFilter
  have hMemF : ∀ W : CoBiortho X, W ∈ F ↔ W.toCompactOpens ∈ P := fun _ ↦ Iff.rfl
  have hFproper : F.IsProper :=
    Order.PFilter.isProper_of_notMem (F := F) (x := ⊥)
      (fun h ↦ P.bot_notMem (hbot ▸ (hMemF ⊥).mp h))
  obtain ⟨x, hx⟩ := exists_coBiorthoFilterAt_eq (OrthoProperFilter.mk F hFproper)
  have hW : ∀ W : CoBiortho X, W.toCompactOpens ∈ P ↔ x ∈ W := fun W ↦ by
    simpa only [OrthoProperFilter.mem_mk, hMemF, mem_coBiorthoFilterAt_iff] using
      SetLike.ext_iff.mp hx W
  have hSup :
      ∀ s : Finset (CoBiortho X), s.sup CoBiortho.toCompactOpens ∈ P ↔ ∃ W ∈ s, x ∈ W := by
    classical
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert a s _ ih =>
      simp only [Finset.sup_insert, Finset.mem_insert, exists_eq_or_imp, ← hW a]
      exact ⟨fun h ↦ (hP h).elim Or.inl (fun hs ↦ Or.inr (ih.mp hs)),
        fun h ↦ h.elim (P.mem_of_le le_sup_left) (fun hs ↦ P.mem_of_le le_sup_right (ih.mpr hs))⟩
  have hPx : P = compactOpensProperFilterAt x := OrthoProperFilter.ext fun K ↦ by
    obtain ⟨s, hs⟩ := exists_finset_coBiortho_eq_of_isCompact_isOpen K.isCompact K.isOpen
    have hKeq : K = s.sup CoBiortho.toCompactOpens :=
      TopologicalSpace.CompactOpens.ext <| hs.trans
        (TopologicalSpace.CompactOpens.coe_finsetSup (f := CoBiortho.toCompactOpens)).symm
    rw [hKeq, hSup s, mem_compactOpensProperFilterAt_iff, ← hKeq, hs]
    simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe]
  refine ⟨x, hPx, fun y hy ↦ coBiorthoFilterAt_injective (OrthoProperFilter.ext fun W ↦ ?_)⟩
  have hxy := SetLike.ext_iff.mp (hPx.symm.trans hy) W.toCompactOpens
  simpa only [mem_coBiorthoFilterAt_iff, mem_compactOpensProperFilterAt_iff,
    CoBiortho.coe_toCompactOpens, SetLike.mem_coe] using hxy.symm

/-- Compact-open completely-prime-filter sobriety of a `UVOSpace`: every completely prime proper
filter in `TopologicalSpace.CompactOpens X` equals `compactOpensProperFilterAt x` for a unique
point `x : X`. -/
theorem existsUnique_compactOpensProperFilterAt_eq_of_isCompletelyPrime
    {P : OrthoProperFilter (TopologicalSpace.CompactOpens X)} (hP : P.IsCompletelyPrime) :
    ∃! x : X, P = compactOpensProperFilterAt x :=
  existsUnique_compactOpensProperFilterAt_eq_of_isPrimeFilter hP.isPrimeFilter
end UVOSpace

/-- Every monadic upper Vietoris orthospace is a spectral space. -/
theorem MonadicUVOSpace.spectralSpace {X : Type*} [TopologicalSpace X] [MonadicUVOSpace X] :
    SpectralSpace X := inferInstance

/-- Into a prespectral target `Y`, a map `f : X → Y` is a spectral map if and only if the preimage
`f ⁻¹' U` of every quasi-compact open subset `U ⊆ Y` is quasi-compact and open in `X`. -/
theorem isSpectralMap_iff_preimage_isCompact_isOpen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PrespectralSpace Y] {f : X → Y} :
    IsSpectralMap f ↔
      ∀ ⦃U : Set Y⦄, IsCompact U → IsOpen U → IsCompact (f ⁻¹' U) ∧ IsOpen (f ⁻¹' U) := by
  refine ⟨fun hf _ hUc hUo ↦
      ⟨hf.isCompact_preimage_of_isOpen hUo hUc, hUo.preimage hf.continuous⟩,
    fun h ↦ ⟨continuous_def.mpr fun W hW ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_,
      fun _ hUo hUc ↦ (h hUc hUo).1⟩⟩
  obtain ⟨U, ⟨hUo, hUc⟩, hfxU, hUW⟩ :=
    (PrespectralSpace.isTopologicalBasis (X := Y)).exists_subset_of_mem_open hx hW
  exact ⟨f ⁻¹' U, Set.preimage_mono hUW, (h hUc hUo).2, hfxU⟩

/-! ### Specialization order, biorthogonal upward closure, and relational filter properties -/

/-- In any `UVOSpace`, the specialization order is antisymmetric (hence a partial order). -/
theorem UVOSpace.specializes_antisymm {X : Type*} [TopologicalSpace X] [UVOSpace X] {x y : X}
    (h₁ : x ⤳ y) (h₂ : y ⤳ x) : x = y :=
  (h₁.antisymm h₂).eq

/-- Every biorthogonally closed subset of a `UVOSpace` is upward closed in the paper's
specialization order (`y ⤳ x` and `x ∈ V` imply `y ∈ V`). -/
theorem UVOSpace.mem_of_specializes_of_isBiorthoClosed {X : Type*} [TopologicalSpace X]
    [UVOSpace X] {V : Set X} (hV : Orthoframe.IsBiorthoClosed V) {x y : X}
    (hyx : y ⤳ x) (hx : x ∈ V) : y ∈ V := by
  rw [← hV]; intro q hq
  obtain ⟨G, hG, hxG, hqG⟩ :=
    UVOSpace.exists_coBiortho_of_perp (Orthoframe.perp_symm (hq x hx))
  exact Orthoframe.perp_symm (hqG y (hyx.mem_open hG.2.1 hxG))

/-- Basis separation for the specialization order on a `UVOSpace`: if `¬ y ⤳ x`, there exists
`U : CoBiortho X` with `x ∈ U` and `y ∉ U`. -/
theorem UVOSpace.exists_coBiortho_mem_notMem_of_not_specializes {X : Type*} [TopologicalSpace X]
    [UVOSpace X] {x y : X} (h : ¬ y ⤳ x) : ∃ U : CoBiortho X, x ∈ U ∧ y ∉ U := by
  rw [specializes_iff_forall_open] at h; push Not at h
  obtain ⟨W, hW, hxW, hyW⟩ := h
  obtain ⟨U, hU, hxU, hUW⟩ :=
    UVOSpace.isTopologicalBasis_isCoBiortho.exists_subset_of_mem_open hxW hW
  exact ⟨CoBiortho.mk U hU, hxU, fun hyU ↦ hyW (hUW hyU)⟩

/-- In any `UVOSpace`, `y ⤳ x` holds iff `coBiorthoFilterAt x ≤ coBiorthoFilterAt y`. -/
theorem UVOSpace.specializes_iff_coBiorthoFilterAt_le {X : Type*} [TopologicalSpace X]
    [UVOSpace X] {x y : X} : y ⤳ x ↔ coBiorthoFilterAt x ≤ coBiorthoFilterAt y := by
  rw [specializes_iff_forall_open]
  refine ⟨fun h U hxU ↦ h U U.isOpen hxU, fun h W hW hxW ↦ ?_⟩
  obtain ⟨U, hU, hxU, hUW⟩ :=
    UVOSpace.isTopologicalBasis_isCoBiortho.exists_subset_of_mem_open hxW hW
  exact hUW (h (mem_coBiorthoFilterAt_iff.mpr hxU) : CoBiortho.mk U hU ∈ coBiorthoFilterAt y)

/-- In a `MonadicUVOSpace`, `x ~[MonadicOrthoframe.rel] y` implies
$\exists_R[\mathcal{COB}_X(x)] \subseteq \mathcal{COB}_X(y)$. -/
theorem MonadicUVOSpace.existsRelImageCoBiortho_subset_of_rel {X : Type*} [TopologicalSpace X]
    [MonadicUVOSpace X] {x y : X} (h : x ~[MonadicOrthoframe.rel] y) :
    existsRelImageCoBiortho x ⊆ (coBiorthoFilterAt y : Set (CoBiortho X)) := by
  rintro _ ⟨V, hxV, rfl⟩; exact ⟨x, hxV, h⟩

/-- In a `MonadicUVOSpace`, `x ~[MonadicOrthoframe.rel] y` holds if and only if
$\exists_R[\mathcal{COB}_X(x)] \subseteq \mathcal{COB}_X(y)$. -/
theorem MonadicUVOSpace.rel_iff_existsRelImageCoBiortho_subset {X : Type*} [TopologicalSpace X]
    [MonadicUVOSpace X] {x y : X} :
    x ~[MonadicOrthoframe.rel] y ↔
      existsRelImageCoBiortho x ⊆ (coBiorthoFilterAt y : Set (CoBiortho X)) := by
  refine ⟨existsRelImageCoBiortho_subset_of_rel, fun hsub ↦ ?_⟩
  by_contra hnot
  obtain ⟨U, ⟨V, hxV, rfl⟩, hyU⟩ := (not_rel_iff_exists_coBiortho (x := x) (y := y)).mp hnot
  exact hyU (hsub ⟨V, hxV, rfl⟩)

/-! ### Diagonal-free and full `I`-dimensional cylindric UVO-spaces and $\mathcal{A}_0(X)$ -/

/-- An *`I`-dimensional diagonal-free cylindric UVO-space* (`DiagFreeCylindricUVOSpace`) is a
topological space `X` that is an `I`-dimensional diagonal-free cylindric orthoframe and a
`UVOSpace` whose coordinate accessibility relations `(orthoRel i)` make each coordinate reduct a
`MonadicUVOSpace`. -/
class DiagFreeCylindricUVOSpace (I X : Type*) [TopologicalSpace X] extends
    UVOSpace X, DiagFreeCylindricOrthoframe I X where
  /-- Each coordinate relational image `(orthoRel i).image` preserves `IsCoBiortho`. -/
  image_orthoRel_isCoBiortho :
    ∀ (i : I) ⦃U : Set X⦄, IsCoBiortho U → IsCoBiortho ((orthoRel i).image U)
  /-- Whenever `¬ x ~[orthoRel i] y`, some `V : CoBiortho X` containing `x` excludes `y` from the
  biorthogonal closure of `(orthoRel i).image V`. -/
  exists_coBiortho_of_not_orthoRel :
    ∀ {i : I} ⦃x y : X⦄, ¬ x ~[orthoRel i] y →
      ∃ V : CoBiortho X, x ∈ V ∧
        y ∉ Orthoframe.orthCompl (Orthoframe.orthCompl ((orthoRel i).image (V : Set X)))

/-- Extensionality for `DiagFreeCylindricUVOSpace` structures over a fixed topology on `X`. -/
@[ext] theorem DiagFreeCylindricUVOSpace.ext {I X : Type*} [TopologicalSpace X]
    {inst₁ inst₂ : DiagFreeCylindricUVOSpace I X}
    (hperp : ∀ x y : X,
      x ~[@Orthoframe.perp X inst₁.toOrthoframe] y ↔
        x ~[@Orthoframe.perp X inst₂.toOrthoframe] y)
    (hrel : ∀ (i : I) (x y : X),
      x ~[@DiagFreeCylindricOrthoframe.orthoRel I X inst₁.toDiagFreeCylindricOrthoframe i] y ↔
        x ~[@DiagFreeCylindricOrthoframe.orthoRel I X inst₂.toDiagFreeCylindricOrthoframe i] y) :
    inst₁ = inst₂ := by
  have hUV : inst₁.toUVOSpace = inst₂.toUVOSpace := UVOSpace.ext hperp
  have hR : inst₁.orthoRel = inst₂.orthoRel := funext fun i ↦ Set.ext fun ⟨x, y⟩ ↦ hrel i x y
  cases inst₁; cases inst₂; change _ = _ at hUV hR; subst hUV; subst hR; rfl

/-- The `i`-th coordinate `MonadicUVOSpace` reduct of a `DiagFreeCylindricUVOSpace`, sharing
`toUVOSpace` and `DiagFreeCylindricOrthoframe.monadicOrthoframe i` definitionally. -/
@[instance_reducible]
def DiagFreeCylindricUVOSpace.monadicUVOSpace {I X : Type*} [TopologicalSpace X]
    [DiagFreeCylindricUVOSpace I X] (i : I) : MonadicUVOSpace X where
  rel := orthoRel i
  isMonadicOrthoframeRel := DiagFreeCylindricOrthoframe.isMonadicOrthoframeRel i
  image_isCoBiortho := DiagFreeCylindricUVOSpace.image_orthoRel_isCoBiortho i
  exists_coBiortho_of_not_rel := DiagFreeCylindricUVOSpace.exists_coBiortho_of_not_orthoRel

/-- An *`I`-dimensional cylindric UVO-space* (`CylindricUVOSpace`) expands an `I`-dimensional
diagonal-free cylindric UVO-space by compact open biorthogonally closed diagonal subsets
`orthoDiag i k`. -/
class CylindricUVOSpace (I X : Type*) [TopologicalSpace X] extends
    DiagFreeCylindricUVOSpace I X, CylindricOrthoframe I X where
  /-- Each diagonal subset `orthoDiag i k` is quasi-compact in `X`. -/
  isCompact_orthoDiag : ∀ i k : I, IsCompact (orthoDiag i k)
  /-- Each diagonal subset `orthoDiag i k` is open in `X`. -/
  isOpen_orthoDiag : ∀ i k : I, IsOpen (orthoDiag i k)

/-- Extensionality for `CylindricUVOSpace` structures over a fixed topology on `X`. -/
@[ext] theorem CylindricUVOSpace.ext {I X : Type*} [TopologicalSpace X]
    {inst₁ inst₂ : CylindricUVOSpace I X}
    (hperp : ∀ x y : X,
      x ~[@Orthoframe.perp X inst₁.toOrthoframe] y ↔
        x ~[@Orthoframe.perp X inst₂.toOrthoframe] y)
    (hrel : ∀ (i : I) (x y : X),
      x ~[@DiagFreeCylindricOrthoframe.orthoRel I X inst₁.toDiagFreeCylindricOrthoframe i] y ↔
        x ~[@DiagFreeCylindricOrthoframe.orthoRel I X inst₂.toDiagFreeCylindricOrthoframe i] y)
    (hdiag : ∀ (i k : I) (x : X),
      x ∈ @CylindricOrthoframe.orthoDiag I X inst₁.toCylindricOrthoframe i k ↔
        x ∈ @CylindricOrthoframe.orthoDiag I X inst₂.toCylindricOrthoframe i k) :
    inst₁ = inst₂ := by
  have hDF : inst₁.toDiagFreeCylindricUVOSpace = inst₂.toDiagFreeCylindricUVOSpace :=
    DiagFreeCylindricUVOSpace.ext hperp hrel
  have hD : inst₁.orthoDiag = inst₂.orthoDiag :=
    funext fun i ↦ funext fun k ↦ Set.ext (hdiag i k)
  cases inst₁; cases inst₂; change _ = _ at hDF hD; subst hDF; subst hD; rfl

/-- In any `CylindricUVOSpace`, every diagonal subset `orthoDiag i k` belongs to `IsCoBiortho`. -/
theorem CylindricUVOSpace.isCoBiortho_orthoDiag {I X : Type*} [TopologicalSpace X]
    [CylindricUVOSpace I X] (i k : I) : IsCoBiortho (orthoDiag (I := I) (X := X) i k) :=
  ⟨CylindricUVOSpace.isCompact_orthoDiag i k, CylindricUVOSpace.isOpen_orthoDiag i k,
    CylindricOrthoframe.isBiorthoClosed_orthoDiag i k⟩

/-- Bundled diagonal element $\Delta_{i,k} \in \mathcal{COB}(X)$ of a `CylindricUVOSpace`. -/
def CylindricUVOSpace.diagCoBiortho {I X : Type*} [TopologicalSpace X]
    [CylindricUVOSpace I X] (i k : I) : CoBiortho X :=
  CoBiortho.mk (orthoDiag i k) (CylindricUVOSpace.isCoBiortho_orthoDiag i k)
@[simp, grind =] theorem CylindricUVOSpace.coe_diagCoBiortho {I X : Type*} [TopologicalSpace X]
    [CylindricUVOSpace I X] (i k : I) :
    (CylindricUVOSpace.diagCoBiortho (I := I) (X := X) i k : Set X) = orthoDiag i k := rfl
@[simp, grind =] theorem CylindricUVOSpace.mem_diagCoBiortho_iff {I X : Type*}
    [TopologicalSpace X] [CylindricUVOSpace I X] {i k : I} {x : X} :
    x ∈ CylindricUVOSpace.diagCoBiortho (I := I) i k ↔ x ∈ orthoDiag i k := Iff.rfl

namespace CoBiortho
section DiagFreeCylindric
variable {I X : Type*} [TopologicalSpace X] [DiagFreeCylindricUVOSpace I X]
/-- Dual `I`-dimensional diagonal-free cylindric ortholattice structure on `CoBiortho X` for a
`DiagFreeCylindricUVOSpace`, with $\exists_{R_i} U = R_i[U]$, sharing `CoBiortho.instOrtholattice`
definitionally. -/
instance instDiagFreeCylindricOrtholattice : DiagFreeCylindricOrtholattice I (CoBiortho X) :=
  let instM (i : I) :=
    @CoBiortho.instMonadicOrtholattice X _ (DiagFreeCylindricUVOSpace.monadicUVOSpace (I := I) i)
  { cylExists i U := mk ((orthoRel i).image (U : Set X))
      (DiagFreeCylindricUVOSpace.image_orthoRel_isCoBiortho i U.isCoBiortho),
    cylExists_sup i := @qExists_sup _ (instM i), cylExists_bot i := @qExists_bot _ (instM i),
    cylExists_idem i := @qExists_idem _ (instM i), le_cylExists i := @le_qExists _ (instM i),
    cylExists_compl_cylExists i := @qExists_compl_qExists _ (instM i),
    cylExists_comm i k U :=
      SetLike.coe_injective (DiagFreeCylindricOrthoframe.orthoRel_image_comm i k (U : Set X)) }
@[simp, grind =] theorem coe_cylExists (i : I) (U : CoBiortho X) :
    ((cylExists i U : CoBiortho X) : Set X) = (orthoRel i).image (U : Set X) := rfl
/-- `CoBiortho.toBiorthoClosed` intertwines `DiagFreeCylindricOrtholattice.cylExists`. -/
@[simp] theorem toBiorthoClosed_cylExists (i : I) (U : CoBiortho X) :
    (cylExists i U).toBiorthoClosed = cylExists i U.toBiorthoClosed :=
  SetLike.coe_injective
    (DiagFreeCylindricUVOSpace.image_orthoRel_isCoBiortho i U.isCoBiortho).2.2.symm
end DiagFreeCylindric

section Cylindric
variable {I X : Type*} [TopologicalSpace X] [CylindricUVOSpace I X]
/-- Dual `I`-dimensional cylindric ortholattice $\mathcal{A}_0(X) = \mathcal{COB}(X)$ of a
`CylindricUVOSpace` `X`, with $\exists_{R_i} U = R_i[U]$ and $\delta_{i,k} = \Delta_{i,k}$,
sharing `CoBiortho.instDiagFreeCylindricOrtholattice` definitionally. -/
instance instCylindricOrtholattice : CylindricOrtholattice I (CoBiortho X) where
  cylDiag := CylindricUVOSpace.diagCoBiortho
  cylDiag_symm i k := SetLike.coe_injective (orthoDiag_symm (X := X) i k)
  cylDiag_self i := SetLike.coe_injective (orthoDiag_self (X := X) i)
  cylExists_cylDiag_inf_cylDiag {_ _ _} hik hlk :=
    SetLike.coe_injective (image_orthoDiag_inter_orthoDiag hik hlk)
@[simp, grind =] theorem coe_cylDiag (i k : I) :
    ((cylDiag i k : CoBiortho X) : Set X) = orthoDiag i k := rfl
/-- `CoBiortho.toBiorthoClosed` intertwines `CylindricOrtholattice.cylDiag`. -/
@[simp] theorem toBiorthoClosed_cylDiag (i k : I) :
    (cylDiag i k : CoBiortho X).toBiorthoClosed = cylDiag i k := rfl
end Cylindric
end CoBiortho

end Papers.arxiv_2507_17715
