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

public import Papers.arxiv_2507_17715.CylindricOrtholattice

/-!
# Orthoframes, Monadic Orthoframes, Cylindric Orthoframes, and Biorthogonal Algebras

This module formalizes orthoframes, biorthogonally closed subsets, Birkhoff's complete ortholattice
construction, Harding's monadic orthoframes and complete monadic ortholattice construction, and
diagonal-free and full `I`-dimensional cylindric orthoframes with their complete cylindric
ortholattice representation from Section 2 of Joseph McDonald, *Canonical completion and duality
for cylindric ortholattices and cylindric Boolean algebras* (`arXiv:2507.17715v1`), formalized
under standard Lean axioms.

For an orthoframe $\langle X, \perp \rangle$ with irreflexive, symmetric orthogonality
$\perp \subseteq X \times X$, the polar map
$U^\perp = \{x \in X \mid \forall y \in U,\, x \perp y\}$ induces biorthogonal closure
$U \mapsto U^{\perp\perp}$, whose fixed points $\mathcal{B}(X)$ form a complete ortholattice.
Adding a reflexive, transitive relation $R$ with $R[R[\{x\}]^\perp] \subseteq R[\{x\}]^\perp$ makes
$U \mapsto R[U]^{\perp\perp}$ a quantifier on $\mathcal{B}(X)$, and commuting families $(R_i)$ with
biorthogonally closed diagonals $(\Delta_{i,k})$ make $\mathcal{B}(X)$ a complete `I`-dimensional
cylindric ortholattice.

## Main declarations

- `Orthoframe`, `Orthoframe.orthCompl`, `Orthoframe.closureOperator`, `Orthoframe.IsBiorthoClosed`:
  orthoframes, orthogonal polarity $U^\perp$, biorthogonal closure, and biorthogonally closed sets.
- `BiorthoClosed`, `BiorthoClosed.instCompleteLattice`, `BiorthoClosed.instOrtholattice`:
  the complete ortholattice $\mathcal{B}(X)$ of biorthogonally closed subsets of an orthoframe.
- `IsMonadicOrthoframeRel`, `MonadicOrthoframe`,
  `MonadicOrthoframe.image_orthCompl_image_singleton`,
  `MonadicOrthoframe.mem_orthCompl_image_singleton_comm`, `MonadicOrthoframe.image_orthCompl_image`,
  `MonadicOrthoframe.orthCompl_image_orthCompl_orthCompl`,
  `MonadicOrthoframe.biorthoClosure_image_biorthoClosure`, `BiorthoClosed.instMonadicOrtholattice`:
  monadic orthoframes, polarity symmetry, and Harding's complete monadic ortholattice.
- `DiagFreeCylindricOrthoframe`, `CylindricOrthoframe`, `CylindricOrthoframe.diagBiorthoClosed`,
  `BiorthoClosed.instDiagFreeCylindricOrtholattice`, `BiorthoClosed.instCylindricOrtholattice`:
  diagonal-free and full `I`-dimensional cylindric orthoframes and $\mathcal{B}(X)$.
- `Orthoframe.discrete`, `setCylOrthoRel`, `setCylindricOrthoframe`, `fin2BoolCylindricOrthoframe`,
  `fin2BoolCylindricOrthoframe_witness`, `exists_not_isBiorthoClosed`: concrete witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.17715v1`):

- Section 2, `\label{of}` (lines 154–161): `Orthoframe`, `Orthoframe.orthCompl`,
  `Orthoframe.closureOperator`, `Orthoframe.IsBiorthoClosed`, `BiorthoClosed`.
- Section 2, `\label{mof}` (lines 163–173): `IsMonadicOrthoframeRel`, `MonadicOrthoframe`,
  `IsMonadicOrthoframeRel.monadicOrthoframe`, `MonadicOrthoframe.image_orthCompl_image_singleton`,
  `MonadicOrthoframe.mem_orthCompl_image_singleton_comm`, `MonadicOrthoframe.image_orthCompl_image`,
  `MonadicOrthoframe.orthCompl_image_orthCompl_orthCompl`,
  `MonadicOrthoframe.biorthoClosure_image_biorthoClosure`.
- Section 2, `\label{col}` (lines 174–186): `DiagFreeCylindricOrthoframe`,
  `DiagFreeCylindricOrthoframe.monadicOrthoframe`, `CylindricOrthoframe`,
  `CylindricOrthoframe.diagBiorthoClosed`.
- Section 2, `\label{set representation}` (lines 188–194): `BiorthoClosed.instCompleteLattice`,
  `BiorthoClosed.instOrtholattice`, `BiorthoClosed.instMonadicOrtholattice`,
  `BiorthoClosed.instDiagFreeCylindricOrtholattice`, `BiorthoClosed.instCylindricOrtholattice`,
  `setCylindricOrthoframe`, `fin2BoolCylindricOrthoframe`, `fin2BoolCylindricOrthoframe_witness`,
  `exists_not_isBiorthoClosed`.

-/

@[expose] public section

namespace Papers.arxiv_2507_17715

open scoped SetRel
open MonadicOrtholattice DiagFreeCylindricOrtholattice CylindricOrtholattice

/-! ### Orthoframes, orthogonal polarity, and Birkhoff's complete ortholattice -/

/-- An *orthoframe* is a carrier type `X` equipped with an irreflexive, symmetric orthogonality
relation `perp : SetRel X X`. -/
class Orthoframe (X : Type*) where
  /-- The binary orthogonality relation $\perp \subseteq X \times X$. -/
  perp : SetRel X X
  /-- Irreflexivity of orthogonality: $\neg (x \perp x)$. -/
  isIrrefl_perp : perp.IsIrrefl
  /-- Symmetry of orthogonality: $x \perp y \Rightarrow y \perp x$. -/
  isSymm_perp : perp.IsSymm

namespace Orthoframe
/-- Two `Orthoframe` structures on `X` agree when their orthogonality relations agree pointwise. -/
@[ext] theorem ext {X : Type*} {inst₁ inst₂ : Orthoframe X}
    (h : ∀ x y : X, x ~[@Orthoframe.perp X inst₁] y ↔ x ~[@Orthoframe.perp X inst₂] y) :
    inst₁ = inst₂ := by
  have hperp : inst₁.perp = inst₂.perp := Set.ext fun ⟨x, y⟩ ↦ h x y
  cases inst₁; cases inst₂; cases hperp; rfl
/-- Two `Orthoframe` structures on `X` agree when their `perp` carriers are equal. -/
theorem ext_perp {X : Type*} {inst₁ inst₂ : Orthoframe X} (h : inst₁.perp = inst₂.perp) :
    inst₁ = inst₂ := ext fun x y ↦ Set.ext_iff.mp h (x, y)

section Basic
variable {X : Type*} [Orthoframe X]
/-- `SetRel.IsIrrefl` instance for `Orthoframe.perp`. -/
instance instIsIrreflPerp : (perp (X := X)).IsIrrefl := Orthoframe.isIrrefl_perp
/-- `SetRel.IsSymm` instance for `Orthoframe.perp`. -/
instance instIsSymmPerp : (perp (X := X)).IsSymm := Orthoframe.isSymm_perp
/-- Orthogonality is irreflexive: `¬ x ~[perp] x`. -/
@[simp] theorem perp_irrefl (x : X) : ¬ x ~[perp] x := perp.irrefl x
/-- Orthogonal points in an orthoframe are distinct. -/
theorem perp_ne {x y : X} (h : x ~[perp] y) : x ≠ y := fun hxy ↦ perp_irrefl x (hxy ▸ h)
/-- Orthogonality is symmetric: `x ~[perp] y → y ~[perp] x`. -/
theorem perp_symm {x y : X} (h : x ~[perp] y) : y ~[perp] x := perp.symm h
/-- Symmetry equivalence for orthogonality: `x ~[perp] y ↔ y ~[perp] x`. -/
theorem perp_comm {x y : X} : x ~[perp] y ↔ y ~[perp] x := perp.comm

/-- The orthogonal complement $U^\perp = \{x \in X \mid \forall y \in U,\, x \perp y\}$ of $U$. -/
def orthCompl (U : Set X) : Set X := {x : X | ∀ y ∈ U, x ~[perp] y}
lemma orthCompl_def (U : Set X) : orthCompl U = {x : X | ∀ y ∈ U, x ~[perp] y} := rfl
@[simp, grind =] lemma mem_orthCompl_iff {U : Set X} {x : X} :
    x ∈ orthCompl U ↔ ∀ y ∈ U, x ~[perp] y := Iff.rfl
@[simp] theorem orthCompl_empty : orthCompl (∅ : Set X) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hy ↦ False.elim hy
@[simp] theorem orthCompl_univ : orthCompl (Set.univ : Set X) = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx ↦ perp_irrefl x (hx x (Set.mem_univ x))
/-- Orthogonal complement of a singleton `{x}` in an orthoframe. -/
theorem orthCompl_singleton (x : X) : orthCompl ({x} : Set X) = {y : X | y ~[perp] x} := by
  ext y; simp
/-- `Orthoframe.orthCompl` reverses subset inclusion. -/
theorem orthCompl_anti {U V : Set X} (h : U ⊆ V) : orthCompl V ⊆ orthCompl U :=
  fun _ hx y hy ↦ hx y (h hy)
/-- Symmetric Galois polarity law `U ⊆ orthCompl V ↔ V ⊆ orthCompl U`. -/
theorem subset_orthCompl_iff {U V : Set X} : U ⊆ orthCompl V ↔ V ⊆ orthCompl U :=
  ⟨fun h _ hy _ hx ↦ perp_symm (h hx _ hy), fun h _ hx _ hy ↦ perp_symm (h hy _ hx)⟩
/-- Extensiveness of biorthogonal closure: $U \subseteq U^{\perp\perp}$. -/
theorem subset_orthCompl_orthCompl (U : Set X) : U ⊆ orthCompl (orthCompl U) :=
  subset_orthCompl_iff.mp Set.Subset.rfl
@[simp] theorem orthCompl_orthCompl_orthCompl (U : Set X) :
    orthCompl (orthCompl (orthCompl U)) = orthCompl U :=
  Set.Subset.antisymm (orthCompl_anti (subset_orthCompl_orthCompl U))
    (subset_orthCompl_orthCompl (orthCompl U))
/-- De Morgan law $(U \cup V)^\perp = U^\perp \cap V^\perp$ for `Orthoframe.orthCompl`. -/
theorem orthCompl_union (U V : Set X) : orthCompl (U ∪ V) = orthCompl U ∩ orthCompl V :=
  Set.ext fun _ ↦ ⟨fun h ↦ ⟨fun y hy ↦ h y (Or.inl hy), fun y hy ↦ h y (Or.inr hy)⟩,
    fun h y hy ↦ hy.elim (h.1 y) (h.2 y)⟩
/-- Indexed De Morgan law $(\bigcup_i f_i)^\perp = \bigcap_i f_i^\perp$. -/
theorem orthCompl_iUnion {ι : Sort*} (f : ι → Set X) :
    orthCompl (⋃ i, f i) = ⋂ i, orthCompl (f i) := by
  ext x; simp only [mem_orthCompl_iff, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i y hy ↦ h y i hy, fun h y i hy ↦ h i y hy⟩
/-- Bounded indexed De Morgan law $(\bigcup_{i \in s} f_i)^\perp = \bigcap_{i \in s} f_i^\perp$. -/
theorem orthCompl_biUnion {ι : Type*} (s : Set ι) (f : ι → Set X) :
    orthCompl (⋃ i ∈ s, f i) = ⋂ i ∈ s, orthCompl (f i) := by
  ext x; simp only [mem_orthCompl_iff, Set.mem_iUnion, Set.mem_iInter, exists_prop]
  exact ⟨fun h i hi y hy ↦ h y ⟨i, hi, hy⟩, fun h y ⟨i, hi, hy⟩ ↦ h i hi y hy⟩
/-- Set-family De Morgan law $(\bigcup_0 S)^\perp = \bigcap_{U \in S} U^\perp$. -/
theorem orthCompl_sUnion (S : Set (Set X)) : orthCompl (⋃₀ S) = ⋂ U ∈ S, orthCompl U := by
  rw [Set.sUnion_eq_biUnion, orthCompl_biUnion]
@[simp] theorem inter_orthCompl_self (U : Set X) : U ∩ orthCompl U = ∅ :=
  Set.eq_empty_of_forall_notMem fun x ⟨hxU, hxO⟩ ↦ perp_irrefl x (hxO x hxU)
@[simp] theorem orthCompl_inter_self (U : Set X) : orthCompl U ∩ U = ∅ := by
  rw [Set.inter_comm, inter_orthCompl_self]
@[simp] theorem orthCompl_union_orthCompl (U : Set X) : orthCompl (U ∪ orthCompl U) = ∅ := by
  rw [orthCompl_union, inter_orthCompl_self]
/-- Absorbing biorthogonal closures inside binary unions under `orthCompl`. -/
theorem orthCompl_orthCompl_orthCompl_union (U V : Set X) :
    orthCompl (orthCompl (orthCompl U) ∪ orthCompl (orthCompl V)) = orthCompl (U ∪ V) := by
  rw [orthCompl_union, orthCompl_orthCompl_orthCompl, orthCompl_orthCompl_orthCompl,
    ← orthCompl_union]

variable (X) in
/-- Biorthogonal closure $U \mapsto U^{\perp\perp}$ bundled as a `ClosureOperator (Set X)`. -/
def closureOperator : ClosureOperator (Set X) where
  toFun U := orthCompl (orthCompl U)
  monotone' _ _ h := orthCompl_anti (orthCompl_anti h)
  le_closure' := subset_orthCompl_orthCompl
  idempotent' U := orthCompl_orthCompl_orthCompl (orthCompl U)
@[simp, grind =] lemma closureOperator_apply (U : Set X) :
    closureOperator X U = orthCompl (orthCompl U) := rfl

/-- A subset $U \subseteq X$ of an orthoframe is *biorthogonally closed* if $U^{\perp\perp} = U$. -/
def IsBiorthoClosed (U : Set X) : Prop := orthCompl (orthCompl U) = U
lemma isBiorthoClosed_def (U : Set X) : IsBiorthoClosed U = (orthCompl (orthCompl U) = U) := rfl
@[simp, grind =] lemma isBiorthoClosed_iff {U : Set X} :
    IsBiorthoClosed U ↔ orthCompl (orthCompl U) = U := Iff.rfl
@[simp, grind =] lemma isClosed_closureOperator_iff {U : Set X} :
    (closureOperator X).IsClosed U ↔ IsBiorthoClosed U := Iff.rfl
/-- `IsBiorthoClosed U` holds if and only if $U^{\perp\perp} \subseteq U$. -/
theorem isBiorthoClosed_iff_subset {U : Set X} :
    IsBiorthoClosed U ↔ orthCompl (orthCompl U) ⊆ U :=
  ⟨fun h ↦ h.subset, fun h ↦ Set.Subset.antisymm h (subset_orthCompl_orthCompl U)⟩
/-- For biorthogonally closed $V$, $U^{\perp\perp} \subseteq V$ iff $U \subseteq V$. -/
theorem IsBiorthoClosed.orthCompl_orthCompl_subset_iff {U V : Set X} (hV : IsBiorthoClosed V) :
    orthCompl (orthCompl U) ⊆ V ↔ U ⊆ V :=
  ⟨(subset_orthCompl_orthCompl U).trans, fun h ↦ (orthCompl_anti (orthCompl_anti h)).trans hV.le⟩
/-- The empty set is biorthogonally closed in every orthoframe. -/
theorem isBiorthoClosed_empty : IsBiorthoClosed (∅ : Set X) := by simp
/-- The full carrier `Set.univ` is biorthogonally closed in every orthoframe. -/
theorem isBiorthoClosed_univ : IsBiorthoClosed (Set.univ : Set X) := by simp
/-- Every orthogonal complement $U^\perp$ is biorthogonally closed. -/
theorem isBiorthoClosed_orthCompl (U : Set X) : IsBiorthoClosed (orthCompl U) :=
  orthCompl_orthCompl_orthCompl U
/-- Binary intersections preserve biorthogonally closed subsets. -/
theorem IsBiorthoClosed.inter {U V : Set X} (hU : IsBiorthoClosed U) (hV : IsBiorthoClosed V) :
    IsBiorthoClosed (U ∩ V) :=
  isBiorthoClosed_iff_subset.mpr <|
    Set.subset_inter ((orthCompl_anti (orthCompl_anti Set.inter_subset_left)).trans hU.le)
      ((orthCompl_anti (orthCompl_anti Set.inter_subset_right)).trans hV.le)
/-- Arbitrary indexed intersections preserve biorthogonally closed subsets. -/
theorem isBiorthoClosed_iInter {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsBiorthoClosed (f i)) :
    IsBiorthoClosed (⋂ i, f i) :=
  isBiorthoClosed_iff_subset.mpr <| Set.subset_iInter fun i ↦
    (orthCompl_anti (orthCompl_anti (Set.iInter_subset f i))).trans (hf i).le
/-- Arbitrary set-family intersections preserve biorthogonally closed subsets. -/
theorem isBiorthoClosed_sInter {S : Set (Set X)} (hS : ∀ U ∈ S, IsBiorthoClosed U) :
    IsBiorthoClosed (⋂₀ S) :=
  isBiorthoClosed_iff_subset.mpr <| Set.subset_sInter fun U hU ↦
    (orthCompl_anti (orthCompl_anti (Set.sInter_subset_of_mem hU))).trans (hS U hU).le
end Basic
end Orthoframe

/-- The bundled collection $\mathcal{B}(X)$ of biorthogonally closed subsets of an orthoframe. -/
def BiorthoClosed (X : Type*) [Orthoframe X] : Type _ :=
  {U : Set X // Orthoframe.IsBiorthoClosed U}

namespace BiorthoClosed
section Orthoframe
variable {X : Type*} [Orthoframe X]
/-- `SetLike` instance viewing an element of `BiorthoClosed X` as a subset of `X`. -/
instance instSetLike : SetLike (BiorthoClosed X) X where
  coe U := U.1; coe_injective _ _ h := Subtype.ext h
/-- Construct an element of `BiorthoClosed X` from `U : Set X` and `Orthoframe.IsBiorthoClosed`. -/
def mk (U : Set X) (hU : Orthoframe.IsBiorthoClosed U) : BiorthoClosed X := ⟨U, hU⟩
lemma mk_def (U : Set X) (hU : Orthoframe.IsBiorthoClosed U) : mk U hU = ⟨U, hU⟩ := rfl
/-- Pointwise extensionality for `BiorthoClosed X`. -/
@[ext] theorem ext {U V : BiorthoClosed X} (h : ∀ x : X, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h
@[simp, grind =] lemma coe_mk (U : Set X) (hU : Orthoframe.IsBiorthoClosed U) :
    (mk U hU : Set X) = U := rfl
@[simp, grind =] lemma mem_mk (U : Set X) (hU : Orthoframe.IsBiorthoClosed U) (x : X) :
    x ∈ mk U hU ↔ x ∈ U := Iff.rfl
/-- Every element of `BiorthoClosed X` satisfies `Orthoframe.IsBiorthoClosed`. -/
theorem isBiorthoClosed (U : BiorthoClosed X) : Orthoframe.IsBiorthoClosed (U : Set X) := U.2
@[simp, grind =] theorem orthCompl_orthCompl_coe (U : BiorthoClosed X) :
    Orthoframe.orthCompl (Orthoframe.orthCompl (U : Set X)) = (U : Set X) := U.2
/-- Bundled biorthogonal closure sending `S : Set X` to $S^{\perp\perp} \in \mathcal{B}(X)$. -/
def closure (S : Set X) : BiorthoClosed X :=
  mk (Orthoframe.orthCompl (Orthoframe.orthCompl S)) (Orthoframe.isBiorthoClosed_orthCompl _)
@[simp, grind =] lemma coe_closure (S : Set X) :
    (closure S : Set X) = Orthoframe.orthCompl (Orthoframe.orthCompl S) := rfl
/-- Inclusion partial order on `BiorthoClosed X`. -/
instance instPartialOrder : PartialOrder (BiorthoClosed X) :=
  PartialOrder.ofSetLike (BiorthoClosed X)

/-- Complete lattice structure on $\mathcal{B}(X)$ with meet $\cap$, join $(U \cup V)^{\perp\perp}$,
infimum $\bigcap_0$, supremum $(\bigcup_0 \mathcal{S})^{\perp\perp}$, $\bot = \emptyset$, and
$\top = X$. -/
instance instCompleteLattice : CompleteLattice (BiorthoClosed X) where
  __ := instPartialOrder
  bot := mk ∅ Orthoframe.isBiorthoClosed_empty; bot_le _ := Set.empty_subset _
  top := mk Set.univ Orthoframe.isBiorthoClosed_univ; le_top _ := Set.subset_univ _
  inf U V := mk ((U : Set X) ∩ (V : Set X)) (U.isBiorthoClosed.inter V.isBiorthoClosed)
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sup U V := mk (Orthoframe.orthCompl (Orthoframe.orthCompl ((U : Set X) ∪ (V : Set X))))
    (Orthoframe.isBiorthoClosed_orthCompl _)
  le_sup_left _ _ := Set.subset_union_left.trans (Orthoframe.subset_orthCompl_orthCompl _)
  le_sup_right _ _ := Set.subset_union_right.trans (Orthoframe.subset_orthCompl_orthCompl _)
  sup_le _ _ W hUW hVW :=
    W.isBiorthoClosed.orthCompl_orthCompl_subset_iff.mpr (Set.union_subset hUW hVW)
  sInf S := mk (⋂₀ (SetLike.coe '' S))
    (Orthoframe.isBiorthoClosed_sInter fun _ ⟨U, _, hU⟩ ↦ hU ▸ U.isBiorthoClosed)
  isGLB_sInf _ := ⟨fun _ hU ↦ Set.sInter_subset_of_mem (Set.mem_image_of_mem SetLike.coe hU),
    fun _ hW ↦ Set.subset_sInter fun _ ⟨_, hUS, hU⟩ ↦ hU ▸ hW hUS⟩
  sSup S := mk (Orthoframe.orthCompl (Orthoframe.orthCompl (⋃₀ (SetLike.coe '' S))))
    (Orthoframe.isBiorthoClosed_orthCompl _)
  isLUB_sSup _ := ⟨fun _ hU ↦ (Set.subset_sUnion_of_mem (Set.mem_image_of_mem SetLike.coe hU)).trans
      (Orthoframe.subset_orthCompl_orthCompl _),
    fun W hW ↦ W.isBiorthoClosed.orthCompl_orthCompl_subset_iff.mpr
      (Set.sUnion_subset fun _ ⟨_, hUS, hU⟩ ↦ hU ▸ hW hUS)⟩

/-- Orthogonal complementation $U \mapsto U^\perp$ on `BiorthoClosed X`. -/
instance instCompl : Compl (BiorthoClosed X) where
  compl U := mk (Orthoframe.orthCompl (U : Set X)) (Orthoframe.isBiorthoClosed_orthCompl _)

@[simp, grind =] lemma coe_bot : ((⊥ : BiorthoClosed X) : Set X) = (∅ : Set X) := rfl
@[simp, grind =] lemma coe_top : ((⊤ : BiorthoClosed X) : Set X) = (Set.univ : Set X) := rfl
@[simp, grind =] lemma coe_inf (U V : BiorthoClosed X) :
    ((U ⊓ V : BiorthoClosed X) : Set X) = (U : Set X) ∩ (V : Set X) := rfl
@[simp, grind =] lemma coe_sup (U V : BiorthoClosed X) :
    ((U ⊔ V : BiorthoClosed X) : Set X) =
      Orthoframe.orthCompl (Orthoframe.orthCompl ((U : Set X) ∪ (V : Set X))) := rfl
@[simp] lemma coe_sInf (S : Set (BiorthoClosed X)) :
    ((sInf S : BiorthoClosed X) : Set X) = ⋂ U ∈ S, (U : Set X) := Set.sInter_image SetLike.coe S
lemma coe_sInf_eq_sInter (S : Set (BiorthoClosed X)) :
    ((sInf S : BiorthoClosed X) : Set X) = ⋂₀ (SetLike.coe '' S) := rfl
@[simp] lemma coe_iInf {ι : Sort*} (f : ι → BiorthoClosed X) :
    ((⨅ i, f i : BiorthoClosed X) : Set X) = ⋂ i, (f i : Set X) := by
  rw [iInf, coe_sInf, Set.biInter_range]
@[simp] lemma coe_sSup (S : Set (BiorthoClosed X)) :
    ((sSup S : BiorthoClosed X) : Set X) =
      Orthoframe.orthCompl (Orthoframe.orthCompl (⋃ U ∈ S, (U : Set X))) :=
  congrArg (fun T ↦ Orthoframe.orthCompl (Orthoframe.orthCompl T)) (Set.sUnion_image SetLike.coe S)
lemma coe_sSup_eq_sUnion (S : Set (BiorthoClosed X)) :
    ((sSup S : BiorthoClosed X) : Set X) =
      Orthoframe.orthCompl (Orthoframe.orthCompl (⋃₀ (SetLike.coe '' S))) := rfl
@[simp] lemma coe_iSup {ι : Sort*} (f : ι → BiorthoClosed X) :
    ((⨆ i, f i : BiorthoClosed X) : Set X) =
      Orthoframe.orthCompl (Orthoframe.orthCompl (⋃ i, (f i : Set X))) := by
  rw [iSup, coe_sSup, Set.biUnion_range]
@[simp, grind =] lemma coe_compl (U : BiorthoClosed X) :
    ((Uᶜ : BiorthoClosed X) : Set X) = Orthoframe.orthCompl (U : Set X) := rfl
@[simp] lemma mem_bot_iff (x : X) : x ∈ (⊥ : BiorthoClosed X) ↔ False := Iff.rfl
@[simp] lemma mem_top_iff (x : X) : x ∈ (⊤ : BiorthoClosed X) ↔ True := Iff.rfl
@[simp] lemma mem_inf_iff {U V : BiorthoClosed X} {x : X} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
@[simp] lemma mem_sInf_iff {S : Set (BiorthoClosed X)} {x : X} :
    x ∈ sInf S ↔ ∀ U ∈ S, x ∈ U := by rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl
@[simp] lemma mem_iInf_iff {ι : Sort*} {f : ι → BiorthoClosed X} {x : X} :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl
@[simp] lemma mem_compl_iff {U : BiorthoClosed X} {x : X} :
    x ∈ Uᶜ ↔ ∀ y ∈ U, x ~[Orthoframe.perp] y := Iff.rfl

/-- Birkhoff's complete ortholattice structure on `BiorthoClosed X` under $\cap$,
$U \sqcup V = (U \cup V)^{\perp\perp}$, and $U^\perp$. -/
instance instOrtholattice : Ortholattice (BiorthoClosed X) where
  compl_compl U := SetLike.coe_injective U.isBiorthoClosed
  compl_anti h := Orthoframe.orthCompl_anti h
  inf_compl_eq_bot U := SetLike.coe_injective (Orthoframe.inter_orthCompl_self (U : Set X))
  sup_compl_eq_top U := SetLike.coe_injective <| by
    rw [coe_sup, coe_compl, Orthoframe.orthCompl_union_orthCompl, Orthoframe.orthCompl_empty,
      coe_top]

/-- De Morgan law `(⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ` in `BiorthoClosed X`. -/
theorem compl_iSup {ι : Sort*} (f : ι → BiorthoClosed X) : (⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ :=
  SetLike.coe_injective <| by
    rw [coe_compl, coe_iSup, Orthoframe.orthCompl_orthCompl_orthCompl, Orthoframe.orthCompl_iUnion,
      coe_iInf]
    rfl

/-- De Morgan law `(⨅ i, f i)ᶜ = ⨆ i, (f i)ᶜ` in `BiorthoClosed X`. -/
theorem compl_iInf {ι : Sort*} (f : ι → BiorthoClosed X) : (⨅ i, f i)ᶜ = ⨆ i, (f i)ᶜ := by
  have h := compl_iSup (fun i ↦ (f i)ᶜ)
  simp only [Ortholattice.compl_compl] at h
  exact Ortholattice.compl_injective (by rw [Ortholattice.compl_compl, h])
end Orthoframe
end BiorthoClosed

/-! ### Monadic orthoframes and Harding's complete monadic ortholattice -/

/-- Predicate asserting that `R : SetRel X X` is a monadic orthoframe relation on an orthoframe `X`:
`R` is reflexive, transitive, and each $(R[\{x\}])^\perp$ is closed under `R.image`. -/
def IsMonadicOrthoframeRel {X : Type*} [Orthoframe X] (R : SetRel X X) : Prop :=
  R.IsRefl ∧ R.IsTrans ∧
    ∀ x : X, R.image (Orthoframe.orthCompl (R.image {x})) ⊆ Orthoframe.orthCompl (R.image {x})
lemma isMonadicOrthoframeRel_def {X : Type*} [Orthoframe X] (R : SetRel X X) :
    IsMonadicOrthoframeRel R = (R.IsRefl ∧ R.IsTrans ∧
      ∀ x : X, R.image (Orthoframe.orthCompl (R.image {x})) ⊆ Orthoframe.orthCompl (R.image {x})) :=
  rfl
@[grind =] lemma isMonadicOrthoframeRel_iff {X : Type*} [Orthoframe X] {R : SetRel X X} :
    IsMonadicOrthoframeRel R ↔ R.IsRefl ∧ R.IsTrans ∧
      ∀ x : X, R.image (Orthoframe.orthCompl (R.image {x})) ⊆ Orthoframe.orthCompl (R.image {x}) :=
  Iff.rfl

/-- A *monadic orthoframe* is an orthoframe `X` equipped with a reflexive, transitive relation
`rel : SetRel X X` satisfying $R[R[\{x\}]^\perp] \subseteq R[\{x\}]^\perp$ for every $x \in X$. -/
class MonadicOrthoframe (X : Type*) extends Orthoframe X where
  /-- Accessibility relation $R \subseteq X \times X$ of the monadic orthoframe. -/
  rel : SetRel X X
  /-- Reflexivity, transitivity, and $(R[\{x\}])^\perp$-stability of `rel`. -/
  isMonadicOrthoframeRel : IsMonadicOrthoframeRel rel

/-- Equip an orthoframe `X` with a `MonadicOrthoframe` structure from `IsMonadicOrthoframeRel R`,
sharing `toOrthoframe` definitionally. -/
@[instance_reducible]
def IsMonadicOrthoframeRel.monadicOrthoframe {X : Type*} [Orthoframe X] {R : SetRel X X}
    (hR : IsMonadicOrthoframeRel R) : MonadicOrthoframe X where
  rel := R; isMonadicOrthoframeRel := hR

namespace MonadicOrthoframe
/-- Extensionality for `MonadicOrthoframe` structures on `X`. -/
@[ext] theorem ext {X : Type*} {inst₁ inst₂ : MonadicOrthoframe X}
    (hperp : ∀ x y : X,
      x ~[@Orthoframe.perp X inst₁.toOrthoframe] y ↔ x ~[@Orthoframe.perp X inst₂.toOrthoframe] y)
    (hrel : ∀ x y : X, x ~[@MonadicOrthoframe.rel X inst₁] y ↔
      x ~[@MonadicOrthoframe.rel X inst₂] y) : inst₁ = inst₂ := by
  have hO : inst₁.toOrthoframe = inst₂.toOrthoframe := Orthoframe.ext hperp
  have hR : inst₁.rel = inst₂.rel := Set.ext fun ⟨x, y⟩ ↦ hrel x y
  cases inst₁; cases inst₂; cases hO; cases hR; rfl

section Polarity
variable {X : Type*} [MonadicOrthoframe X]
/-- `SetRel.IsRefl` instance for `MonadicOrthoframe.rel`. -/
instance instIsReflRel : (rel (X := X)).IsRefl := isMonadicOrthoframeRel.1
/-- `SetRel.IsTrans` instance for `MonadicOrthoframe.rel`. -/
instance instIsTransRel : (rel (X := X)).IsTrans := isMonadicOrthoframeRel.2.1
/-- Reflexivity of `MonadicOrthoframe.rel`. -/
@[simp] theorem rel_refl (x : X) : x ~[rel] x := rel.refl x
/-- Transitivity of `MonadicOrthoframe.rel`. -/
theorem rel_trans {x y z : X} (h₁ : x ~[rel] y) (h₂ : y ~[rel] z) : x ~[rel] z := rel.trans h₁ h₂
/-- Defining inclusion $R[R[\{x\}]^\perp] \subseteq R[\{x\}]^\perp$ in a monadic orthoframe. -/
theorem image_orthCompl_image_singleton_subset (x : X) :
    rel.image (Orthoframe.orthCompl (rel.image {x})) ⊆ Orthoframe.orthCompl (rel.image {x}) :=
  isMonadicOrthoframeRel.2.2 x
/-- In any monadic orthoframe, $R[R[\{x\}]^\perp] = R[\{x\}]^\perp$ by reflexivity of `rel`. -/
theorem image_orthCompl_image_singleton (x : X) :
    rel.image (Orthoframe.orthCompl (rel.image {x})) = Orthoframe.orthCompl (rel.image {x}) :=
  Set.Subset.antisymm (image_orthCompl_image_singleton_subset x) (rel.self_subset_image _)

private lemma mem_orthCompl_image_singleton_symm {x y : X}
    (hx : x ∈ Orthoframe.orthCompl (rel.image {y})) : y ∈ Orthoframe.orthCompl (rel.image {x}) := by
  rintro z ⟨u, hu, huz⟩; rw [Set.mem_singleton_iff] at hu; subst hu
  exact Orthoframe.perp_symm
    (image_orthCompl_image_singleton_subset y ⟨u, hx, huz⟩ y ⟨y, rfl, rel_refl y⟩)

/-- Singleton-image polarity symmetry: $x \in (R[\{y\}])^\perp \iff y \in (R[\{x\}])^\perp$. -/
theorem mem_orthCompl_image_singleton_comm {x y : X} :
    x ∈ Orthoframe.orthCompl (rel.image {y}) ↔ y ∈ Orthoframe.orthCompl (rel.image {x}) :=
  ⟨mem_orthCompl_image_singleton_symm, mem_orthCompl_image_singleton_symm⟩

/-- For every subset $S \subseteq X$ of a monadic orthoframe, $R[(R[S])^\perp] = (R[S])^\perp$. -/
theorem image_orthCompl_image (S : Set X) :
    rel.image (Orthoframe.orthCompl (rel.image S)) = Orthoframe.orthCompl (rel.image S) := by
  refine Set.Subset.antisymm ?_ (rel.self_subset_image _)
  rintro z ⟨w, hw, hwz⟩ u ⟨x, hxS, hxu⟩
  have hw_single : w ∈ Orthoframe.orthCompl (rel.image {x}) :=
    Orthoframe.orthCompl_anti (rel.image_subset_image (Set.singleton_subset_iff.mpr hxS)) hw
  exact image_orthCompl_image_singleton_subset x ⟨w, hw_single, hwz⟩ u ⟨x, rfl, hxu⟩

/-- Biorthogonal absorption inside relational images: $(R[S^{\perp\perp}])^\perp = (R[S])^\perp$. -/
theorem orthCompl_image_orthCompl_orthCompl (S : Set X) :
    Orthoframe.orthCompl (rel.image (Orthoframe.orthCompl (Orthoframe.orthCompl S))) =
      Orthoframe.orthCompl (rel.image S) := by
  refine Set.Subset.antisymm
    (Orthoframe.orthCompl_anti (rel.image_subset_image (Orthoframe.subset_orthCompl_orthCompl S)))
    fun y hy z ⟨w, hw, hwz⟩ ↦ ?_
  have hS : S ⊆ Orthoframe.orthCompl (rel.image {y}) := fun x hx ↦
    mem_orthCompl_image_singleton_comm.mp
      (Orthoframe.orthCompl_anti (rel.image_subset_image (Set.singleton_subset_iff.mpr hx)) hy)
  have hw_mem : w ∈ Orthoframe.orthCompl (rel.image {y}) :=
    (Orthoframe.isBiorthoClosed_orthCompl _).orthCompl_orthCompl_subset_iff.mpr hS hw
  exact mem_orthCompl_image_singleton_comm.mp hw_mem z ⟨w, rfl, hwz⟩

/-- Biorthogonal closure of relational images absorbs inner biorthogonal closures:
$(R[S^{\perp\perp}])^{\perp\perp} = (R[S])^{\perp\perp}$. -/
@[simp] theorem biorthoClosure_image_biorthoClosure (S : Set X) :
    Orthoframe.orthCompl
        (Orthoframe.orthCompl (rel.image (Orthoframe.orthCompl (Orthoframe.orthCompl S)))) =
      Orthoframe.orthCompl (Orthoframe.orthCompl (rel.image S)) :=
  congrArg Orthoframe.orthCompl (orthCompl_image_orthCompl_orthCompl S)
end Polarity
end MonadicOrthoframe

namespace BiorthoClosed
section MonadicOrthoframe
variable {X : Type*} [MonadicOrthoframe X]
/-- Harding's complete monadic ortholattice structure on `BiorthoClosed X` with existential
quantifier $\exists_R U = (R[U])^{\perp\perp}$. -/
instance instMonadicOrtholattice : MonadicOrtholattice (BiorthoClosed X) where
  qExists U := mk (Orthoframe.orthCompl (Orthoframe.orthCompl (MonadicOrthoframe.rel.image U)))
    (Orthoframe.isBiorthoClosed_orthCompl _)
  qExists_sup U V := SetLike.coe_injective <| by
    rw [coe_sup, coe_mk, coe_sup, coe_mk, coe_mk,
      MonadicOrthoframe.biorthoClosure_image_biorthoClosure, SetRel.image_union,
      Orthoframe.orthCompl_orthCompl_orthCompl_union]
  qExists_bot := SetLike.coe_injective <| by
    rw [coe_mk, coe_bot, SetRel.image_empty_right, Orthoframe.orthCompl_empty,
      Orthoframe.orthCompl_univ]
  qExists_idem U := SetLike.coe_injective <| by
    rw [coe_mk, coe_mk, MonadicOrthoframe.biorthoClosure_image_biorthoClosure, SetRel.image_idem]
  le_qExists U := (MonadicOrthoframe.rel.self_subset_image (U : Set X)).trans
    (Orthoframe.subset_orthCompl_orthCompl _)
  qExists_compl_qExists U := SetLike.coe_injective <| by
    rw [coe_mk, coe_compl, coe_mk, Orthoframe.orthCompl_orthCompl_orthCompl,
      MonadicOrthoframe.image_orthCompl_image, Orthoframe.orthCompl_orthCompl_orthCompl]

@[simp, grind =] theorem coe_qExists (U : BiorthoClosed X) :
    ((qExists U : BiorthoClosed X) : Set X) =
      Orthoframe.orthCompl (Orthoframe.orthCompl (MonadicOrthoframe.rel.image (U : Set X))) := rfl
/-- When $R[U]$ is already biorthogonally closed, $\exists_R U$ has underlying set $R[U]$. -/
theorem coe_qExists_of_isBiorthoClosed {U : BiorthoClosed X}
    (h : Orthoframe.IsBiorthoClosed (MonadicOrthoframe.rel.image (U : Set X))) :
    ((qExists U : BiorthoClosed X) : Set X) = MonadicOrthoframe.rel.image (U : Set X) := h
end MonadicOrthoframe
end BiorthoClosed

/-! ### Diagonal-free and full `I`-dimensional cylindric orthoframes -/

/-- An *`I`-dimensional diagonal-free cylindric orthoframe* is an orthoframe `X` equipped with an
`I`-indexed family of pairwise commuting monadic orthoframe relations `orthoRel i : SetRel X X`. -/
class DiagFreeCylindricOrthoframe (I X : Type*) extends Orthoframe X where
  /-- Coordinate accessibility relations $R_i \subseteq X \times X$. -/
  orthoRel : I → SetRel X X
  /-- Each coordinate relation `orthoRel i` satisfies `IsMonadicOrthoframeRel`. -/
  isMonadicOrthoframeRel : ∀ i : I, IsMonadicOrthoframeRel (orthoRel i)
  /-- Pairwise commutation: `orthoRel i ○ orthoRel k = orthoRel k ○ orthoRel i`. -/
  orthoRel_comm : ∀ i k : I, orthoRel i ○ orthoRel k = orthoRel k ○ orthoRel i

open DiagFreeCylindricOrthoframe

namespace DiagFreeCylindricOrthoframe
/-- Extensionality for `DiagFreeCylindricOrthoframe` structures on `X`. -/
@[ext] theorem ext {I X : Type*} {inst₁ inst₂ : DiagFreeCylindricOrthoframe I X}
    (hperp : ∀ x y : X,
      x ~[@Orthoframe.perp X inst₁.toOrthoframe] y ↔ x ~[@Orthoframe.perp X inst₂.toOrthoframe] y)
    (hrel : ∀ (i : I) (x y : X),
      x ~[@DiagFreeCylindricOrthoframe.orthoRel I X inst₁ i] y ↔
        x ~[@DiagFreeCylindricOrthoframe.orthoRel I X inst₂ i] y) : inst₁ = inst₂ := by
  have hO : inst₁.toOrthoframe = inst₂.toOrthoframe := Orthoframe.ext hperp
  have hR : inst₁.orthoRel = inst₂.orthoRel := funext fun i ↦ Set.ext fun ⟨x, y⟩ ↦ hrel i x y
  cases inst₁; cases inst₂; cases hO; cases hR; rfl

section Basic
variable {I X : Type*} [DiagFreeCylindricOrthoframe I X]
/-- The `i`-th coordinate `MonadicOrthoframe` reduct of a `DiagFreeCylindricOrthoframe`, sharing
`toOrthoframe` definitionally. -/
@[instance_reducible]
def monadicOrthoframe (i : I) : MonadicOrthoframe X where
  rel := orthoRel i; isMonadicOrthoframeRel := isMonadicOrthoframeRel i
/-- `SetRel.IsRefl` instance for each coordinate relation `orthoRel i`. -/
instance instIsReflOrthoRel (i : I) : (orthoRel (I := I) (X := X) i).IsRefl :=
  (isMonadicOrthoframeRel (I := I) (X := X) i).1
/-- `SetRel.IsTrans` instance for each coordinate relation `orthoRel i`. -/
instance instIsTransOrthoRel (i : I) : (orthoRel (I := I) (X := X) i).IsTrans :=
  (isMonadicOrthoframeRel (I := I) (X := X) i).2.1
/-- Reflexivity of `orthoRel i`. -/
@[simp] theorem orthoRel_refl (i : I) (x : X) : x ~[orthoRel i] x := (orthoRel i).refl x
/-- Transitivity of `orthoRel i`. -/
theorem orthoRel_trans {i : I} {x y z : X} (h₁ : x ~[orthoRel i] y) (h₂ : y ~[orthoRel i] z) :
    x ~[orthoRel i] z := (orthoRel i).trans h₁ h₂
/-- Relational image operators along `orthoRel i` and `orthoRel k` commute on all subsets. -/
theorem orthoRel_image_comm (i k : I) (U : Set X) :
    (orthoRel i).image ((orthoRel k).image U) = (orthoRel k).image ((orthoRel i).image U) :=
  SetRel.image_comm_of_comp_comm (orthoRel_comm i k) U
/-- Biorthogonal closure along `orthoRel i` absorbs inner biorthogonal closures. -/
@[simp] theorem biorthoClosure_image_biorthoClosure (i : I) (S : Set X) :
    Orthoframe.orthCompl (Orthoframe.orthCompl
        ((orthoRel i).image (Orthoframe.orthCompl (Orthoframe.orthCompl S)))) =
      Orthoframe.orthCompl (Orthoframe.orthCompl ((orthoRel i).image S)) :=
  @MonadicOrthoframe.biorthoClosure_image_biorthoClosure X (monadicOrthoframe i) S
end Basic
end DiagFreeCylindricOrthoframe

/-- An *`I`-dimensional cylindric orthoframe* expands an `I`-dimensional diagonal-free cylindric
orthoframe by biorthogonally closed diagonals `orthoDiag : I → I → Set X` satisfying symmetry,
self-diagonal universality, and off-diagonal relational transitivity. -/
class CylindricOrthoframe (I X : Type*) extends DiagFreeCylindricOrthoframe I X where
  /-- Distinguished diagonal subsets $\Delta_{i,k} \subseteq X$. -/
  orthoDiag : I → I → Set X
  /-- Symmetry of diagonal subsets: $\Delta_{i,k} = \Delta_{k,i}$. -/
  orthoDiag_symm : ∀ i k : I, orthoDiag i k = orthoDiag k i
  /-- Each diagonal subset $\Delta_{i,k}$ is biorthogonally closed. -/
  isBiorthoClosed_orthoDiag : ∀ i k : I, Orthoframe.IsBiorthoClosed (orthoDiag i k)
  /-- Self-diagonal universality: $\Delta_{i,i} = X$. -/
  orthoDiag_self : ∀ i : I, orthoDiag i i = Set.univ
  /-- Off-diagonal relational transitivity: $R_k[\Delta_{i,k} \cap \Delta_{k,l}] = \Delta_{i,l}$
  whenever $i \neq k$ and $l \neq k$. -/
  image_orthoDiag_inter_orthoDiag :
    ∀ {i k l : I}, i ≠ k → l ≠ k →
      (orthoRel k).image (orthoDiag i k ∩ orthoDiag k l) = orthoDiag i l

open CylindricOrthoframe
attribute [simp, grind =] orthoDiag_self

namespace CylindricOrthoframe
/-- Extensionality for `CylindricOrthoframe` structures on `X`. -/
@[ext] theorem ext {I X : Type*} {inst₁ inst₂ : CylindricOrthoframe I X}
    (hperp : ∀ x y : X,
      x ~[@Orthoframe.perp X inst₁.toOrthoframe] y ↔ x ~[@Orthoframe.perp X inst₂.toOrthoframe] y)
    (hrel : ∀ (i : I) (x y : X),
      x ~[@DiagFreeCylindricOrthoframe.orthoRel I X inst₁.toDiagFreeCylindricOrthoframe i] y ↔
        x ~[@DiagFreeCylindricOrthoframe.orthoRel I X inst₂.toDiagFreeCylindricOrthoframe i] y)
    (hdiag : ∀ (i k : I) (x : X),
      x ∈ @CylindricOrthoframe.orthoDiag I X inst₁ i k ↔
        x ∈ @CylindricOrthoframe.orthoDiag I X inst₂ i k) : inst₁ = inst₂ := by
  have hDF : inst₁.toDiagFreeCylindricOrthoframe = inst₂.toDiagFreeCylindricOrthoframe :=
    DiagFreeCylindricOrthoframe.ext hperp hrel
  have hD : inst₁.orthoDiag = inst₂.orthoDiag := funext fun i ↦ funext fun k ↦ Set.ext (hdiag i k)
  cases inst₁; cases inst₂; cases hDF; cases hD; rfl

/-- Bundled diagonal element $\Delta_{i,k} \in \mathcal{B}(X)$ of a `CylindricOrthoframe`. -/
def diagBiorthoClosed {I X : Type*} [CylindricOrthoframe I X] (i k : I) : BiorthoClosed X :=
  BiorthoClosed.mk (orthoDiag i k) (isBiorthoClosed_orthoDiag i k)
@[simp, grind =] theorem coe_diagBiorthoClosed {I X : Type*} [CylindricOrthoframe I X] (i k : I) :
    (diagBiorthoClosed (X := X) i k : Set X) = orthoDiag i k := rfl
@[simp, grind =] theorem mem_diagBiorthoClosed_iff {I X : Type*} [CylindricOrthoframe I X]
    {i k : I} {x : X} : x ∈ diagBiorthoClosed i k ↔ x ∈ orthoDiag i k := Iff.rfl
end CylindricOrthoframe

/-! ### Complete cylindric ortholattice representation of biorthogonally closed subsets -/

namespace BiorthoClosed
section DiagFreeCylindric
variable {I X : Type*} [DiagFreeCylindricOrthoframe I X]
/-- Complete `I`-dimensional diagonal-free cylindric ortholattice structure on `BiorthoClosed X`
with $\exists_{R_i} U = (R_i[U])^{\perp\perp}$, sharing `BiorthoClosed.instOrtholattice`
definitionally. -/
instance instDiagFreeCylindricOrtholattice :
    DiagFreeCylindricOrtholattice I (BiorthoClosed X) :=
  let instM (i : I) := @instMonadicOrtholattice X (DiagFreeCylindricOrthoframe.monadicOrthoframe i)
  { cylExists i U := mk
      (Orthoframe.orthCompl (Orthoframe.orthCompl ((orthoRel i).image (U : Set X))))
      (Orthoframe.isBiorthoClosed_orthCompl _),
    cylExists_sup i := @qExists_sup _ (instM i), cylExists_bot i := @qExists_bot _ (instM i),
    cylExists_idem i := @qExists_idem _ (instM i), le_cylExists i := @le_qExists _ (instM i),
    cylExists_compl_cylExists i := @qExists_compl_qExists _ (instM i),
    cylExists_comm i k U := SetLike.coe_injective <| by
      rw [coe_mk, coe_mk, coe_mk, coe_mk,
        DiagFreeCylindricOrthoframe.biorthoClosure_image_biorthoClosure,
        DiagFreeCylindricOrthoframe.biorthoClosure_image_biorthoClosure,
        SetRel.image_comm_of_comp_comm (orthoRel_comm i k)] }
@[simp, grind =] theorem coe_cylExists (i : I) (U : BiorthoClosed X) :
    ((cylExists i U : BiorthoClosed X) : Set X) =
      Orthoframe.orthCompl (Orthoframe.orthCompl ((orthoRel i).image (U : Set X))) := rfl
/-- When $R_i[U]$ is already biorthogonally closed, $\exists_{R_i} U$ has underlying set $R_i[U]$.
-/
theorem coe_cylExists_of_isBiorthoClosed {i : I} {U : BiorthoClosed X}
    (h : Orthoframe.IsBiorthoClosed ((orthoRel i).image (U : Set X))) :
    ((cylExists i U : BiorthoClosed X) : Set X) = (orthoRel i).image (U : Set X) := h
end DiagFreeCylindric

section Cylindric
variable {I X : Type*} [CylindricOrthoframe I X]
/-- Complete `I`-dimensional cylindric ortholattice structure on `BiorthoClosed X` with
$\exists_{R_i} U = (R_i[U])^{\perp\perp}$ and $\Delta_{i,k}$, sharing
`BiorthoClosed.instDiagFreeCylindricOrtholattice` definitionally. -/
instance instCylindricOrtholattice : CylindricOrtholattice I (BiorthoClosed X) where
  cylDiag := CylindricOrthoframe.diagBiorthoClosed
  cylDiag_symm i k := SetLike.coe_injective (orthoDiag_symm i k)
  cylDiag_self i := SetLike.coe_injective (orthoDiag_self i)
  cylExists_cylDiag_inf_cylDiag {_ _ _} hik hlk := SetLike.coe_injective <| by
    change Orthoframe.orthCompl (Orthoframe.orthCompl
        ((orthoRel _).image (orthoDiag _ _ ∩ orthoDiag _ _))) = orthoDiag _ _
    rw [image_orthoDiag_inter_orthoDiag hik hlk, isBiorthoClosed_orthoDiag]
@[simp, grind =] theorem coe_cylDiag (i k : I) :
    ((cylDiag i k : BiorthoClosed X) : Set X) = orthoDiag i k := rfl
end Cylindric
end BiorthoClosed

/-! ### Concrete set-theoretic cylindric orthoframes and non-degeneracy witnesses -/

/-- Discrete orthoframe structure on any type `α` with disequality orthogonality `(· ≠ ·)`. -/
@[instance_reducible] def Orthoframe.discrete (α : Type*) : Orthoframe α where
  perp := {p : α × α | p.1 ≠ p.2}
  isIrrefl_perp := ⟨fun _ h ↦ h rfl⟩; isSymm_perp := ⟨fun _ _ h ↦ h.symm⟩
/-- In `Orthoframe.discrete α`, `Orthoframe.orthCompl U` coincides with ordinary set complement. -/
theorem Orthoframe.orthCompl_discrete {α : Type*} (U : Set α) :
    @Orthoframe.orthCompl α (Orthoframe.discrete α) U = Uᶜ := by
  ext x; change (∀ y ∈ U, x ≠ y) ↔ x ∉ U
  exact ⟨fun h hx ↦ h x hx rfl, fun hx _ hy hxy ↦ hx (hxy ▸ hy)⟩
/-- In `Orthoframe.discrete α`, every subset of `α` is biorthogonally closed. -/
theorem Orthoframe.isBiorthoClosed_discrete {α : Type*} (U : Set α) :
    @Orthoframe.IsBiorthoClosed α (Orthoframe.discrete α) U := by
  change @Orthoframe.orthCompl α (Orthoframe.discrete α)
    (@Orthoframe.orthCompl α (Orthoframe.discrete α) U) = U
  rw [Orthoframe.orthCompl_discrete, Orthoframe.orthCompl_discrete, compl_compl]
/-- Tarski's `i`-th coordinate agreement relation `{(f, g) | ∀ j ≠ i, f j = g j}` on `I → α`. -/
def setCylOrthoRel {I α : Type*} (i : I) : SetRel (I → α) (I → α) :=
  {p | ∀ j, j ≠ i → p.1 j = p.2 j}
lemma setCylOrthoRel_def {I α : Type*} (i : I) :
    setCylOrthoRel (α := α) i = {p | ∀ j, j ≠ i → p.1 j = p.2 j} := rfl
@[simp, grind =] lemma mem_setCylOrthoRel {I α : Type*} {i : I} {f g : I → α} :
    f ~[setCylOrthoRel i] g ↔ ∀ j, j ≠ i → f j = g j := Iff.rfl
/-- Relational image along `setCylOrthoRel i` coincides with `setCylOp i`. -/
theorem image_setCylOrthoRel {I α : Type*} (i : I) (S : Set (I → α)) :
    (setCylOrthoRel i).image S = setCylOp i S := by
  ext f; simp only [SetRel.mem_image, mem_setCylOrthoRel, mem_setCylOp]
  exact ⟨fun ⟨g, hg, hgf⟩ ↦ ⟨g, hg, fun j hj ↦ (hgf j hj).symm⟩,
    fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, fun j hj ↦ (hfg j hj).symm⟩⟩
/-- Each coordinate agreement relation `setCylOrthoRel i` is an equivalence relation. -/
instance instIsEquivSetCylOrthoRel {I α : Type*} (i : I) :
    (setCylOrthoRel (I := I) (α := α) i).IsEquiv :=
  SetRel.isEquiv_iff.mpr ⟨⟨fun _ _ _ ↦ rfl⟩, ⟨fun _ _ h j hj ↦ (h j hj).symm⟩,
    ⟨fun _ _ _ h₁ h₂ j hj ↦ (h₁ j hj).trans (h₂ j hj)⟩⟩

/-- Concrete `CylindricOrthoframe` structure on `I → α` with `perp := (· ≠ ·)`,
`orthoRel := setCylOrthoRel`, and `orthoDiag := setDiag`. -/
@[instance_reducible]
def setCylindricOrthoframe (I α : Type*) : CylindricOrthoframe I (I → α) where
  __ := Orthoframe.discrete (I → α)
  orthoRel := setCylOrthoRel
  isMonadicOrthoframeRel _ := by
    let _ : Orthoframe (I → α) := Orthoframe.discrete (I → α)
    refine ⟨inferInstance, inferInstance, fun _ ↦ ?_⟩
    rw [Orthoframe.orthCompl_discrete, SetRel.image_compl_image]
  orthoRel_comm i k := SetRel.comp_comm_of_forall_image_comm fun S ↦ by
    rw [image_setCylOrthoRel, image_setCylOrthoRel, image_setCylOrthoRel, image_setCylOrthoRel]
    exact (setCylindricBooleanAlgebra I α).cylOp_comm i k S
  orthoDiag := setDiag
  orthoDiag_symm := (setCylindricBooleanAlgebra I α).diag_symm
  isBiorthoClosed_orthoDiag i k := Orthoframe.isBiorthoClosed_discrete (setDiag i k)
  orthoDiag_self := (setCylindricBooleanAlgebra I α).diag_self
  image_orthoDiag_inter_orthoDiag hik hlk := by
    rw [image_setCylOrthoRel]; exact (setCylindricBooleanAlgebra I α).cylOp_diag_inf_diag hik hlk

/-- Concrete 2-dimensional `CylindricOrthoframe` on `Fin 2 → Bool` with `perp := (· ≠ ·)`,
`orthoRel i := {p | ∀ j ≠ i, p.1 j = p.2 j}`, and `orthoDiag i k := {f | f i = f k}`. -/
@[instance_reducible]
def fin2BoolCylindricOrthoframe : CylindricOrthoframe (Fin 2) (Fin 2 → Bool) :=
  setCylindricOrthoframe (Fin 2) Bool

section ConcreteWitnesses
attribute [local instance] fin2BoolCylindricOrthoframe
/-- Non-degeneracy witness for `fin2BoolCylindricOrthoframe` on `Fin 2 → Bool`:
`BiorthoClosed (Fin 2 → Bool)` is nontrivial, the coordinate relations and induced quantifiers at
`0` and `1` are distinct, and the off-diagonal `cylDiag 0 1` lies strictly between `⊥` and `⊤`. -/
theorem fin2BoolCylindricOrthoframe_witness :
    let B := BiorthoClosed (Fin 2 → Bool)
    Nontrivial B ∧
      orthoRel (I := Fin 2) (X := Fin 2 → Bool) 0 ≠ orthoRel (I := Fin 2) (X := Fin 2 → Bool) 1 ∧
      cylExists (I := Fin 2) (A := B) 0 ≠ cylExists (I := Fin 2) (A := B) 1 ∧
      ⊥ < (cylDiag (0 : Fin 2) 1 : B) ∧ (cylDiag (0 : Fin 2) 1 : B) < ⊤ := by
  refine ⟨⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩, fun hrel ↦ ?_, fun hcyl ↦ ?_, ?_, ?_⟩
  · have hmem : (fun _ : Fin 2 ↦ false) ∈ ((⊤ : BiorthoClosed (Fin 2 → Bool)) : Set _) := trivial
    rw [← h] at hmem; exact hmem
  · have hmem : (fun _ : Fin 2 ↦ false) ~[orthoRel (I := Fin 2) (X := Fin 2 → Bool) 0]
        (fun j : Fin 2 ↦ j == 0) := fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; rfl]
    rw [hrel] at hmem
    change (fun _ : Fin 2 ↦ false) ~[setCylOrthoRel (1 : Fin 2)] (fun j : Fin 2 ↦ j == 0) at hmem
    exact Bool.false_ne_true (hmem 0 (by decide))
  · let c0 := BiorthoClosed.mk (setCoordTrue (Fin 2) 0) (Orthoframe.isBiorthoClosed_discrete _)
    have hEq := congrArg SetLike.coe (congrFun hcyl c0)
    simp only [BiorthoClosed.coe_cylExists] at hEq
    change @Orthoframe.orthCompl _ (Orthoframe.discrete _) (@Orthoframe.orthCompl _
        (Orthoframe.discrete _) ((setCylOrthoRel (0 : Fin 2)).image (setCoordTrue (Fin 2) 0))) =
      @Orthoframe.orthCompl _ (Orthoframe.discrete _) (@Orthoframe.orthCompl _
        (Orthoframe.discrete _) ((setCylOrthoRel (1 : Fin 2)).image (setCoordTrue (Fin 2) 0)))
      at hEq
    rw [Orthoframe.isBiorthoClosed_discrete, Orthoframe.isBiorthoClosed_discrete,
      image_setCylOrthoRel, image_setCylOrthoRel] at hEq
    have hmem : (fun _ : Fin 2 ↦ false) ∈ setCylOp (0 : Fin 2) (setCoordTrue (Fin 2) 0) :=
      mem_setCylOp.mpr ⟨fun j ↦ j == 0, mem_setCoordTrue.mpr rfl,
        fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; rfl]⟩
    rw [hEq, mem_setCylOp] at hmem; rcases hmem with ⟨g, hg0, hfg⟩
    exact Bool.false_ne_true ((hfg 0 (by decide)).trans (mem_setCoordTrue.mp hg0))
  · refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have hmem : (fun _ : Fin 2 ↦ false) ∈
        ((cylDiag (0 : Fin 2) 1 : BiorthoClosed (Fin 2 → Bool)) : Set (Fin 2 → Bool)) :=
      (mem_setDiag (i := (0 : Fin 2)) (k := (1 : Fin 2))).mpr rfl
    rw [← hbot] at hmem; exact hmem
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hmem : (fun j : Fin 2 ↦ j == 0) ∈ ((⊤ : BiorthoClosed (Fin 2 → Bool)) : Set _) := trivial
    rw [← htop] at hmem
    exact Bool.false_ne_true ((mem_setDiag (i := (0 : Fin 2)) (k := (1 : Fin 2))).mp hmem).symm

/-- Negative benchmark showing that `Orthoframe.IsBiorthoClosed` is non-tautological on finite
orthoframes: on `Fin 3` with `0` orthogonal to `1` and `2`, `{1}` has closure `{1, 2} ≠ {1}`. -/
theorem exists_not_isBiorthoClosed :
    ∃ (X : Type) (inst : Orthoframe X) (U : Set X), ¬ @Orthoframe.IsBiorthoClosed X inst U := by
  let inst : Orthoframe (Fin 3) :=
    { perp := {p | (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.2 = 0 ∧ p.1 ≠ 0)}
      isIrrefl_perp := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2 h1.1) (fun h2 ↦ h2.2 h2.1)⟩
      isSymm_perp := ⟨fun _ _ h ↦ h.symm⟩ }
  refine ⟨Fin 3, inst, {1}, fun hclosed ↦ ?_⟩
  let _ : Orthoframe (Fin 3) := inst
  have h2 : (2 : Fin 3) ∈ Orthoframe.orthCompl (Orthoframe.orthCompl ({1} : Set (Fin 3))) := by
    intro y hy
    rcases (hy 1 rfl : (y = 0 ∧ (1 : Fin 3) ≠ 0) ∨ ((1 : Fin 3) = 0 ∧ y ≠ 0)) with
      ⟨rfl, _⟩ | ⟨h10, _⟩
    · exact Or.inr ⟨rfl, by decide⟩
    · nomatch h10
  rw [hclosed] at h2
  nomatch (Set.mem_singleton_iff.mp h2 : (2 : Fin 3) = 1)
end ConcreteWitnesses

end Papers.arxiv_2507_17715
