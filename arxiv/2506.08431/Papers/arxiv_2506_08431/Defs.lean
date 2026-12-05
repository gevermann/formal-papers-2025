module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, Fahed Zulfeqarr,
   M. C. Sharma, "Softly $\pi g\widehat{D}$-Normal Spaces", arXiv:2506.08431 (v1),
   https://arxiv.org/abs/2506.08431 (DOI: 10.5281/zenodo.15551191). Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Topology.GeneralizedOpen.AOpen
public import PaperLib.Topology.GeneralizedOpen.GeneralizedClosed
public import PaperLib.Topology.GeneralizedOpen.Preopen
public import PaperLib.Topology.Separation.Semiregular
public import PaperLib.Topology.Sets.RegularClosed
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Order.Real

/-!
# Core Definitions for Softly $\pi g\widehat{D}$-Normal Spaces (`arXiv:2506.08431v1`)

Defines all paper-specific subset classes, closure/interior operators, normality and separation
axioms, and map classes from Neeraj Kumar Tomar, Fahed Zulfeqarr, and M. C. Sharma,
*Softly $\pi g\widehat{D}$-Normal Spaces* (`arXiv:2506.08431v1`), built directly on canonical
`Mathlib` and `PaperLib` carriers (`TopologicalSpace.IsRegularOpen`, `IsRegularClosed`,
`IsPreopen`, `IsPreclosed`, `preClosure`, `preInterior`, `IsSemiOpen`, `IsSemiClosed`,
`semiClosure`, `semiInterior`, `IsAlphaOpen`, `IsAlphaClosed`, `IsBetaOpen`, `IsBetaClosed`,
`betaClosure`, `betaInterior`, `IsGClosed`, `IsGOpen`, `IsWClosed`, `IsWOpen`).

All declarations live strictly in `namespace Papers.«arxiv-2506.08431»`.
-/

public section

namespace Papers.arxiv_2506_08431

open Set TopologicalSpace

/-! ### Transparent aliases for canonical `PaperLib` carriers (`Definition 2.1`) -/

section CanonicalAliases

variable {X : Type*} [TopologicalSpace X]

/-- Semi-preopen ($\beta$-open) subset: transparent alias for `TopologicalSpace.IsBetaOpen`. -/
abbrev IsSemiPreOpen (A : Set X) : Prop :=
  IsBetaOpen A

/-- Semi-preclosed ($\beta$-closed) subset: transparent alias for
`TopologicalSpace.IsBetaClosed`. -/
abbrev IsSemiPreClosed (A : Set X) : Prop :=
  IsBetaClosed A

/-- Semi-preclosure ($\beta$-closure): transparent alias for `TopologicalSpace.betaClosure`. -/
abbrev semiPreClosure (A : Set X) : Set X :=
  betaClosure A

/-- Semi-preinterior ($\beta$-interior): transparent alias for `TopologicalSpace.betaInterior`. -/
abbrev semiPreInterior (A : Set X) : Set X :=
  betaInterior A

end CanonicalAliases

/-! ### $\pi$-open/closed sets and $\alpha$-closure (`Definition 2.1`) -/

section PiAndAlpha

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is **$\pi$-open** if it is a finite union of regular open subsets. -/
def IsPiOpen (A : Set X) : Prop :=
  ∃ S : Finset (Set X), (∀ U ∈ S, IsRegularOpen U) ∧ ⋃ U ∈ S, U = A

/-- Definitional unfolding of `IsPiOpen`. -/
lemma isPiOpen_def (A : Set X) :
    IsPiOpen A = ∃ S : Finset (Set X), (∀ U ∈ S, IsRegularOpen U) ∧ ⋃ U ∈ S, U = A := by
  unfold IsPiOpen; rfl

/-- Characterization of `IsPiOpen`. -/
lemma isPiOpen_iff {A : Set X} :
    IsPiOpen A ↔ ∃ S : Finset (Set X), (∀ U ∈ S, IsRegularOpen U) ∧ ⋃ U ∈ S, U = A := Iff.rfl

/-- A subset $A \subseteq X$ is **$\pi$-closed** if its complement $A^c$ is $\pi$-open. -/
def IsPiClosed (A : Set X) : Prop :=
  IsPiOpen Aᶜ

/-- Definitional unfolding of `IsPiClosed`. -/
lemma isPiClosed_def (A : Set X) :
    IsPiClosed A = IsPiOpen Aᶜ := by
  unfold IsPiClosed; rfl

/-- Characterization of `IsPiClosed` via complement. -/
@[simp, grind =]
lemma isPiClosed_iff {A : Set X} :
    IsPiClosed A ↔ IsPiOpen Aᶜ := Iff.rfl

/-- The **$\alpha$-closure** `alphaClosure A` is the intersection of all $\alpha$-closed sets
containing `A`. -/
def alphaClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsAlphaClosed F ∧ A ⊆ F}

/-- Definitional unfolding of `alphaClosure`. -/
lemma alphaClosure_def (A : Set X) :
    alphaClosure A = ⋂₀ {F : Set X | IsAlphaClosed F ∧ A ⊆ F} := by
  unfold alphaClosure; rfl

end PiAndAlpha

/-! ### Generalized closed sets (`Definitions 2.2–2.5` and Section 4 $g\alpha$-closed) -/

section GeneralizedClosedDefs

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is **$\pi g$-closed** if $\overline{A} \subseteq U$ whenever
$A \subseteq U$ and $U$ is $\pi$-open. -/
def IsPiGClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsPiOpen U → A ⊆ U → closure A ⊆ U

/-- A subset $A \subseteq X$ is **$\pi g$-open** if $A^c$ is $\pi g$-closed. -/
def IsPiGOpen (A : Set X) : Prop :=
  IsPiGClosed Aᶜ

/-- A subset $A \subseteq X$ is **$\alpha g$-closed** if $\alpha\text{-}\mathrm{cl}(A) \subseteq U$
whenever $A \subseteq U$ and $U$ is open. -/
def IsAlphaGClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → A ⊆ U → alphaClosure A ⊆ U

/-- A subset $A \subseteq X$ is **$\alpha g$-open** if $A^c$ is $\alpha g$-closed. -/
def IsAlphaGOpen (A : Set X) : Prop :=
  IsAlphaGClosed Aᶜ

/-- A subset $A \subseteq X$ is **$\pi g\alpha$-closed** if
$\alpha\text{-}\mathrm{cl}(A) \subseteq U$ whenever $A \subseteq U$ and $U$ is $\pi$-open. -/
def IsPiGAlphaClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsPiOpen U → A ⊆ U → alphaClosure A ⊆ U

/-- A subset $A \subseteq X$ is **$\pi g\alpha$-open** if $A^c$ is $\pi g\alpha$-closed. -/
def IsPiGAlphaOpen (A : Set X) : Prop :=
  IsPiGAlphaClosed Aᶜ

/-- A subset $A \subseteq X$ is **$gsp$-closed** if $\mathrm{spcl}(A) \subseteq U$ whenever
$A \subseteq U$ and $U$ is open. -/
def IsGspClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → A ⊆ U → semiPreClosure A ⊆ U

/-- A subset $A \subseteq X$ is **$gsp$-open** if $A^c$ is $gsp$-closed. -/
def IsGspOpen (A : Set X) : Prop :=
  IsGspClosed Aᶜ

/-- A subset $A \subseteq X$ is **$rg$-closed** if $\overline{A} \subseteq U$ whenever
$A \subseteq U$ and $U$ is regular open. -/
def IsRgClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsRegularOpen U → A ⊆ U → closure A ⊆ U

/-- A subset $A \subseteq X$ is **$rg$-open** if $A^c$ is $rg$-closed. -/
def IsRgOpen (A : Set X) : Prop :=
  IsRgClosed Aᶜ

/-- A subset $A \subseteq X$ is **$gpr$-closed** if $\mathrm{pcl}(A) \subseteq U$ whenever
$A \subseteq U$ and $U$ is regular open. -/
def IsGprClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsRegularOpen U → A ⊆ U → preClosure A ⊆ U

/-- A subset $A \subseteq X$ is **$gpr$-open** if $A^c$ is $gpr$-closed. -/
def IsGprOpen (A : Set X) : Prop :=
  IsGprClosed Aᶜ

/-- A subset $A \subseteq X$ is **pre-semi-closed** if $\mathrm{spcl}(A) \subseteq U$ whenever
$A \subseteq U$ and $U$ is $g$-open. -/
def IsPreSemiClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsGOpen U → A ⊆ U → semiPreClosure A ⊆ U

/-- A subset $A \subseteq X$ is **pre-semi-open** if $A^c$ is pre-semi-closed. -/
def IsPreSemiOpen (A : Set X) : Prop :=
  IsPreSemiClosed Aᶜ

/-- A subset $A \subseteq X$ is **$D$-closed** if $\mathrm{pcl}(A) \subseteq \mathrm{int}(U)$
whenever $A \subseteq U$ and $U$ is $w$-open. -/
def IsDClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsWOpen U → A ⊆ U → preClosure A ⊆ interior U

/-- A subset $A \subseteq X$ is **$D$-open** if $A^c$ is $D$-closed. -/
def IsDOpen (A : Set X) : Prop :=
  IsDClosed Aᶜ

/-- A subset $A \subseteq X$ is **$\widehat{D}$-closed** if $\mathrm{spcl}(A) \subseteq U$
whenever $A \subseteq U$ and $U$ is $D$-open. -/
def IsDHatClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsDOpen U → A ⊆ U → semiPreClosure A ⊆ U

/-- A subset $A \subseteq X$ is **$\widehat{D}$-open** if $A^c$ is $\widehat{D}$-closed. -/
def IsDHatOpen (A : Set X) : Prop :=
  IsDHatClosed Aᶜ

/-- The **$\widehat{D}$-closure** `dHatClosure A` is the intersection of all $\widehat{D}$-closed
subsets containing `A`. -/
def dHatClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsDHatClosed F ∧ A ⊆ F}

/-- The **$\widehat{D}$-interior** `dHatInterior A` is the union of all $\widehat{D}$-open
subsets contained in `A`. -/
def dHatInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsDHatOpen U ∧ U ⊆ A}

/-- A subset $A \subseteq X$ is **$g\widehat{D}$-closed** if $\widehat{D}\text{-}\mathrm{cl}(A)
\subseteq U$ whenever $A \subseteq U$ and $U$ is open. -/
def IsGDHatClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → A ⊆ U → dHatClosure A ⊆ U

/-- A subset $A \subseteq X$ is **$g\widehat{D}$-open** if $A^c$ is $g\widehat{D}$-closed. -/
def IsGDHatOpen (A : Set X) : Prop :=
  IsGDHatClosed Aᶜ

/-- A subset $A \subseteq X$ is **$\pi g\widehat{D}$-closed** if
$\widehat{D}\text{-}\mathrm{cl}(A) \subseteq U$ whenever $A \subseteq U$ and $U$ is $\pi$-open. -/
def IsPiGDHatClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsPiOpen U → A ⊆ U → dHatClosure A ⊆ U

/-- A subset $A \subseteq X$ is **$\pi g\widehat{D}$-open** if $A^c$ is
$\pi g\widehat{D}$-closed. -/
def IsPiGDHatOpen (A : Set X) : Prop :=
  IsPiGDHatClosed Aᶜ

/-- The **$\pi g\widehat{D}$-closure** `piGDHatClosure A` is the intersection of all
$\pi g\widehat{D}$-closed subsets containing `A`. -/
def piGDHatClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsPiGDHatClosed F ∧ A ⊆ F}

/-- The **$\pi g\widehat{D}$-interior** `piGDHatInterior A` is the union of all
$\pi g\widehat{D}$-open subsets contained in `A`. -/
def piGDHatInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsPiGDHatOpen U ∧ U ⊆ A}

/-- A subset $A \subseteq X$ is **$g\alpha$-closed** if $\alpha\text{-}\mathrm{cl}(A) \subseteq U$
whenever $A \subseteq U$ and $U$ is $\alpha$-open. -/
def IsGAlphaClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsAlphaOpen U → A ⊆ U → alphaClosure A ⊆ U

lemma isPiGClosed_iff {A : Set X} :
    IsPiGClosed A ↔ ∀ U : Set X, IsPiOpen U → A ⊆ U → closure A ⊆ U := Iff.rfl

lemma isAlphaGClosed_iff {A : Set X} :
    IsAlphaGClosed A ↔ ∀ U : Set X, IsOpen U → A ⊆ U → alphaClosure A ⊆ U := Iff.rfl

lemma isPiGAlphaClosed_iff {A : Set X} :
    IsPiGAlphaClosed A ↔ ∀ U : Set X, IsPiOpen U → A ⊆ U → alphaClosure A ⊆ U := Iff.rfl

lemma isDClosed_iff {A : Set X} :
    IsDClosed A ↔ ∀ U : Set X, IsWOpen U → A ⊆ U → preClosure A ⊆ interior U := Iff.rfl

@[simp, grind =]
lemma isDOpen_iff {A : Set X} : IsDOpen A ↔ IsDClosed Aᶜ := Iff.rfl

lemma isDHatClosed_def (A : Set X) :
    IsDHatClosed A = ∀ U : Set X, IsDOpen U → A ⊆ U → semiPreClosure A ⊆ U := by
  unfold IsDHatClosed; rfl

lemma isDHatClosed_iff {A : Set X} :
    IsDHatClosed A ↔ ∀ U : Set X, IsDOpen U → A ⊆ U → semiPreClosure A ⊆ U := Iff.rfl

@[simp, grind =]
lemma isDHatOpen_iff {A : Set X} : IsDHatOpen A ↔ IsDHatClosed Aᶜ := Iff.rfl

lemma dHatClosure_def (A : Set X) :
    dHatClosure A = ⋂₀ {F : Set X | IsDHatClosed F ∧ A ⊆ F} := by
  unfold dHatClosure; rfl

lemma isGDHatClosed_iff {A : Set X} :
    IsGDHatClosed A ↔ ∀ U : Set X, IsOpen U → A ⊆ U → dHatClosure A ⊆ U := Iff.rfl

@[simp, grind =]
lemma isGDHatOpen_iff {A : Set X} : IsGDHatOpen A ↔ IsGDHatClosed Aᶜ := Iff.rfl

lemma isPiGDHatClosed_def (A : Set X) :
    IsPiGDHatClosed A = ∀ U : Set X, IsPiOpen U → A ⊆ U → dHatClosure A ⊆ U := by
  unfold IsPiGDHatClosed; rfl

lemma isPiGDHatClosed_iff {A : Set X} :
    IsPiGDHatClosed A ↔ ∀ U : Set X, IsPiOpen U → A ⊆ U → dHatClosure A ⊆ U := Iff.rfl

lemma isPiGDHatOpen_def (A : Set X) :
    IsPiGDHatOpen A = IsPiGDHatClosed Aᶜ := by
  unfold IsPiGDHatOpen; rfl

@[simp, grind =]
lemma isPiGDHatOpen_iff {A : Set X} :
    IsPiGDHatOpen A ↔ IsPiGDHatClosed Aᶜ := Iff.rfl

lemma piGDHatClosure_def (A : Set X) :
    piGDHatClosure A = ⋂₀ {F : Set X | IsPiGDHatClosed F ∧ A ⊆ F} := by
  unfold piGDHatClosure; rfl

lemma piGDHatInterior_def (A : Set X) :
    piGDHatInterior A = ⋃₀ {U : Set X | IsPiGDHatOpen U ∧ U ⊆ A} := by
  unfold piGDHatInterior; rfl

lemma isGAlphaClosed_iff {A : Set X} :
    IsGAlphaClosed A ↔ ∀ U : Set X, IsAlphaOpen U → A ⊆ U → alphaClosure A ⊆ U := Iff.rfl

end GeneralizedClosedDefs

/-! ### Normality and separation classes (`Definitions 3.1–3.5`, `3.20`) -/

section NormalityDefs

variable (X : Type*) [TopologicalSpace X]

/-- A space `X` is **softly normal** if every disjoint pair `(A, B)` with `A` $\pi$-closed and `B`
regular closed can be separated by disjoint open sets. -/
class IsSoftlyNormal : Prop where
  /-- Disjoint $\pi$-closed and regular closed sets are separated by disjoint open sets. -/
  separated : ∀ ⦃A B : Set X⦄, IsPiClosed A → IsRegularClosed B → Disjoint A B →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- A space `X` is **softly $\pi g\widehat{D}$-normal** if every disjoint pair `(A, B)` with `A`
$\pi$-closed and `B` regular closed can be separated by disjoint $\pi g\widehat{D}$-open sets. -/
class IsSoftlyPiGDHatNormal : Prop where
  /-- Disjoint $\pi$-closed and regular closed sets are separated by disjoint
  $\pi g\widehat{D}$-open sets. -/
  separated : ∀ ⦃A B : Set X⦄, IsPiClosed A → IsRegularClosed B → Disjoint A B →
    ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- A space `X` is **almost normal** if every disjoint pair `(A, B)` with `A` closed and `B`
regular closed can be separated by disjoint open sets. -/
class IsAlmostNormal : Prop where
  /-- Disjoint closed and regular closed sets are separated by disjoint open sets. -/
  separated : ∀ ⦃A B : Set X⦄, IsClosed A → IsRegularClosed B → Disjoint A B →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- A space `X` is **almost $\pi g\widehat{D}$-normal** if every disjoint pair `(A, B)` with `A`
closed and `B` regular closed can be separated by disjoint $\pi g\widehat{D}$-open sets. -/
class IsAlmostPiGDHatNormal : Prop where
  /-- Disjoint closed and regular closed sets are separated by disjoint $\pi g\widehat{D}$-open
  sets. -/
  separated : ∀ ⦃A B : Set X⦄, IsClosed A → IsRegularClosed B → Disjoint A B →
    ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- A space `X` is **$\pi$-normal** if every disjoint pair `(A, B)` with `A` closed and `B`
$\pi$-closed can be separated by disjoint open sets. -/
class IsPiNormal : Prop where
  /-- Disjoint closed and $\pi$-closed sets are separated by disjoint open sets. -/
  separated : ∀ ⦃A B : Set X⦄, IsClosed A → IsPiClosed B → Disjoint A B →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- A space `X` is **$\pi g\widehat{D}$-normal** if every disjoint pair `(A, B)` with `A` closed
and `B` $\pi$-closed can be separated by disjoint $\pi g\widehat{D}$-open sets. -/
class IsPiGDHatNormal : Prop where
  /-- Disjoint closed and $\pi$-closed sets are separated by disjoint $\pi g\widehat{D}$-open
  sets. -/
  separated : ∀ ⦃A B : Set X⦄, IsClosed A → IsPiClosed B → Disjoint A B →
    ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- A space `X` is **quasi-normal** if every disjoint pair of $\pi$-closed sets can be separated
by disjoint open sets. -/
class IsQuasiNormal : Prop where
  /-- Disjoint $\pi$-closed sets are separated by disjoint open sets. -/
  separated : ∀ ⦃A B : Set X⦄, IsPiClosed A → IsPiClosed B → Disjoint A B →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- A space `X` is **quasi $\pi g\widehat{D}$-normal** if every disjoint pair of $\pi$-closed sets
can be separated by disjoint $\pi g\widehat{D}$-open sets. -/
class IsQuasiPiGDHatNormal : Prop where
  /-- Disjoint $\pi$-closed sets are separated by disjoint $\pi g\widehat{D}$-open sets. -/
  separated : ∀ ⦃A B : Set X⦄, IsPiClosed A → IsPiClosed B → Disjoint A B →
    ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- A space `X` is **mildly normal** if every disjoint pair of regular closed sets can be
separated by disjoint open sets. -/
class IsMildlyNormal : Prop where
  /-- Disjoint regular closed sets are separated by disjoint open sets. -/
  separated : ∀ ⦃A B : Set X⦄, IsRegularClosed A → IsRegularClosed B → Disjoint A B →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- A space `X` is **mildly $\pi g\widehat{D}$-normal** if every disjoint pair of regular closed
sets can be separated by disjoint $\pi g\widehat{D}$-open sets. -/
class IsMildlyPiGDHatNormal : Prop where
  /-- Disjoint regular closed sets are separated by disjoint $\pi g\widehat{D}$-open sets. -/
  separated : ∀ ⦃A B : Set X⦄, IsRegularClosed A → IsRegularClosed B → Disjoint A B →
    ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- A space `X` is **$\pi g\widehat{D}$-$T_1$** if every singleton `{x}` is
$\pi g\widehat{D}$-closed. -/
class IsPiGDHatT1 : Prop where
  /-- Every singleton subset is $\pi g\widehat{D}$-closed. -/
  piGDHatClosed_singleton : ∀ x : X, IsPiGDHatClosed ({x} : Set X)

/-- A space `X` is **$\pi g\widehat{D}$-$T_2$** if any two distinct points belong to disjoint
$\pi g\widehat{D}$-open sets. -/
class IsPiGDHatT2 : Prop where
  /-- Distinct points are separated by disjoint $\pi g\widehat{D}$-open neighborhoods. -/
  separated : ∀ ⦃x y : X⦄, x ≠ y →
    ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

/-- A space `X` is **$\pi g\widehat{D}$-$T_3$** if it is both softly $\pi g\widehat{D}$-normal
and $\pi g\widehat{D}$-$T_1$. -/
class IsPiGDHatT3 : Prop extends IsSoftlyPiGDHatNormal X, IsPiGDHatT1 X

/-- Urysohn separation property for $(\pi\text{-closed}, \text{regular closed})$ pairs: disjoint
$\pi$-closed `A` and regular closed `B` can be separated by a continuous map to `[0, 1] ⊆ ℝ`. -/
def ContinuousUrysohnPiRegular : Prop :=
  ∀ ⦃A B : Set X⦄, IsPiClosed A → IsRegularClosed B → Disjoint A B →
    ∃ f : C(X, Set.Icc (0 : ℝ) 1),
      (∀ x ∈ A, (f x : ℝ) = 0) ∧ (∀ x ∈ B, (f x : ℝ) = 1)

lemma continuousUrysohnPiRegular_iff :
    ContinuousUrysohnPiRegular X ↔
      ∀ ⦃A B : Set X⦄, IsPiClosed A → IsRegularClosed B → Disjoint A B →
        ∃ f : C(X, Set.Icc (0 : ℝ) 1),
          (∀ x ∈ A, (f x : ℝ) = 0) ∧ (∀ x ∈ B, (f x : ℝ) = 1) := Iff.rfl

end NormalityDefs

/-! ### Map classes (`Definition 4.1` and Section 4 diagram) -/

section MapDefs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function `f : X → Y` is **$\pi g\widehat{D}$-closed** if images of closed sets are
$\pi g\widehat{D}$-closed. -/
def IsPiGDHatClosedMap (f : X → Y) : Prop :=
  ∀ F : Set X, IsClosed F → IsPiGDHatClosed (f '' F)

/-- A function `f : X → Y` is **almost $\pi g\widehat{D}$-closed** if images of regular closed
sets are $\pi g\widehat{D}$-closed. -/
def IsAlmostPiGDHatClosedMap (f : X → Y) : Prop :=
  ∀ F : Set X, IsRegularClosed F → IsPiGDHatClosed (f '' F)

/-- A function `f : X → Y` is **$\pi$-continuous** if preimages of closed sets are $\pi$-closed. -/
def IsPiContinuous (f : X → Y) : Prop :=
  ∀ F : Set Y, IsClosed F → IsPiClosed (f ⁻¹' F)

/-- A function `f : X → Y` is **$\pi g\alpha$-continuous** if preimages of closed sets are
$\pi g\alpha$-closed. -/
def IsPiGAlphaContinuous (f : X → Y) : Prop :=
  ∀ F : Set Y, IsClosed F → IsPiGAlphaClosed (f ⁻¹' F)

/-- A function `f : X → Y` is **$\pi g\widehat{D}$-continuous** if preimages of closed sets are
$\pi g\widehat{D}$-closed. -/
def IsPiGDHatContinuous (f : X → Y) : Prop :=
  ∀ F : Set Y, IsClosed F → IsPiGDHatClosed (f ⁻¹' F)

/-- A function `f : X → Y` is **almost continuous** if preimages of regular closed sets are
closed. -/
def IsAlmostContinuous (f : X → Y) : Prop :=
  ∀ F : Set Y, IsRegularClosed F → IsClosed (f ⁻¹' F)

/-- A function `f : X → Y` is **almost $\pi$-continuous** if preimages of regular closed sets are
$\pi$-closed. -/
def IsAlmostPiContinuous (f : X → Y) : Prop :=
  ∀ F : Set Y, IsRegularClosed F → IsPiClosed (f ⁻¹' F)

/-- A function `f : X → Y` is **almost $\pi g\alpha$-continuous** if preimages of regular closed
sets are $\pi g\alpha$-closed. -/
def IsAlmostPiGAlphaContinuous (f : X → Y) : Prop :=
  ∀ F : Set Y, IsRegularClosed F → IsPiGAlphaClosed (f ⁻¹' F)

/-- A function `f : X → Y` is **almost $\pi g\widehat{D}$-continuous** if preimages of regular
closed sets are $\pi g\widehat{D}$-closed. -/
def IsAlmostPiGDHatContinuous (f : X → Y) : Prop :=
  ∀ F : Set Y, IsRegularClosed F → IsPiGDHatClosed (f ⁻¹' F)

/-- A function `f : X → Y` is **$rc$-preserving** if images of regular closed sets are regular
closed. -/
def IsRcPreserving (f : X → Y) : Prop :=
  ∀ F : Set X, IsRegularClosed F → IsRegularClosed (f '' F)

/-- A subset `N` is a **$\pi g\widehat{D}$-neighborhood** of `x` if there exists a
$\pi g\widehat{D}$-open set `U` with `x ∈ U` and `U ⊆ N`. -/
def IsPiGDHatNhds {Z : Type*} [TopologicalSpace Z] (x : Z) (N : Set Z) : Prop :=
  ∃ U : Set Z, IsPiGDHatOpen U ∧ x ∈ U ∧ U ⊆ N

/-- A function `f : X → Y` is **softly $\pi g\widehat{D}$-irresolute** if for each `x : X` and each
$\pi g\widehat{D}$-neighborhood `V` of `f x`, `piGDHatClosure (f ⁻¹' V)` is a
$\pi g\widehat{D}$-neighborhood of `x`. -/
def IsSoftlyPiGDHatIrresolute (f : X → Y) : Prop :=
  ∀ (x : X) (V : Set Y), IsPiGDHatNhds (f x) V →
    IsPiGDHatNhds x (piGDHatClosure (f ⁻¹' V))

/-- A function `f : X → Y` is **$\alpha$-closed** if images of closed sets are
$\alpha$-closed. -/
def IsAlphaClosedMap (f : X → Y) : Prop :=
  ∀ F : Set X, IsClosed F → IsAlphaClosed (f '' F)

/-- A function `f : X → Y` is **$g\alpha$-closed** if images of closed sets are $g\alpha$-closed. -/
def IsGAlphaClosedMap (f : X → Y) : Prop :=
  ∀ F : Set X, IsClosed F → IsGAlphaClosed (f '' F)

/-- A function `f : X → Y` is **$\pi g\alpha$-closed** if images of closed sets are
$\pi g\alpha$-closed. -/
def IsPiGAlphaClosedMap (f : X → Y) : Prop :=
  ∀ F : Set X, IsClosed F → IsPiGAlphaClosed (f '' F)

/-- A function `f : X → Y` is **$\pi g$-closed** if images of closed sets are $\pi g$-closed. -/
def IsPiGClosedMap (f : X → Y) : Prop :=
  ∀ F : Set X, IsClosed F → IsPiGClosed (f '' F)

/-- A function `f : X → Y` is **almost closed** if images of regular closed sets are closed. -/
def IsAlmostClosedMap (f : X → Y) : Prop :=
  ∀ F : Set X, IsRegularClosed F → IsClosed (f '' F)

/-- A function `f : X → Y` is **almost $\widehat{D}$-closed** if images of regular closed sets are
$\widehat{D}$-closed. -/
def IsAlmostDHatClosedMap (f : X → Y) : Prop :=
  ∀ F : Set X, IsRegularClosed F → IsDHatClosed (f '' F)

/-- A function `f : X → Y` is **almost $g\widehat{D}$-closed** if images of regular closed sets
are $g\widehat{D}$-closed. -/
def IsAlmostGDHatClosedMap (f : X → Y) : Prop :=
  ∀ F : Set X, IsRegularClosed F → IsGDHatClosed (f '' F)

/-- A function `f : X → Y` is **almost $\pi g\alpha$-closed** if images of regular closed sets
are $\pi g\alpha$-closed. -/
def IsAlmostPiGAlphaClosedMap (f : X → Y) : Prop :=
  ∀ F : Set X, IsRegularClosed F → IsPiGAlphaClosed (f '' F)

lemma isPiGDHatClosedMap_iff {f : X → Y} :
    IsPiGDHatClosedMap f ↔ ∀ F : Set X, IsClosed F → IsPiGDHatClosed (f '' F) := Iff.rfl

lemma isAlmostPiGDHatClosedMap_iff_forall {f : X → Y} :
    IsAlmostPiGDHatClosedMap f ↔
      ∀ F : Set X, IsRegularClosed F → IsPiGDHatClosed (f '' F) := Iff.rfl

lemma isPiContinuous_iff {f : X → Y} :
    IsPiContinuous f ↔ ∀ F : Set Y, IsClosed F → IsPiClosed (f ⁻¹' F) := Iff.rfl

lemma isPiGAlphaContinuous_iff {f : X → Y} :
    IsPiGAlphaContinuous f ↔ ∀ F : Set Y, IsClosed F → IsPiGAlphaClosed (f ⁻¹' F) := Iff.rfl

lemma isPiGDHatContinuous_iff {f : X → Y} :
    IsPiGDHatContinuous f ↔ ∀ F : Set Y, IsClosed F → IsPiGDHatClosed (f ⁻¹' F) := Iff.rfl

lemma isAlmostContinuous_iff {f : X → Y} :
    IsAlmostContinuous f ↔ ∀ F : Set Y, IsRegularClosed F → IsClosed (f ⁻¹' F) := Iff.rfl

lemma isAlmostPiContinuous_iff {f : X → Y} :
    IsAlmostPiContinuous f ↔ ∀ F : Set Y, IsRegularClosed F → IsPiClosed (f ⁻¹' F) := Iff.rfl

lemma isAlmostPiGAlphaContinuous_iff {f : X → Y} :
    IsAlmostPiGAlphaContinuous f ↔
      ∀ F : Set Y, IsRegularClosed F → IsPiGAlphaClosed (f ⁻¹' F) := Iff.rfl

lemma isAlmostPiGDHatContinuous_iff {f : X → Y} :
    IsAlmostPiGDHatContinuous f ↔
      ∀ F : Set Y, IsRegularClosed F → IsPiGDHatClosed (f ⁻¹' F) := Iff.rfl

lemma isRcPreserving_iff {f : X → Y} :
    IsRcPreserving f ↔ ∀ F : Set X, IsRegularClosed F → IsRegularClosed (f '' F) := Iff.rfl

lemma isPiGDHatNhds_iff {Z : Type*} [TopologicalSpace Z] {x : Z} {N : Set Z} :
    IsPiGDHatNhds x N ↔ ∃ U : Set Z, IsPiGDHatOpen U ∧ x ∈ U ∧ U ⊆ N := Iff.rfl

lemma isSoftlyPiGDHatIrresolute_iff {f : X → Y} :
    IsSoftlyPiGDHatIrresolute f ↔
      ∀ (x : X) (V : Set Y), IsPiGDHatNhds (f x) V →
        IsPiGDHatNhds x (piGDHatClosure (f ⁻¹' V)) := Iff.rfl

lemma isAlphaClosedMap_iff {f : X → Y} :
    IsAlphaClosedMap f ↔ ∀ F : Set X, IsClosed F → IsAlphaClosed (f '' F) := Iff.rfl

lemma isGAlphaClosedMap_iff {f : X → Y} :
    IsGAlphaClosedMap f ↔ ∀ F : Set X, IsClosed F → IsGAlphaClosed (f '' F) := Iff.rfl

lemma isPiGAlphaClosedMap_iff {f : X → Y} :
    IsPiGAlphaClosedMap f ↔ ∀ F : Set X, IsClosed F → IsPiGAlphaClosed (f '' F) := Iff.rfl

lemma isPiGClosedMap_iff {f : X → Y} :
    IsPiGClosedMap f ↔ ∀ F : Set X, IsClosed F → IsPiGClosed (f '' F) := Iff.rfl

lemma isAlmostClosedMap_iff {f : X → Y} :
    IsAlmostClosedMap f ↔ ∀ F : Set X, IsRegularClosed F → IsClosed (f '' F) := Iff.rfl

lemma isAlmostDHatClosedMap_iff {f : X → Y} :
    IsAlmostDHatClosedMap f ↔ ∀ F : Set X, IsRegularClosed F → IsDHatClosed (f '' F) := Iff.rfl

lemma isAlmostGDHatClosedMap_iff {f : X → Y} :
    IsAlmostGDHatClosedMap f ↔ ∀ F : Set X, IsRegularClosed F → IsGDHatClosed (f '' F) := Iff.rfl

lemma isAlmostPiGAlphaClosedMap_iff {f : X → Y} :
    IsAlmostPiGAlphaClosedMap f ↔
      ∀ F : Set X, IsRegularClosed F → IsPiGAlphaClosed (f '' F) := Iff.rfl

end MapDefs

end Papers.arxiv_2506_08431
