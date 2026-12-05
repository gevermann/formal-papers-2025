module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajlaxmi Mukherjee, Tuhin Manna, Kamalika
   Chakraborty, Sujit Kumar Sardar, "On Union of Regular Near-rings", arXiv:2507.06572,
   https://arxiv.org/abs/2507.06572. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.GreenRelations

/-!
# Definitions for Unions of Regular Near-rings (`arXiv:2507.06572`)

Core definitions and characterizations for Rajlaxmi Mukherjee, Tuhin Manna, Kamalika Chakraborty,
and Sujit Kumar Sardar, *On Union of Regular Near-rings* (`arXiv:2507.06572`, Section 2):

- **Notations 2.3**: additive Green's relations `GreensAddL`, `GreensAddR`,
  `GreensAddH`, `GreensAddJ`, their classes `greensLClass`, `greensRClass`, `greensHClass`,
  `greensJClass`, and additive idempotents `addIdempotents`.
- **Definition 2.1**: `IsAddRegular`,
  `IsAddInverse`, `IsAddCompletelyRegular`, `IsAddCompletelySimple`, `IsAddClifford`,
  `IsMulRegular`, `IsMulInverse`, `IsMulCompletelyRegular`, and `IsMulClifford`.
- **Note 2.2**: `IsSubNearRing`, `IsZeroSymmetricNearRing`, `IsRegularNearRing`,
  `IsInverseNearRing`, `IsCompletelyRegularNearRing`, and `IsCliffordNearRing`.
- **Definitions 2.4**: `IsLCR`, `IsRCR`, `IsGLCR`, and `IsGRCR`.
-/

public section

namespace Papers.arxiv_2507_06572

section AdditiveGreensDefs

variable {S : Type*} [AddSemigroup S]

/-- Additive Green's relation $\mathcal{L}^+$ on $(S, +)$. -/
@[expose] def GreensAddL (a b : S) : Prop :=
  (a = b ∨ ∃ x : S, x + a = b) ∧ (b = a ∨ ∃ y : S, y + b = a)

/-- Characterization of `GreensAddL`. -/
lemma greensAddL_iff {a b : S} :
    GreensAddL a b ↔ (a = b ∨ ∃ x : S, x + a = b) ∧ (b = a ∨ ∃ y : S, y + b = a) := Iff.rfl

/-- Additive Green's relation $\mathcal{R}^+$ on $(S, +)$. -/
@[expose] def GreensAddR (a b : S) : Prop :=
  (a = b ∨ ∃ x : S, a + x = b) ∧ (b = a ∨ ∃ y : S, b + y = a)

/-- Characterization of `GreensAddR`. -/
lemma greensAddR_iff {a b : S} :
    GreensAddR a b ↔ (a = b ∨ ∃ x : S, a + x = b) ∧ (b = a ∨ ∃ y : S, b + y = a) := Iff.rfl

/-- Additive Green's relation $\mathcal{H}^+ = \mathcal{L}^+ \cap \mathcal{R}^+$ on $(S, +)$. -/
@[expose] def GreensAddH (a b : S) : Prop :=
  GreensAddL a b ∧ GreensAddR a b

/-- Characterization of `GreensAddH`. -/
lemma greensAddH_iff {a b : S} : GreensAddH a b ↔ GreensAddL a b ∧ GreensAddR a b := Iff.rfl

/-- Additive Green's relation $\mathcal{J}^+$ on $(S, +)$. -/
@[expose] def GreensAddJ (a b : S) : Prop :=
  (a = b ∨ (∃ x : S, x + a = b) ∨ (∃ y : S, a + y = b) ∨ ∃ x y : S, x + a + y = b) ∧
  (b = a ∨ (∃ x : S, x + b = a) ∨ (∃ y : S, b + y = a) ∨ ∃ x y : S, x + b + y = a)

/-- Characterization of `GreensAddJ`. -/
lemma greensAddJ_iff {a b : S} :
    GreensAddJ a b ↔
      (a = b ∨ (∃ x : S, x + a = b) ∨ (∃ y : S, a + y = b) ∨ ∃ x y : S, x + a + y = b) ∧
      (b = a ∨ (∃ x : S, x + b = a) ∨ (∃ y : S, b + y = a) ∨ ∃ x y : S, x + b + y = a) := Iff.rfl

/-- The $\mathcal{L}^+$-class $\mathcal{L}^+_a = \{b \in S \mid a \mathrel{\mathcal{L}^+} b\}$. -/
@[expose] def greensLClass (a : S) : Set S := {b : S | GreensAddL a b}

/-- Membership characterization for `greensLClass`. -/
@[simp, grind =]
lemma mem_greensLClass_iff {a b : S} : b ∈ greensLClass a ↔ GreensAddL a b := Iff.rfl

/-- The $\mathcal{R}^+$-class $\mathcal{R}^+_a = \{b \in S \mid a \mathrel{\mathcal{R}^+} b\}$. -/
@[expose] def greensRClass (a : S) : Set S := {b : S | GreensAddR a b}

/-- Membership characterization for `greensRClass`. -/
@[simp, grind =]
lemma mem_greensRClass_iff {a b : S} : b ∈ greensRClass a ↔ GreensAddR a b := Iff.rfl

/-- The $\mathcal{H}^+$-class $\mathcal{H}^+_a = \{b \in S \mid a \mathrel{\mathcal{H}^+} b\}$. -/
@[expose] def greensHClass (a : S) : Set S := {b : S | GreensAddH a b}

/-- Membership characterization for `greensHClass`. -/
@[simp, grind =]
lemma mem_greensHClass_iff {a b : S} : b ∈ greensHClass a ↔ GreensAddH a b := Iff.rfl

/-- The $\mathcal{J}^+$-class $\mathcal{J}^+_a = \{b \in S \mid a \mathrel{\mathcal{J}^+} b\}$. -/
@[expose] def greensJClass (a : S) : Set S := {b : S | GreensAddJ a b}

/-- Membership characterization for `greensJClass`. -/
@[simp, grind =]
lemma mem_greensJClass_iff {a b : S} : b ∈ greensJClass a ↔ GreensAddJ a b := Iff.rfl

end AdditiveGreensDefs

section AdditiveRegularityDefs

/-- The set $E^+(S) = \{e \in S \mid e + e = e\}$ of additive idempotents of $(S, +)$. -/
@[expose] def addIdempotents (S : Type*) [AddSemigroup S] : Set S := {e : S | e + e = e}

/-- Membership characterization for `addIdempotents`. -/
@[simp, grind =]
lemma mem_addIdempotents_iff {S : Type*} [AddSemigroup S] {e : S} :
    e ∈ addIdempotents S ↔ e + e = e := Iff.rfl

/-- $(S, +)$ is *additively regular* if every $a \in S$ admits $x \in S$ with $a + x + a = a$. -/
@[expose] def IsAddRegular (S : Type*) [AddSemigroup S] : Prop :=
  ∀ a : S, ∃ x : S, a + x + a = a

/-- Characterization of `IsAddRegular`. -/
lemma isAddRegular_iff {S : Type*} [AddSemigroup S] :
    IsAddRegular S ↔ ∀ a : S, ∃ x : S, a + x + a = a := Iff.rfl

/-- $(S, +)$ is *additively inverse* if it is additively regular and its additive idempotents
commute. -/
@[expose] def IsAddInverse (S : Type*) [AddSemigroup S] : Prop :=
  IsAddRegular S ∧ ∀ e f : S, e + e = e → f + f = f → e + f = f + e

/-- Characterization of `IsAddInverse`. -/
lemma isAddInverse_iff {S : Type*} [AddSemigroup S] :
    IsAddInverse S ↔ IsAddRegular S ∧ ∀ e f : S, e + e = e → f + f = f → e + f = f + e := Iff.rfl

/-- $(S, +)$ is *additively completely regular* if every $a \in S$ admits $x \in S$ with
$a + x + a = a$ and $a + x = x + a$. -/
@[expose] def IsAddCompletelyRegular (S : Type*) [AddSemigroup S] : Prop :=
  ∀ a : S, ∃ x : S, a + x + a = a ∧ a + x = x + a

/-- Characterization of `IsAddCompletelyRegular`. -/
lemma isAddCompletelyRegular_iff {S : Type*} [AddSemigroup S] :
    IsAddCompletelyRegular S ↔ ∀ a : S, ∃ x : S, a + x + a = a ∧ a + x = x + a := Iff.rfl

/-- $(S, +)$ is *additively completely simple* if `Multiplicative S` is completely simple. -/
@[expose] def IsAddCompletelySimple (S : Type*) [AddSemigroup S] : Prop :=
  Semigroup.IsCompletelySimple (Multiplicative S)

/-- Characterization of `IsAddCompletelySimple`. -/
lemma isAddCompletelySimple_iff {S : Type*} [AddSemigroup S] :
    IsAddCompletelySimple S ↔ Semigroup.IsCompletelySimple (Multiplicative S) := Iff.rfl

/-- $(S, +)$ is *additively Clifford* if it is additively completely regular and its additive
idempotents commute. -/
@[expose] def IsAddClifford (S : Type*) [AddSemigroup S] : Prop :=
  IsAddCompletelyRegular S ∧ ∀ e f : S, e + e = e → f + f = f → e + f = f + e

/-- Characterization of `IsAddClifford`. -/
lemma isAddClifford_iff {S : Type*} [AddSemigroup S] :
    IsAddClifford S ↔
      IsAddCompletelyRegular S ∧ ∀ e f : S, e + e = e → f + f = f → e + f = f + e := Iff.rfl

end AdditiveRegularityDefs

section MultiplicativeRegularityDefs

/-- A semigroup $(M, \cdot)$ is *regular* if every $a \in M$ admits $b \in M$ with $a b a = a$. -/
@[expose] def IsMulRegular (M : Type*) [Semigroup M] : Prop :=
  ∀ a : M, ∃ b : M, a * b * a = a

/-- Characterization of `IsMulRegular`. -/
lemma isMulRegular_iff {M : Type*} [Semigroup M] :
    IsMulRegular M ↔ ∀ a : M, ∃ b : M, a * b * a = a := Iff.rfl

/-- A semigroup $(M, \cdot)$ is *inverse* if it is regular and its idempotents commute. -/
@[expose] def IsMulInverse (M : Type*) [Semigroup M] : Prop :=
  IsMulRegular M ∧ ∀ e f : M, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e

/-- Characterization of `IsMulInverse`. -/
lemma isMulInverse_iff {M : Type*} [Semigroup M] :
    IsMulInverse M ↔
      IsMulRegular M ∧ ∀ e f : M, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e :=
  Iff.rfl

/-- A semigroup $(M, \cdot)$ is *completely regular* if every $a \in M$ admits $c \in M$ with
$a c a = a$ and $a c = c a$. -/
@[expose] def IsMulCompletelyRegular (M : Type*) [Semigroup M] : Prop :=
  ∀ a : M, ∃ c : M, a * c * a = a ∧ a * c = c * a

/-- Characterization of `IsMulCompletelyRegular`. -/
lemma isMulCompletelyRegular_iff {M : Type*} [Semigroup M] :
    IsMulCompletelyRegular M ↔ ∀ a : M, ∃ c : M, a * c * a = a ∧ a * c = c * a := Iff.rfl

/-- A semigroup $(M, \cdot)$ is *Clifford* if it is completely regular and idempotents commute. -/
@[expose] def IsMulClifford (M : Type*) [Semigroup M] : Prop :=
  IsMulCompletelyRegular M ∧ ∀ e f : M, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e

/-- Characterization of `IsMulClifford`. -/
lemma isMulClifford_iff {M : Type*} [Semigroup M] :
    IsMulClifford M ↔
      IsMulCompletelyRegular M ∧
        ∀ e f : M, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e := Iff.rfl

end MultiplicativeRegularityDefs

section SubNearRingDefs

variable {S : Type*} [AddSemigroup S] [Semigroup S]

/-- A subset $N \subseteq S$ is a *sub-near-ring* if it is nonempty, closed under $+$ and $\cdot$,
and $(N, +)$ is a group. -/
structure IsSubNearRing (N : Set S) : Prop where
  /-- Nonemptiness of $N$. -/
  nonempty : N.Nonempty
  /-- Closure under addition. -/
  add_mem : ∀ {a b : S}, a ∈ N → b ∈ N → a + b ∈ N
  /-- Closure under multiplication. -/
  mul_mem : ∀ {a b : S}, a ∈ N → b ∈ N → a * b ∈ N
  /-- Existence of an additive identity and two-sided additive inverses in $N$. -/
  exists_zero : ∃ e ∈ N, (∀ a ∈ N, e + a = a ∧ a + e = a) ∧
    ∀ a ∈ N, ∃ b ∈ N, a + b = e ∧ b + a = e

/-- A sub-near-ring $N \subseteq S$ is *zero-symmetric* if $a \cdot 0_N = 0_N$ for all
$a \in N$. -/
@[expose] def IsZeroSymmetricNearRing (N : Set S) : Prop :=
  IsSubNearRing N ∧ ∀ e ∈ N, (∀ x ∈ N, e + x = x ∧ x + e = x) → ∀ a ∈ N, a * e = e

/-- Characterization of `IsZeroSymmetricNearRing`. -/
lemma isZeroSymmetricNearRing_iff {N : Set S} :
    IsZeroSymmetricNearRing N ↔
      IsSubNearRing N ∧ ∀ e ∈ N, (∀ x ∈ N, e + x = x ∧ x + e = x) → ∀ a ∈ N, a * e = e :=
  Iff.rfl

/-- A sub-near-ring $N \subseteq S$ is a *regular near-ring* if $(N, \cdot)$ is regular. -/
@[expose] def IsRegularNearRing (N : Set S) : Prop :=
  IsSubNearRing N ∧ ∀ a ∈ N, ∃ b ∈ N, a * b * a = a

/-- Characterization of `IsRegularNearRing`. -/
lemma isRegularNearRing_iff {N : Set S} :
    IsRegularNearRing N ↔ IsSubNearRing N ∧ ∀ a ∈ N, ∃ b ∈ N, a * b * a = a := Iff.rfl

/-- A sub-near-ring $N \subseteq S$ is an *inverse near-ring* if $(N, \cdot)$ is inverse. -/
@[expose] def IsInverseNearRing (N : Set S) : Prop :=
  IsRegularNearRing N ∧ ∀ e ∈ N, ∀ f ∈ N, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e

/-- Characterization of `IsInverseNearRing`. -/
lemma isInverseNearRing_iff {N : Set S} :
    IsInverseNearRing N ↔
      IsRegularNearRing N ∧
        ∀ e ∈ N, ∀ f ∈ N, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e := Iff.rfl

/-- A sub-near-ring $N \subseteq S$ is *completely regular* if $(N, \cdot)$ is completely
regular. -/
@[expose] def IsCompletelyRegularNearRing (N : Set S) : Prop :=
  IsSubNearRing N ∧ ∀ a ∈ N, ∃ c ∈ N, a * c * a = a ∧ a * c = c * a

/-- Characterization of `IsCompletelyRegularNearRing`. -/
lemma isCompletelyRegularNearRing_iff {N : Set S} :
    IsCompletelyRegularNearRing N ↔
      IsSubNearRing N ∧ ∀ a ∈ N, ∃ c ∈ N, a * c * a = a ∧ a * c = c * a := Iff.rfl

/-- A sub-near-ring $N \subseteq S$ is a *Clifford near-ring* if $(N, \cdot)$ is Clifford. -/
@[expose] def IsCliffordNearRing (N : Set S) : Prop :=
  IsCompletelyRegularNearRing N ∧
    ∀ e ∈ N, ∀ f ∈ N, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e

/-- Characterization of `IsCliffordNearRing`. -/
lemma isCliffordNearRing_iff {N : Set S} :
    IsCliffordNearRing N ↔
      IsCompletelyRegularNearRing N ∧
        ∀ e ∈ N, ∀ f ∈ N, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e := Iff.rfl

end SubNearRingDefs

section CompleteRegularityDefs

/-- A seminearring $S$ is *left completely regular (LCR)* (`Definitions 2.4(i)–(ii)`). -/
@[expose] def IsLCR (S : Type*) [AddSemigroup S] [Semigroup S] : Prop :=
  IsAddCompletelyRegular S ∧
  (∀ a : S, ∃ x : S, a + x + a = a ∧ a + x = x + a ∧ (a + x) * a = a + x) ∧
  (∀ b : S, ∀ e ∈ addIdempotents S, GreensAddJ (b * e) (e * b))

/-- Characterization of `IsLCR`. -/
lemma isLCR_iff {S : Type*} [AddSemigroup S] [Semigroup S] :
    IsLCR S ↔
      IsAddCompletelyRegular S ∧
      (∀ a : S, ∃ x : S, a + x + a = a ∧ a + x = x + a ∧ (a + x) * a = a + x) ∧
      (∀ b : S, ∀ e ∈ addIdempotents S, GreensAddJ (b * e) (e * b)) := Iff.rfl

/-- A seminearring $S$ is *right completely regular (RCR)* (`Definitions 2.4(i)–(ii)`). -/
@[expose] def IsRCR (S : Type*) [AddSemigroup S] [Semigroup S] : Prop :=
  IsAddCompletelyRegular S ∧
  (∀ a : S, ∃ x : S, a + x + a = a ∧ a + x = x + a ∧ a * (a + x) = a + x) ∧
  (∀ b : S, ∀ e ∈ addIdempotents S, GreensAddJ (b * e) (e * b))

/-- Characterization of `IsRCR`. -/
lemma isRCR_iff {S : Type*} [AddSemigroup S] [Semigroup S] :
    IsRCR S ↔
      IsAddCompletelyRegular S ∧
      (∀ a : S, ∃ x : S, a + x + a = a ∧ a + x = x + a ∧ a * (a + x) = a + x) ∧
      (∀ b : S, ∀ e ∈ addIdempotents S, GreensAddJ (b * e) (e * b)) := Iff.rfl

/-- A seminearring $S$ is *generalized left completely regular (GLCR)* (`Definitions 2.4`). -/
@[expose] def IsGLCR (S : Type*) [AddSemigroup S] [Semigroup S] : Prop :=
  IsAddCompletelyRegular S ∧
  ∀ a : S, ∃ x : S, a + x + a = a ∧ a + x = x + a ∧ (a + x) * a = a + x

/-- Characterization of `IsGLCR`. -/
lemma isGLCR_iff {S : Type*} [AddSemigroup S] [Semigroup S] :
    IsGLCR S ↔
      IsAddCompletelyRegular S ∧
      ∀ a : S, ∃ x : S, a + x + a = a ∧ a + x = x + a ∧ (a + x) * a = a + x := Iff.rfl

/-- A seminearring $S$ is *generalized right completely regular (GRCR)* (`Definitions 2.4`). -/
@[expose] def IsGRCR (S : Type*) [AddSemigroup S] [Semigroup S] : Prop :=
  IsAddCompletelyRegular S ∧
  ∀ a : S, ∃ x : S, a + x + a = a ∧ a + x = x + a ∧ a * (a + x) = a + x

/-- Characterization of `IsGRCR`. -/
lemma isGRCR_iff {S : Type*} [AddSemigroup S] [Semigroup S] :
    IsGRCR S ↔
      IsAddCompletelyRegular S ∧
      ∀ a : S, ∃ x : S, a + x + a = a ∧ a + x = x + a ∧ a * (a + x) = a + x := Iff.rfl

end CompleteRegularityDefs

end Papers.arxiv_2507_06572
