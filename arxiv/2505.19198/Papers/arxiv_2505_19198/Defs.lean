module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abuzer Gündüz, Osama A. Naji, Mehmet Özen,
   "New Results On $S-r-$ideals in Commutative Rings", arXiv:2505.19198,
   https://arxiv.org/abs/2505.19198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Localization.Ideal

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic.TFAE

/-!
# Core Definitions and Basic Properties of $S$-$r$-Ideals

This module formalizes the foundational definitions, APIs, separation examples, and initial
structural propositions for $S$-$r$-ideals and related classes of ideals and commutative rings
from Abuzer Gündüz, Osama A. Naji, and Mehmet Özen, *New Results On $S$-$r$-ideals in Commutative
Rings* (`arXiv:2505.19198`). All proofs are carried out under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_19198.zeroDivisorSet`, `Papers.arxiv_2505_19198.mem_zeroDivisorSet_iff`,
  `Papers.arxiv_2505_19198.colon_bot_singleton_eq_bot_iff`,
  `Papers.arxiv_2505_19198.mem_colon_bot_singleton_iff`,
  `Papers.arxiv_2505_19198.subset_zeroDivisorSet_iff_disjoint`: zero-divisor locus
  $\mathrm{zd}(H)$ defined via point annihilators $(0 :_H \{w\}) \neq 0$ and bridged to
  `nonZeroDivisors H`.
- `Papers.arxiv_2505_19198.IsRegularIdeal`, `Papers.arxiv_2505_19198.IsSPrimeIdeal`,
  `Papers.arxiv_2505_19198.IsZZeroIdeal`, `Papers.arxiv_2505_19198.IsRIdeal`,
  `Papers.arxiv_2505_19198.IsPRIdeal`, `Papers.arxiv_2505_19198.IsSRIdeal`,
  `Papers.arxiv_2505_19198.IsSZZeroIdeal`: ideal predicates for regular, $S$-prime, $z^0$-, $r$-,
  $pr$-, $S$-$r$-, and $S$-$z^0$-ideals together with their `⊥`-submonoid specializations.
- `Papers.arxiv_2505_19198.IsSIdempotent`, `Papers.arxiv_2505_19198.IsSUnit`,
  `Papers.arxiv_2505_19198.IsUZRing`, `Papers.arxiv_2505_19198.IsSUZRing`: $S$-idempotents,
  $S$-units, $uz$-rings, and $S$-$uz$-rings, with `isUZRing_of_finite` and
  `isUZRing_localization_nonZeroDivisors`.
- `Papers.arxiv_2505_19198.HasPropertyA`, `Papers.arxiv_2505_19198.HasAnnihilatorCondition`,
  `Papers.arxiv_2505_19198.HasFiniteAnnihilatorCondition`,
  `Papers.arxiv_2505_19198.finiteSubmonoidProd`: annihilator conditions on commutative rings and
  the product of all elements of a finite submonoid.
- `Papers.arxiv_2505_19198.isSRIdeal_intProdZeroTwoIdeal`,
  `Papers.arxiv_2505_19198.not_isRIdeal_intProdZeroTwoIdeal`: separation of $S$-$r$-ideals from
  $r$-ideals in $\mathbb{Z} \times \mathbb{Z}$.
- `Papers.arxiv_2505_19198.IsSRIdeal.mono`,
  `Papers.arxiv_2505_19198.IsSRIdeal.of_le_of_forall_exists_mul_mem`: transfer of the
  $S$-$r$-ideal property along inclusions of multiplicatively closed subsets.
- `Papers.arxiv_2505_19198.IsSRIdeal.isRIdeal_map_localization`,
  `Papers.arxiv_2505_19198.isSRIdeal_of_finite_of_isRIdeal_map_localization`,
  `Papers.arxiv_2505_19198.isSRIdeal_iff_isRIdeal_map_localization_of_finite`: localization
  characterization of $S$-$r$-ideals when $S \subseteq \mathrm{reg}(H)$ is finite.
- `Papers.arxiv_2505_19198.exists_isRegularIdeal_and_lt_mul_le_of_not_isSRIdeal`,
  `Papers.arxiv_2505_19198.not_exists_lt_mul_le_zmodSixIdempSubmonoid`: factorization witness
  for zero-divisor ideals disjoint from $S$ that fail to be $S$-$r$-ideals, and counterexample on
  $\mathbb{Z}/6\mathbb{Z}$ when disjointness is omitted.
- `Papers.arxiv_2505_19198.isSRIdeal_nonZeroDivisors_tfae`: four-way equivalence characterizing
  $\mathrm{reg}(H)$-$r$-ideals.
- `Papers.arxiv_2505_19198.IsSRIdeal.exists_colon_eq_colon_pow`: stabilization of
  $(A :_H s) = (A :_H s^n)$ for $n \ge 2$ when $S \subseteq \mathrm{reg}(H)$.

## Source correspondence

- Section 1 (`\label{sec1}`, lines 79–99): `zeroDivisorSet`, `IsRegularIdeal`, `IsSPrimeIdeal`,
  `IsZZeroIdeal`, `IsRIdeal`, `IsPRIdeal`, `IsSRIdeal`, `HasPropertyA`,
  `HasAnnihilatorCondition`, `isRIdeal_bot_zmod_six`, `not_isPrime_bot_zmod_six`,
  `isPrime_span_three_int`, `not_isRIdeal_span_three_int`.
- Section 2:
  - Definition 2.1 (line 129): `IsSRIdeal`.
  - Example 2.1 (`\label{Ex.1}`, line 135): `intProdUnitsSubmonoid`, `intProdZeroTwoIdeal`,
    `isSRIdeal_intProdZeroTwoIdeal`, `not_isRIdeal_intProdZeroTwoIdeal`.
  - Proposition 2.1 (`\label{Prop.23}`, line 143): `IsSRIdeal.mono`,
    `IsSRIdeal.of_le_of_forall_exists_mul_mem`.
  - Example 2.2 (`\label{Ex.2}`, line 151): `isRIdeal_of_ne_top_zmod_twelve`,
    `isSRIdeal_of_disjoint_zmod_twelve`.
  - Proposition 2.2 and cited converse (lines 160–171): `IsSRIdeal.isRIdeal_map_localization`,
    `isSRIdeal_of_finite_of_isRIdeal_map_localization`,
    `isSRIdeal_iff_isRIdeal_map_localization_of_finite`.
  - Proposition 2.3 (line 183): `exists_isRegularIdeal_and_lt_mul_le_of_not_isSRIdeal`,
    `zmodSixIdempSubmonoid`, `not_exists_lt_mul_le_zmodSixIdempSubmonoid`.
  - Theorem 2.1 (`\label{Thm 2.1}`, line 193): `isSRIdeal_nonZeroDivisors_tfae`.
  - Proposition 2.4 (`\label{lemma:exponent}`, line 216): `IsSRIdeal.exists_colon_eq_colon_pow`.
  - Section 2b & Section 4 definitions (`Definition 2.2`, `Definition 2.3`, lines 229, 376,
    392–403, 556): `IsSZZeroIdeal`, `IsSIdempotent`, `IsIdempotentElem.isSIdempotent`, `IsSUnit`,
    `IsUZRing`, `isUZRing_of_finite`, `isUZRing_localization_nonZeroDivisors`, `IsSUZRing`,
    `HasFiniteAnnihilatorCondition`.

## Formalization Notes

- Proposition 2.3 (line 183 of `arXiv:2505.19198`): The printed statement assumes $A \subseteq
  \mathrm{zd}(H)$ is not an $S$-$r$-ideal without explicitly repeating the standing condition
  $A \cap S = \varnothing$ from Definition 2.1, whereas the proof on line 188 negates the witness
  quantifier directly as if $A \cap S = \varnothing$ already held. Without $A \cap S = \varnothing$,
  taking $H = \mathbb{Z}/6\mathbb{Z}$, $S = \{1, 4\}$, and $A = 2\mathbb{Z}/6\mathbb{Z} =
  \{0, 2, 4\} \subseteq \mathrm{zd}(H)$ gives a nonzero proper ideal that is not an $S$-$r$-ideal
  (since $4 \in A \cap S$), while $A$ is maximal so no ideals $B, K \supsetneq A$ satisfy
  $BK \subseteq A$ (`not_exists_lt_mul_le_zmodSixIdempSubmonoid`). Including
  `Disjoint (A : Set H) S` restores the conclusion
  (`exists_isRegularIdeal_and_lt_mul_le_of_not_isSRIdeal`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2505_19198

section CoreDefs

variable {H : Type*} [CommRing H]

variable (H) in
/-- The set $\mathrm{zd}(H)$ of zero divisors of a commutative ring $H$, defined as those elements
$w \in H$ whose point annihilator $(0 :_H \{w\})$ is nonzero. -/
def zeroDivisorSet : Set H :=
  {w : H | (⊥ : Ideal H).colon {w} ≠ ⊥}

variable (H) in
/-- Definitional unfolding of `zeroDivisorSet`. -/
theorem zeroDivisorSet_def :
    zeroDivisorSet H = {w : H | (⊥ : Ideal H).colon {w} ≠ ⊥} := rfl

/-- Membership in the point annihilator $(0 :_H \{w\})$ is equivalent to annihilating $w$ by left
multiplication. -/
theorem mem_colon_bot_singleton_iff {r w : H} :
    r ∈ (⊥ : Ideal H).colon {w} ↔ r * w = 0 := by
  simp [Submodule.mem_colon_singleton]

/-- The point annihilator $(0 :_H \{w\})$ is trivial if and only if $w$ belongs to the submonoid of
regular elements `nonZeroDivisors H`. -/
theorem colon_bot_singleton_eq_bot_iff {w : H} :
    (⊥ : Ideal H).colon {w} = ⊥ ↔ w ∈ nonZeroDivisors H := by
  rw [Submodule.eq_bot_iff, mem_nonZeroDivisors_iff]
  simp only [mem_colon_bot_singleton_iff]
  refine ⟨fun h ↦ ⟨fun x hxw ↦ h x (by rw [mul_comm, hxw]), fun x hxw ↦ h x hxw⟩,
    fun h r hrw ↦ h.2 r hrw⟩

/-- An element belongs to `zeroDivisorSet H` if and only if it is not a regular element of $H$. -/
@[simp, grind =]
theorem mem_zeroDivisorSet_iff {w : H} :
    w ∈ zeroDivisorSet H ↔ w ∉ nonZeroDivisors H := by
  rw [zeroDivisorSet, Set.mem_ofPred_eq, ne_eq, colon_bot_singleton_eq_bot_iff]

/-- An element does not belong to `zeroDivisorSet H` if and only if it is regular in $H$. -/
theorem notMem_zeroDivisorSet_iff {w : H} :
    w ∉ zeroDivisorSet H ↔ w ∈ nonZeroDivisors H := by simp

/-- Explicit nonzero annihilator witness characterization of `zeroDivisorSet H`. -/
theorem mem_zeroDivisorSet_iff_exists {w : H} :
    w ∈ zeroDivisorSet H ↔ ∃ r : H, r ≠ 0 ∧ r * w = 0 := by
  rw [zeroDivisorSet, Set.mem_ofPred_eq, Submodule.ne_bot_iff]
  simp only [mem_colon_bot_singleton_iff, and_comm]

/-- A subset of $H$ consists entirely of zero divisors if and only if it is disjoint from the
regular elements `nonZeroDivisors H`. -/
theorem subset_zeroDivisorSet_iff_disjoint {s : Set H} :
    s ⊆ zeroDivisorSet H ↔ Disjoint s (nonZeroDivisors H) := by
  simp [Set.subset_def, Set.disjoint_left]

/-- An ideal $A$ of $H$ is *regular* if it contains at least one regular element of $H$. -/
def IsRegularIdeal (A : Ideal H) : Prop :=
  ((A : Set H) ∩ (nonZeroDivisors H : Set H)).Nonempty

/-- Definitional unfolding of `IsRegularIdeal`. -/
theorem isRegularIdeal_def (A : Ideal H) :
    IsRegularIdeal A ↔ ((A : Set H) ∩ (nonZeroDivisors H : Set H)).Nonempty :=
  Iff.rfl

/-- An ideal $A$ is regular if and only if some element of $A$ belongs to `nonZeroDivisors H`. -/
@[simp, grind =]
theorem isRegularIdeal_iff {A : Ideal H} :
    IsRegularIdeal A ↔ ∃ r ∈ A, r ∈ nonZeroDivisors H := by
  simp [IsRegularIdeal, Set.Nonempty]

/-- An ideal fails to be regular if and only if it is contained in `zeroDivisorSet H`. -/
theorem not_isRegularIdeal_iff_subset_zeroDivisorSet {A : Ideal H} :
    ¬ IsRegularIdeal A ↔ (A : Set H) ⊆ zeroDivisorSet H := by
  simp [Set.subset_def]

/-- Given a submonoid $S \subseteq H$, an ideal $A$ of $H$ is an *$S$-prime ideal* if
$A \cap S = \varnothing$ and there exists $s \in S$ such that $wz \in A$ implies $sw \in A$ or
$sz \in A$ for all $w, z \in H$. -/
def IsSPrimeIdeal (S : Submonoid H) (A : Ideal H) : Prop :=
  Disjoint (A : Set H) S ∧ ∃ s ∈ S, ∀ w z : H, w * z ∈ A → s * w ∈ A ∨ s * z ∈ A

/-- Definitional unfolding of `IsSPrimeIdeal`. -/
theorem isSPrimeIdeal_def (S : Submonoid H) (A : Ideal H) :
    IsSPrimeIdeal S A ↔
      Disjoint (A : Set H) S ∧ ∃ s ∈ S, ∀ w z : H, w * z ∈ A → s * w ∈ A ∨ s * z ∈ A :=
  Iff.rfl

/-- Elementwise disjointness and witness characterization of `IsSPrimeIdeal`. -/
theorem isSPrimeIdeal_iff {S : Submonoid H} {A : Ideal H} :
    IsSPrimeIdeal S A ↔
      (∀ s ∈ S, s ∉ A) ∧ ∃ s ∈ S, ∀ w z : H, w * z ∈ A → s * w ∈ A ∨ s * z ∈ A := by
  rw [isSPrimeIdeal_def, Set.disjoint_right]
  rfl

/-- For the trivial submonoid $\{1\}$, $S$-primality coincides with ordinary primality. -/
@[simp]
theorem isSPrimeIdeal_bot_iff {A : Ideal H} :
    IsSPrimeIdeal (⊥ : Submonoid H) A ↔ A.IsPrime := by
  rw [isSPrimeIdeal_iff, Ideal.isPrime_iff]
  simp [Ideal.eq_top_iff_one]

/-- Every prime ideal disjoint from a submonoid $S$ is an $S$-prime ideal (with witness $1 \in S$).
-/
theorem IsPrime.isSPrimeIdeal {S : Submonoid H} {A : Ideal H} (hA : A.IsPrime)
    (hdisj : Disjoint (A : Set H) S) : IsSPrimeIdeal S A := by
  refine ⟨hdisj, 1, S.one_mem, fun w z hwz ↦ ?_⟩
  simpa using hA.mem_or_mem hwz

/-- A proper ideal $A$ of $H$ is a *$z^0$-ideal* if whenever $w \in A$ and $z \in H$ have the same
point annihilator $(0 :_H \{w\}) = (0 :_H \{z\})$, we have $z \in A$. -/
def IsZZeroIdeal (A : Ideal H) : Prop :=
  A ≠ ⊤ ∧ ∀ w z : H, w ∈ A → (⊥ : Ideal H).colon {w} = (⊥ : Ideal H).colon {z} → z ∈ A

/-- Definitional unfolding of `IsZZeroIdeal`. -/
theorem isZZeroIdeal_def (A : Ideal H) :
    IsZZeroIdeal A ↔
      A ≠ ⊤ ∧ ∀ w z : H, w ∈ A → (⊥ : Ideal H).colon {w} = (⊥ : Ideal H).colon {z} → z ∈ A :=
  Iff.rfl

/-- Elementwise annihilator characterization of `IsZZeroIdeal`. -/
theorem isZZeroIdeal_iff {A : Ideal H} :
    IsZZeroIdeal A ↔
      A ≠ ⊤ ∧ ∀ w z : H, w ∈ A → (∀ r : H, r * w = 0 ↔ r * z = 0) → z ∈ A := by
  simp_rw [isZZeroIdeal_def, SetLike.ext_iff, mem_colon_bot_singleton_iff]

/-- A proper ideal $A$ of $H$ is an *$r$-ideal* if whenever $wz \in A$ and $(0 :_H \{w\}) = 0$, we
have $z \in A$. -/
def IsRIdeal (A : Ideal H) : Prop :=
  A ≠ ⊤ ∧ ∀ w z : H, w * z ∈ A → (⊥ : Ideal H).colon {w} = ⊥ → z ∈ A

/-- Definitional unfolding of `IsRIdeal`. -/
theorem isRIdeal_def (A : Ideal H) :
    IsRIdeal A ↔ A ≠ ⊤ ∧ ∀ w z : H, w * z ∈ A → (⊥ : Ideal H).colon {w} = ⊥ → z ∈ A :=
  Iff.rfl

/-- Characterization of `IsRIdeal` in terms of `nonZeroDivisors H`. -/
theorem isRIdeal_iff_nonZeroDivisors {A : Ideal H} :
    IsRIdeal A ↔ A ≠ ⊤ ∧ ∀ w z : H, w * z ∈ A → w ∈ nonZeroDivisors H → z ∈ A := by
  simp_rw [isRIdeal_def, colon_bot_singleton_eq_bot_iff]

/-- Every $r$-ideal is a proper ideal. -/
theorem IsRIdeal.ne_top {A : Ideal H} (hA : IsRIdeal A) : A ≠ ⊤ :=
  hA.1

/-- Elimination principle for `IsRIdeal` using `nonZeroDivisors H`. -/
theorem IsRIdeal.mem_of_mul_mem {A : Ideal H} (hA : IsRIdeal A) {w z : H} (hwz : w * z ∈ A)
    (hw : w ∈ nonZeroDivisors H) : z ∈ A :=
  hA.2 w z hwz (colon_bot_singleton_eq_bot_iff.mpr hw)

/-- A proper ideal $A$ of $H$ is a *$pr$-ideal* if whenever $wz \in A$ and $(0 :_H \{w\}) = 0$,
some positive power $z^n$ ($n \ge 1$) belongs to $A$. -/
def IsPRIdeal (A : Ideal H) : Prop :=
  A ≠ ⊤ ∧ ∀ w z : H, w * z ∈ A → (⊥ : Ideal H).colon {w} = ⊥ → ∃ n : ℕ, 0 < n ∧ z ^ n ∈ A

/-- Definitional unfolding of `IsPRIdeal`. -/
theorem isPRIdeal_def (A : Ideal H) :
    IsPRIdeal A ↔
      A ≠ ⊤ ∧ ∀ w z : H, w * z ∈ A → (⊥ : Ideal H).colon {w} = ⊥ → ∃ n : ℕ, 0 < n ∧ z ^ n ∈ A :=
  Iff.rfl

/-- Characterization of `IsPRIdeal` in terms of `nonZeroDivisors H`. -/
theorem isPRIdeal_iff_nonZeroDivisors {A : Ideal H} :
    IsPRIdeal A ↔
      A ≠ ⊤ ∧ ∀ w z : H, w * z ∈ A → w ∈ nonZeroDivisors H → ∃ n : ℕ, 0 < n ∧ z ^ n ∈ A := by
  simp_rw [isPRIdeal_def, colon_bot_singleton_eq_bot_iff]

/-- Every $r$-ideal is a $pr$-ideal (taking exponent $n = 1$). -/
theorem IsRIdeal.isPRIdeal {A : Ideal H} (hA : IsRIdeal A) : IsPRIdeal A :=
  ⟨hA.1, fun w z hwz hw ↦ ⟨1, Nat.one_pos, by simpa using hA.2 w z hwz hw⟩⟩

/-- Given a submonoid $S \subseteq H$, an ideal $A$ of $H$ is an *$S$-$r$-ideal* if
$A \cap S = \varnothing$ and there exists $s \in S$ such that whenever $wz \in A$ and
$(0 :_H \{w\}) = 0$, we have $sz \in A$. -/
def IsSRIdeal (S : Submonoid H) (A : Ideal H) : Prop :=
  Disjoint (A : Set H) S ∧
    ∃ s ∈ S, ∀ w z : H, w * z ∈ A → (⊥ : Ideal H).colon {w} = ⊥ → s * z ∈ A

/-- Definitional unfolding of `IsSRIdeal`. -/
theorem isSRIdeal_def (S : Submonoid H) (A : Ideal H) :
    IsSRIdeal S A ↔
      Disjoint (A : Set H) S ∧
        ∃ s ∈ S, ∀ w z : H, w * z ∈ A → (⊥ : Ideal H).colon {w} = ⊥ → s * z ∈ A :=
  Iff.rfl

/-- Characterization of `IsSRIdeal` in terms of `nonZeroDivisors H`. -/
theorem isSRIdeal_iff_nonZeroDivisors {S : Submonoid H} {A : Ideal H} :
    IsSRIdeal S A ↔
      Disjoint (A : Set H) S ∧
        ∃ s ∈ S, ∀ w z : H, w * z ∈ A → w ∈ nonZeroDivisors H → s * z ∈ A := by
  simp_rw [isSRIdeal_def, colon_bot_singleton_eq_bot_iff]

/-- For the trivial submonoid $\{1\}$, being an $S$-$r$-ideal is equivalent to being an $r$-ideal.
-/
@[simp]
theorem isSRIdeal_bot_iff {A : Ideal H} :
    IsSRIdeal (⊥ : Submonoid H) A ↔ IsRIdeal A := by
  rw [isSRIdeal_def, isRIdeal_def, Set.disjoint_right]
  simp [Ideal.eq_top_iff_one]

/-- Every $r$-ideal disjoint from $S$ is an $S$-$r$-ideal (with witness $1 \in S$). -/
theorem IsRIdeal.isSRIdeal {S : Submonoid H} {A : Ideal H} (hA : IsRIdeal A)
    (hdisj : Disjoint (A : Set H) S) : IsSRIdeal S A := by
  refine ⟨hdisj, 1, S.one_mem, fun w z hwz hw ↦ ?_⟩
  simpa using hA.2 w z hwz hw

/-- An $S$-$r$-ideal is disjoint from $S$. -/
theorem IsSRIdeal.disjoint {S : Submonoid H} {A : Ideal H} (hA : IsSRIdeal S A) :
    Disjoint (A : Set H) S :=
  hA.1

/-- Every $S$-$r$-ideal is a proper ideal of $H$. -/
theorem IsSRIdeal.ne_top {S : Submonoid H} {A : Ideal H} (hA : IsSRIdeal S A) : A ≠ ⊤ := by
  intro htop
  exact Set.disjoint_left.mp hA.1 (htop ▸ Submodule.mem_top) S.one_mem

/-- If $H$ admits an $S$-$r$-ideal, then $0 \notin S$. -/
theorem IsSRIdeal.zero_notMem {S : Submonoid H} {A : Ideal H} (hA : IsSRIdeal S A) :
    (0 : H) ∉ S :=
  Set.disjoint_left.mp hA.1 A.zero_mem

/-- Any commutative ring admitting an $S$-$r$-ideal is nontrivial. -/
theorem IsSRIdeal.nontrivial {S : Submonoid H} {A : Ideal H} (hA : IsSRIdeal S A) :
    Nontrivial H :=
  ⟨⟨0, 1, fun h01 ↦ hA.zero_notMem (h01 ▸ S.one_mem)⟩⟩

/-- Extraction of the uniform multiplier $s \in S$ for an $S$-$r$-ideal in terms of
`nonZeroDivisors H`. -/
theorem IsSRIdeal.exists_witness {S : Submonoid H} {A : Ideal H} (hA : IsSRIdeal S A) :
    ∃ s ∈ S, ∀ w z : H, w * z ∈ A → w ∈ nonZeroDivisors H → s * z ∈ A :=
  (isSRIdeal_iff_nonZeroDivisors.mp hA).2

/-- Given a submonoid $S \subseteq H$, an ideal $A$ of $H$ is an *$S$-$z^0$-ideal* if
$A \cap S = \varnothing$ and there exists $s \in S$ such that whenever $(0 :_H \{w\}) =
(0 :_H \{z\})$ and $w \in A$, we have $sz \in A$. -/
def IsSZZeroIdeal (S : Submonoid H) (A : Ideal H) : Prop :=
  Disjoint (A : Set H) S ∧
    ∃ s ∈ S, ∀ w z : H, (⊥ : Ideal H).colon {w} = (⊥ : Ideal H).colon {z} → w ∈ A → s * z ∈ A

/-- Definitional unfolding of `IsSZZeroIdeal`. -/
theorem isSZZeroIdeal_def (S : Submonoid H) (A : Ideal H) :
    IsSZZeroIdeal S A ↔
      Disjoint (A : Set H) S ∧
        ∃ s ∈ S, ∀ w z : H,
          (⊥ : Ideal H).colon {w} = (⊥ : Ideal H).colon {z} → w ∈ A → s * z ∈ A :=
  Iff.rfl

/-- Elementwise annihilator characterization of `IsSZZeroIdeal`. -/
theorem isSZZeroIdeal_iff {S : Submonoid H} {A : Ideal H} :
    IsSZZeroIdeal S A ↔
      Disjoint (A : Set H) S ∧
        ∃ s ∈ S, ∀ w z : H, (∀ r : H, r * w = 0 ↔ r * z = 0) → w ∈ A → s * z ∈ A := by
  simp_rw [isSZZeroIdeal_def, SetLike.ext_iff, mem_colon_bot_singleton_iff]

/-- For the trivial submonoid $\{1\}$, being an $S$-$z^0$-ideal is equivalent to being a
$z^0$-ideal. -/
@[simp]
theorem isSZZeroIdeal_bot_iff {A : Ideal H} :
    IsSZZeroIdeal (⊥ : Submonoid H) A ↔ IsZZeroIdeal A := by
  rw [isSZZeroIdeal_def, isZZeroIdeal_def, Set.disjoint_right]
  simp only [SetLike.mem_coe, Submonoid.mem_bot, forall_eq, ne_eq, Ideal.eq_top_iff_one,
    exists_eq_left, one_mul]
  exact and_congr_right' ⟨fun h w z hw hcol ↦ h w z hcol hw, fun h w z hcol hw ↦ h w z hw hcol⟩

/-- Given a ring homomorphism $f : H \to H'$ and a submonoid $S \subseteq H$, an element
$a \in H'$ is *$S$-idempotent* with respect to $f$ if $a^2 = f(s)a$ for some $s \in S$. -/
def IsSIdempotent {H' : Type*} [CommRing H'] (f : H →+* H') (S : Submonoid H) (a : H') : Prop :=
  ∃ s ∈ S, a ^ 2 = f s * a

/-- Definitional unfolding of `IsSIdempotent`. -/
theorem isSIdempotent_def {H' : Type*} [CommRing H'] (f : H →+* H') (S : Submonoid H) (a : H') :
    IsSIdempotent f S a ↔ ∃ s ∈ S, a ^ 2 = f s * a := Iff.rfl

/-- Every idempotent element in $H'$ is $S$-idempotent with respect to any ring homomorphism
$f : H \to H'$ and submonoid $S \subseteq H$ (via $1 \in S$). -/
theorem IsIdempotentElem.isSIdempotent {H' : Type*} [CommRing H'] {f : H →+* H'}
    {S : Submonoid H} {a : H'} (ha : IsIdempotentElem a) : IsSIdempotent f S a :=
  ⟨1, S.one_mem, by rw [sq, ha.eq, map_one, one_mul]⟩

/-- An element $a \in H$ is an *$S$-unit* if the principal ideal $Ha$ meets $S$. -/
def IsSUnit (S : Submonoid H) (a : H) : Prop :=
  ((Ideal.span {a} : Set H) ∩ S).Nonempty

/-- Definitional unfolding of `IsSUnit`. -/
theorem isSUnit_def (S : Submonoid H) (a : H) :
    IsSUnit S a ↔ ((Ideal.span {a} : Set H) ∩ S).Nonempty := Iff.rfl

/-- An element $a \in H$ is an $S$-unit if and only if $va \in S$ for some $v \in H$. -/
@[simp, grind =]
theorem isSUnit_iff_exists {S : Submonoid H} {a : H} :
    IsSUnit S a ↔ ∃ v : H, v * a ∈ S := by
  rw [isSUnit_def, Set.Nonempty]
  refine ⟨fun ⟨x, hxA, hxS⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨v * a, ?_, hv⟩⟩
  · obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hxA
    exact ⟨v, mul_comm a v ▸ hxS⟩
  · exact Ideal.mem_span_singleton.mpr ⟨v, mul_comm v a⟩

/-- An element $a \in H$ fails to be an $S$-unit if and only if $Ha$ is disjoint from $S$. -/
theorem not_isSUnit_iff_disjoint {S : Submonoid H} {a : H} :
    ¬ IsSUnit S a ↔ Disjoint (Ideal.span {a} : Set H) S := by
  rw [isSUnit_def, Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty]

/-- For the trivial submonoid $\{1\}$, $S$-units coincide with ordinary units of $H$. -/
@[simp high]
theorem isSUnit_bot_iff {a : H} :
    IsSUnit (⊥ : Submonoid H) a ↔ IsUnit a := by
  rw [isSUnit_iff_exists, isUnit_iff_exists_inv']
  simp

variable (H) in
/-- A commutative ring $H$ is a *$uz$-ring* if every element of $H$ is either a zero divisor or a
unit. -/
def IsUZRing : Prop :=
  ∀ a : H, a ∈ zeroDivisorSet H ∨ IsUnit a

variable (H) in
/-- Definitional unfolding of `IsUZRing`. -/
theorem isUZRing_def :
    IsUZRing H ↔ ∀ a : H, a ∈ zeroDivisorSet H ∨ IsUnit a := Iff.rfl

/-- A commutative ring $H$ is a $uz$-ring if and only if every regular element of $H$ is a unit. -/
theorem isUZRing_iff_forall_mem_nonZeroDivisors :
    IsUZRing H ↔ ∀ a ∈ nonZeroDivisors H, IsUnit a := by
  rw [isUZRing_def]
  refine forall_congr' fun a ↦ ?_
  rw [mem_zeroDivisorSet_iff]
  by_cases ha : a ∈ nonZeroDivisors H <;> simp [ha]

/-- Every finite commutative ring is a $uz$-ring, since left multiplication by a regular element is
injective and hence surjective. -/
theorem isUZRing_of_finite [Finite H] : IsUZRing H := by
  rw [isUZRing_iff_forall_mem_nonZeroDivisors]
  intro a ha
  have hinj : Function.Injective (fun x : H ↦ a * x) := by
    intro x y hxy
    dsimp only at hxy
    have hsub : a * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
    exact sub_eq_zero.mp (ha.1 (x - y) hsub)
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨b, hb⟩

/-- The total ring of fractions $\mathrm{reg}(H)^{-1}H$ of any commutative ring $H$ is a $uz$-ring.
-/
theorem isUZRing_localization_nonZeroDivisors :
    IsUZRing (Localization (nonZeroDivisors H)) := by
  rw [isUZRing_iff_forall_mem_nonZeroDivisors]
  intro x hx
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors H) x
  have hinj : Function.Injective (algebraMap H (Localization (nonZeroDivisors H))) :=
    IsLocalization.injective (Localization (nonZeroDivisors H)) le_rfl
  have hr : r ∈ nonZeroDivisors H := by
    rw [mem_nonZeroDivisors_iff]
    suffices hleft : ∀ y : H, r * y = 0 → y = 0 from
      ⟨hleft, fun y hyr ↦ hleft y (mul_comm r y ▸ hyr)⟩
    intro y hry
    have hmap : algebraMap H (Localization (nonZeroDivisors H)) (r * y) = 0 := by
      rw [hry, map_zero]
    rw [map_mul, ← IsLocalization.mk'_spec (Localization (nonZeroDivisors H)) r s,
      mul_assoc] at hmap
    have hsy : algebraMap H (Localization (nonZeroDivisors H)) s *
        algebraMap H (Localization (nonZeroDivisors H)) y = 0 := hx.1 _ hmap
    have hy0 : algebraMap H (Localization (nonZeroDivisors H)) y = 0 :=
      (IsLocalization.map_units (Localization (nonZeroDivisors H)) s).mul_right_eq_zero.mp hsy
    exact hinj (hy0.trans (map_zero _).symm)
  have hu_r : IsUnit (algebraMap H (Localization (nonZeroDivisors H)) r) :=
    IsLocalization.map_units (Localization (nonZeroDivisors H)) ⟨r, hr⟩
  have hmul_u : IsUnit (IsLocalization.mk' (Localization (nonZeroDivisors H)) r s *
      algebraMap H (Localization (nonZeroDivisors H)) s) := by
    rwa [IsLocalization.mk'_spec (Localization (nonZeroDivisors H)) r s]
  exact isUnit_of_mul_isUnit_left hmul_u

/-- Given a submonoid $S \subseteq H$, the ring $H$ is an *$S$-$uz$-ring* if every element of $H$
is either a zero divisor or an $S$-unit. -/
def IsSUZRing (S : Submonoid H) : Prop :=
  ∀ a : H, a ∈ zeroDivisorSet H ∨ IsSUnit S a

/-- Definitional unfolding of `IsSUZRing`. -/
theorem isSUZRing_def (S : Submonoid H) :
    IsSUZRing S ↔ ∀ a : H, a ∈ zeroDivisorSet H ∨ IsSUnit S a := Iff.rfl

/-- A commutative ring $H$ is an $S$-$uz$-ring if and only if every regular element is an $S$-unit.
-/
theorem isSUZRing_iff_forall_mem_nonZeroDivisors {S : Submonoid H} :
    IsSUZRing S ↔ ∀ a ∈ nonZeroDivisors H, IsSUnit S a := by
  rw [isSUZRing_def]
  refine forall_congr' fun a ↦ ?_
  rw [mem_zeroDivisorSet_iff]
  by_cases ha : a ∈ nonZeroDivisors H <;> simp [ha]

/-- For the trivial submonoid $\{1\}$, being an $S$-$uz$-ring is equivalent to being a $uz$-ring.
-/
@[simp]
theorem isSUZRing_bot_iff :
    IsSUZRing (⊥ : Submonoid H) ↔ IsUZRing H := by
  simp [IsSUZRing, IsUZRing]

variable (H) in
/-- A commutative ring $H$ satisfies *Property A* if every finitely generated ideal
$B \subseteq \mathrm{zd}(H)$ has nonzero annihilator. -/
def HasPropertyA : Prop :=
  ∀ B : Ideal H, B.FG → (B : Set H) ⊆ zeroDivisorSet H → B.annihilator ≠ ⊥

variable (H) in
/-- Definitional unfolding of `HasPropertyA`. -/
theorem hasPropertyA_def :
    HasPropertyA H ↔ ∀ B : Ideal H, B.FG → (B : Set H) ⊆ zeroDivisorSet H → B.annihilator ≠ ⊥ :=
  Iff.rfl

/-- Elementwise nonzero annihilator characterization of `HasPropertyA`. -/
theorem hasPropertyA_iff :
    HasPropertyA H ↔
      ∀ B : Ideal H, B.FG → Disjoint (B : Set H) (nonZeroDivisors H) →
        ∃ r : H, r ≠ 0 ∧ ∀ b ∈ B, r * b = 0 := by
  rw [hasPropertyA_def]
  refine forall_congr' fun B ↦ imp_congr_right fun _ ↦ ?_
  rw [subset_zeroDivisorSet_iff_disjoint, Submodule.ne_bot_iff]
  simp only [Submodule.mem_annihilator, smul_eq_mul, and_comm]

variable (H) in
/-- A commutative ring $H$ satisfies the *annihilator condition* (a.c.) if the annihilator of every
finitely generated ideal equals the point annihilator $(0 :_H \{z\})$ of some element $z \in H$. -/
def HasAnnihilatorCondition : Prop :=
  ∀ A : Ideal H, A.FG → ∃ z : H, A.annihilator = (⊥ : Ideal H).colon {z}

variable (H) in
/-- Definitional unfolding of `HasAnnihilatorCondition`. -/
theorem hasAnnihilatorCondition_def :
    HasAnnihilatorCondition H ↔
      ∀ A : Ideal H, A.FG → ∃ z : H, A.annihilator = (⊥ : Ideal H).colon {z} := Iff.rfl

/-- Elementwise characterization of `HasAnnihilatorCondition`. -/
theorem hasAnnihilatorCondition_iff :
    HasAnnihilatorCondition H ↔
      ∀ A : Ideal H, A.FG → ∃ z : H, ∀ r : H, (∀ a ∈ A, r * a = 0) ↔ r * z = 0 := by
  simp_rw [hasAnnihilatorCondition_def, SetLike.ext_iff, Submodule.mem_annihilator, smul_eq_mul,
    mem_colon_bot_singleton_iff]

variable (H) in
/-- A commutative ring $H$ satisfies the *finite annihilator condition* (f.a.c.) if every nonempty
finite subset $A \subseteq H$ contains an element $w \in A$ with $(0 :_H A) = (0 :_H \{w\})$. -/
def HasFiniteAnnihilatorCondition : Prop :=
  ∀ A : Set H, A.Finite → A.Nonempty → ∃ w ∈ A, (⊥ : Ideal H).colon A = (⊥ : Ideal H).colon {w}

variable (H) in
/-- Definitional unfolding of `HasFiniteAnnihilatorCondition`. -/
theorem hasFiniteAnnihilatorCondition_def :
    HasFiniteAnnihilatorCondition H ↔
      ∀ A : Set H, A.Finite → A.Nonempty →
        ∃ w ∈ A, (⊥ : Ideal H).colon A = (⊥ : Ideal H).colon {w} := Iff.rfl

/-- Reformulation of `HasFiniteAnnihilatorCondition` quantified over nonempty `Finset`s. -/
theorem hasFiniteAnnihilatorCondition_iff_finset :
    HasFiniteAnnihilatorCondition H ↔
      ∀ F : Finset H, F.Nonempty →
        ∃ w ∈ F, (⊥ : Ideal H).colon (F : Set H) = (⊥ : Ideal H).colon {w} := by
  rw [hasFiniteAnnihilatorCondition_def]
  refine ⟨fun h F hF ↦ h (F : Set H) F.finite_toSet (Finset.coe_nonempty.mpr hF),
    fun h A hfin hne ↦ ?_⟩
  obtain ⟨w, hwF, hcol⟩ := h hfin.toFinset (hfin.toFinset_nonempty.mpr hne)
  rw [hfin.coe_toFinset] at hcol
  exact ⟨w, hfin.mem_toFinset.mp hwF, hcol⟩

/-- The product $\prod_{u \in S} u$ of all elements of a finite submonoid $S \subseteq H$. -/
noncomputable def finiteSubmonoidProd {S : Submonoid H} (hS : (S : Set H).Finite) : H :=
  hS.toFinset.prod id

/-- Definitional unfolding of `finiteSubmonoidProd`. -/
theorem finiteSubmonoidProd_def {S : Submonoid H} (hS : (S : Set H).Finite) :
    finiteSubmonoidProd hS = hS.toFinset.prod id := rfl

/-- The product `finiteSubmonoidProd hS` belongs to the submonoid $S$. -/
theorem finiteSubmonoidProd_mem {S : Submonoid H} (hS : (S : Set H).Finite) :
    finiteSubmonoidProd hS ∈ S :=
  S.prod_mem fun _ hx ↦ hS.mem_toFinset.mp hx

/-- Every element $u \in S$ of a finite submonoid divides `finiteSubmonoidProd hS`. -/
theorem dvd_finiteSubmonoidProd_of_mem {S : Submonoid H} (hS : (S : Set H).Finite) {u : H}
    (hu : u ∈ S) : u ∣ finiteSubmonoidProd hS :=
  Finset.dvd_prod_of_mem id (hS.mem_toFinset.mpr hu)

end CoreDefs

section SeparationExamples

/-- The zero ideal in $\mathbb{Z}/6\mathbb{Z}$ is an $r$-ideal. -/
theorem isRIdeal_bot_zmod_six : IsRIdeal (⊥ : Ideal (ZMod 6)) := by
  rw [isRIdeal_iff_nonZeroDivisors]
  have hne : (⊥ : Ideal (ZMod 6)) ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 6) ∈ (⊥ : Ideal (ZMod 6)) := htop ▸ Submodule.mem_top
    rw [Ideal.mem_bot] at h1
    revert h1; decide
  refine ⟨hne, fun w z hwz hw ↦ ?_⟩
  rw [Ideal.mem_bot] at hwz ⊢
  exact hw.1 z hwz

/-- The zero ideal in $\mathbb{Z}/6\mathbb{Z}$ is not prime, since $2 \cdot 3 = 0$ with
$2 \neq 0$ and $3 \neq 0$. -/
theorem not_isPrime_bot_zmod_six : ¬ (⊥ : Ideal (ZMod 6)).IsPrime := by
  intro hprime
  have hmem : (2 : ZMod 6) * 3 ∈ (⊥ : Ideal (ZMod 6)) := by
    rw [Ideal.mem_bot]
    decide
  rcases hprime.mem_or_mem hmem with h2 | h3
  · rw [Ideal.mem_bot] at h2
    revert h2; decide
  · rw [Ideal.mem_bot] at h3
    revert h3; decide

/-- The ideal $3\mathbb{Z}$ in $\mathbb{Z}$ is prime. -/
theorem isPrime_span_three_int : (Ideal.span {(3 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr Int.prime_three

/-- The prime ideal $3\mathbb{Z}$ in $\mathbb{Z}$ is not an $r$-ideal, since
$3 \cdot 1 \in 3\mathbb{Z}$ with $3$ regular, whereas $1 \notin 3\mathbb{Z}$. -/
theorem not_isRIdeal_span_three_int : ¬ IsRIdeal (Ideal.span {(3 : ℤ)}) := by
  intro hR
  have hmem : (3 : ℤ) * 1 ∈ Ideal.span {(3 : ℤ)} := by simp
  have hreg : (3 : ℤ) ∈ nonZeroDivisors ℤ := mem_nonZeroDivisors_of_ne_zero (by omega)
  have h1 : (1 : ℤ) ∈ Ideal.span {(3 : ℤ)} := hR.mem_of_mul_mem hmem hreg
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
  omega

/-- The multiplicatively closed subset $S = \mathbb{Z}^\times \times \mathbb{Z}$ of
$\mathbb{Z} \times \mathbb{Z}$. -/
def intProdUnitsSubmonoid : Submonoid (ℤ × ℤ) :=
  (IsUnit.submonoid ℤ).prod ⊤

/-- Definitional unfolding of `intProdUnitsSubmonoid`. -/
theorem intProdUnitsSubmonoid_def :
    intProdUnitsSubmonoid = (IsUnit.submonoid ℤ).prod ⊤ := rfl

/-- A pair $(a, b) \in \mathbb{Z} \times \mathbb{Z}$ belongs to `intProdUnitsSubmonoid` if and only
if $a$ is a unit in $\mathbb{Z}$. -/
@[simp, grind =]
theorem mem_intProdUnitsSubmonoid_iff {x : ℤ × ℤ} :
    x ∈ intProdUnitsSubmonoid ↔ IsUnit x.1 := by
  simp [intProdUnitsSubmonoid, Submonoid.mem_prod, IsUnit.mem_submonoid_iff]

/-- The ideal $A = \{0\} \times 2\mathbb{Z}$ of $\mathbb{Z} \times \mathbb{Z}$. -/
def intProdZeroTwoIdeal : Ideal (ℤ × ℤ) :=
  Ideal.prod ⊥ (Ideal.span {(2 : ℤ)})

/-- Definitional unfolding of `intProdZeroTwoIdeal`. -/
theorem intProdZeroTwoIdeal_def :
    intProdZeroTwoIdeal = Ideal.prod ⊥ (Ideal.span {(2 : ℤ)}) := rfl

/-- Membership in `intProdZeroTwoIdeal` means vanishing first coordinate and even second
coordinate. -/
@[simp, grind =]
theorem mem_intProdZeroTwoIdeal_iff {x : ℤ × ℤ} :
    x ∈ intProdZeroTwoIdeal ↔ x.1 = 0 ∧ (2 : ℤ) ∣ x.2 := by
  simp [intProdZeroTwoIdeal, Ideal.mem_prod, Ideal.mem_span_singleton]

/-- The ideal $\{0\} \times 2\mathbb{Z}$ is an $S$-$r$-ideal of $\mathbb{Z} \times \mathbb{Z}$ for
$S = \mathbb{Z}^\times \times \mathbb{Z}$, witnessed by $s = (1, 0) \in S$. -/
theorem isSRIdeal_intProdZeroTwoIdeal :
    IsSRIdeal intProdUnitsSubmonoid intProdZeroTwoIdeal := by
  rw [isSRIdeal_iff_nonZeroDivisors]
  refine ⟨?_, (1, 0), by simp, fun w z hwz hw ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro x hxA hxS
    rw [SetLike.mem_coe, mem_intProdZeroTwoIdeal_iff] at hxA
    rw [SetLike.mem_coe, mem_intProdUnitsSubmonoid_iff, hxA.1] at hxS
    exact not_isUnit_zero hxS
  · rw [mem_intProdZeroTwoIdeal_iff] at hwz ⊢
    have hkill : (z.1, (0 : ℤ)) * w = 0 := by
      ext
      · simpa [mul_comm] using hwz.1
      · simp
    have hz0 : (z.1, (0 : ℤ)) = 0 := hw.2 _ hkill
    have hz1 : z.1 = 0 := congrArg Prod.fst hz0
    simp [hz1]

/-- The ideal $\{0\} \times 2\mathbb{Z}$ is not an $r$-ideal of $\mathbb{Z} \times \mathbb{Z}$,
witnessed by $(1, 2) \cdot (0, 1) = (0, 2) \in \{0\} \times 2\mathbb{Z}$ with $(1, 2)$ regular. -/
theorem not_isRIdeal_intProdZeroTwoIdeal :
    ¬ IsRIdeal intProdZeroTwoIdeal := by
  intro hR
  have hwz : ((1 : ℤ), (2 : ℤ)) * (0, 1) ∈ intProdZeroTwoIdeal := by simp
  have hw : ((1 : ℤ), (2 : ℤ)) ∈ nonZeroDivisors (ℤ × ℤ) := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases x with ⟨x₁, x₂⟩
      simp only [Prod.mk_mul_mk, one_mul, Prod.mk_eq_zero] at hx
      ext <;> dsimp <;> omega
    · rcases x with ⟨x₁, x₂⟩
      simp only [Prod.mk_mul_mk, mul_one, Prod.mk_eq_zero] at hx
      ext <;> dsimp <;> omega
  have hz : ((0 : ℤ), (1 : ℤ)) ∈ intProdZeroTwoIdeal := hR.mem_of_mul_mem hwz hw
  rw [mem_intProdZeroTwoIdeal_iff] at hz
  obtain ⟨k, hk⟩ := hz.2
  omega

end SeparationExamples

section BasicProperties

variable {H : Type*} [CommRing H]

/-- Monotonicity of the $S$-$r$-ideal property along an inclusion $S_1 \le S_2$ of submonoids,
provided $A$ remains disjoint from $S_2$. -/
theorem IsSRIdeal.mono {S₁ S₂ : Submonoid H} {A : Ideal H} (hS : S₁ ≤ S₂) (hA : IsSRIdeal S₁ A)
    (hdisj : Disjoint (A : Set H) S₂) : IsSRIdeal S₂ A := by
  obtain ⟨_, s, hs, h⟩ := hA
  exact ⟨hdisj, s, hS hs, h⟩

/-- Descent of the $S$-$r$-ideal property along an inclusion $S_1 \le S_2$ when every element of
$S_2$ can be multiplied into $S_1$. -/
theorem IsSRIdeal.of_le_of_forall_exists_mul_mem {S₁ S₂ : Submonoid H} {A : Ideal H}
    (hS : S₁ ≤ S₂) (hmul : ∀ s ∈ S₂, ∃ r : H, r * s ∈ S₁) (hA : IsSRIdeal S₂ A) :
    IsSRIdeal S₁ A := by
  obtain ⟨hdisj₂, s, hs, h⟩ := hA
  obtain ⟨r, hrs⟩ := hmul s hs
  refine ⟨hdisj₂.mono_right (SetLike.coe_subset_coe.mpr hS), r * s, hrs, fun w z hwz hw ↦ ?_⟩
  rw [mul_assoc]
  exact A.mul_mem_left r (h w z hwz hw)

/-- Every proper ideal of $\mathbb{Z}/12\mathbb{Z}$ is an $r$-ideal, because every regular element
of $\mathbb{Z}/12\mathbb{Z}$ is a unit. -/
theorem isRIdeal_of_ne_top_zmod_twelve {A : Ideal (ZMod 12)} (hA : A ≠ ⊤) :
    IsRIdeal A := by
  rw [isRIdeal_iff_nonZeroDivisors]
  refine ⟨hA, fun w z hwz hw ↦ ?_⟩
  have hu : IsUnit w :=
    (isUZRing_iff_forall_mem_nonZeroDivisors.mp (isUZRing_of_finite (H := ZMod 12))) w hw
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hu
  have hvz : v * (w * z) ∈ A := A.mul_mem_left v hwz
  rwa [← mul_assoc, hv, one_mul] at hvz

/-- Every ideal of $\mathbb{Z}/12\mathbb{Z}$ disjoint from a submonoid $S$ is an $S$-$r$-ideal. -/
theorem isSRIdeal_of_disjoint_zmod_twelve {S : Submonoid (ZMod 12)} {A : Ideal (ZMod 12)}
    (hAS : Disjoint (A : Set (ZMod 12)) S) : IsSRIdeal S A := by
  have hA : A ≠ ⊤ := fun htop ↦
    Set.disjoint_left.mp hAS (htop ▸ Submodule.mem_top) S.one_mem
  exact (isRIdeal_of_ne_top_zmod_twelve hA).isSRIdeal hAS

/-- If $A$ is an $S$-$r$-ideal of $H$ and $S \subseteq \mathrm{reg}(H)$, then the extended ideal
$S^{-1}A$ is an $r$-ideal of the localization $S^{-1}H$. -/
theorem IsSRIdeal.isRIdeal_map_localization {S : Submonoid H} {A : Ideal H}
    (hS : S ≤ nonZeroDivisors H) (hA : IsSRIdeal S A) :
    IsRIdeal (A.map (algebraMap H (Localization S))) := by
  rw [isRIdeal_iff_nonZeroDivisors]
  have hne : A.map (algebraMap H (Localization S)) ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint S (Localization S) A).mpr hA.disjoint.symm
  obtain ⟨s, hs, hwit⟩ := hA.exists_witness
  have hinj : Function.Injective (algebraMap H (Localization S)) :=
    IsLocalization.injective (Localization S) hS
  refine ⟨hne, fun w' z' hwz' hw' ↦ ?_⟩
  obtain ⟨w, s₁, rfl⟩ := IsLocalization.exists_mk'_eq S w'
  obtain ⟨z, s₂, rfl⟩ := IsLocalization.exists_mk'_eq S z'
  rw [← IsLocalization.mk'_mul] at hwz'
  obtain ⟨u, hu, huwz⟩ :=
    (IsLocalization.mk'_mem_map_algebraMap_iff S (Localization S) A (w * z) (s₁ * s₂)).mp hwz'
  have hw_reg : w ∈ nonZeroDivisors H := by
    rw [mem_nonZeroDivisors_iff]
    suffices hleft : ∀ r : H, w * r = 0 → r = 0 from
      ⟨hleft, fun r hrw ↦ hleft r (mul_comm w r ▸ hrw)⟩
    intro r hwr
    have hmap : algebraMap H (Localization S) (w * r) = 0 := by rw [hwr, map_zero]
    rw [map_mul, ← IsLocalization.mk'_spec (Localization S) w s₁, mul_assoc] at hmap
    have hs₁r : algebraMap H (Localization S) s₁ * algebraMap H (Localization S) r = 0 :=
      hw'.1 _ hmap
    have hr0 : algebraMap H (Localization S) r = 0 :=
      (IsLocalization.map_units (Localization S) s₁).mul_right_eq_zero.mp hs₁r
    exact hinj (hr0.trans (map_zero _).symm)
  have huw_reg : u * w ∈ nonZeroDivisors H := Submonoid.mul_mem _ (hS hu) hw_reg
  have hsz : s * z ∈ A := hwit (u * w) z (mul_assoc u w z ▸ huwz) huw_reg
  exact (IsLocalization.mk'_mem_map_algebraMap_iff S (Localization S) A z s₂).mpr ⟨s, hs, hsz⟩

/-- If $S \subseteq \mathrm{reg}(H)$ is finite and $S^{-1}A$ is an $r$-ideal of $S^{-1}H$, then $A$
is an $S$-$r$-ideal of $H$. -/
theorem isSRIdeal_of_finite_of_isRIdeal_map_localization {S : Submonoid H} {A : Ideal H}
    (hS : S ≤ nonZeroDivisors H) (hfin : (S : Set H).Finite)
    (hloc : IsRIdeal (A.map (algebraMap H (Localization S)))) : IsSRIdeal S A := by
  rw [isSRIdeal_iff_nonZeroDivisors]
  have hdisj : Disjoint (A : Set H) S :=
    ((IsLocalization.map_algebraMap_ne_top_iff_disjoint S (Localization S) A).mp hloc.ne_top).symm
  have hinj : Function.Injective (algebraMap H (Localization S)) :=
    IsLocalization.injective (Localization S) hS
  refine ⟨hdisj, finiteSubmonoidProd hfin, finiteSubmonoidProd_mem hfin, fun w z hwz hw ↦ ?_⟩
  let φ := algebraMap H (Localization S)
  have hwz_loc : φ w * φ z ∈ A.map φ := by
    rw [← map_mul]
    exact Ideal.mem_map_of_mem φ hwz
  have hw_loc : φ w ∈ nonZeroDivisors (Localization S) := by
    rw [mem_nonZeroDivisors_iff]
    suffices hleft : ∀ q : Localization S, φ w * q = 0 → q = 0 from
      ⟨hleft, fun q hqw ↦ hleft q (mul_comm (φ w) q ▸ hqw)⟩
    intro q hwq
    obtain ⟨r, t, rfl⟩ := IsLocalization.exists_mk'_eq S q
    have hmul : φ w * (IsLocalization.mk' (Localization S) r t * φ t) = 0 := by
      rw [← mul_assoc, hwq, zero_mul]
    rw [IsLocalization.mk'_spec (Localization S) r t, ← map_mul] at hmul
    have hwr : w * r = 0 := hinj (hmul.trans (map_zero φ).symm)
    have hr0 : r = 0 := hw.1 r hwr
    simp [hr0]
  have hz_loc : φ z ∈ A.map φ := hloc.mem_of_mul_mem hwz_loc hw_loc
  obtain ⟨u, hu, huz⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff S (Localization S) A z).mp hz_loc
  obtain ⟨k, hk⟩ := dvd_finiteSubmonoidProd_of_mem hfin hu
  rw [hk, mul_comm u k, mul_assoc]
  exact A.mul_mem_left k huz

/-- For a finite submonoid $S \subseteq \mathrm{reg}(H)$, an ideal $A$ of $H$ is an $S$-$r$-ideal if
and only if $S^{-1}A$ is an $r$-ideal of $S^{-1}H$. -/
theorem isSRIdeal_iff_isRIdeal_map_localization_of_finite {S : Submonoid H} {A : Ideal H}
    (hS : S ≤ nonZeroDivisors H) (hfin : (S : Set H).Finite) :
    IsSRIdeal S A ↔ IsRIdeal (A.map (algebraMap H (Localization S))) :=
  ⟨fun h ↦ h.isRIdeal_map_localization hS, isSRIdeal_of_finite_of_isRIdeal_map_localization hS hfin⟩

/-- If an ideal $A \subseteq \mathrm{zd}(H)$ disjoint from $S$ is not an $S$-$r$-ideal, then there
exist ideals $B, K$ strictly containing $A$ such that $B$ is regular and $BK \subseteq A$. -/
theorem exists_isRegularIdeal_and_lt_mul_le_of_not_isSRIdeal {S : Submonoid H} {A : Ideal H}
    (hAzd : (A : Set H) ⊆ zeroDivisorSet H) (hAS : Disjoint (A : Set H) S)
    (hnot : ¬ IsSRIdeal S A) :
    ∃ B K : Ideal H, IsRegularIdeal B ∧ A < B ∧ A < K ∧ B * K ≤ A := by
  rw [isSRIdeal_iff_nonZeroDivisors, not_and] at hnot
  have hnowit := hnot hAS
  push Not at hnowit
  obtain ⟨r, x, hrx, hr, hxA⟩ := hnowit 1 S.one_mem
  rw [one_mul] at hxA
  let B : Ideal H := A.colon {x}
  let K : Ideal H := A.colon (B : Set H)
  have hrB : r ∈ B := by
    rw [Submodule.mem_colon_singleton]
    exact hrx
  have hrA : r ∉ A := fun hmem ↦ (mem_zeroDivisorSet_iff.mp (hAzd hmem)) hr
  have hxK : x ∈ K := by
    rw [Submodule.mem_colon]
    intro b hb
    rw [SetLike.mem_coe] at hb
    change b ∈ A.colon {x} at hb
    rw [Submodule.mem_colon_singleton] at hb
    simpa [smul_eq_mul, mul_comm] using hb
  refine ⟨B, K, isRegularIdeal_iff.mpr ⟨r, hrB, hr⟩, ?_, ?_, ?_⟩
  · exact lt_of_le_not_ge Ideal.le_colon fun hBA ↦ hrA (hBA hrB)
  · exact lt_of_le_not_ge Ideal.le_colon fun hKA ↦ hxA (hKA hxK)
  · rw [Ideal.mul_le]
    intro b hb k hk
    rw [Submodule.mem_colon] at hk
    simpa [smul_eq_mul, mul_comm] using hk b hb

/-- The idempotent submonoid $\{1, 4\}$ of $\mathbb{Z}/6\mathbb{Z}$. -/
def zmodSixIdempSubmonoid : Submonoid (ZMod 6) where
  carrier := {(1 : ZMod 6), 4}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Definitional carrier characterization of `zmodSixIdempSubmonoid`. -/
theorem zmodSixIdempSubmonoid_def :
    (zmodSixIdempSubmonoid : Set (ZMod 6)) = {(1 : ZMod 6), 4} := rfl

/-- Membership in `zmodSixIdempSubmonoid` means equality to $1$ or $4$ in $\mathbb{Z}/6\mathbb{Z}$.
-/
@[simp, grind =]
theorem mem_zmodSixIdempSubmonoid_iff {x : ZMod 6} :
    x ∈ zmodSixIdempSubmonoid ↔ x = 1 ∨ x = 4 := Iff.rfl

/-- Counterexample in $\mathbb{Z}/6\mathbb{Z}$ showing that `Disjoint (A : Set H) S` cannot be
dropped from `exists_isRegularIdeal_and_lt_mul_le_of_not_isSRIdeal`: for $S = \{1, 4\}$ and
$A = 2\mathbb{Z}/6\mathbb{Z}$, we have $0 \notin S$, $A$ is nonzero, proper, and contained in
$\mathrm{zd}(\mathbb{Z}/6\mathbb{Z})$, and $A$ is not an $S$-$r$-ideal, yet no ideals $B, K$
strictly containing $A$ satisfy $BK \subseteq A$. -/
theorem not_exists_lt_mul_le_zmodSixIdempSubmonoid :
    (0 : ZMod 6) ∉ zmodSixIdempSubmonoid ∧
      Ideal.span {(2 : ZMod 6)} ≠ ⊤ ∧
      Ideal.span {(2 : ZMod 6)} ≠ ⊥ ∧
      ((Ideal.span {(2 : ZMod 6)} : Ideal (ZMod 6)) : Set (ZMod 6)) ⊆ zeroDivisorSet (ZMod 6) ∧
      ¬ IsSRIdeal zmodSixIdempSubmonoid (Ideal.span {(2 : ZMod 6)}) ∧
      ¬ ∃ B K : Ideal (ZMod 6),
        Ideal.span {(2 : ZMod 6)} < B ∧
        Ideal.span {(2 : ZMod 6)} < K ∧
        B * K ≤ Ideal.span {(2 : ZMod 6)} := by
  let A : Ideal (ZMod 6) := Ideal.span {(2 : ZMod 6)}
  have h0notS : (0 : ZMod 6) ∉ zmodSixIdempSubmonoid := by
    rw [mem_zmodSixIdempSubmonoid_iff]
    decide
  have h1notA : (1 : ZMod 6) ∉ A := by
    intro h1
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
    revert k hk; decide
  have hAne_top : A ≠ ⊤ := fun htop ↦ h1notA (htop ▸ Submodule.mem_top)
  have hAne_bot : A ≠ ⊥ := by
    intro hbot
    have h2 : (2 : ZMod 6) ∈ (⊥ : Ideal (ZMod 6)) := hbot ▸ Ideal.mem_span_singleton_self 2
    rw [Ideal.mem_bot] at h2
    revert h2; decide
  have hAzd : (A : Set (ZMod 6)) ⊆ zeroDivisorSet (ZMod 6) := by
    intro x hx
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [mem_zeroDivisorSet_iff_exists]
    refine ⟨3, by decide, ?_⟩
    rw [← mul_assoc]
    have h32 : (3 : ZMod 6) * 2 = 0 := by decide
    rw [h32, zero_mul]
  have h4A : (4 : ZMod 6) ∈ A := Ideal.mem_span_singleton.mpr ⟨2, by decide⟩
  have hnotSR : ¬ IsSRIdeal zmodSixIdempSubmonoid A := by
    intro hSR
    have h4S : (4 : ZMod 6) ∈ zmodSixIdempSubmonoid := Or.inr rfl
    exact Set.disjoint_left.mp hSR.disjoint h4A h4S
  have hcases : ∀ x : ZMod 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
  have hmax : ∀ I : Ideal (ZMod 6), A < I → I = ⊤ := by
    intro I hAI
    obtain ⟨x, hxI, hxA⟩ := IsConcreteLE.exists_of_lt hAI
    have h2I : (2 : ZMod 6) ∈ I := hAI.le (Ideal.mem_span_singleton_self 2)
    have h4I : (4 : ZMod 6) ∈ I := hAI.le h4A
    rw [Ideal.eq_top_iff_one]
    rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hxA A.zero_mem)
    · exact hxI
    · exact False.elim (hxA (Ideal.mem_span_singleton_self 2))
    · have h32 : (3 : ZMod 6) - 2 = 1 := by decide
      exact h32 ▸ I.sub_mem hxI h2I
    · exact False.elim (hxA h4A)
    · have h54 : (5 : ZMod 6) - 4 = 1 := by decide
      exact h54 ▸ I.sub_mem hxI h4I
  refine ⟨h0notS, hAne_top, hAne_bot, hAzd, hnotSR, ?_⟩
  rintro ⟨B, K, hAB, hAK, hBK⟩
  have h1BK : (1 : ZMod 6) * 1 ∈ B * K :=
    Ideal.mul_mem_mul (hmax B hAB ▸ Submodule.mem_top) (hmax K hAK ▸ Submodule.mem_top)
  rw [one_mul] at h1BK
  exact h1notA (hBK h1BK)

/-- Four-way characterization of $\mathrm{reg}(H)$-$r$-ideals for an ideal $A$ disjoint from
`nonZeroDivisors H` (note that `A ≠ ⊤` follows automatically from `hAS` since
`1 ∈ nonZeroDivisors H`). -/
theorem isSRIdeal_nonZeroDivisors_tfae {A : Ideal H}
    (hAS : Disjoint (A : Set H) (nonZeroDivisors H)) :
    List.TFAE
      [IsSRIdeal (nonZeroDivisors H) A,
       ∃ s ∈ nonZeroDivisors H, ∀ r ∈ nonZeroDivisors H, s • (Ideal.span {r} ⊓ A) ≤ r • A,
       ∃ s ∈ nonZeroDivisors H, ∀ r ∈ nonZeroDivisors H, s • A.colon {r} ≤ A,
       ∃ s ∈ nonZeroDivisors H,
         s • (A.map (algebraMap H (Localization (nonZeroDivisors H)))).comap
           (algebraMap H (Localization (nonZeroDivisors H))) ≤ A] := by
  tfae_have 1 → 2 := by
    intro h1
    obtain ⟨s, hs, hwit⟩ := h1.exists_witness
    refine ⟨s, hs, fun r hr y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y s _).mp hy
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hx.1
    have hsw : s * w ∈ A := hwit r w hx.2 hr
    rw [smul_eq_mul, ← mul_assoc, mul_comm s r, mul_assoc]
    exact Submodule.smul_mem_pointwise_smul (s * w) r A hsw
  tfae_have 2 → 3 := by
    rintro ⟨s, hs, h2⟩
    refine ⟨s, hs, fun r hr y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y s _).mp hy
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
    have hrx : r * x ∈ Ideal.span {r} ⊓ A :=
      ⟨Ideal.mem_span_singleton.mpr ⟨x, rfl⟩, mul_comm x r ▸ hx⟩
    have hsrx : s • (r * x) ∈ r • A := h2 r hr (Submodule.smul_mem_pointwise_smul _ s _ hrx)
    obtain ⟨a, ha, hra⟩ := (Submodule.mem_smul_pointwise_iff_exists _ r A).mp hsrx
    simp only [smul_eq_mul] at hra ⊢
    have hdiff : r * (a - s * x) = 0 := by
      rw [mul_sub, hra, ← mul_assoc, mul_comm s r, mul_assoc, sub_self]
    have heq : a = s * x := sub_eq_zero.mp (hr.1 _ hdiff)
    exact heq ▸ ha
  tfae_have 3 → 4 := by
    rintro ⟨s, hs, h3⟩
    refine ⟨s, hs, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y s _).mp hy
    rw [Ideal.mem_comap] at hx
    obtain ⟨u, hu, hux⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (nonZeroDivisors H)
        (Localization (nonZeroDivisors H)) A x).mp hx
    have hcol : x ∈ A.colon {u} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact hux
    exact h3 u hu (Submodule.smul_mem_pointwise_smul x s (A.colon {u}) hcol)
  tfae_have 4 → 1 := by
    rintro ⟨s, hs, h4⟩
    rw [isSRIdeal_iff_nonZeroDivisors]
    refine ⟨hAS, s, hs, fun w z hwz hw ↦ ?_⟩
    have hz_comap : z ∈ (A.map (algebraMap H (Localization (nonZeroDivisors H)))).comap
        (algebraMap H (Localization (nonZeroDivisors H))) := by
      rw [Ideal.mem_comap]
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (nonZeroDivisors H)
        (Localization (nonZeroDivisors H)) A z).mpr ⟨w, hw, hwz⟩
    exact h4 (Submodule.smul_mem_pointwise_smul z s _ hz_comap)
  tfae_finish

/-- If $A$ is an $S$-$r$-ideal and $S \subseteq \mathrm{reg}(H)$, then there exists $s \in S$ such
that $(A :_H \{s\}) = (A :_H \{s^n\})$ for all $n \ge 2$. -/
theorem IsSRIdeal.exists_colon_eq_colon_pow {S : Submonoid H} {A : Ideal H} (hA : IsSRIdeal S A)
    (hS : S ≤ nonZeroDivisors H) :
    ∃ s ∈ S, ∀ n : ℕ, 2 ≤ n → A.colon {s} = A.colon {s ^ n} := by
  obtain ⟨s, hs, hwit⟩ := hA.exists_witness
  refine ⟨s, hs, fun n hn ↦ le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + k = 1 + (1 + k) by omega, pow_add, pow_one, ← mul_assoc]
    exact A.mul_mem_right _ hx
  · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx ⊢
    have hsn_reg : s ^ n ∈ nonZeroDivisors H := Submonoid.pow_mem _ (hS hs) n
    have hsx : s * x ∈ A := hwit (s ^ n) x (mul_comm x (s ^ n) ▸ hx) hsn_reg
    rwa [mul_comm]

end BasicProperties

end Papers.arxiv_2505_19198
