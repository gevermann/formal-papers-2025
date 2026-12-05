module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Push

/-!
# Sumsets, $P(2)$/$P(3)$ Sets, and Symmetric Lacunary Spectra ($q > 3$)

This module formalizes the additive-combinatorial foundations of $P(2)$ and $P(3)$ sets and
symmetric lacunary spectra $A_{\lambda, q} = \{\pm \lambda_n : n \ge 0\} \subseteq \mathbb{Z}$ with
$\lambda_0 = 0$, $\lambda_1 > 0$, and $\lambda_{n+1} > 3 \lambda_n$ for all $n \ge 1$, under
standard Lean axioms:

- **Sumsets and unordered representations**: `sumset2`, `sumset3`, `rep2`, `rep3`,
  `IsTrivialRep2`, `IsTrivialRep3`, `IsUniqueP2Point`, `IsTrivialP2Point`, `IsP2Point`, `IsP2Set`,
  `IsUniqueP3Point`, `IsTrivialP3Point`, `IsP3Point`, `IsP3Set`, `p3Points`, `p3Exceptions`, and
  the exclusive-or characterizations `isP2Point_iff_xor` and `isP3Point_iff_xor`.
- **Lacunary spectra with constant $> 3$**: `IsLacunaryThree`, `lacunarySpec`, strict monotonicity
  and growth bounds (`strictMono_of_isLacunaryThree`, `three_mul_lt_of_lt`,
  `nine_mul_lt_of_add_one_lt`, `not_mem_lacunarySpec_of_lt_abs_lt`), the $P(2)$-set theorem
  `isP2Set_lacunarySpec`, triviality of spectral $P(3)$ points
  `isTrivialP3Point_of_mem_lacunarySpec`, and negation symmetry `neg_mem_p3Exceptions_iff`.

## Main declarations

- `Papers.arxiv_2510_20934.sumset2`, `Papers.arxiv_2510_20934.sumset3`,
  `Papers.arxiv_2510_20934.rep2`, `Papers.arxiv_2510_20934.rep3`.
- `Papers.arxiv_2510_20934.IsP2Point`, `Papers.arxiv_2510_20934.IsP2Set`,
  `Papers.arxiv_2510_20934.IsP3Point`, `Papers.arxiv_2510_20934.IsP3Set`,
  `Papers.arxiv_2510_20934.p3Points`, `Papers.arxiv_2510_20934.p3Exceptions`,
  `Papers.arxiv_2510_20934.isP2Point_iff_xor`, `Papers.arxiv_2510_20934.isP3Point_iff_xor`.
- `Papers.arxiv_2510_20934.IsLacunaryThree`, `Papers.arxiv_2510_20934.lacunarySpec`,
  `Papers.arxiv_2510_20934.strictMono_of_isLacunaryThree`,
  `Papers.arxiv_2510_20934.isP2Set_lacunarySpec`,
  `Papers.arxiv_2510_20934.isTrivialP3Point_of_mem_lacunarySpec`,
  `Papers.arxiv_2510_20934.not_mem_lacunarySpec_of_mem_p3Exceptions`,
  `Papers.arxiv_2510_20934.neg_mem_p3Exceptions_iff`.

## Source correspondence

Formalizes `SFE.tex` (`arXiv:2510.20934v1`):
- `\label{DefP(3)set}`: `IsP3Point`, `IsP3Set`, `p3Points`, `p3Exceptions`, `isP3Point_iff_xor`.
- `\label{DefP(2)set}`: `IsP2Point`, `IsP2Set`, `isP2Point_iff_xor`, `isP2Set_lacunarySpec`.
- Section 1 & Section 2 lacunary setup: `IsLacunaryThree`,
  `lacunarySpec`, `isTrivialP3Point_of_mem_lacunarySpec`, `neg_mem_p3Exceptions_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

/-! ### Sumsets and $P(2)$ / $P(3)$ properties -/

/-- The twofold sumset $A + A$ of a set $A \subseteq \mathbb{Z}$. -/
def sumset2 (A : Set ℤ) : Set ℤ := {D | ∃ n₁ ∈ A, ∃ n₂ ∈ A, n₁ + n₂ = D}

/-- The threefold sumset $A + A + A$ of a set $A \subseteq \mathbb{Z}$. -/
def sumset3 (A : Set ℤ) : Set ℤ := {D | ∃ n₁ ∈ A, ∃ n₂ ∈ A, ∃ n₃ ∈ A, n₁ + n₂ + n₃ = D}

/-- Unordered representations of $D \in \mathbb{Z}$ as a sum of two elements of $A$. -/
def rep2 (A : Set ℤ) (D : ℤ) : Set (Multiset ℤ) := {m | m.card = 2 ∧ (∀ x ∈ m, x ∈ A) ∧ m.sum = D}

/-- Unordered representations of $D \in \mathbb{Z}$ as a sum of three elements of $A$. -/
def rep3 (A : Set ℤ) (D : ℤ) : Set (Multiset ℤ) := {m | m.card = 3 ∧ (∀ x ∈ m, x ∈ A) ∧ m.sum = D}

/-- A trivial twofold representation in $A$ has the form $\{a, -a\}$ with $a, -a \in A$. -/
def IsTrivialRep2 (A : Set ℤ) (m : Multiset ℤ) : Prop := ∃ a ∈ A, -a ∈ A ∧ m = {a, -a}

/-- A trivial threefold representation of $D$ in $A$ has the form $\{D, a, -a\}$ with
$a, -a \in A$. -/
def IsTrivialRep3 (A : Set ℤ) (D : ℤ) (m : Multiset ℤ) : Prop := ∃ a ∈ A, -a ∈ A ∧ m = {D, a, -a}

/-- $D$ is a unique $P(2)$ point of $A$ if it has a unique unordered twofold representation. -/
def IsUniqueP2Point (A : Set ℤ) (D : ℤ) : Prop := ∃! m, m ∈ rep2 A D

/-- $D$ is a trivial $P(2)$ point of $A$ if $D = 0$, $A \cap (-A) \neq \emptyset$, and all
twofold representations of $D$ in $A$ are trivial. -/
def IsTrivialP2Point (A : Set ℤ) (D : ℤ) : Prop :=
  D = 0 ∧ (∃ a ∈ A, -a ∈ A) ∧ ∀ m ∈ rep2 A D, IsTrivialRep2 A m

/-- $D$ satisfies the $P(2)$ property with respect to $A$. -/
def IsP2Point (A : Set ℤ) (D : ℤ) : Prop :=
  D ∈ sumset2 A ∧ (IsUniqueP2Point A D ∨ IsTrivialP2Point A D)

/-- $A \subseteq \mathbb{Z}$ is a $P(2)$-set if every element of $A + A$ is a $P(2)$ point. -/
def IsP2Set (A : Set ℤ) : Prop := ∀ D ∈ sumset2 A, IsP2Point A D

/-- $D$ is a unique $P(3)$ point of $A$ if it has a unique unordered threefold representation. -/
def IsUniqueP3Point (A : Set ℤ) (D : ℤ) : Prop := ∃! m, m ∈ rep3 A D

/-- $D$ is a trivial $P(3)$ point of $A$ if $D \in A$, $A \cap (-A) \neq \emptyset$, and all
threefold representations of $D$ in $A$ have the trivial form $\{D, a, -a\}$. -/
def IsTrivialP3Point (A : Set ℤ) (D : ℤ) : Prop :=
  D ∈ A ∧ (∃ a ∈ A, -a ∈ A) ∧ ∀ m ∈ rep3 A D, IsTrivialRep3 A D m

/-- $D$ satisfies the $P(3)$ property with respect to $A$. -/
def IsP3Point (A : Set ℤ) (D : ℤ) : Prop :=
  D ∈ sumset3 A ∧ (IsUniqueP3Point A D ∨ IsTrivialP3Point A D)

/-- $A \subseteq \mathbb{Z}$ is a $P(3)$-set if every element of $A + A + A$ is a $P(3)$ point. -/
def IsP3Set (A : Set ℤ) : Prop := ∀ D ∈ sumset3 A, IsP3Point A D

/-- The set $A_{P(3)}^3$ of $P(3)$ points in $A + A + A$. -/
def p3Points (A : Set ℤ) : Set ℤ := {D ∈ sumset3 A | IsP3Point A D}

/-- The set $A_E^3$ of $P(3)$ exceptions in $A + A + A$. -/
def p3Exceptions (A : Set ℤ) : Set ℤ := {D ∈ sumset3 A | ¬ IsP3Point A D}

@[simp] theorem mem_sumset2 {A : Set ℤ} {D : ℤ} :
    D ∈ sumset2 A ↔ ∃ n₁ ∈ A, ∃ n₂ ∈ A, n₁ + n₂ = D := by rfl

@[simp] theorem mem_sumset3 {A : Set ℤ} {D : ℤ} :
    D ∈ sumset3 A ↔ ∃ n₁ ∈ A, ∃ n₂ ∈ A, ∃ n₃ ∈ A, n₁ + n₂ + n₃ = D := by rfl

@[simp] theorem mem_rep2 {A : Set ℤ} {D : ℤ} {m : Multiset ℤ} :
    m ∈ rep2 A D ↔ m.card = 2 ∧ (∀ x ∈ m, x ∈ A) ∧ m.sum = D := by rfl

@[simp] theorem mem_rep3 {A : Set ℤ} {D : ℤ} {m : Multiset ℤ} :
    m ∈ rep3 A D ↔ m.card = 3 ∧ (∀ x ∈ m, x ∈ A) ∧ m.sum = D := by rfl

@[simp] theorem isTrivialRep2_iff {A : Set ℤ} {m : Multiset ℤ} :
    IsTrivialRep2 A m ↔ ∃ a ∈ A, -a ∈ A ∧ m = {a, -a} := by rfl

@[simp] theorem isTrivialRep3_iff {A : Set ℤ} {D : ℤ} {m : Multiset ℤ} :
    IsTrivialRep3 A D m ↔ ∃ a ∈ A, -a ∈ A ∧ m = {D, a, -a} := by rfl

@[simp] theorem isUniqueP2Point_iff {A : Set ℤ} {D : ℤ} :
    IsUniqueP2Point A D ↔ ∃! m, m ∈ rep2 A D := by rfl

@[simp] theorem isTrivialP2Point_iff {A : Set ℤ} {D : ℤ} :
    IsTrivialP2Point A D ↔
      D = 0 ∧ (∃ a ∈ A, -a ∈ A) ∧ ∀ m ∈ rep2 A D, IsTrivialRep2 A m := by rfl

@[simp] theorem isP2Point_iff {A : Set ℤ} {D : ℤ} :
    IsP2Point A D ↔ D ∈ sumset2 A ∧ (IsUniqueP2Point A D ∨ IsTrivialP2Point A D) := by rfl

@[simp] theorem isP2Set_iff {A : Set ℤ} :
    IsP2Set A ↔ ∀ D ∈ sumset2 A, IsP2Point A D := by rfl

@[simp] theorem isUniqueP3Point_iff {A : Set ℤ} {D : ℤ} :
    IsUniqueP3Point A D ↔ ∃! m, m ∈ rep3 A D := by rfl

@[simp] theorem isTrivialP3Point_iff {A : Set ℤ} {D : ℤ} :
    IsTrivialP3Point A D ↔
      D ∈ A ∧ (∃ a ∈ A, -a ∈ A) ∧ ∀ m ∈ rep3 A D, IsTrivialRep3 A D m := by rfl

@[simp] theorem isP3Point_iff {A : Set ℤ} {D : ℤ} :
    IsP3Point A D ↔ D ∈ sumset3 A ∧ (IsUniqueP3Point A D ∨ IsTrivialP3Point A D) := by rfl

@[simp] theorem isP3Set_iff {A : Set ℤ} :
    IsP3Set A ↔ ∀ D ∈ sumset3 A, IsP3Point A D := by rfl

@[simp] theorem mem_p3Points {A : Set ℤ} {D : ℤ} :
    D ∈ p3Points A ↔ D ∈ sumset3 A ∧ IsP3Point A D := by rfl

@[simp] theorem mem_p3Exceptions {A : Set ℤ} {D : ℤ} :
    D ∈ p3Exceptions A ↔ D ∈ sumset3 A ∧ ¬ IsP3Point A D := by rfl

/-- Characterization of two-element multisets `{n₁, n₂}` belonging to `rep2 A D`. -/
theorem pair_mem_rep2_iff {A : Set ℤ} {D n₁ n₂ : ℤ} :
    ({n₁, n₂} : Multiset ℤ) ∈ rep2 A D ↔ n₁ ∈ A ∧ n₂ ∈ A ∧ n₁ + n₂ = D := by
  simp only [mem_rep2, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
    Multiset.mem_cons, Multiset.mem_singleton, Multiset.sum_cons, Multiset.sum_singleton, true_and]
  exact ⟨fun ⟨hm, hs⟩ ↦ ⟨hm n₁ (Or.inl rfl), hm n₂ (Or.inr rfl), hs⟩,
    fun ⟨h₁, h₂, hs⟩ ↦ ⟨by rintro x (rfl | rfl) <;> assumption, hs⟩⟩

/-- Characterization of three-element multisets `{n₁, n₂, n₃}` belonging to `rep3 A D`. -/
theorem triple_mem_rep3_iff {A : Set ℤ} {D n₁ n₂ n₃ : ℤ} :
    ({n₁, n₂, n₃} : Multiset ℤ) ∈ rep3 A D ↔ n₁ ∈ A ∧ n₂ ∈ A ∧ n₃ ∈ A ∧ n₁ + n₂ + n₃ = D := by
  simp only [mem_rep3, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
    Multiset.mem_cons, Multiset.mem_singleton, Multiset.sum_cons, Multiset.sum_singleton, true_and]
  exact ⟨fun ⟨hm, hs⟩ ↦ ⟨hm n₁ (Or.inl rfl), hm n₂ (Or.inr (Or.inl rfl)),
      hm n₃ (Or.inr (Or.inr rfl)), by omega⟩,
    fun ⟨h₁, h₂, h₃, hs⟩ ↦ ⟨by rintro x (rfl | rfl | rfl) <;> assumption, by omega⟩⟩

/-- Every element of `rep2 A D` decomposes explicitly into a pair `{n₁, n₂}` in `A`. -/
theorem exists_pair_of_mem_rep2 {A : Set ℤ} {D : ℤ} {m : Multiset ℤ} (hm : m ∈ rep2 A D) :
    ∃ n₁ n₂, n₁ ∈ A ∧ n₂ ∈ A ∧ n₁ + n₂ = D ∧ m = {n₁, n₂} := by
  rcases Multiset.card_eq_two.mp hm.1 with ⟨n₁, n₂, rfl⟩
  rcases pair_mem_rep2_iff.mp hm with ⟨h₁, h₂, hs⟩; exact ⟨n₁, n₂, h₁, h₂, hs, rfl⟩

/-- Every element of `rep3 A D` decomposes explicitly into a triple `{n₁, n₂, n₃}` in `A`. -/
theorem exists_triple_of_mem_rep3 {A : Set ℤ} {D : ℤ} {m : Multiset ℤ} (hm : m ∈ rep3 A D) :
    ∃ n₁ n₂ n₃, n₁ ∈ A ∧ n₂ ∈ A ∧ n₃ ∈ A ∧ n₁ + n₂ + n₃ = D ∧ m = {n₁, n₂, n₃} := by
  rcases Multiset.card_eq_three.mp hm.1 with ⟨n₁, n₂, n₃, rfl⟩
  rcases triple_mem_rep3_iff.mp hm with ⟨h₁, h₂, h₃, hs⟩; exact ⟨n₁, n₂, n₃, h₁, h₂, h₃, hs, rfl⟩

/-- `rep2 A D` is nonempty if and only if `D ∈ sumset2 A`. -/
theorem rep2_nonempty_iff_mem_sumset2 {A : Set ℤ} {D : ℤ} : (rep2 A D).Nonempty ↔ D ∈ sumset2 A :=
  ⟨fun ⟨_, hm⟩ ↦ let ⟨n₁, n₂, h₁, h₂, hs, _⟩ := exists_pair_of_mem_rep2 hm; ⟨n₁, h₁, n₂, h₂, hs⟩,
   fun ⟨n₁, h₁, n₂, h₂, hs⟩ ↦ ⟨{n₁, n₂}, pair_mem_rep2_iff.mpr ⟨h₁, h₂, hs⟩⟩⟩

/-- `rep3 A D` is nonempty if and only if `D ∈ sumset3 A`. -/
theorem rep3_nonempty_iff_mem_sumset3 {A : Set ℤ} {D : ℤ} : (rep3 A D).Nonempty ↔ D ∈ sumset3 A :=
  ⟨fun ⟨_, hm⟩ ↦ let ⟨n₁, n₂, n₃, h₁, h₂, h₃, hs, _⟩ := exists_triple_of_mem_rep3 hm
      ⟨n₁, h₁, n₂, h₂, n₃, h₃, hs⟩,
   fun ⟨n₁, h₁, n₂, h₂, n₃, h₃, hs⟩ ↦ ⟨{n₁, n₂, n₃}, triple_mem_rep3_iff.mpr ⟨h₁, h₂, h₃, hs⟩⟩⟩

/-- $A_{P(3)}^3$ and $A_E^3$ cover $A + A + A$. -/
theorem p3Points_union_p3Exceptions (A : Set ℤ) : p3Points A ∪ p3Exceptions A = sumset3 A := by
  ext D; simp only [Set.mem_union, mem_p3Points, mem_p3Exceptions]; tauto

/-- $A_{P(3)}^3$ and $A_E^3$ are disjoint. -/
theorem disjoint_p3Points_p3Exceptions (A : Set ℤ) : Disjoint (p3Points A) (p3Exceptions A) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2

/-- When $0 \in A$ and $A$ contains a nonzero opposite pair $\{a, -a\}$, no point is both a unique
and a trivial $P(2)$ point. -/
theorem not_isUniqueP2Point_and_isTrivialP2Point {A : Set ℤ} {D : ℤ} (h0 : (0 : ℤ) ∈ A)
    (hpair : ∃ a ∈ A, a ≠ 0 ∧ -a ∈ A) : ¬ (IsUniqueP2Point A D ∧ IsTrivialP2Point A D) := by
  rintro ⟨⟨_, _, hmuniq⟩, rfl, _, _⟩; rcases hpair with ⟨a, ha, hne, hna⟩
  have heq : ({a, -a} : Multiset ℤ) = {0, 0} :=
    (hmuniq _ (pair_mem_rep2_iff.mpr ⟨ha, hna, by omega⟩)).trans
      (hmuniq _ (pair_mem_rep2_iff.mpr ⟨h0, h0, by omega⟩)).symm
  have hmem : a ∈ ({0, 0} : Multiset ℤ) := heq ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hmem
  exact hne hmem

/-- When $0 \in A$ and $A$ contains a nonzero opposite pair $\{a, -a\}$, being a $P(2)$ point is
equivalent to satisfying `Xor` of the unique and trivial $P(2)$ alternatives. -/
theorem isP2Point_iff_xor {A : Set ℤ} {D : ℤ} (h0 : (0 : ℤ) ∈ A)
    (hpair : ∃ a ∈ A, a ≠ 0 ∧ -a ∈ A) :
    IsP2Point A D ↔ D ∈ sumset2 A ∧ Xor (IsUniqueP2Point A D) (IsTrivialP2Point A D) := by
  have hnot := not_isUniqueP2Point_and_isTrivialP2Point (D := D) h0 hpair
  simp only [IsP2Point, Xor]; tauto

/-- When $0 \in A$ and $A$ contains a nonzero opposite pair $\{a, -a\}$, no point is both a unique
and a trivial $P(3)$ point. -/
theorem not_isUniqueP3Point_and_isTrivialP3Point {A : Set ℤ} {D : ℤ} (h0 : (0 : ℤ) ∈ A)
    (hpair : ∃ a ∈ A, a ≠ 0 ∧ -a ∈ A) : ¬ (IsUniqueP3Point A D ∧ IsTrivialP3Point A D) := by
  rintro ⟨⟨_, _, hmuniq⟩, hD, _, _⟩; rcases hpair with ⟨a, ha, hne, hna⟩
  have heq : ({D, a, -a} : Multiset ℤ) = {D, 0, 0} :=
    (hmuniq _ (triple_mem_rep3_iff.mpr ⟨hD, ha, hna, by omega⟩)).trans
      (hmuniq _ (triple_mem_rep3_iff.mpr ⟨hD, h0, h0, by omega⟩)).symm
  simp only [Multiset.insert_eq_cons] at heq
  have hmem : a ∈ (0 ::ₘ 0 ::ₘ 0 : Multiset ℤ) := (Multiset.cons_inj_right D).mp heq ▸ by simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self] at hmem
  exact hne hmem

/-- When $0 \in A$ and $A$ contains a nonzero opposite pair $\{a, -a\}$, being a $P(3)$ point is
equivalent to satisfying `Xor` of the unique and trivial $P(3)$ alternatives. -/
theorem isP3Point_iff_xor {A : Set ℤ} {D : ℤ} (h0 : (0 : ℤ) ∈ A)
    (hpair : ∃ a ∈ A, a ≠ 0 ∧ -a ∈ A) :
    IsP3Point A D ↔ D ∈ sumset3 A ∧ Xor (IsUniqueP3Point A D) (IsTrivialP3Point A D) := by
  have hnot := not_isUniqueP3Point_and_isTrivialP3Point (D := D) h0 hpair
  simp only [IsP3Point, Xor]; tauto

/-! ### Lacunary sequences with constant $> 3$ -/

/-- A sequence $\lambda : \mathbb{N} \to \mathbb{N}$ is lacunary with constant $> 3$ if
$\lambda_0 = 0$, $\lambda_1 > 0$, and $3 \lambda_n < \lambda_{n+1}$ for all $n \ge 1$. -/
def IsLacunaryThree (lam : ℕ → ℕ) : Prop :=
  lam 0 = 0 ∧ 0 < lam 1 ∧ ∀ n, 1 ≤ n → 3 * lam n < lam (n + 1)

@[simp] theorem isLacunaryThree_iff {lam : ℕ → ℕ} :
    IsLacunaryThree lam ↔
      lam 0 = 0 ∧ 0 < lam 1 ∧ ∀ n, 1 ≤ n → 3 * lam n < lam (n + 1) := by rfl

/-- The symmetric spectrum $A_{\lambda, q} = \{\pm \lambda_n : n \ge 0\} \subseteq \mathbb{Z}$. -/
def lacunarySpec (lam : ℕ → ℕ) : Set ℤ :=
  {k : ℤ | ∃ n : ℕ, k = (lam n : ℤ) ∨ k = -(lam n : ℤ)}

@[simp] theorem mem_lacunarySpec_iff {lam : ℕ → ℕ} {k : ℤ} :
    k ∈ lacunarySpec lam ↔ ∃ n : ℕ, k = (lam n : ℤ) ∨ k = -(lam n : ℤ) := by rfl

/-- Every lacunary sequence with constant $> 3$ is strictly increasing. -/
theorem strictMono_of_isLacunaryThree {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) :
    StrictMono lam := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases n with _ | n
  · rw [hlam.1]; exact hlam.2.1
  · have hpos : 0 < lam (n + 1) := by
      induction n with
      | zero => exact hlam.2.1
      | succ k ih => have := hlam.2.2 (k + 1) (by omega); omega
    have := hlam.2.2 (n + 1) (by omega); omega

/-- Positivity $\lambda_n > 0$ for every index $n \ge 1$ of a lacunary sequence. -/
theorem pos_of_isLacunaryThree {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) {n : ℕ}
    (hn : 1 ≤ n) : 0 < lam n := by
  have := strictMono_of_isLacunaryThree hlam (show 0 < n by omega); omega

/-- Strict growth $3 \lambda_m < \lambda_n$ whenever $m < n$. -/
theorem three_mul_lt_of_lt {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) {m n : ℕ}
    (hmn : m < n) : 3 * lam m < lam n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hlam.1]; simpa using pos_of_isLacunaryThree hlam (by omega)
  · exact (hlam.2.2 m hm).trans_le ((strictMono_of_isLacunaryThree hlam).monotone (by omega))

/-- Two-step growth bound $9 \lambda_m < \lambda_n$ whenever $m + 1 < n$. -/
theorem nine_mul_lt_of_add_one_lt {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) {m n : ℕ}
    (hmn : m + 1 < n) : 9 * lam m < lam n := by
  have := three_mul_lt_of_lt hlam (show m < m + 1 by omega)
  have := three_mul_lt_of_lt hlam hmn; omega

/-- $0 \in A_{\lambda, q}$ whenever $\lambda$ is lacunary with constant $> 3$. -/
theorem zero_mem_lacunarySpec {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) :
    (0 : ℤ) ∈ lacunarySpec lam := ⟨0, Or.inl (by simp [hlam.1])⟩

/-- The symmetric spectrum $A_{\lambda, q}$ is closed under negation. -/
theorem neg_mem_lacunarySpec {lam : ℕ → ℕ} {k : ℤ} (hk : k ∈ lacunarySpec lam) :
    -k ∈ lacunarySpec lam := by
  rcases hk with ⟨n, rfl | rfl⟩
  · exact ⟨n, Or.inr rfl⟩
  · exact ⟨n, Or.inl (neg_neg _)⟩

/-- The absolute value of any element of $A_{\lambda, q}$ lies in the range of $\lambda$. -/
theorem natAbs_mem_range_of_mem_lacunarySpec {lam : ℕ → ℕ} {k : ℤ} (hk : k ∈ lacunarySpec lam) :
    k.natAbs ∈ Set.range lam := by rcases hk with ⟨n, rfl | rfl⟩ <;> exact ⟨n, by simp⟩

/-- Membership in $A_{\lambda, q}$ is equivalent to $|k|$ lying in the range of $\lambda$. -/
theorem mem_lacunarySpec_iff_natAbs_mem_range {lam : ℕ → ℕ} {k : ℤ} :
    k ∈ lacunarySpec lam ↔ k.natAbs ∈ Set.range lam := by
  refine ⟨natAbs_mem_range_of_mem_lacunarySpec, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  rcases Int.natAbs_eq k with hk | hk <;> [left; right] <;> omega

/-- No integer strictly between consecutive lacunary magnitudes $\lambda_n$ and $\lambda_{n+1}$
belongs to $A_{\lambda, q}$. -/
theorem not_mem_lacunarySpec_of_lt_abs_lt {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {n : ℕ} {D : ℤ} (hlo : (lam n : ℤ) < |D|) (hhi : |D| < (lam (n + 1) : ℤ)) :
    D ∉ lacunarySpec lam := by
  intro hmem; rcases natAbs_mem_range_of_mem_lacunarySpec hmem with ⟨r, hr⟩
  have hmono := strictMono_of_isLacunaryThree hlam; have := Int.natCast_natAbs D
  rcases le_or_gt r n with hle | hgt
  · have := hmono.monotone hle; omega
  · have := hmono.monotone (show n + 1 ≤ r by omega); omega

private lemma four_sum_zero_pairs_of_max {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {u₁ u₂ u₃ u₄ : ℤ} (h₁ : u₁ ∈ lacunarySpec lam) (h₂ : u₂ ∈ lacunarySpec lam)
    (h₃ : u₃ ∈ lacunarySpec lam) (h₄ : u₄ ∈ lacunarySpec lam) (hsum : u₁ + u₂ + u₃ + u₄ = 0)
    (hmax₂ : u₂.natAbs ≤ u₁.natAbs) (hmax₃ : u₃.natAbs ≤ u₁.natAbs)
    (hmax₄ : u₄.natAbs ≤ u₁.natAbs) :
    (u₁ + u₂ = 0 ∧ u₃ + u₄ = 0) ∨ (u₁ + u₃ = 0 ∧ u₂ + u₄ = 0) ∨ (u₁ + u₄ = 0 ∧ u₂ + u₃ = 0) := by
  by_cases hu₁ : u₁ = 0
  · subst hu₁; left; omega
  · rcases natAbs_mem_range_of_mem_lacunarySpec h₁ with ⟨a₁, ha₁⟩
    rcases natAbs_mem_range_of_mem_lacunarySpec h₂ with ⟨a₂, ha₂⟩
    rcases natAbs_mem_range_of_mem_lacunarySpec h₃ with ⟨a₃, ha₃⟩
    rcases natAbs_mem_range_of_mem_lacunarySpec h₄ with ⟨a₄, ha₄⟩
    have hmono := strictMono_of_isLacunaryThree hlam
    have ha₂₁ := hmono.le_iff_le.mp (show lam a₂ ≤ lam a₁ by omega)
    have ha₃₁ := hmono.le_iff_le.mp (show lam a₃ ≤ lam a₁ by omega)
    have ha₄₁ := hmono.le_iff_le.mp (show lam a₄ ≤ lam a₁ by omega)
    have hhit : a₂ = a₁ ∨ a₃ = a₁ ∨ a₄ = a₁ := by
      by_contra hlt; push Not at hlt
      have := three_mul_lt_of_lt hlam (show a₂ < a₁ by omega)
      have := three_mul_lt_of_lt hlam (show a₃ < a₁ by omega)
      have := three_mul_lt_of_lt hlam (show a₄ < a₁ by omega); omega
    have haux : ∀ {v₁ v₂ v₃ v₄ : ℤ}, v₁ + v₂ + v₃ + v₄ = 0 → v₂.natAbs = v₁.natAbs →
        v₃.natAbs ≤ v₁.natAbs → v₄.natAbs ≤ v₁.natAbs →
        (v₁ + v₂ = 0 ∧ v₃ + v₄ = 0) ∨ (v₁ + v₃ = 0 ∧ v₂ + v₄ = 0) := fun hs heq hle₃ hle₄ ↦ by
      rcases Int.natAbs_eq_natAbs_iff.mp heq with rfl | hneg <;> [right; left] <;> omega
    rcases hhit with rfl | rfl | rfl
    · exact (haux hsum (by omega) hmax₃ hmax₄).elim Or.inl (Or.inr ∘ Or.inl)
    · exact (haux (v₁ := u₁) (v₂ := u₃) (v₃ := u₂) (v₄ := u₄) (by omega) (by omega) hmax₂
        hmax₄).elim (Or.inr ∘ Or.inl) Or.inl
    · exact (haux (v₁ := u₁) (v₂ := u₄) (v₃ := u₂) (v₄ := u₃) (by omega) (by omega) hmax₂
        hmax₃).elim (Or.inr ∘ Or.inr) fun h ↦ Or.inl ⟨h.1, by omega⟩

private lemma four_sum_zero_pairs {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {u₁ u₂ u₃ u₄ : ℤ} (h₁ : u₁ ∈ lacunarySpec lam) (h₂ : u₂ ∈ lacunarySpec lam)
    (h₃ : u₃ ∈ lacunarySpec lam) (h₄ : u₄ ∈ lacunarySpec lam) (hsum : u₁ + u₂ + u₃ + u₄ = 0) :
    (u₁ + u₂ = 0 ∧ u₃ + u₄ = 0) ∨ (u₁ + u₃ = 0 ∧ u₂ + u₄ = 0) ∨ (u₁ + u₄ = 0 ∧ u₂ + u₃ = 0) := by
  by_cases hm₁ : u₂.natAbs ≤ u₁.natAbs ∧ u₃.natAbs ≤ u₁.natAbs ∧ u₄.natAbs ≤ u₁.natAbs
  · exact four_sum_zero_pairs_of_max hlam h₁ h₂ h₃ h₄ hsum hm₁.1 hm₁.2.1 hm₁.2.2
  · by_cases hm₂ : u₁.natAbs ≤ u₂.natAbs ∧ u₃.natAbs ≤ u₂.natAbs ∧ u₄.natAbs ≤ u₂.natAbs
    · rcases four_sum_zero_pairs_of_max hlam h₂ h₁ h₃ h₄ (by omega) hm₂.1 hm₂.2.1 hm₂.2.2
        with h | h | h
      · exact Or.inl ⟨by omega, h.2⟩
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · by_cases hm₃ : u₁.natAbs ≤ u₃.natAbs ∧ u₂.natAbs ≤ u₃.natAbs ∧ u₄.natAbs ≤ u₃.natAbs
      · rcases four_sum_zero_pairs_of_max hlam h₃ h₁ h₂ h₄ (by omega) hm₃.1 hm₃.2.1 hm₃.2.2
          with h | h | h
        · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inl ⟨by omega, by omega⟩
      · rcases four_sum_zero_pairs_of_max hlam h₄ h₁ h₂ h₃ (by omega) (by omega) (by omega)
          (by omega) with h | h | h
        · exact Or.inr (Or.inr ⟨by omega, h.2⟩)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inl ⟨by omega, by omega⟩

/-- Every symmetric lacunary spectrum with constant $> 3$ is a $P(2)$-set. -/
theorem isP2Set_lacunarySpec {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) :
    IsP2Set (lacunarySpec lam) := by
  intro D hD; refine ⟨hD, ?_⟩
  by_cases hD0 : D = 0
  · subst hD0; right
    refine ⟨rfl, ⟨0, zero_mem_lacunarySpec hlam, by simpa using zero_mem_lacunarySpec hlam⟩, ?_⟩
    intro m hm; rcases exists_pair_of_mem_rep2 hm with ⟨n₁, n₂, h₁, h₂, hs, rfl⟩
    have hn₂ : n₂ = -n₁ := by omega
    subst hn₂; exact ⟨n₁, h₁, h₂, rfl⟩
  · left; rcases rep2_nonempty_iff_mem_sumset2.mpr hD with ⟨m₀, hm₀⟩
    refine ⟨m₀, hm₀, fun m hm ↦ ?_⟩
    rcases exists_pair_of_mem_rep2 hm with ⟨x₁, x₂, hx₁, hx₂, hxs, rfl⟩
    rcases exists_pair_of_mem_rep2 hm₀ with ⟨y₁, y₂, hy₁, hy₂, hys, rfl⟩
    rcases four_sum_zero_pairs hlam hx₁ hx₂ (neg_mem_lacunarySpec hy₁)
        (neg_mem_lacunarySpec hy₂) (by omega) with ⟨h12, _⟩ | ⟨h13, h24⟩ | ⟨h14, h23⟩
    · exact absurd (by omega : D = 0) hD0
    · rw [show x₁ = y₁ by omega, show x₂ = y₂ by omega]
    · rw [show x₁ = y₂ by omega, show x₂ = y₁ by omega]; exact Multiset.pair_comm y₂ y₁

/-- Every element of $A_{\lambda, q}$ is a trivial $P(3)$ point of $A_{\lambda, q}$. -/
theorem isTrivialP3Point_of_mem_lacunarySpec {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {D : ℤ} (hD : D ∈ lacunarySpec lam) : IsTrivialP3Point (lacunarySpec lam) D := by
  refine ⟨hD, ⟨0, zero_mem_lacunarySpec hlam, by simpa using zero_mem_lacunarySpec hlam⟩, ?_⟩
  intro m hm; rcases exists_triple_of_mem_rep3 hm with ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hs, rfl⟩
  rcases four_sum_zero_pairs hlam hx₁ hx₂ hx₃ (neg_mem_lacunarySpec hD) (by omega) with
    ⟨h12, h3D⟩ | ⟨h13, h2D⟩ | ⟨h1D, h23⟩
  · have h3 : x₃ = D := by omega
    have h2 : x₂ = -x₁ := by omega
    subst h3 h2; refine ⟨x₁, hx₁, hx₂, ?_⟩
    ext z; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · have h2 : x₂ = D := by omega
    have h3 : x₃ = -x₁ := by omega
    subst h2 h3; refine ⟨x₁, hx₁, hx₃, ?_⟩
    ext z; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · have h1 : x₁ = D := by omega
    have h3 : x₃ = -x₂ := by omega
    subst h1 h3; exact ⟨x₂, hx₂, hx₃, rfl⟩

/-- No $P(3)$ exception of $A_{\lambda, q}$ belongs to $A_{\lambda, q}$ itself. -/
theorem not_mem_lacunarySpec_of_mem_p3Exceptions {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {D : ℤ} (hD : D ∈ p3Exceptions (lacunarySpec lam)) : D ∉ lacunarySpec lam :=
  fun hmem ↦ hD.2 ⟨hD.1, Or.inr (isTrivialP3Point_of_mem_lacunarySpec hlam hmem)⟩

private lemma multiset_sum_map_mul (s : ℤ) (T : Multiset ℤ) :
    (T.map (s * ·)).sum = s * T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih, Int.mul_add]

/-- Negating every element of a multiset swaps `rep3 (lacunarySpec lam) D` and
`rep3 (lacunarySpec lam) (-D)`. -/
theorem map_neg_mem_rep3_iff {lam : ℕ → ℕ} {D : ℤ} {m : Multiset ℤ} :
    m.map (-·) ∈ rep3 (lacunarySpec lam) (-D) ↔ m ∈ rep3 (lacunarySpec lam) D := by
  simp only [mem_rep3, Multiset.card_map, Multiset.mem_map]
  have hsum : (m.map (-·)).sum = -m.sum := by
    rw [show m.map (-·) = m.map ((-1 : ℤ) * ·) by simp, multiset_sum_map_mul]; omega
  rw [hsum]
  refine ⟨fun ⟨hc, hm, hs⟩ ↦ ⟨hc, fun x hx ↦ ?_, by omega⟩,
    fun ⟨hc, hm, hs⟩ ↦ ⟨hc, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ neg_mem_lacunarySpec (hm x hx), by omega⟩⟩
  simpa using neg_mem_lacunarySpec (hm (-x) ⟨x, hx, rfl⟩)

/-- The set $A_E^3$ of $P(3)$ exceptions of $A_{\lambda, q}$ is invariant under negation. -/
theorem neg_mem_p3Exceptions_iff {lam : ℕ → ℕ} {D : ℤ} :
    -D ∈ p3Exceptions (lacunarySpec lam) ↔ D ∈ p3Exceptions (lacunarySpec lam) := by
  have hneg : ∀ {E : ℤ}, E ∈ p3Exceptions (lacunarySpec lam) →
      -E ∈ p3Exceptions (lacunarySpec lam) := by
    intro E hE; rcases rep3_nonempty_iff_mem_sumset3.mpr hE.1 with ⟨m₀, hm₀⟩
    refine ⟨rep3_nonempty_iff_mem_sumset3.mp ⟨m₀.map (-·), map_neg_mem_rep3_iff.mpr hm₀⟩,
      fun hP3 ↦ hE.2 ⟨hE.1, ?_⟩⟩
    rcases hP3.2 with ⟨m, hm, huniq⟩ | ⟨hmem, hpair, htriv⟩
    · left; refine ⟨m.map (-·), ?_, fun m' hm' ↦ ?_⟩
      · have h1 : (m.map (-·)).map (-·) = m := by simp [Multiset.map_map]
        exact map_neg_mem_rep3_iff.mp (by simpa [h1] using hm)
      · have h1 : (m'.map (-·)).map (-·) = m' := by simp [Multiset.map_map]
        rw [← h1, huniq (m'.map (-·)) (map_neg_mem_rep3_iff.mpr hm')]
    · right; refine ⟨by simpa using neg_mem_lacunarySpec hmem, hpair, fun m' hm' ↦ ?_⟩
      rcases htriv (m'.map (-·)) (map_neg_mem_rep3_iff.mpr hm') with ⟨a, ha, hna, heq⟩
      have h1 : (m'.map (-·)).map (-·) = m' := by simp [Multiset.map_map]
      refine ⟨-a, hna, by simpa using ha, ?_⟩; rw [← h1, heq]; simp [Multiset.insert_eq_cons]
  exact ⟨fun h ↦ by simpa using hneg h, hneg⟩

end Papers.arxiv_2510_20934
