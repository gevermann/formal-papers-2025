module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Shubham Gupta, and
Krishnarjun Krishnamoorthy, "Diophantine tuples and Integral Ideals of $\mathbb{Q}(\sqrt{d})$",
arXiv:2509.06522 (v1), https://arxiv.org/abs/2509.06522v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.Basic
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.RamificationInertia.Inert
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Diophantine Sets, Quadratic Ideal Norms, and Preliminary Lemmas

Foundational definitions, rational-square field scaling equivalences, benchmark witnesses, and
Section 2 preliminary lemmas for Kalyan Chakraborty, Shubham Gupta, and Krishnarjun
Krishnamoorthy, *"Diophantine tuples and Integral Ideals of $\mathbb{Q}(\sqrt{d})$"*
(`arXiv:2509.06522v1`).

## Main declarations

- **Diophantine finite sets (`Finset`, extending `Finset.IsDiophantineSet` and
  `Finset.IsDiophantineTuple`)**: `IsRatDiophantineSet`, `isRatDiophantineSet_intCast`,
  `IsDiophantineSet.image_div`, `IsRatDiophantineSet.image_mul`, `IsPowerDiophantineSet`,
  `IsPowerDiophantineTuple`, `isPowerDiophantineSet_two`, `isDiophantineTuple_fermat_quadruple`,
  `not_isDiophantineSet_one_two`, `isPowerDiophantineSet_three_example`,
  `isPowerDiophantineSet_four_example`.
- **Fundamental discriminants, prime splitting, and radicand scaling (`Int`, `NumberField`,
  `QuadraticAlgebra`)**: `Int.IsFundamentalDiscr.not_isSquare_of_ne_one`,
  `Int.IsFundamentalDiscr.ne_one_of_not_isSquare`, `NumberField.IsInertRatPrime`,
  `NumberField.IsSplitRatPrime`, `NumberField.IsInertRatPrime.inertiaDegIn_eq_finrank`,
  `NumberField.isInertRatPrime_or_isSplitRatPrime_of_notMem_ramifiedPrimes`,
  `instFactNotIsSquareDivSq`, `instFactNotIsSquareIntCastDivNatCastSq`,
  `instFactNotIsSquareDivFour`, `QuadraticAlgebra.divSqAlgEquiv`,
  `QuadraticAlgebra.exists_absNorm_div_sq_iff`, `QuadraticAlgebra.exists_absNorm_div_four_iff`.
- **Ideal-norm Diophantine sets and tuples (`Finset`)**: `IsIdealNormSet`,
  `IsPrincipalIdealNormSet`, `IsIdealNormTuple`, `IsPrincipalIdealNormTuple`, `IsRatIdealNormSet`,
  `isRatIdealNormSet_intCast`, `isRatIdealNormSet_div_sq_iff`, `isRatIdealNormSet_div_four_iff`,
  `isPrincipalIdealNormSet_one_five`.
- **Preliminary lemmas (`QuadraticAlgebra`)**: `mul_add_eq_sq_iff_exists_ringOfIntegers_ratCoord`,
  `mul_add_eq_sq_iff_exists_ringOfIntegers`, `pow_inertiaDegIn_dvd_mul_of_mul_add_eq_sq`.

## Source correspondence

- Section 1: `isDiophantineTuple_fermat_quadruple`,
  `not_isDiophantineSet_one_two`, `IsRatDiophantineSet`, `IsDiophantineSet.image_div`.
- Definition 1: `IsIdealNormSet`,
  `IsPrincipalIdealNormSet`, `IsIdealNormTuple`, `IsPrincipalIdealNormTuple`, `IsRatIdealNormSet`.
- Section 2: Lemma 1 -> `mul_add_eq_sq_iff_exists_ringOfIntegers`;
  Lemma 2 ->
  `pow_inertiaDegIn_dvd_mul_of_mul_add_eq_sq`.
- Section 5 (`KSK.tex`, lines 265–268): `IsPowerDiophantineSet`, `IsPowerDiophantineTuple`,
  `isPowerDiophantineSet_three_example`, `isPowerDiophantineSet_four_example`.

## Formalization Notes

None.
-/

public section
namespace Finset
export PaperLib.Finset (IsDiophantineSet IsDiophantineTuple)
end Finset
end

namespace Papers.arxiv_2509_06522

public section

open _root_.NumberField _root_.QuadraticAlgebra
open scoped NumberField Papers.arxiv_2509_06522

/-! ### 1. Diophantine finite sets (`D(n)`, `D(q)`, and `D_k(n)`) -/

namespace Finset

/-- A finite set $T \subset \mathbb{N}$ is a rational-modulus Diophantine set with property $D(q)$
for $q \in \mathbb{Q}$ if every element of $T$ is strictly positive and $a b + q$ is a square in
$\mathbb{Q}$ for all distinct $a, b \in T$. -/
@[expose] def IsRatDiophantineSet (T : Finset ℕ) (q : ℚ) : Prop :=
  (∀ a ∈ T, 0 < a) ∧
    (T : Set ℕ).Pairwise fun a b ↦ IsSquare ((a : ℚ) * (b : ℚ) + q)

/-- Unfolding identity for `Finset.IsRatDiophantineSet`. -/
theorem isRatDiophantineSet_def (T : Finset ℕ) (q : ℚ) :
    IsRatDiophantineSet T q =
      ((∀ a ∈ T, 0 < a) ∧
        (T : Set ℕ).Pairwise fun a b ↦ IsSquare ((a : ℚ) * (b : ℚ) + q)) := rfl

@[simp, grind =]
theorem isRatDiophantineSet_iff {T : Finset ℕ} {q : ℚ} :
    IsRatDiophantineSet T q ↔
      (∀ a ∈ T, 0 < a) ∧
        (T : Set ℕ).Pairwise fun a b ↦ IsSquare ((a : ℚ) * (b : ℚ) + q) := Iff.rfl

/-- Every element of a $D(q)$ rational-modulus Diophantine set is a positive natural number. -/
theorem IsRatDiophantineSet.pos {T : Finset ℕ} {q : ℚ} (h : IsRatDiophantineSet T q) {a : ℕ}
    (ha : a ∈ T) : 0 < a := h.1 a ha

/-- For any two distinct elements $a, b$ of a $D(q)$ rational-modulus Diophantine set, $a b + q$ is
a square in $\mathbb{Q}$. -/
theorem IsRatDiophantineSet.isSquare_mul_add {T : Finset ℕ} {q : ℚ} (h : IsRatDiophantineSet T q)
    {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    IsSquare ((a : ℚ) * (b : ℚ) + q) := h.2 ha hb hab

/-- Any subset of a $D(q)$ rational-modulus Diophantine set is again a $D(q)$ rational-modulus
Diophantine set. -/
theorem IsRatDiophantineSet.mono {S T : Finset ℕ} {q : ℚ} (hST : S ⊆ T)
    (hT : IsRatDiophantineSet T q) : IsRatDiophantineSet S q :=
  ⟨fun a ha ↦ hT.1 a (hST ha), hT.2.mono (_root_.Finset.coe_subset.mpr hST)⟩

/-- A two-element finite set $\{a, b\} \subset \mathbb{N}$ with $a \ne b$ is a $D(q)$
rational-modulus Diophantine set if and only if $a > 0$, $b > 0$, and $a b + q$ is a square in
$\mathbb{Q}$. -/
theorem isRatDiophantineSet_pair {a b : ℕ} {q : ℚ} (hab : a ≠ b) :
    IsRatDiophantineSet ({a, b} : Finset ℕ) q ↔
      0 < a ∧ 0 < b ∧ IsSquare ((a : ℚ) * (b : ℚ) + q) := by
  rw [isRatDiophantineSet_iff]
  refine ⟨fun ⟨hpos, hpair⟩ ↦ ⟨hpos a (by simp), hpos b (by simp), hpair (by simp) (by simp) hab⟩,
    fun ⟨ha, hb, hsq⟩ ↦ ⟨?_, ?_⟩⟩
  · intro x hx
    rcases _root_.Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact _root_.Finset.mem_singleton.mp hx ▸ hb
  · rw [_root_.Finset.coe_insert, _root_.Finset.coe_singleton, Set.pairwise_pair]
    exact fun _ ↦ ⟨hsq, by rwa [mul_comm]⟩

/-- At an integer modulus $n \in \mathbb{Z}$, the rational-modulus property $D((n : \mathbb{Q}))$
coincides with $D(n)$. -/
theorem isRatDiophantineSet_intCast {n : ℤ} {T : Finset ℕ} :
    IsRatDiophantineSet T (n : ℚ) ↔ T.IsDiophantineSet n := by
  rw [isRatDiophantineSet_iff, PaperLib.Finset.isDiophantineSet_iff]
  refine and_congr_right' (forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦
    imp_congr_right fun _ ↦ ?_)
  dsimp only
  have hcast : ((a : ℚ) * (b : ℚ) + (n : ℚ)) = (((a : ℤ) * (b : ℤ) + n : ℤ) : ℚ) := by
    push_cast; rfl
  rw [hcast, Rat.isSquare_intCast_iff]

/-- Dividing every element of a finite set $T \subset \mathbb{N}$ by a common divisor $\kappa$
preserves cardinality. -/
theorem card_image_div_of_dvd {T : Finset ℕ} {κ : ℕ} (hdvd : ∀ t ∈ T, κ ∣ t) :
    (T.image (· / κ)).card = T.card := by
  refine _root_.Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
  rw [← Nat.mul_div_cancel' (hdvd a ha), hab, Nat.mul_div_cancel' (hdvd b hb)]

/-- Multiplying by $\kappa$ after dividing every element of $T$ by a common divisor $\kappa$
recovers $T$. -/
theorem image_mul_image_div_of_dvd {T : Finset ℕ} {κ : ℕ} (hdvd : ∀ t ∈ T, κ ∣ t) :
    (T.image (· / κ)).image (κ * ·) = T := by
  ext t
  simp only [_root_.Finset.mem_image]
  refine ⟨?_, fun ht ↦ ⟨t / κ, ⟨t, ht, rfl⟩, Nat.mul_div_cancel' (hdvd t ht)⟩⟩
  rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  rwa [Nat.mul_div_cancel' (hdvd s hs)]

/-- Dividing every element of a $D(n)$ Diophantine set $T$ by a positive common divisor $\kappa > 0$
produces a rational-modulus $D(n / \kappa^2)$ Diophantine set. -/
theorem IsDiophantineSet.image_div {n : ℤ} {T : Finset ℕ} (hT : T.IsDiophantineSet n) {κ : ℕ}
    (hκ : 0 < κ) (hdvd : ∀ t ∈ T, κ ∣ t) :
    IsRatDiophantineSet (T.image (· / κ)) ((n : ℚ) / (κ : ℚ) ^ 2) := by
  rw [isRatDiophantineSet_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := _root_.Finset.mem_image.mp hx
    exact Nat.div_pos (Nat.le_of_dvd (hT.pos ht) (hdvd t ht)) hκ
  · intro x hx y hy hxy
    rw [_root_.Finset.mem_coe, _root_.Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h ↦ hxy (congrArg (· / κ) h)
    obtain ⟨r, hr⟩ := hT.isSquare_of_ne ha hb hab
    have hκq : (κ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
    have haq : ((a / κ : ℕ) : ℚ) = (a : ℚ) / (κ : ℚ) := by
      rw [eq_div_iff hκq]; exact_mod_cast Nat.div_mul_cancel (hdvd a ha)
    have hbq : ((b / κ : ℕ) : ℚ) = (b : ℚ) / (κ : ℚ) := by
      rw [eq_div_iff hκq]; exact_mod_cast Nat.div_mul_cancel (hdvd b hb)
    refine ⟨(r : ℚ) / (κ : ℚ), ?_⟩
    have hrq : (a : ℚ) * (b : ℚ) + (n : ℚ) = (r : ℚ) * (r : ℚ) := by exact_mod_cast hr
    rw [haq, hbq]
    field_simp
    linear_combination hrq

/-- Scaling a rational-modulus $D(n / \kappa^2)$ Diophantine set $T'$ by a positive integer
$\kappa > 0$ produces an integer-modulus $D(n)$ Diophantine set. -/
theorem IsRatDiophantineSet.image_mul {n : ℤ} {T' : Finset ℕ} {κ : ℕ} (hκ : 0 < κ)
    (hT' : IsRatDiophantineSet T' ((n : ℚ) / (κ : ℚ) ^ 2)) :
    (T'.image (κ * ·)).IsDiophantineSet n := by
  rw [PaperLib.Finset.isDiophantineSet_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := _root_.Finset.mem_image.mp hx
    exact Nat.mul_pos hκ (hT'.pos ha)
  · intro x hx y hy hxy
    rw [_root_.Finset.mem_coe, _root_.Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h ↦ hxy (congrArg (κ * ·) h)
    obtain ⟨r, hr⟩ := hT'.isSquare_mul_add ha hb hab
    have hκq : (κ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
    refine Rat.isSquare_intCast_iff.mp ⟨(κ : ℚ) * r, ?_⟩
    push_cast
    have hr' : (κ : ℚ) ^ 2 * ((a : ℚ) * (b : ℚ) + (n : ℚ) / (κ : ℚ) ^ 2) =
        (κ : ℚ) ^ 2 * (r * r) := congrArg ((κ : ℚ) ^ 2 * ·) hr
    have hdiv : (κ : ℚ) ^ 2 * ((n : ℚ) / (κ : ℚ) ^ 2) = (n : ℚ) :=
      mul_div_cancel₀ _ (pow_ne_zero 2 hκq)
    linear_combination hr' - hdiv

/-- A finite set $T \subset \mathbb{N}$ is a higher-power Diophantine set with property $D_k(n)$ if
$k \ge 2$, every element of $T$ is strictly positive, and $a b + n = x^k$ for some $x \in
\mathbb{Z}$
for all distinct $a, b \in T$. -/
@[expose] def IsPowerDiophantineSet (T : Finset ℕ) (k : ℕ) (n : ℤ) : Prop :=
  2 ≤ k ∧ (∀ a ∈ T, 0 < a) ∧
    (T : Set ℕ).Pairwise fun a b ↦ ∃ x : ℤ, (a : ℤ) * (b : ℤ) + n = x ^ k

/-- Unfolding identity for `Finset.IsPowerDiophantineSet`. -/
theorem isPowerDiophantineSet_def (T : Finset ℕ) (k : ℕ) (n : ℤ) :
    IsPowerDiophantineSet T k n =
      (2 ≤ k ∧ (∀ a ∈ T, 0 < a) ∧
        (T : Set ℕ).Pairwise fun a b ↦ ∃ x : ℤ, (a : ℤ) * (b : ℤ) + n = x ^ k) := rfl

@[simp, grind =]
theorem isPowerDiophantineSet_iff {T : Finset ℕ} {k : ℕ} {n : ℤ} :
    IsPowerDiophantineSet T k n ↔
      2 ≤ k ∧ (∀ a ∈ T, 0 < a) ∧
        (T : Set ℕ).Pairwise fun a b ↦ ∃ x : ℤ, (a : ℤ) * (b : ℤ) + n = x ^ k := Iff.rfl

/-- Every $D_k(n)$ higher-power Diophantine set has exponent $k \ge 2$. -/
theorem IsPowerDiophantineSet.two_le_exp {T : Finset ℕ} {k : ℕ} {n : ℤ}
    (h : IsPowerDiophantineSet T k n) : 2 ≤ k := h.1

/-- Every element of a $D_k(n)$ higher-power Diophantine set is positive. -/
theorem IsPowerDiophantineSet.pos {T : Finset ℕ} {k : ℕ} {n : ℤ}
    (h : IsPowerDiophantineSet T k n) {a : ℕ} (ha : a ∈ T) : 0 < a := h.2.1 a ha

/-- For any two distinct elements $a, b$ of a $D_k(n)$ higher-power Diophantine set, $a b + n$ is an
integer $k$-th power. -/
theorem IsPowerDiophantineSet.exists_mul_add_eq_pow {T : Finset ℕ} {k : ℕ} {n : ℤ}
    (h : IsPowerDiophantineSet T k n) {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ x : ℤ, (a : ℤ) * (b : ℤ) + n = x ^ k := h.2.2 ha hb hab

/-- A finite set $T \subset \mathbb{N}$ is a higher-power $D_k(n)$ Diophantine $m$-tuple if it is
a $D_k(n)$ higher-power Diophantine set of cardinality $m$. -/
@[expose] def IsPowerDiophantineTuple (T : Finset ℕ) (k : ℕ) (n : ℤ) (m : ℕ) : Prop :=
  IsPowerDiophantineSet T k n ∧ T.card = m

/-- Unfolding identity for `Finset.IsPowerDiophantineTuple`. -/
theorem isPowerDiophantineTuple_def (T : Finset ℕ) (k : ℕ) (n : ℤ) (m : ℕ) :
    IsPowerDiophantineTuple T k n m = (IsPowerDiophantineSet T k n ∧ T.card = m) := rfl

@[simp, grind =]
theorem isPowerDiophantineTuple_iff {T : Finset ℕ} {k : ℕ} {n : ℤ} {m : ℕ} :
    IsPowerDiophantineTuple T k n m ↔ IsPowerDiophantineSet T k n ∧ T.card = m := Iff.rfl

/-- For $k = 2$, the higher-power Diophantine property $D_2(n)$ coincides with $D(n)$. -/
theorem isPowerDiophantineSet_two {n : ℤ} {T : Finset ℕ} :
    IsPowerDiophantineSet T 2 n ↔ T.IsDiophantineSet n := by
  rw [isPowerDiophantineSet_iff, PaperLib.Finset.isDiophantineSet_iff, and_iff_right (le_refl 2)]
  refine and_congr_right' (forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦
    imp_congr_right fun _ ↦ ?_)
  simp [IsSquare, sq]

private lemma isPowerDiophantineSet_and_card_triple_of_lt {k : ℕ} {n : ℤ} {a b c : ℕ}
    (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hab_pow : ∃ x : ℤ, (a : ℤ) * (b : ℤ) + n = x ^ k)
    (hac_pow : ∃ x : ℤ, (a : ℤ) * (c : ℤ) + n = x ^ k)
    (hbc_pow : ∃ x : ℤ, (b : ℤ) * (c : ℤ) + n = x ^ k) :
    IsPowerDiophantineSet ({a, b, c} : Finset ℕ) k n ∧ ({a, b, c} : Finset ℕ).card = 3 := by
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [_root_.Finset.card_insert_of_notMem, _root_.Finset.card_pair hbc.ne]
    simp [hab.ne, (hab.trans hbc).ne]
  refine ⟨⟨hk, ?_, ?_⟩, hcard⟩
  · intro x hx
    simp only [_root_.Finset.mem_insert, _root_.Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · intro x hx y hy hxy
    simp only [_root_.Finset.mem_coe, _root_.Finset.mem_insert,
      _root_.Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab_pow
    · exact hac_pow
    · rwa [mul_comm]
    · exact absurd rfl hxy
    · exact hbc_pow
    · rwa [mul_comm]
    · rwa [mul_comm]
    · exact absurd rfl hxy

/-- Fermat's quadruple $\{1, 3, 8, 120\}$ is a $D(1)$ Diophantine $4$-tuple. -/
theorem isDiophantineTuple_fermat_quadruple :
    ({1, 3, 8, 120} : Finset ℕ).IsDiophantineTuple 1 4 :=
  PaperLib.Finset.isDiophantineTuple_fermat

/-- The pair $\{1, 2\}$ is not a $D(1)$ Diophantine set, since $1 \cdot 2 + 1 = 3$ is not a square
in $\mathbb{Z}$. -/
theorem not_isDiophantineSet_one_two : ¬ ({1, 2} : Finset ℕ).IsDiophantineSet 1 := by
  rw [PaperLib.Finset.isDiophantineSet_pair (by omega)]
  rintro ⟨_, _, r, hr⟩
  norm_num at hr
  rcases le_or_gt r 1 with hle | hgt
  · rcases lt_or_ge r (-1) with hlt | hge
    · nlinarith
    · interval_cases r <;> norm_num at hr
  · nlinarith

/-- The triple $\{2, 171, 25326\}$ is a $D_3(1)$ higher-power Diophantine set of cardinality $3$,
witnessed by $7^3, 37^3, 163^3$. -/
theorem isPowerDiophantineSet_three_example :
    IsPowerDiophantineSet ({2, 171, 25326} : Finset ℕ) 3 1 ∧
      ({2, 171, 25326} : Finset ℕ).card = 3 :=
  isPowerDiophantineSet_and_card_triple_of_lt (by omega) (by omega) (by omega) (by omega)
    ⟨7, by norm_num⟩ ⟨37, by norm_num⟩ ⟨163, by norm_num⟩

/-- The triple $\{1352, 9539880, 9768370\}$ is a $D_4(1)$ higher-power Diophantine set of
cardinality $3$, witnessed by $337^4, 339^4, 3107^4$. -/
theorem isPowerDiophantineSet_four_example :
    IsPowerDiophantineSet ({1352, 9539880, 9768370} : Finset ℕ) 4 1 ∧
      ({1352, 9539880, 9768370} : Finset ℕ).card = 3 :=
  isPowerDiophantineSet_and_card_triple_of_lt (by omega) (by omega) (by omega) (by omega)
    ⟨337, by norm_num⟩ ⟨339, by norm_num⟩ ⟨3107, by norm_num⟩

/-- The triple $\{2, 171, 25326\}$ is a $D_3(1)$ higher-power Diophantine $3$-tuple. -/
theorem isPowerDiophantineTuple_three_example :
    IsPowerDiophantineTuple ({2, 171, 25326} : Finset ℕ) 3 1 3 :=
  isPowerDiophantineSet_three_example

/-- The triple $\{1352, 9539880, 9768370\}$ is a $D_4(1)$ higher-power Diophantine $3$-tuple. -/
theorem isPowerDiophantineTuple_four_example :
    IsPowerDiophantineTuple ({1352, 9539880, 9768370} : Finset ℕ) 4 1 3 :=
  isPowerDiophantineSet_four_example

end Finset

/-! ### 2. Fundamental discriminants, prime splitting, and quadratic radicand scaling -/

namespace Int

/-- If an integer $n \in \mathbb{Z}$ is not a square, then $n \ne 1$. -/
theorem IsFundamentalDiscr.ne_one_of_not_isSquare {n : ℤ} (hnsq : ¬ IsSquare n) : n ≠ 1 := by
  rintro rfl
  exact hnsq IsSquare.one

/-- Any fundamental discriminant $n \ne 1$ is not a square in $\mathbb{Z}$. -/
theorem IsFundamentalDiscr.not_isSquare_of_ne_one {n : ℤ} (hn : Int.IsFundamentalDiscr n)
    (hn1 : n ≠ 1) : ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hn with ⟨_, hsq⟩ | ⟨hmod4, hsq4, hrem⟩
  · have hunit : IsUnit r := hsq r ⟨1, by linear_combination hr⟩
    rcases Int.isUnit_iff.mp hunit with rfl | rfl <;> omega
  · have heven : 2 ∣ r := by
      rcases Int.emod_two_eq_zero_or_one r with h0 | h1
      · exact Int.dvd_of_emod_eq_zero h0
      · exfalso
        have hr2 : r = 2 * (r / 2) + 1 := by omega
        have hn2 : n = 4 * ((r / 2) * (r / 2) + r / 2) + 1 := by
          calc n = r * r := hr
            _ = (2 * (r / 2) + 1) * (2 * (r / 2) + 1) := by rw [← hr2]
            _ = 4 * ((r / 2) * (r / 2) + r / 2) + 1 := by ring
        omega
    obtain ⟨k, rfl⟩ := heven
    have hn4 : n = 4 * (k * k) := by
      calc n = (2 * k) * (2 * k) := hr
        _ = 4 * (k * k) := by ring
    have hdiv4 : n / 4 = k * k := by omega
    rw [hdiv4] at hsq4 hrem
    have hunit : IsUnit k := hsq4 k ⟨1, by ring⟩
    rcases Int.isUnit_iff.mp hunit with rfl | rfl <;> omega

end Int

namespace NumberField

/-- A rational prime $p \in \mathbb{N}$ is inert in a field $K$ over $\mathbb{Q}$ if $p$ is prime,
unramified in $K$, and there is a unique prime ideal of $\mathcal{O}_K$ lying over $(p)$. -/
@[expose] def IsInertRatPrime (K : Type*) [Field K] (p : ℕ) : Prop :=
  p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧
    ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 1

/-- Unfolding identity for `NumberField.IsInertRatPrime`. -/
theorem isInertRatPrime_def (K : Type*) [Field K] (p : ℕ) :
    IsInertRatPrime K p =
      (p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧
        ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 1) := rfl

@[simp, grind =]
theorem isInertRatPrime_iff {K : Type*} [Field K] {p : ℕ} :
    IsInertRatPrime K p ↔
      p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧
        ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 1 := Iff.rfl

/-- An inert rational prime is a prime natural number. -/
theorem IsInertRatPrime.prime {K : Type*} [Field K] {p : ℕ}
    (h : IsInertRatPrime K p) : p.Prime := h.1

/-- An inert rational prime does not ramify in $K$. -/
theorem IsInertRatPrime.notMem_ramifiedPrimes {K : Type*} [Field K] {p : ℕ}
    (h : IsInertRatPrime K p) : p ∉ NumberField.ramifiedPrimes K := h.2.1

/-- An inert rational prime has a single prime ideal of $\mathcal{O}_K$ lying over it. -/
theorem IsInertRatPrime.ncard_primesOver {K : Type*} [Field K] {p : ℕ}
    (h : IsInertRatPrime K p) :
    ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 1 := h.2.2

/-- In a Galois number field $K / \mathbb{Q}$, an inert rational prime $p$ has residue degree
$f_p = [K : \mathbb{Q}]$. -/
theorem IsInertRatPrime.inertiaDegIn_eq_finrank {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {p : ℕ} (h : IsInertRatPrime K p) :
    (Ideal.span {(p : ℤ)} : Ideal ℤ).inertiaDegIn (𝓞 K) = Module.finrank ℚ K := by
  have := Fact.mk h.prime
  obtain ⟨⟨Q, hQprime, hQover⟩⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)))
  let _ := hQprime
  let _ := hQover
  have hunr : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
    by_contra hram
    exact h.notMem_ramifiedPrimes (mem_ramifiedPrimes_iff.mpr ⟨h.prime, hram⟩)
  have he : Q.ramificationIdx ℤ = 1 :=
    Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hunr hQover
  rw [Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) Q Gal(K/ℚ),
    TauCeti.RamificationInertia.inertiaDeg_eq_finrank_of_ncard_primesOver_eq_one
      (Ideal.span {(p : ℤ)}) Q h.ncard_primesOver he,
    NumberField.RingOfIntegers.rank]

/-- A rational prime $p \in \mathbb{N}$ splits completely in a number field $K$ if $p$ is prime and
there are $[K : \mathbb{Q}]$ prime ideals of $\mathcal{O}_K$ lying over $(p)$. -/
@[expose] def IsSplitRatPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  p.Prime ∧ ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = Module.finrank ℚ K

/-- Unfolding identity for `NumberField.IsSplitRatPrime`. -/
theorem isSplitRatPrime_def (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    IsSplitRatPrime K p =
      (p.Prime ∧
        ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = Module.finrank ℚ K) := rfl

@[simp, grind =]
theorem isSplitRatPrime_iff {K : Type*} [Field K] [NumberField K] {p : ℕ} :
    IsSplitRatPrime K p ↔
      p.Prime ∧ ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = Module.finrank ℚ K :=
  Iff.rfl

/-- A completely split rational prime is a prime natural number. -/
theorem IsSplitRatPrime.prime {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (h : IsSplitRatPrime K p) : p.Prime := h.1

/-- A completely split rational prime has $[K : \mathbb{Q}]$ prime ideals of $\mathcal{O}_K$ lying
over it. -/
theorem IsSplitRatPrime.ncard_primesOver {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (h : IsSplitRatPrime K p) :
    ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = Module.finrank ℚ K := h.2

/-- In a number field $K$ with $[K : \mathbb{Q}] \ne 1$, a completely split rational prime is not
inert. -/
theorem IsSplitRatPrime.not_isInertRatPrime {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K ≠ 1) {p : ℕ} (h : IsSplitRatPrime K p) :
    ¬ IsInertRatPrime K p := fun hin ↦
  hK (h.ncard_primesOver.symm.trans hin.ncard_primesOver)

/-- In a quadratic number field ($[K : \mathbb{Q}] = 2$), every unramified rational prime is either
inert or completely split. -/
theorem isInertRatPrime_or_isSplitRatPrime_of_notMem_ramifiedPrimes {K : Type*} [Field K]
    [NumberField K] (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (hunr : p ∉ NumberField.ramifiedPrimes K) :
    IsInertRatPrime K p ∨ IsSplitRatPrime K p := by
  have := Fact.mk hp
  rcases ncard_primesOver_eq_one_or_eq_two hK p with h1 | h2
  · exact Or.inl ⟨hp, hunr, h1⟩
  · exact Or.inr ⟨hp, h2.trans hK.symm⟩

end NumberField

/-- Typeclass synthesis of `Fact (¬ IsSquare (q / c ^ 2))` from `[Fact (¬ IsSquare q)]` and
`[NeZero c]`. -/
scoped instance instFactNotIsSquareDivSq {q c : ℚ} [Fact (¬ IsSquare q)]
    [NeZero c] : Fact (¬ IsSquare (q / c ^ 2)) :=
  ⟨by
    rintro ⟨r, hr⟩
    refine (Fact.out : ¬ IsSquare q) ⟨r * c, ?_⟩
    have hq' : q = r * r * c ^ 2 := (div_eq_iff (pow_ne_zero 2 (NeZero.ne c))).mp hr
    linear_combination hq'⟩

/-- Typeclass synthesis of `Fact (¬ IsSquare ((n : ℚ) / (κ : ℚ) ^ 2))` for a non-square integer
$n$ and a nonzero natural number $\kappa$. -/
scoped instance instFactNotIsSquareIntCastDivNatCastSq (n : ℤ) (κ : ℕ)
    [Fact (¬ IsSquare n)] [NeZero κ] : Fact (¬ IsSquare ((n : ℚ) / (κ : ℚ) ^ 2)) :=
  ⟨by
    have hc : (κ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne κ)
    rintro ⟨r, hr⟩
    refine (Fact.out : ¬ IsSquare (n : ℚ)) ⟨r * κ, ?_⟩
    have hq' : (n : ℚ) = r * r * (κ : ℚ) ^ 2 := (div_eq_iff (pow_ne_zero 2 hc)).mp hr
    linear_combination hq'⟩

/-- Typeclass synthesis of `Fact (¬ IsSquare (q / 4))` from `[Fact (¬ IsSquare q)]`, enabling
seamless elaboration of `Finset.IsRatIdealNormSet _ ((n : ℚ) / 4)` for `[Fact (¬ IsSquare n)]`. -/
scoped instance instFactNotIsSquareDivFour {q : ℚ} [Fact (¬ IsSquare q)] :
    Fact (¬ IsSquare (q / 4)) :=
  ⟨by
    have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
    rw [h4]
    exact (instFactNotIsSquareDivSq (q := q) (c := 2)).out⟩

namespace QuadraticAlgebra

/-- Dividing a non-square rational $q \in \mathbb{Q}$ by the square of a nonzero rational $c \ne 0$
yields a non-square rational $q / c^2$. -/
theorem not_isSquare_div_sq {q c : ℚ} (hq : ¬ IsSquare q) (hc : c ≠ 0) :
    ¬ IsSquare (q / c ^ 2) := by
  rintro ⟨r, hr⟩
  refine hq ⟨r * c, ?_⟩
  have hq' : q = r * r * c ^ 2 := (div_eq_iff (pow_ne_zero 2 hc)).mp hr
  linear_combination hq'

/-- The $\mathbb{Q}$-algebra isomorphism $\mathbb{Q}(\sqrt{q / c^2}) \simeq_{\mathbb{Q}}
\mathbb{Q}(\sqrt{q})$ for $c \ne 0$, sending $x + y \omega \mapsto x + (y / c) \omega$ with inverse
$x + y \omega \mapsto x + (y c) \omega$. -/
@[expose] def divSqAlgEquiv (q : ℚ) {c : ℚ} (hc : c ≠ 0) :
    QuadraticAlgebra ℚ (q / c ^ 2) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ q 0 where
  toFun z := ⟨z.re, z.im / c⟩
  invFun w := ⟨w.re, w.im * c⟩
  left_inv z := by ext <;> simp [div_mul_cancel₀ _ hc]
  right_inv w := by ext <;> simp [mul_div_cancel_right₀ _ hc]
  map_mul' z₁ z₂ := by ext <;> simp [div_eq_mul_inv] <;> ring
  map_add' z₁ z₂ := by ext <;> simp [add_div]
  commutes' r := by ext <;> simp

/-- Unfolding identity for `QuadraticAlgebra.divSqAlgEquiv`. -/
theorem divSqAlgEquiv_def (q : ℚ) {c : ℚ} (hc : c ≠ 0) :
    divSqAlgEquiv q hc =
      { toFun := fun z ↦ ⟨z.re, z.im / c⟩
        invFun := fun w ↦ ⟨w.re, w.im * c⟩
        left_inv := fun z ↦ by ext <;> simp [div_mul_cancel₀ _ hc]
        right_inv := fun w ↦ by ext <;> simp [mul_div_cancel_right₀ _ hc]
        map_mul' := fun z₁ z₂ ↦ by ext <;> simp [div_eq_mul_inv] <;> ring
        map_add' := fun z₁ z₂ ↦ by ext <;> simp [add_div]
        commutes' := fun r ↦ by ext <;> simp } := rfl

@[simp, grind =]
theorem divSqAlgEquiv_apply_re (q : ℚ) {c : ℚ} (hc : c ≠ 0)
    (z : QuadraticAlgebra ℚ (q / c ^ 2) 0) : (divSqAlgEquiv q hc z).re = z.re := rfl

@[simp, grind =]
theorem divSqAlgEquiv_apply_im (q : ℚ) {c : ℚ} (hc : c ≠ 0)
    (z : QuadraticAlgebra ℚ (q / c ^ 2) 0) : (divSqAlgEquiv q hc z).im = z.im / c := rfl

@[simp, grind =]
theorem divSqAlgEquiv_symm_apply_re (q : ℚ) {c : ℚ} (hc : c ≠ 0)
    (w : QuadraticAlgebra ℚ q 0) : ((divSqAlgEquiv q hc).symm w).re = w.re := rfl

@[simp, grind =]
theorem divSqAlgEquiv_symm_apply_im (q : ℚ) {c : ℚ} (hc : c ≠ 0)
    (w : QuadraticAlgebra ℚ q 0) : ((divSqAlgEquiv q hc).symm w).im = w.im * c := rfl

/-- Transporting integral ideals along `QuadraticAlgebra.divSqAlgEquiv` identifies the set of
integral ideal norms of $\mathbb{Q}(\sqrt{q / c^2})$ with that of $\mathbb{Q}(\sqrt{q})$ for any
nonzero $c \in \mathbb{Q}$. -/
theorem exists_absNorm_div_sq_iff {q c : ℚ} [Fact (¬ IsSquare q)]
    (hc : c ≠ 0) {t : ℕ} :
    let _ : Fact (¬ IsSquare (q / c ^ 2)) := ⟨not_isSquare_div_sq Fact.out hc⟩
    (∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (q / c ^ 2) 0)), Ideal.absNorm I = t) ↔
      ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ q 0)), Ideal.absNorm I = t := by
  intro _
  let e := NumberField.RingOfIntegers.mapRingEquiv (divSqAlgEquiv q hc).toRingEquiv
  exact ⟨fun ⟨I, hI⟩ ↦ ⟨I.map e, by rw [Ideal.absNorm_map_of_ringEquiv, hI]⟩,
    fun ⟨J, hJ⟩ ↦ ⟨J.comap e, by rw [Ideal.absNorm_comap_of_ringEquiv, hJ]⟩⟩

/-- Specialization of `QuadraticAlgebra.exists_absNorm_div_sq_iff` to $c = 2$ ($c^2 = 4$),
identifying integral ideal norms in $\mathbb{Q}(\sqrt{q / 4})$ and $\mathbb{Q}(\sqrt{q})$. -/
theorem exists_absNorm_div_four_iff {q : ℚ} [Fact (¬ IsSquare q)] {t : ℕ} :
    (∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (q / 4) 0)), Ideal.absNorm I = t) ↔
      ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ q 0)), Ideal.absNorm I = t := by
  let eqv : QuadraticAlgebra ℚ (q / 4) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ q 0 :=
    changeGeneratorEquiv q 0 (Units.mk0 (1 / 2 : ℚ) (by norm_num)) 0 (by simp; ring) (by ring)
  let e := NumberField.RingOfIntegers.mapRingEquiv eqv.toRingEquiv
  exact ⟨fun ⟨I, hI⟩ ↦ ⟨I.map e, by rw [Ideal.absNorm_map_of_ringEquiv, hI]⟩,
    fun ⟨J, hJ⟩ ↦ ⟨J.comap e, by rw [Ideal.absNorm_comap_of_ringEquiv, hJ]⟩⟩

end QuadraticAlgebra

/-! ### 3. Ideal-norm and principal-ideal-norm Diophantine sets and tuples (Definition 1) -/

namespace Finset

/-- A $D(n)$ Diophantine set $T \subset \mathbb{N}$ (for non-square $n \in \mathbb{Z}$) is an
ideal-norm set if every $t \in T$ is the absolute norm of an integral ideal of
$\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$. -/
@[expose] def IsIdealNormSet (T : Finset ℕ) (n : ℤ) [Fact (¬ IsSquare n)] : Prop :=
  T.IsDiophantineSet n ∧
    ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), Ideal.absNorm I = t

/-- Unfolding identity for `Finset.IsIdealNormSet`. -/
theorem isIdealNormSet_def (T : Finset ℕ) (n : ℤ) [Fact (¬ IsSquare n)] :
    IsIdealNormSet T n =
      (T.IsDiophantineSet n ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), Ideal.absNorm I = t) := rfl

@[simp, grind =]
theorem isIdealNormSet_iff {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)] :
    IsIdealNormSet T n ↔
      T.IsDiophantineSet n ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), Ideal.absNorm I = t := Iff.rfl

/-- Every ideal-norm Diophantine set is a $D(n)$ Diophantine set. -/
theorem IsIdealNormSet.isDiophantineSet {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)]
    (h : IsIdealNormSet T n) : T.IsDiophantineSet n := h.1

/-- Every element of an ideal-norm Diophantine set is the absolute norm of an integral ideal of
$\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$. -/
theorem IsIdealNormSet.exists_absNorm {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)]
    (h : IsIdealNormSet T n) {t : ℕ} (ht : t ∈ T) :
    ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), Ideal.absNorm I = t := h.2 t ht

/-- A $D(n)$ Diophantine set $T \subset \mathbb{N}$ (for non-square $n \in \mathbb{Z}$) is a
principal-ideal-norm set if every $t \in T$ is the absolute norm of a principal integral ideal of
$\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$. -/
@[expose] def IsPrincipalIdealNormSet (T : Finset ℕ) (n : ℤ) [Fact (¬ IsSquare n)] : Prop :=
  T.IsDiophantineSet n ∧
    ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)),
      I.IsPrincipal ∧ Ideal.absNorm I = t

/-- Unfolding identity for `Finset.IsPrincipalIdealNormSet`. -/
theorem isPrincipalIdealNormSet_def (T : Finset ℕ) (n : ℤ) [Fact (¬ IsSquare n)] :
    IsPrincipalIdealNormSet T n =
      (T.IsDiophantineSet n ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)),
          I.IsPrincipal ∧ Ideal.absNorm I = t) := rfl

@[simp, grind =]
theorem isPrincipalIdealNormSet_iff {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)] :
    IsPrincipalIdealNormSet T n ↔
      T.IsDiophantineSet n ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)),
          I.IsPrincipal ∧ Ideal.absNorm I = t := Iff.rfl

/-- Every principal-ideal-norm Diophantine set is a $D(n)$ Diophantine set. -/
theorem IsPrincipalIdealNormSet.isDiophantineSet {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)]
    (h : IsPrincipalIdealNormSet T n) : T.IsDiophantineSet n := h.1

/-- Every element of a principal-ideal-norm Diophantine set is the absolute norm of a principal
integral ideal of $\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$. -/
theorem IsPrincipalIdealNormSet.exists_isPrincipal_and_absNorm {T : Finset ℕ} {n : ℤ}
    [Fact (¬ IsSquare n)] (h : IsPrincipalIdealNormSet T n) {t : ℕ} (ht : t ∈ T) :
    ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), I.IsPrincipal ∧ Ideal.absNorm I = t :=
  h.2 t ht

/-- Every principal-ideal-norm Diophantine set is an ideal-norm Diophantine set. -/
theorem IsPrincipalIdealNormSet.isIdealNormSet {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)]
    (h : IsPrincipalIdealNormSet T n) : IsIdealNormSet T n :=
  ⟨h.1, fun t ht ↦ let ⟨I, _, hI⟩ := h.2 t ht; ⟨I, hI⟩⟩

/-- A finite set $T \subset \mathbb{N}$ is an ideal-norm $D(n)$ Diophantine $m$-tuple if it is
an ideal-norm $D(n)$ Diophantine set of cardinality $m$. -/
@[expose] def IsIdealNormTuple (T : Finset ℕ) (n : ℤ) [Fact (¬ IsSquare n)] (m : ℕ) : Prop :=
  IsIdealNormSet T n ∧ T.card = m

/-- Unfolding identity for `Finset.IsIdealNormTuple`. -/
theorem isIdealNormTuple_def (T : Finset ℕ) (n : ℤ) [Fact (¬ IsSquare n)] (m : ℕ) :
    IsIdealNormTuple T n m = (IsIdealNormSet T n ∧ T.card = m) := rfl

@[simp, grind =]
theorem isIdealNormTuple_iff {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)] {m : ℕ} :
    IsIdealNormTuple T n m ↔ IsIdealNormSet T n ∧ T.card = m := Iff.rfl

/-- Every ideal-norm Diophantine $m$-tuple is an ideal-norm Diophantine set. -/
theorem IsIdealNormTuple.isIdealNormSet {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)] {m : ℕ}
    (h : IsIdealNormTuple T n m) : IsIdealNormSet T n := h.1

/-- Every ideal-norm Diophantine $m$-tuple is a $D(n)$ Diophantine $m$-tuple. -/
theorem IsIdealNormTuple.isDiophantineTuple {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)] {m : ℕ}
    (h : IsIdealNormTuple T n m) : T.IsDiophantineTuple n m := ⟨h.1.1, h.2⟩

/-- A finite set $T \subset \mathbb{N}$ is a principal-ideal-norm $D(n)$ Diophantine $m$-tuple if
it is a principal-ideal-norm $D(n)$ Diophantine set of cardinality $m$. -/
@[expose] def IsPrincipalIdealNormTuple (T : Finset ℕ) (n : ℤ) [Fact (¬ IsSquare n)] (m : ℕ) :
    Prop :=
  IsPrincipalIdealNormSet T n ∧ T.card = m

/-- Unfolding identity for `Finset.IsPrincipalIdealNormTuple`. -/
theorem isPrincipalIdealNormTuple_def (T : Finset ℕ) (n : ℤ) [Fact (¬ IsSquare n)] (m : ℕ) :
    IsPrincipalIdealNormTuple T n m = (IsPrincipalIdealNormSet T n ∧ T.card = m) := rfl

@[simp, grind =]
theorem isPrincipalIdealNormTuple_iff {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)] {m : ℕ} :
    IsPrincipalIdealNormTuple T n m ↔ IsPrincipalIdealNormSet T n ∧ T.card = m := Iff.rfl

/-- Every principal-ideal-norm Diophantine $m$-tuple is an ideal-norm Diophantine $m$-tuple. -/
theorem IsPrincipalIdealNormTuple.isIdealNormTuple {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)]
    {m : ℕ} (h : IsPrincipalIdealNormTuple T n m) : IsIdealNormTuple T n m :=
  ⟨h.1.isIdealNormSet, h.2⟩

/-- Every principal-ideal-norm Diophantine $m$-tuple is a $D(n)$ Diophantine $m$-tuple. -/
theorem IsPrincipalIdealNormTuple.isDiophantineTuple {T : Finset ℕ} {n : ℤ} [Fact (¬ IsSquare n)]
    {m : ℕ} (h : IsPrincipalIdealNormTuple T n m) : T.IsDiophantineTuple n m := ⟨h.1.1, h.2⟩

/-- A rational-modulus $D(q)$ Diophantine set $T \subset \mathbb{N}$ (for non-square
$q \in \mathbb{Q}$) is a rational ideal-norm set if every $t \in T$ is the absolute norm of an
integral ideal of $\mathcal{O}_{\mathbb{Q}(\sqrt{q})}$. -/
@[expose] def IsRatIdealNormSet (T : Finset ℕ) (q : ℚ) [Fact (¬ IsSquare q)] : Prop :=
  IsRatDiophantineSet T q ∧
    ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ q 0)), Ideal.absNorm I = t

/-- Unfolding identity for `Finset.IsRatIdealNormSet`. -/
theorem isRatIdealNormSet_def (T : Finset ℕ) (q : ℚ) [Fact (¬ IsSquare q)] :
    IsRatIdealNormSet T q =
      (IsRatDiophantineSet T q ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ q 0)), Ideal.absNorm I = t) := rfl

@[simp, grind =]
theorem isRatIdealNormSet_iff {T : Finset ℕ} {q : ℚ} [Fact (¬ IsSquare q)] :
    IsRatIdealNormSet T q ↔
      IsRatDiophantineSet T q ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ q 0)), Ideal.absNorm I = t := Iff.rfl

/-- Every rational ideal-norm Diophantine set is a $D(q)$ rational-modulus Diophantine set. -/
theorem IsRatIdealNormSet.isRatDiophantineSet {T : Finset ℕ} {q : ℚ} [Fact (¬ IsSquare q)]
    (h : IsRatIdealNormSet T q) : IsRatDiophantineSet T q := h.1

/-- Every element of a rational ideal-norm Diophantine set is the absolute norm of an integral ideal
of $\mathcal{O}_{\mathbb{Q}(\sqrt{q})}$. -/
theorem IsRatIdealNormSet.exists_absNorm {T : Finset ℕ} {q : ℚ} [Fact (¬ IsSquare q)]
    (h : IsRatIdealNormSet T q) {t : ℕ} (ht : t ∈ T) :
    ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ q 0)), Ideal.absNorm I = t := h.2 t ht

/-- At an integer modulus $n \in \mathbb{Z}$, `Finset.IsRatIdealNormSet _ (n : ℚ)` coincides with
`Finset.IsIdealNormSet _ n`. -/
theorem isRatIdealNormSet_intCast {n : ℤ} [Fact (¬ IsSquare n)] {T : Finset ℕ} :
    IsRatIdealNormSet T (n : ℚ) ↔ IsIdealNormSet T n := by
  rw [isRatIdealNormSet_iff, isIdealNormSet_iff, isRatDiophantineSet_intCast]

/-- By quadratic radicand scaling, `IsRatIdealNormSet T (q / c ^ 2)` is equivalent to
`IsRatDiophantineSet T (q / c ^ 2)` together with every $t \in T$ being an integral ideal norm of
$\mathbb{Q}(\sqrt{q})$. -/
theorem isRatIdealNormSet_div_sq_iff {q c : ℚ} [Fact (¬ IsSquare q)]
    (hc : c ≠ 0) {T : Finset ℕ} :
    let _ : Fact (¬ IsSquare (q / c ^ 2)) :=
      ⟨QuadraticAlgebra.not_isSquare_div_sq Fact.out hc⟩
    IsRatIdealNormSet T (q / c ^ 2) ↔
      IsRatDiophantineSet T (q / c ^ 2) ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ q 0)), Ideal.absNorm I = t := by
  intro _
  rw [isRatIdealNormSet_iff]
  exact and_congr_right' (forall₂_congr fun _ _ ↦ QuadraticAlgebra.exists_absNorm_div_sq_iff hc)

/-- Specialization of `Finset.isRatIdealNormSet_div_sq_iff` to $q / 4$: `IsRatIdealNormSet T
(q / 4)` holds if and only if $T$ is a $D(q / 4)$ set whose elements are integral ideal norms of
$\mathbb{Q}(\sqrt{q})$. -/
theorem isRatIdealNormSet_div_four_iff {q : ℚ} [Fact (¬ IsSquare q)] {T : Finset ℕ} :
    IsRatIdealNormSet T (q / 4) ↔
      IsRatDiophantineSet T (q / 4) ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ q 0)), Ideal.absNorm I = t := by
  rw [isRatIdealNormSet_iff]
  exact and_congr_right' (forall₂_congr fun _ _ ↦ QuadraticAlgebra.exists_absNorm_div_four_iff)

end Finset

/-! ### 4. Section 2 — Preliminary Lemmas (`QuadraticAlgebra`) -/

namespace QuadraticAlgebra

/-- For integers $n, t_1, t_2, r$ with $n$ not a square, $t_1 t_2 + n = r^2$ if and only if there
exists an algebraic integer $\alpha \in \mathcal{O}_{\mathbb{Q}(\sqrt{n})}$ of the form
$\alpha = a + \sqrt{n}$ with $a \in \mathbb{Q}$ having trace $-2 r$ and norm $t_1 t_2$. -/
theorem mul_add_eq_sq_iff_exists_ringOfIntegers_ratCoord {n t₁ t₂ r : ℤ} [Fact (¬ IsSquare n)] :
    t₁ * t₂ + n = r ^ 2 ↔
      ∃ α : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0),
        (∃ a : ℚ, (α : QuadraticAlgebra ℚ (n : ℚ) 0) =
          (a : QuadraticAlgebra ℚ (n : ℚ) 0) + QuadraticAlgebra.omega) ∧
        Algebra.trace ℤ (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) α = -2 * r ∧
        Algebra.norm ℤ α = t₁ * t₂ := by
  constructor
  · intro h
    let α : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0) :=
      ((-r : ℤ) : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) +
        NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := n))
    have hα : (α : QuadraticAlgebra ℚ (n : ℚ) 0) =
        ((-r : ℚ) : QuadraticAlgebra ℚ (n : ℚ) 0) + QuadraticAlgebra.omega := by
      simp [α, NumberField.RingOfIntegers.coe_eq_algebraMap]
    refine ⟨α, ⟨-r, hα⟩, ?_, ?_⟩
    · have htr : (Algebra.trace ℤ (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) α : ℚ) =
          ((-2 * r : ℤ) : ℚ) := by
        rw [Algebra.coe_trace_int, hα, Algebra.trace_quadraticAlgebra_apply, trace_def]
        simp
      exact_mod_cast htr
    · have hnm : (Algebra.norm ℤ α : ℚ) = ((t₁ * t₂ : ℤ) : ℚ) := by
        have hq : (t₁ : ℚ) * (t₂ : ℚ) + (n : ℚ) = (r : ℚ) ^ 2 := by exact_mod_cast h
        rw [Algebra.coe_norm_int, hα, Algebra.norm_quadraticAlgebra_apply, norm_def]
        simp
        linear_combination -hq
      exact_mod_cast hnm
  · rintro ⟨α, ⟨a, hα⟩, htr, hnm⟩
    have htr_rat : (Algebra.trace ℤ (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) α : ℚ) = 2 * a := by
      rw [Algebra.coe_trace_int, hα, Algebra.trace_quadraticAlgebra_apply, trace_def]
      simp
    have ha : a = -(r : ℚ) := by
      rw [htr] at htr_rat
      push_cast at htr_rat
      linarith
    have hnm_rat : (Algebra.norm ℤ α : ℚ) = (r : ℚ) ^ 2 - (n : ℚ) := by
      rw [Algebra.coe_norm_int, hα, Algebra.norm_quadraticAlgebra_apply, norm_def, ha]
      simp [sq]
    have heq_rat : (t₁ : ℚ) * (t₂ : ℚ) + (n : ℚ) = (r : ℚ) ^ 2 := by
      rw [hnm] at hnm_rat
      push_cast at hnm_rat
      linarith
    exact_mod_cast heq_rat

/-- For integers $n, t_1, t_2, r$ with $n$ not a square, $t_1 t_2 + n = r^2$ if and only if there
exists an algebraic integer $\alpha \in \mathcal{O}_{\mathbb{Q}(\sqrt{n})}$ of the form
$\alpha = a + \sqrt{n}$ with $a \in \mathbb{Z}$ having trace $-2 r$ and norm $t_1 t_2$. -/
theorem mul_add_eq_sq_iff_exists_ringOfIntegers {n t₁ t₂ r : ℤ} [Fact (¬ IsSquare n)] :
    t₁ * t₂ + n = r ^ 2 ↔
      ∃ α : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0),
        (∃ a : ℤ, (α : QuadraticAlgebra ℚ (n : ℚ) 0) =
          (a : QuadraticAlgebra ℚ (n : ℚ) 0) + QuadraticAlgebra.omega) ∧
        Algebra.trace ℤ (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) α = -2 * r ∧
        Algebra.norm ℤ α = t₁ * t₂ := by
  constructor
  · intro h
    obtain ⟨α, ⟨a, hα⟩, htr, hnm⟩ := mul_add_eq_sq_iff_exists_ringOfIntegers_ratCoord.mp h
    have htr_rat : (Algebra.trace ℤ (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) α : ℚ) = 2 * a := by
      rw [Algebra.coe_trace_int, hα, Algebra.trace_quadraticAlgebra_apply, trace_def]
      simp
    have ha : a = -(r : ℚ) := by
      rw [htr] at htr_rat
      push_cast at htr_rat
      linarith
    refine ⟨α, ⟨-r, ?_⟩, htr, hnm⟩
    simpa [ha] using hα
  · rintro ⟨α, ⟨a, hα⟩, htr, hnm⟩
    exact mul_add_eq_sq_iff_exists_ringOfIntegers_ratCoord.mpr
      ⟨α, ⟨(a : ℚ), by simpa using hα⟩, htr, hnm⟩

/-- If integers $n, t_1, t_2, r$ with $n$ not a square satisfy $t_1 t_2 + n = r^2$, then for every
prime $q \in \mathbb{N}$ dividing $t_1 t_2$, the power $q^{f_q}$ divides $t_1 t_2$, where $f_q$ is
the residue degree of $(q)$ in $\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$. -/
theorem pow_inertiaDegIn_dvd_mul_of_mul_add_eq_sq {n t₁ t₂ r : ℤ} [Fact (¬ IsSquare n)]
    (h : t₁ * t₂ + n = r ^ 2) {q : ℕ} (hq : q.Prime) (hdvd : (q : ℤ) ∣ t₁ * t₂) :
    ((q : ℤ) ^ ((Ideal.span {(q : ℤ)} : Ideal ℤ).inertiaDegIn
      (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)))) ∣ t₁ * t₂ := by
  let K := QuadraticAlgebra ℚ (n : ℚ) 0
  obtain ⟨α, _, _, hnm⟩ := mul_add_eq_sq_iff_exists_ringOfIntegers.mp h
  have hqdvd : q ∣ Ideal.absNorm (Ideal.span {α}) := by
    rw [Ideal.absNorm_span_singleton, hnm]
    exact Int.natCast_dvd.mp hdvd
  obtain ⟨P, hPmax, hPunder, hPdvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hq (Ideal.span {α}) hqdvd
  let _ : P.IsPrime := hPmax.isPrime
  let _ : P.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hPunder.symm⟩
  have hfin : Module.finrank ℚ K = 2 :=
    NumberField.finrank_rat_eq_two minpoly_integralSqrt_omega adjoin_integralSqrt_omega
  let _ : Algebra.IsQuadraticExtension ℚ K := ⟨hfin⟩
  have hinertia : (Ideal.span {(q : ℤ)} : Ideal ℤ).inertiaDegIn (𝓞 K) = P.inertiaDeg ℤ :=
    Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(q : ℤ)}) P (K ≃ₐ[ℚ] K)
  have hnormP : Ideal.absNorm P = q ^ (Ideal.span {(q : ℤ)} : Ideal ℤ).inertiaDegIn (𝓞 K) := by
    rw [hinertia, ← Ideal.pow_inertiaDeg q P]
  have hpow_nat : q ^ (Ideal.span {(q : ℤ)} : Ideal ℤ).inertiaDegIn (𝓞 K) ∣ (t₁ * t₂).natAbs := by
    rw [← hnormP, ← hnm, ← Ideal.absNorm_span_singleton]
    exact map_dvd Ideal.absNorm hPdvd
  exact_mod_cast Int.natCast_dvd.mpr hpow_nat

end QuadraticAlgebra

namespace Finset

/-- The pair $\{1, 5\}$ is a principal-ideal-norm $D(-1)$ Diophantine set in
$\mathbb{Q}(\sqrt{-1})$, witnessed by the principal ideals $(1)$ and $(-2 + \sqrt{-1})$. -/
theorem isPrincipalIdealNormSet_one_five :
    IsPrincipalIdealNormSet ({1, 5} : Finset ℕ) (-(1 : ℕ)) := by
  rw [isPrincipalIdealNormSet_iff, PaperLib.Finset.isDiophantineSet_pair (by omega)]
  refine ⟨⟨by omega, by omega, ⟨2, by norm_num⟩⟩, ?_⟩
  intro t ht
  rcases _root_.Finset.mem_insert.mp ht with rfl | ht
  · exact ⟨Ideal.span {1}, ⟨1, rfl⟩, by rw [Ideal.absNorm_span_singleton, map_one]; rfl⟩
  · rw [_root_.Finset.mem_singleton.mp ht]
    have hsq : (1 : ℤ) * 5 + -(1 : ℕ) = (2 : ℤ) ^ 2 := by norm_num
    obtain ⟨α, _, _, hnm⟩ :=
      QuadraticAlgebra.mul_add_eq_sq_iff_exists_ringOfIntegers.mp hsq
    refine ⟨Ideal.span {α}, ⟨α, rfl⟩, ?_⟩
    rw [Ideal.absNorm_span_singleton, hnm]
    rfl

/-- The pair $\{1, 5\}$ is a principal-ideal-norm $D(-1)$ Diophantine $2$-tuple. -/
theorem isPrincipalIdealNormTuple_one_five :
    IsPrincipalIdealNormTuple ({1, 5} : Finset ℕ) (-(1 : ℕ)) 2 :=
  ⟨isPrincipalIdealNormSet_one_five, by decide⟩

end Finset

end

end Papers.arxiv_2509_06522
