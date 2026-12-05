/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Yan, "On the spectral identities and
   fundamental properties of one-sided Drazin inverses in Banach algebras", arXiv:2504.18995v1,
   https://arxiv.org/abs/2504.18995v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GeneralizedInverse.OneSidedDrazin
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.OneSided
public import Mathlib.Algebra.Group.Center

/-!
# Fundamental Properties of One-Sided (Generalized) Drazin Inverses

Formalization of Sections 1 and 2 of Kai Yan, *"On the spectral identities and fundamental
properties of one-sided Drazin inverses in Banach algebras"* (`arXiv:2504.18995`), under
standard Lean axioms only:

* **Section 1**: Strong $\pi$-regularity, Azumaya's realization (Theorem 1.1,
  `isStronglyPiRegularElem_iff_isDrazinInvertible`), and two-sided coincidence and index equality
  (Proposition 1.4: `isLeftDrazinInvertible_and_isRightDrazinInvertible_iff`,
  `eq_of_isLeftDrazinInverseOf_of_isRightDrazinInverseOf`,
  `leftDrazinIndex_eq_rightDrazinIndex_of_isDrazinInvertible`,
  `isLeftGeneralizedDrazinInvertible_and_isRightGeneralizedDrazinInvertible_iff`,
  `eq_of_isLeftGeneralizedDrazinInverseOf_of_isRightGeneralizedDrazinInverseOf`).
* **Section 2.1**: Left reduced characterization (Proposition 2.1(i),
  `isLeftGeneralizedDrazinInvertible_iff_exists_reduced`, noting the unused parameter
  $j \in \mathbb{Z}$), disproof of the misprinted right condition $a c a = c^2 a$ (at
  $a = 2 \in \mathbb{C}$), and its sharp repair $a c a = a^2 c$
  (`isRightGeneralizedDrazinInvertible_iff_exists_reduced`).
* **Section 2.2**: Intertwining uniqueness $x z = z y$ over rings and normed/Banach algebras
  (Proposition 2.2, Corollary 2.3).
* **Section 2.3**: Double-commutant invariance and one-sided reverse order laws (Theorem 2.4),
  disproof of the right `y * x` claim on $\mathcal{B}((\mathbb{N} \to_b \mathbb{C}) \times
  \mathbb{C})$, and its sharp repair `x * y`.
* **Section 2.4**: One-sided $\pi$-regularity and strong $\pi$-regularity (Theorem 2.6:
  `isLeftDrazinInvertible_iff_isLeftStronglyPiRegularElem`,
  `isRightDrazinInvertible_iff_isRightStronglyPiRegularElem`; Remark 2.7:
  `isLeftDrazinInverseOf_pow_succ_mul`, `isRightDrazinInverseOf_pow_succ_mul`) and Azumaya's
  six-way equivalence (Corollary 2.8, `hasBoundedNilpotency_piRegular_tfae`).

All declarations live inside `namespace Papers.«arxiv-2504.18995»`.
-/

public section

namespace Papers.arxiv_2504_18995

open GeneralizedInverse GeneralizedDrazin
open scoped BoundedContinuousFunction

/-! ### Section 1: Strong $\pi$-Regularity, Theorem 1.1, and Proposition 1.4 -/

section SectionOne

/-- Characterization of strongly $\pi$-regular elements in a ring via stabilization at some
positive exponent $n \ge 1$. -/
theorem isStronglyPiRegularElem_iff_exists_pos {R : Type*} [Ring R] {a : R} :
    IsStronglyPiRegularElem a ↔
      ∃ n : ℕ, 1 ≤ n ∧ (∃ x : R, a ^ n = a ^ (n + 1) * x) ∧
        (∃ y : R, a ^ n = y * a ^ (n + 1)) := by
  rw [isStronglyPiRegularElem_iff]
  constructor
  · rintro ⟨⟨y, p, hy⟩, ⟨x, q, hx⟩⟩
    refine ⟨max p q + 1, by omega, ⟨x, ?_⟩, ⟨y, ?_⟩⟩
    · conv_rhs => rw [show max p q + 1 + 1 = (max p q + 1 - q) + (q + 1) by omega,
        pow_add, mul_assoc, hx, ← pow_add, Nat.sub_add_cancel (by omega)]
    · conv_rhs => rw [show max p q + 1 + 1 = (p + 1) + (max p q + 1 - p) by omega,
        pow_add, ← mul_assoc, hy, ← pow_add, Nat.add_sub_of_le (by omega)]
  · exact fun ⟨n, _, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨⟨y, n, hy.symm⟩, ⟨x, n, hx.symm⟩⟩

/-- Azumaya's characterization of strongly $\pi$-regular elements in a ring: an element $a$ is
strongly $\pi$-regular iff there exist $b$ commuting with $a$ and $n \ge 1$ such that
$a^n = a^{n+1} b$. -/
theorem isStronglyPiRegularElem_iff_exists_commute_pow_eq_pow_succ_mul {R : Type*} [Ring R]
    {a : R} :
    IsStronglyPiRegularElem a ↔
      ∃ b : R, Commute a b ∧ ∃ n : ℕ, 1 ≤ n ∧ a ^ n = a ^ (n + 1) * b := by
  constructor
  · intro ha
    obtain ⟨b, k, hb⟩ := (GeneralizedInverse.isStronglyPiRegularElem_iff_isDrazinInvertible a).mp ha
    exact ⟨b, hb.commute, k + 1, Nat.succ_pos k, (hb.pow_succ_mul_eq_pow (Nat.le_succ k)).symm⟩
  · rintro ⟨b, hc, n, _, hpow⟩
    refine isStronglyPiRegularElem_iff.mpr ⟨⟨b, n, ?_⟩, ⟨b, n, hpow.symm⟩⟩
    rw [(hc.pow_left (n + 1)).symm.eq, ← hpow]

/-- An element of a ring is strongly $\pi$-regular if and only if it is Drazin invertible. -/
theorem isStronglyPiRegularElem_iff_isDrazinInvertible {R : Type*} [Ring R] (a : R) :
    IsStronglyPiRegularElem a ↔ IsDrazinInvertible a :=
  GeneralizedInverse.isStronglyPiRegularElem_iff_isDrazinInvertible a

/-- An element of a semiring (in particular, of a ring or Banach algebra) is both left and right
Drazin invertible if and only if it is Drazin invertible. -/
theorem isLeftDrazinInvertible_and_isRightDrazinInvertible_iff {S : Type*} [Semiring S] {a : S} :
    IsLeftDrazinInvertible a ∧ IsRightDrazinInvertible a ↔ IsDrazinInvertible a :=
  GeneralizedInverse.isLeftDrazinInvertible_and_isRightDrazinInvertible_iff

/-- Uniqueness across one-sided Drazin inverses: any left Drazin inverse $x$ of $a$ equals any
right Drazin inverse $y$ of $a$. -/
theorem eq_of_isLeftDrazinInverseOf_of_isRightDrazinInverseOf {S : Type*} [Semiring S]
    {a x y : S} {j k : ℕ} (hx : IsLeftDrazinInverseOf a x j)
    (hy : IsRightDrazinInverseOf a y k) : x = y :=
  hx.eq_of_isRightDrazinInverseOf hy

/-- For any Drazin-invertible element $a$ of a semiring (in particular, of a ring or Banach
algebra), the left Drazin index equals the right Drazin index. -/
theorem leftDrazinIndex_eq_rightDrazinIndex_of_isDrazinInvertible {S : Type*} [Semiring S]
    {a : S} (ha : IsDrazinInvertible a) : leftDrazinIndex a = rightDrazinIndex a :=
  ha.leftDrazinIndex_eq_rightDrazinIndex

/-- An element of a normed ring (in particular, of a Banach algebra) is both left and right
generalized Drazin invertible if and only if it is generalized Drazin invertible. -/
theorem isLeftGeneralizedDrazinInvertible_and_isRightGeneralizedDrazinInvertible_iff
    {A : Type*} [NormedRing A] {a : A} :
    IsLeftGeneralizedDrazinInvertible a ∧ IsRightGeneralizedDrazinInvertible a ↔
      IsGeneralizedDrazinInvertible a :=
  GeneralizedDrazin.isLeftGeneralizedDrazinInvertible_and_isRightGeneralizedDrazinInvertible_iff

/-- Uniqueness across one-sided generalized Drazin inverses: in a normed ring, any left
generalized Drazin inverse $x$ of $a$ equals any right generalized Drazin inverse $y$ of $a$. -/
theorem eq_of_isLeftGeneralizedDrazinInverseOf_of_isRightGeneralizedDrazinInverseOf
    {A : Type*} [NormedRing A] {a x y : A} (hx : IsLeftGeneralizedDrazinInverseOf a x)
    (hy : IsRightGeneralizedDrazinInverseOf a y) : x = y :=
  hx.eq_of_isRightGeneralizedDrazinInverseOf hy

end SectionOne

/-! ### Section 2.1: Reduced Characterizations and Erratum 1 -/

section PropositionTwoOne

/-- Reduced characterization of left generalized Drazin invertibility in a seminormed ring. -/
theorem isLeftGeneralizedDrazinInvertible_iff_exists_reduced {A : Type*} [SeminormedRing A]
    {a : A} :
    IsLeftGeneralizedDrazinInvertible a ↔
      ∃ b : A, a * b * a = b * a ^ 2 ∧ b * a * b = b ∧ b ^ 2 * a = b ∧
        IsQuasinilpotent (a * b * a - a) :=
  GeneralizedDrazin.isLeftGeneralizedDrazinInvertible_iff_exists_reduced

/-- Non-vacuity witness for the reduced right generalized Drazin characterization:
$2 \in \mathbb{C}$ is right generalized Drazin invertible in the complex Banach algebra
$\mathbb{C}$. -/
theorem isRightGeneralizedDrazinInvertible_two_complex :
    IsRightGeneralizedDrazinInvertible (2 : ℂ) :=
  (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).isGeneralizedDrazinInvertible
    |>.isRightGeneralizedDrazinInvertible

/-- At $a = 2 \in \mathbb{C}$, no $c \in \mathbb{C}$ satisfies the misprinted reduced condition
$2 c \cdot 2 = c^2 \cdot 2$, $c \cdot 2 c = c$, $2 c^2 = c$, and $2 c \cdot 2 - 2$
quasinilpotent. -/
theorem not_exists_erratum_one_reduced_two_complex :
    ¬ ∃ c : ℂ, (2 : ℂ) * c * 2 = c ^ 2 * 2 ∧ c * 2 * c = c ∧ (2 : ℂ) * c ^ 2 = c ∧
      IsQuasinilpotent ((2 : ℂ) * c * 2 - 2) := by
  rintro ⟨c, h1, _, h3, h4⟩
  have hfac : (2 * c - 1) * c = 0 := by linear_combination h3
  rcases mul_eq_zero.mp hfac with hc_half | hc0
  · have hc_val : c = 2⁻¹ := by linear_combination (1 / 2 : ℂ) * sub_eq_zero.mp hc_half
    rw [hc_val] at h1; norm_num at h1
  · rw [hc0] at h4
    have hqn : IsQuasinilpotent (-2 : ℂ) := by simpa using h4
    have hunit := (hqn.smul (-2⁻¹ : ℂ)).isUnit_one_sub
    norm_num at hunit

/-- Disproof of the misprinted right reduced characterization in complex Banach algebras: the
condition $a c a = c^2 a$ fails in general, witnessed by $A = \mathbb{C}$ and $a = 2$. -/
theorem not_prop_2_1_ii_erratum_banach :
    ¬ (∀ (A : Type) [NormedRing A] [CompleteSpace A] [NormedAlgebra ℂ A] (a : A),
      IsRightGeneralizedDrazinInvertible a ↔
        ∃ c : A, a * c * a = c ^ 2 * a ∧ c * a * c = c ∧ a * c ^ 2 = c ∧
          IsQuasinilpotent (a * c * a - a)) := fun h ↦
  not_exists_erratum_one_reduced_two_complex
    ((h ℂ (2 : ℂ)).mp isRightGeneralizedDrazinInvertible_two_complex)

/-- Disproof of the misprinted right reduced characterization in complete normed rings: the
condition $a c a = c^2 a$ fails over complete normed rings, witnessed by $A = \mathbb{C}$ and
$a = 2$. -/
theorem not_prop_2_1_ii_erratum :
    ¬ (∀ (A : Type) [NormedRing A] [CompleteSpace A] (a : A),
      IsRightGeneralizedDrazinInvertible a ↔
        ∃ c : A, a * c * a = c ^ 2 * a ∧ c * a * c = c ∧ a * c ^ 2 = c ∧
          IsQuasinilpotent (a * c * a - a)) := fun h ↦
  not_exists_erratum_one_reduced_two_complex
    ((h ℂ (2 : ℂ)).mp isRightGeneralizedDrazinInvertible_two_complex)

/-- Sharp repair of the reduced characterization of right generalized Drazin invertibility:
replacing $a c a = c^2 a$ with $a c a = a^2 c$ gives an exact characterization. -/
theorem isRightGeneralizedDrazinInvertible_iff_exists_reduced {A : Type*} [SeminormedRing A]
    {a : A} :
    IsRightGeneralizedDrazinInvertible a ↔
      ∃ c : A, a * c * a = a ^ 2 * c ∧ c * a * c = c ∧ a * c ^ 2 = c ∧
        IsQuasinilpotent (a * c * a - a) :=
  GeneralizedDrazin.isRightGeneralizedDrazinInvertible_iff_exists_reduced

end PropositionTwoOne

/-! ### Section 2.2: Intertwining Uniqueness (Proposition 2.2 and Corollary 2.3) -/

section Intertwining

/-- Intertwining property for one-sided Drazin inverses over a general ring (and in particular
in any Banach algebra): if $a z = z b$, $x$ is a left Drazin inverse of $a$, and $y$ is a right
Drazin inverse of $b$, then $x z = z y$. -/
theorem intertwine_leftDrazin_rightDrazin {R : Type*} [Ring R] {a b x y z : R} {j k : ℕ}
    (hx : IsLeftDrazinInverseOf a x j) (hy : IsRightDrazinInverseOf b y k)
    (hz : a * z = z * b) : x * z = z * y := by
  have hpow_z : ∀ n : ℕ, a ^ n * z = z * b ^ n := Nat.rec (by simp) fun n ih ↦ by
    rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc, hz, mul_assoc]
  set n := max j k
  have hx_sq : x ^ 2 * a = x := (isLeftDrazinInverseOf_iff.mp hx).2.1
  have hy_sq : b * y ^ 2 = y := (isRightDrazinInverseOf_iff.mp hy).2.1
  have hxn := (isLeftDrazinInverseOf_iff.mp (hx.mono (le_max_left j k))).2.2
  have hyn := (isRightDrazinInverseOf_iff.mp (hy.mono (le_max_right j k))).2.2
  have hx_eq : x * z = x * a * z * y := by
    have hxpow : x = x ^ (n + 1) * a ^ n :=
      (pow_succ_mul_pow_eq_of_mul_self_left hx_sq n).symm
    calc x * z = x ^ (n + 1) * (z * b ^ n) := by
          conv_lhs => rw [hxpow, mul_assoc, hpow_z n]
      _ = x ^ (n + 1) * (a ^ (n + 1) * z) * y := by
          rw [← hyn, ← mul_assoc z, ← hpow_z (n + 1)]; simp only [mul_assoc]
      _ = x * a * z * y := by
          rw [pow_succ a n]; simp only [mul_assoc]
          rw [← mul_assoc (x ^ (n + 1)), ← hxpow]
  have hy_eq : z * y = x * a * z * y := by
    have hypow : y = b ^ n * y ^ (n + 1) :=
      (pow_mul_pow_succ_eq_of_mul_self_right hy_sq n).symm
    calc z * y = (a ^ n * z) * y ^ (n + 1) := by
          conv_lhs => rw [hypow, ← mul_assoc, ← hpow_z n]
      _ = x * (z * b ^ (n + 1)) * y ^ (n + 1) := by
          rw [← hxn, mul_assoc x, hpow_z (n + 1)]
      _ = x * a * z * y := by
          rw [pow_succ' b n]; simp only [mul_assoc]
          rw [← hypow, ← mul_assoc z b y, ← hz]; simp only [mul_assoc]
  exact hx_eq.trans hy_eq.symm

/-- Intertwining property for one-sided generalized Drazin inverses in a normed ring: if
$a z = z b$, $x$ is a left generalized Drazin inverse of $a$, and $y$ is a right generalized
Drazin inverse of $b$, then $x z = z y$. -/
theorem intertwine_leftGeneralizedDrazin_rightGeneralizedDrazin {A : Type*} [NormedRing A]
    {a b x y z : A} (hx : IsLeftGeneralizedDrazinInverseOf a x)
    (hy : IsRightGeneralizedDrazinInverseOf b y) (hz : a * z = z * b) : x * z = z * y :=
  hx.mul_eq_mul_of_intertwine hy hz

/-- Two-sided algebraic Drazin intertwining: if $a z = z b$, $x$ is a Drazin inverse of $a$,
and $y$ is a Drazin inverse of $b$, then $x z = z y$. -/
theorem intertwine_drazin {R : Type*} [Ring R] {a b x y z : R} {j k : ℕ}
    (hx : IsDrazinInverseOf a x j) (hy : IsDrazinInverseOf b y k) (hz : a * z = z * b) :
    x * z = z * y :=
  intertwine_leftDrazin_rightDrazin
    (isLeftDrazinInverseOf_iff.mpr ⟨by rw [hx.commute.eq, mul_assoc, ← sq],
      by rw [sq, mul_assoc, hx.commute.symm.eq, ← mul_assoc, hx.mul_self],
      hx.mul_pow_succ_eq_pow le_rfl⟩)
    (isRightDrazinInverseOf_iff.mpr
      ⟨by rw [mul_assoc b y b, hy.commute.symm.eq, ← mul_assoc, ← sq],
      by rw [sq, ← mul_assoc, hy.commute.eq, hy.mul_self], hy.pow_succ_mul_eq_pow le_rfl⟩) hz

/-- Two-sided generalized Drazin intertwining: if $a z = z b$, $x$ is a generalized Drazin
inverse of $a$, and $y$ is a generalized Drazin inverse of $b$, then $x z = z y$. -/
theorem intertwine_generalizedDrazin {A : Type*} [NormedRing A] {a b x y z : A}
    (hx : IsGeneralizedDrazinInverseOf a x) (hy : IsGeneralizedDrazinInverseOf b y)
    (hz : a * z = z * b) : x * z = z * y :=
  intertwine_leftGeneralizedDrazin_rightGeneralizedDrazin
    hx.isLeftGeneralizedDrazinInverseOf hy.isRightGeneralizedDrazinInverseOf hz

end Intertwining

/-! ### Section 2.3: Double Commutant, Reverse Order Laws (Theorem 2.4), and Erratum 2 -/

section ReverseOrderLaw

/-- The commutant $\mathrm{comm}(a) = \{x \in M \mid x a = a x\}$. -/
def commutant {M : Type*} [Mul M] (a : M) : Set M := Set.centralizer {a}

/-- Definitional unfolding of `commutant`. -/
theorem commutant_def {M : Type*} [Mul M] (a : M) :
    commutant a = Set.centralizer {a} := by ext x; rfl

/-- Membership characterization for `commutant`. -/
@[simp, grind =] theorem mem_commutant_iff {M : Type*} [Mul M] {a x : M} :
    x ∈ commutant a ↔ Commute a x := by
  simp [commutant, Set.mem_centralizer_iff, Commute, SemiconjBy]

/-- The double commutant $\mathrm{comm}^2(a) = \{x \in M \mid \forall y \in \mathrm{comm}(a),
x y = y x\}$. -/
def doubleCommutant {M : Type*} [Mul M] (a : M) : Set M := Set.centralizer (commutant a)

/-- Definitional unfolding of `doubleCommutant`. -/
theorem doubleCommutant_def {M : Type*} [Mul M] (a : M) :
    doubleCommutant a = Set.centralizer (commutant a) := by ext x; rfl

/-- Membership characterization for `doubleCommutant`. -/
@[simp, grind =] theorem mem_doubleCommutant_iff {M : Type*} [Mul M] {a x : M} :
    x ∈ doubleCommutant a ↔ ∀ y : M, Commute a y → Commute x y := by
  simp [doubleCommutant, Set.mem_centralizer_iff, mem_commutant_iff, Commute, SemiconjBy, eq_comm]

/-- Any element of `doubleCommutant b` commutes with $b$. -/
theorem commute_of_mem_doubleCommutant {M : Type*} [Mul M] {a b : M}
    (h : a ∈ doubleCommutant b) : Commute a b :=
  (mem_doubleCommutant_iff.mp h) b (Commute.refl b)

/-- Duality for `doubleCommutant` under `MulOpposite`. -/
private lemma mulOpposite_mem_doubleCommutant_iff {M : Type*} [Mul M] {a b : M} :
    MulOpposite.op a ∈ doubleCommutant (MulOpposite.op b) ↔ a ∈ doubleCommutant b := by
  simp only [mem_doubleCommutant_iff]
  refine ⟨fun h y hy ↦ MulOpposite.op_injective ?_, fun h y hy ↦ ?_⟩
  · simpa [MulOpposite.op_mul] using (h (MulOpposite.op y) hy.op).eq.symm
  · have hy' : Commute b y.unop := by
      rw [Commute, SemiconjBy]
      exact MulOpposite.op_injective (by simpa [MulOpposite.op_mul] using hy.eq.symm)
    simpa using (h y.unop hy').op

private lemma isQuasinilpotent_mulOpposite_iff {A : Type*} [SeminormedRing A] {a : A} :
    IsQuasinilpotent (MulOpposite.op a) ↔ IsQuasinilpotent a := by
  simp only [isQuasinilpotent_iff_tendsto_norm_pow_rpow, ← MulOpposite.op_pow,
    MulOpposite.norm_op]

private lemma isGeneralizedDrazinInverseOf_mulOpposite_iff {A : Type*} [NormedRing A] {a x : A} :
    IsGeneralizedDrazinInverseOf (MulOpposite.op a) (MulOpposite.op x) ↔
      IsGeneralizedDrazinInverseOf a x := by
  simp only [isGeneralizedDrazinInverseOf_iff, ← MulOpposite.op_pow, ← MulOpposite.op_mul,
    ← MulOpposite.op_sub, isQuasinilpotent_mulOpposite_iff]
  refine ⟨fun ⟨hc, h1, h2⟩ ↦ ?_,
    fun ⟨hc, h1, h2⟩ ↦ ⟨hc.op, by rw [(hc.pow_right 2).eq, h1], by simpa [mul_assoc] using h2⟩⟩
  have hc' : Commute a x := by
    rw [Commute, SemiconjBy]; exact (MulOpposite.op_injective hc.eq).symm
  have h1' : a * x ^ 2 = x := MulOpposite.op_injective h1
  rw [(hc'.pow_right 2).eq] at h1'
  exact ⟨hc', h1', by simpa [mul_assoc] using h2⟩

private lemma isLeftGeneralizedDrazinInverseOf_mulOpposite_iff {A : Type*} [NormedRing A]
    {a y : A} :
    IsLeftGeneralizedDrazinInverseOf (MulOpposite.op a) (MulOpposite.op y) ↔
      IsRightGeneralizedDrazinInverseOf a y := by
  simp only [isLeftGeneralizedDrazinInverseOf_iff, isRightGeneralizedDrazinInverseOf_iff,
    ← MulOpposite.op_pow, ← MulOpposite.op_mul, ← MulOpposite.op_sub,
    isQuasinilpotent_mulOpposite_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by simpa [mul_assoc] using MulOpposite.op_injective h1,
      MulOpposite.op_injective h2, by simpa [mul_assoc] using h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨congrArg MulOpposite.op (by simpa [mul_assoc] using h1),
      congrArg MulOpposite.op h2, by simpa [mul_assoc] using h3⟩⟩

/-- Any Drazin inverse $x$ of $a$ in a ring belongs to $\mathrm{comm}^2(a)$. -/
theorem mem_doubleCommutant_of_isDrazinInverseOf {R : Type*} [Ring R] {a x : R} {k : ℕ}
    (hx : IsDrazinInverseOf a x k) : x ∈ doubleCommutant a :=
  mem_doubleCommutant_iff.mpr fun _ hy ↦ intertwine_drazin hx hx hy.eq

/-- Any generalized Drazin inverse $x$ of $a$ in a normed ring belongs to $\mathrm{comm}^2(a)$. -/
theorem mem_doubleCommutant_of_isGeneralizedDrazinInverseOf {A : Type*} [NormedRing A] {a x : A}
    (hx : IsGeneralizedDrazinInverseOf a x) : x ∈ doubleCommutant a :=
  mem_doubleCommutant_iff.mpr fun _ hy ↦ intertwine_generalizedDrazin hx hx hy.eq

private lemma mul_self_left_of_doubleCommutant {R : Type*} [Ring R] {a b x y : R}
    (hc_ab : Commute a b) (hc_ax : Commute a x) (hc_xb : Commute x b)
    (hy1 : b * y * b = y * b ^ 2) (hc_ayb : Commute a (y * b)) :
    (a * b) * (y * x) * (a * b) = (y * x) * (a * b) ^ 2 := by
  calc (a * b) * (y * x) * (a * b)
      = a * (b * y * b) * (x * a) := by
        simp only [mul_assoc]
        rw [hc_ab.eq, ← mul_assoc x b a, hc_xb.eq]; simp only [mul_assoc]
    _ = y * (b * (a * (b * (x * a)))) := by
        rw [hy1, sq b, ← mul_assoc y b b, ← mul_assoc a (y * b) b, hc_ayb.eq]
        simp only [mul_assoc]
    _ = y * (x * (b * (a * (b * a)))) := by
        rw [← mul_assoc b x a, hc_xb.symm.eq, mul_assoc x, ← mul_assoc a x, hc_ax.eq,
          mul_assoc x, ← mul_assoc b x, hc_xb.symm.eq]; simp only [mul_assoc]
    _ = (y * x) * (a * b) ^ 2 := by
        rw [← mul_assoc b a, hc_ab.symm.eq, ← sq (a * b), ← mul_assoc]

private lemma sq_mul_of_doubleCommutant {R : Type*} [Ring R] {a b x y : R}
    (hc_ab : Commute a b) (hc_xb : Commute x b) (hc_xyb : Commute x (y * b))
    (hxsq : x ^ 2 * a = x) (hysq : y ^ 2 * b = y) :
    (y * x) ^ 2 * (a * b) = y * x := by
  calc (y * x) ^ 2 * (a * b)
      = y * (x * ((y * b) * (x * a))) := by
        rw [sq]; simp only [mul_assoc]
        rw [hc_ab.eq, ← mul_assoc x b a, hc_xb.eq]; simp only [mul_assoc]
    _ = (y ^ 2 * b) * (x ^ 2 * a) := by
        rw [← mul_assoc x (y * b), hc_xyb.eq, mul_assoc (y * b), ← mul_assoc y (y * b),
          ← mul_assoc y y b, ← sq y, ← mul_assoc x x a, ← sq x]
    _ = y * x := by rw [hysq, hxsq]

/-- Reverse order law for left Drazin inverses under double-commutant hypothesis: if
$a \in \mathrm{comm}^2(b)$, $x$ is a Drazin inverse of $a$ of index $j$, and $y$ is a left
Drazin inverse of $b$ of index $k$, then $y x$ is a left Drazin inverse of $a b$ of index
$\max(j, k)$. -/
theorem isLeftDrazinInverseOf_mul_of_mem_doubleCommutant {R : Type*} [Ring R] {a b x y : R}
    {j k : ℕ} (hab : a ∈ doubleCommutant b) (hx : IsDrazinInverseOf a x j)
    (hy : IsLeftDrazinInverseOf b y k) :
    IsLeftDrazinInverseOf (a * b) (y * x) (max j k) := by
  have hy_spec := isLeftDrazinInverseOf_iff.mp hy
  have hc_ab : Commute a b := commute_of_mem_doubleCommutant hab
  have hc_b_yb : Commute b (y * b) := by
    rw [Commute, SemiconjBy, ← mul_assoc, hy_spec.1, sq, mul_assoc]
  have hc_a_yb : Commute a (y * b) := (mem_doubleCommutant_iff.mp hab) (y * b) hc_b_yb
  have hx_dc : x ∈ doubleCommutant a := mem_doubleCommutant_of_isDrazinInverseOf hx
  have hc_xb : Commute x b := (mem_doubleCommutant_iff.mp hx_dc) b hc_ab
  have hc_x_yb : Commute x (y * b) := (mem_doubleCommutant_iff.mp hx_dc) (y * b) hc_a_yb
  have hxsq : x ^ 2 * a = x := by rw [sq, mul_assoc, hx.commute.symm.eq, ← mul_assoc, hx.mul_self]
  refine isLeftDrazinInverseOf_iff.mpr
    ⟨mul_self_left_of_doubleCommutant hc_ab hx.commute hc_xb hy_spec.1 hc_a_yb,
     sq_mul_of_doubleCommutant hc_ab hc_xb hc_x_yb hxsq hy_spec.2.1, ?_⟩
  set m := max j k
  have hxm : x * a ^ (m + 1) = a ^ m := hx.mul_pow_succ_eq_pow (le_max_left j k)
  have hym : y * b ^ (m + 1) = b ^ m :=
    (isLeftDrazinInverseOf_iff.mp (hy.mono (le_max_right j k))).2.2
  calc (y * x) * (a * b) ^ (m + 1)
      = y * ((x * a ^ (m + 1)) * b ^ (m + 1)) := by rw [hc_ab.mul_pow]; simp only [mul_assoc]
    _ = y * b ^ (m + 1) * a ^ m := by
        rw [hxm, (hc_ab.pow_pow m (m + 1)).eq]; simp only [mul_assoc]
    _ = (a * b) ^ m := by rw [hym, hc_ab.mul_pow, (hc_ab.pow_pow m m).eq]

/-- If $a \in \mathrm{comm}^2(b)$, $a$ is Drazin invertible, and $b$ is left Drazin invertible,
then $a b$ is left Drazin invertible. -/
theorem isLeftDrazinInvertible_mul_of_mem_doubleCommutant {R : Type*} [Ring R] {a b : R}
    (hab : a ∈ doubleCommutant b) (ha : IsDrazinInvertible a) (hb : IsLeftDrazinInvertible b) :
    IsLeftDrazinInvertible (a * b) :=
  let ⟨_, _, hx⟩ := isDrazinInvertible_iff.mp ha
  let ⟨_, _, hy⟩ := isLeftDrazinInvertible_iff.mp hb
  isLeftDrazinInvertible_iff.mpr
    ⟨_, _, isLeftDrazinInverseOf_mul_of_mem_doubleCommutant hab hx hy⟩

/-- Reverse order law for left generalized Drazin inverses under double-commutant hypothesis:
in a normed ring, if $a \in \mathrm{comm}^2(b)$, $x$ is a generalized Drazin inverse of $a$, and
$y$ is a left generalized Drazin inverse of $b$, then $y x$ is a left generalized Drazin inverse
of $a b$. -/
theorem isLeftGeneralizedDrazinInverseOf_mul_of_mem_doubleCommutant {A : Type*} [NormedRing A]
    {a b x y : A} (hab : a ∈ doubleCommutant b) (hx : IsGeneralizedDrazinInverseOf a x)
    (hy : IsLeftGeneralizedDrazinInverseOf b y) :
    IsLeftGeneralizedDrazinInverseOf (a * b) (y * x) := by
  have hc_ab : Commute a b := commute_of_mem_doubleCommutant hab
  have hc_b_yb : Commute b (y * b) := by
    rw [Commute, SemiconjBy, ← mul_assoc, hy.mul_self_left, sq, mul_assoc]
  have hc_a_yb : Commute a (y * b) := (mem_doubleCommutant_iff.mp hab) (y * b) hc_b_yb
  have hx_dc : x ∈ doubleCommutant a := mem_doubleCommutant_of_isGeneralizedDrazinInverseOf hx
  have hc_xb : Commute x b := (mem_doubleCommutant_iff.mp hx_dc) b hc_ab
  have hc_x_yb : Commute x (y * b) := (mem_doubleCommutant_iff.mp hx_dc) (y * b) hc_a_yb
  have h1 := mul_self_left_of_doubleCommutant hc_ab hx.commute hc_xb hy.mul_self_left hc_a_yb
  have h2 := sq_mul_of_doubleCommutant hc_ab hc_xb hc_x_yb hx.sq_mul hy.sq_mul
  have h3 : IsQuasinilpotent ((a * b) * (y * x) * (a * b) - a * b) := by
    have hc_b_ybb : Commute b (y * b ^ 2) := by
      rw [sq b, ← mul_assoc]; exact hc_b_yb.mul_right (Commute.refl b)
    have hc_a_ybb : Commute a (y * b ^ 2) := (mem_doubleCommutant_iff.mp hab) (y * b ^ 2) hc_b_ybb
    have hc_x_ybb : Commute x (y * b ^ 2) :=
      (mem_doubleCommutant_iff.mp hx_dc) (y * b ^ 2) hc_a_ybb
    let p₁ : A := a - a ^ 2 * x
    let q₁ : A := b - y * b ^ 2
    let r₁ : A := a ^ 2 * x
    let s₁ : A := y * b ^ 2
    have hp₁_qn : IsQuasinilpotent p₁ := hx.isQuasinilpotent_sub_sq_mul
    have hq₁_qn : IsQuasinilpotent q₁ := by
      simpa [q₁, hy.mul_self_left, neg_sub] using hy.isQuasinilpotent.neg
    have hc_aq : Commute a q₁ := hc_ab.sub_right hc_a_ybb
    have hc_xq : Commute x q₁ := (mem_doubleCommutant_iff.mp hx_dc) q₁ hc_aq
    have hc_pq : Commute p₁ q₁ := hc_aq.sub_left ((hc_aq.pow_left 2).mul_left hc_xq)
    have hc_rq : Commute r₁ q₁ := (hc_aq.pow_left 2).mul_left hc_xq
    have hc_ps : Commute p₁ s₁ := hc_a_ybb.sub_left ((hc_a_ybb.pow_left 2).mul_left hc_x_ybb)
    have hc_rs : Commute r₁ s₁ := (hc_a_ybb.pow_left 2).mul_left hc_x_ybb
    have hc_pr : Commute p₁ r₁ :=
      (((Commute.refl a).pow_right 2).mul_right hx.commute).sub_left (Commute.refl r₁)
    have hc_qs : Commute q₁ s₁ := hc_b_ybb.sub_left (Commute.refl s₁)
    have hsum_qn : IsQuasinilpotent (p₁ * q₁ + r₁ * q₁ + s₁ * p₁) :=
      (((hc_ps.mul_right (Commute.refl p₁)).mul_left (hc_qs.mul_right hc_pq.symm)).add_left
        ((hc_rs.mul_right hc_pr.symm).mul_left (hc_qs.mul_right hc_pq.symm))).isQuasinilpotent_add
        (((hc_pr.mul_right hc_pq).mul_left
          (hc_rq.symm.mul_right (Commute.refl q₁))).isQuasinilpotent_add
          (hc_pq.isQuasinilpotent_mul_left hp₁_qn) (hc_rq.isQuasinilpotent_mul_right hq₁_qn))
        (hc_ps.symm.isQuasinilpotent_mul_right hp₁_qn)
    have hexpand : p₁ * q₁ + r₁ * q₁ + s₁ * p₁ = a * b - (y * x) * (a * b) ^ 2 := by
      have hcomm_xab : x * (a * b) ^ 2 = (a * b) ^ 2 * x :=
        ((hx.commute.symm.mul_right hc_xb).pow_right 2).eq
      calc p₁ * q₁ + r₁ * q₁ + s₁ * p₁
          = a * (b - y * b ^ 2) + (y * b ^ 2) * (a - a ^ 2 * x) := by
            rw [← add_mul, show p₁ + r₁ = a by simp [p₁, r₁]]
        _ = a * b - a * (y * b ^ 2) + ((y * b ^ 2) * a - y * (b ^ 2 * a ^ 2) * x) := by
            rw [mul_sub, mul_sub]; simp only [mul_assoc]
        _ = a * b - y * ((a * b) ^ 2 * x) := by
            rw [hc_a_ybb.eq, sub_add_sub_cancel, hc_ab.mul_pow, (hc_ab.pow_pow 2 2).eq,
              mul_assoc y]
        _ = a * b - (y * x) * (a * b) ^ 2 := by rw [← hcomm_xab, mul_assoc]
    have hneg : (a * b) * (y * x) * (a * b) - a * b = -(p₁ * q₁ + r₁ * q₁ + s₁ * p₁) := by
      rw [h1, hexpand, neg_sub]
    exact hneg ▸ hsum_qn.neg
  exact isLeftGeneralizedDrazinInverseOf_iff.mpr ⟨h1, h2, h3⟩

/-- If $a \in \mathrm{comm}^2(b)$, $a$ is generalized Drazin invertible, and $b$ is left
generalized Drazin invertible, then $a b$ is left generalized Drazin invertible. -/
theorem isLeftGeneralizedDrazinInvertible_mul_of_mem_doubleCommutant {A : Type*} [NormedRing A]
    {a b : A} (hab : a ∈ doubleCommutant b) (ha : IsGeneralizedDrazinInvertible a)
    (hb : IsLeftGeneralizedDrazinInvertible b) :
    IsLeftGeneralizedDrazinInvertible (a * b) :=
  let ⟨_, hx⟩ := isGeneralizedDrazinInvertible_iff.mp ha
  let ⟨_, hy⟩ := isLeftGeneralizedDrazinInvertible_iff.mp hb
  isLeftGeneralizedDrazinInvertible_iff.mpr
    ⟨_, isLeftGeneralizedDrazinInverseOf_mul_of_mem_doubleCommutant hab hx hy⟩

/-- Sharp repair of the right reverse order law for Drazin inverses: replacing $y x$ with
$x y$, if $a \in \mathrm{comm}^2(b)$, $x$ is a Drazin inverse of $a$ of index $j$, and $y$ is a
right Drazin inverse of $b$ of index $k$, then $x y$ is a right Drazin inverse of $a b$ of
index $\max(j, k)$. -/
theorem isRightDrazinInverseOf_mul_of_mem_doubleCommutant {R : Type*} [Ring R] {a b x y : R}
    {j k : ℕ} (hab : a ∈ doubleCommutant b) (hx : IsDrazinInverseOf a x j)
    (hy : IsRightDrazinInverseOf b y k) :
    IsRightDrazinInverseOf (a * b) (x * y) (max j k) := by
  have hx_op : IsDrazinInverseOf (MulOpposite.op a) (MulOpposite.op x) j :=
    isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hx.commute.op,
      by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, hx.mul_self],
      by rw [← MulOpposite.op_pow, ← MulOpposite.op_pow, ← MulOpposite.op_mul,
        hx.mul_pow_succ_eq_pow le_rfl]⟩
  have hL := isLeftDrazinInverseOf_mul_of_mem_doubleCommutant
    (mulOpposite_mem_doubleCommutant_iff.mpr hab) hx_op
    (isLeftDrazinInverseOf_mulOpposite_iff.mpr hy)
  rw [(by rw [← MulOpposite.op_mul, (commute_of_mem_doubleCommutant hab).eq] :
      MulOpposite.op a * MulOpposite.op b = MulOpposite.op (a * b)),
    ← MulOpposite.op_mul x y] at hL
  exact isLeftDrazinInverseOf_mulOpposite_iff.mp hL

/-- If $a \in \mathrm{comm}^2(b)$, $a$ is Drazin invertible, and $b$ is right Drazin invertible,
then $a b$ is right Drazin invertible. -/
theorem isRightDrazinInvertible_mul_of_mem_doubleCommutant {R : Type*} [Ring R] {a b : R}
    (hab : a ∈ doubleCommutant b) (ha : IsDrazinInvertible a) (hb : IsRightDrazinInvertible b) :
    IsRightDrazinInvertible (a * b) :=
  let ⟨_, _, hx⟩ := isDrazinInvertible_iff.mp ha
  let ⟨_, _, hy⟩ := isRightDrazinInvertible_iff.mp hb
  isRightDrazinInvertible_iff.mpr
    ⟨_, _, isRightDrazinInverseOf_mul_of_mem_doubleCommutant hab hx hy⟩

/-- Sharp repair of the right reverse order law for generalized Drazin inverses: replacing
$y x$ with $x y$, if $a \in \mathrm{comm}^2(b)$, $x$ is a generalized Drazin inverse of $a$, and
$y$ is a right generalized Drazin inverse of $b$, then $x y$ is a right generalized Drazin
inverse of $a b$. -/
theorem isRightGeneralizedDrazinInverseOf_mul_of_mem_doubleCommutant {A : Type*} [NormedRing A]
    {a b x y : A} (hab : a ∈ doubleCommutant b) (hx : IsGeneralizedDrazinInverseOf a x)
    (hy : IsRightGeneralizedDrazinInverseOf b y) :
    IsRightGeneralizedDrazinInverseOf (a * b) (x * y) := by
  have hL := isLeftGeneralizedDrazinInverseOf_mul_of_mem_doubleCommutant
    (mulOpposite_mem_doubleCommutant_iff.mpr hab)
    (isGeneralizedDrazinInverseOf_mulOpposite_iff.mpr hx)
    (isLeftGeneralizedDrazinInverseOf_mulOpposite_iff.mpr hy)
  rw [(by rw [← MulOpposite.op_mul, (commute_of_mem_doubleCommutant hab).eq] :
      MulOpposite.op a * MulOpposite.op b = MulOpposite.op (a * b)),
    ← MulOpposite.op_mul x y] at hL
  exact isLeftGeneralizedDrazinInverseOf_mulOpposite_iff.mp hL

/-- If $a \in \mathrm{comm}^2(b)$, $a$ is generalized Drazin invertible, and $b$ is right
generalized Drazin invertible, then $a b$ is right generalized Drazin invertible. -/
theorem isRightGeneralizedDrazinInvertible_mul_of_mem_doubleCommutant {A : Type*} [NormedRing A]
    {a b : A} (hab : a ∈ doubleCommutant b) (ha : IsGeneralizedDrazinInvertible a)
    (hb : IsRightGeneralizedDrazinInvertible b) :
    IsRightGeneralizedDrazinInvertible (a * b) :=
  let ⟨_, hx⟩ := isGeneralizedDrazinInvertible_iff.mp ha
  let ⟨_, hy⟩ := isRightGeneralizedDrazinInvertible_iff.mp hb
  isRightGeneralizedDrazinInvertible_iff.mpr
    ⟨_, isRightGeneralizedDrazinInverseOf_mul_of_mem_doubleCommutant hab hx hy⟩

/-! #### Erratum 2 Disproof on $\mathcal{B}((\mathbb{N} \to_b \mathbb{C}) \times \mathbb{C})$ -/

private noncomputable def mkNatBCF (f : ℕ → ℂ) (C : ℝ) (hf : ∀ n, ‖f n‖ ≤ C) : ℕ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (2 * C) fun n m ↦ by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hf n) (hf m)).trans_eq (two_mul C).symm)

/-- Unilateral left shift $L : (\mathbb{N} \to_b \mathbb{C}) \to_L (\mathbb{N} \to_b \mathbb{C})$
sending $f \mapsto (n \mapsto f(n+1))$. -/
noncomputable def natBCFLeftShift : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkNatBCF (fun n ↦ f (n + 1)) ‖f‖ fun n ↦
        BoundedContinuousFunction.norm_coe_le_norm f (n + 1)
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
    1 fun f ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun n ↦
        BoundedContinuousFunction.norm_coe_le_norm f (n + 1)

/-- Evaluation of `natBCFLeftShift`. -/
@[simp, grind =] theorem natBCFLeftShift_apply (f : ℕ →ᵇ ℂ) (n : ℕ) :
    natBCFLeftShift f n = f (n + 1) := by rfl

private lemma natBCFRightShift_bound (f : ℕ →ᵇ ℂ) :
    ∀ k : ℕ, ‖match k with | 0 => (0 : ℂ) | k + 1 => f k‖ ≤ ‖f‖
  | 0 => by simp [norm_nonneg]
  | k + 1 => BoundedContinuousFunction.norm_coe_le_norm f k

/-- Unilateral right shift $R : (\mathbb{N} \to_b \mathbb{C}) \to_L (\mathbb{N} \to_b \mathbb{C})$
sending $f \mapsto (0 \mapsto 0,\, n+1 \mapsto f(n))$. -/
noncomputable def natBCFRightShift : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkNatBCF _ ‖f‖ (natBCFRightShift_bound f)
      map_add' := fun _ _ ↦ by ext (_ | n) <;> simp [mkNatBCF]
      map_smul' := fun _ _ ↦ by ext (_ | n) <;> simp [mkNatBCF] }
    1 fun f ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (natBCFRightShift_bound f)

/-- Evaluation of `natBCFRightShift` at $0$. -/
@[simp, grind =] theorem natBCFRightShift_apply_zero (f : ℕ →ᵇ ℂ) :
    natBCFRightShift f 0 = 0 := by rfl

/-- Evaluation of `natBCFRightShift` at $n + 1$. -/
@[simp, grind =] theorem natBCFRightShift_apply_succ (f : ℕ →ᵇ ℂ) (n : ℕ) :
    natBCFRightShift f (n + 1) = f n := by rfl

/-- The standard basis vector $e_0 \in \mathbb{N} \to_b \mathbb{C}$. -/
noncomputable def natBCFE0 : ℕ →ᵇ ℂ :=
  mkNatBCF (fun n ↦ if n = 0 then (1 : ℂ) else 0) 1 fun k ↦ by split_ifs <;> simp

/-- Evaluation of `natBCFE0` at $0$. -/
@[simp, grind =] theorem natBCFE0_apply_zero : natBCFE0 0 = 1 := by rfl

/-- Evaluation of `natBCFE0` at $n + 1$. -/
@[simp, grind =] theorem natBCFE0_apply_succ (n : ℕ) : natBCFE0 (n + 1) = 0 := by rfl

section
open ContinuousLinearMap (inl inr fst snd)

/-- The coordinate projection $(f, z) \mapsto (0, z)$ on
$(\mathbb{N} \to_b \mathbb{C}) \times \mathbb{C}$. -/
noncomputable def erratumTwoA : ((ℕ →ᵇ ℂ) × ℂ) →L[ℂ] ((ℕ →ᵇ ℂ) × ℂ) :=
  (inr ℂ (ℕ →ᵇ ℂ) ℂ).comp (snd ℂ (ℕ →ᵇ ℂ) ℂ)

/-- Definitional unfolding of `erratumTwoA`. -/
theorem erratumTwoA_def :
    erratumTwoA = (inr ℂ (ℕ →ᵇ ℂ) ℂ).comp (snd ℂ (ℕ →ᵇ ℂ) ℂ) := by rfl

/-- Evaluation of `erratumTwoA`. -/
@[simp, grind =] theorem erratumTwoA_apply (p : (ℕ →ᵇ ℂ) × ℂ) : erratumTwoA p = (0, p.2) := by rfl

/-- The operator $(f, z) \mapsto (L f, 2 z)$ on $(\mathbb{N} \to_b \mathbb{C}) \times
\mathbb{C}$. -/
noncomputable def erratumTwoB : ((ℕ →ᵇ ℂ) × ℂ) →L[ℂ] ((ℕ →ᵇ ℂ) × ℂ) :=
  (inl ℂ (ℕ →ᵇ ℂ) ℂ).comp (natBCFLeftShift.comp (fst ℂ (ℕ →ᵇ ℂ) ℂ)) +
    (inr ℂ (ℕ →ᵇ ℂ) ℂ).comp ((2 : ℂ) • snd ℂ (ℕ →ᵇ ℂ) ℂ)

/-- Definitional unfolding of `erratumTwoB`. -/
theorem erratumTwoB_def :
    erratumTwoB =
      (inl ℂ (ℕ →ᵇ ℂ) ℂ).comp (natBCFLeftShift.comp (fst ℂ (ℕ →ᵇ ℂ) ℂ)) +
        (inr ℂ (ℕ →ᵇ ℂ) ℂ).comp ((2 : ℂ) • snd ℂ (ℕ →ᵇ ℂ) ℂ) := by rfl

/-- Evaluation of `erratumTwoB`. -/
@[simp, grind =] theorem erratumTwoB_apply (p : (ℕ →ᵇ ℂ) × ℂ) :
    erratumTwoB p = (natBCFLeftShift p.1, 2 * p.2) := by simp [erratumTwoB_def]

/-- The upper-triangular right inverse $(f, z) \mapsto (R f + z e_0, 2^{-1} z)$ on
$(\mathbb{N} \to_b \mathbb{C}) \times \mathbb{C}$. -/
noncomputable def erratumTwoY : ((ℕ →ᵇ ℂ) × ℂ) →L[ℂ] ((ℕ →ᵇ ℂ) × ℂ) :=
  (inl ℂ (ℕ →ᵇ ℂ) ℂ).comp
      (natBCFRightShift.comp (fst ℂ (ℕ →ᵇ ℂ) ℂ) + (snd ℂ (ℕ →ᵇ ℂ) ℂ).smulRight natBCFE0) +
    (inr ℂ (ℕ →ᵇ ℂ) ℂ).comp ((2⁻¹ : ℂ) • snd ℂ (ℕ →ᵇ ℂ) ℂ)

/-- Definitional unfolding of `erratumTwoY`. -/
theorem erratumTwoY_def :
    erratumTwoY =
      (inl ℂ (ℕ →ᵇ ℂ) ℂ).comp
          (natBCFRightShift.comp (fst ℂ (ℕ →ᵇ ℂ) ℂ) + (snd ℂ (ℕ →ᵇ ℂ) ℂ).smulRight natBCFE0) +
        (inr ℂ (ℕ →ᵇ ℂ) ℂ).comp ((2⁻¹ : ℂ) • snd ℂ (ℕ →ᵇ ℂ) ℂ) := by rfl

/-- Evaluation of `erratumTwoY`. -/
@[simp, grind =] theorem erratumTwoY_apply (p : (ℕ →ᵇ ℂ) × ℂ) :
    erratumTwoY p = (natBCFRightShift p.1 + p.2 • natBCFE0, 2⁻¹ * p.2) := by
  simp [erratumTwoY_def]

end

private lemma norm_natBCFLeftShift_pow_le : ∀ (n : ℕ) (f : ℕ →ᵇ ℂ),
    ‖(natBCFLeftShift ^ n) f‖ ≤ ‖f‖ := by
  intro n; induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f; rw [pow_succ, _root_.mul_apply_eq_comp]
    exact (ih (natBCFLeftShift f)).trans
      ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun k ↦
        BoundedContinuousFunction.norm_coe_le_norm f (k + 1))

private lemma eq_zero_of_two_pow_mul_norm_le {x : ℂ} {C : ℝ}
    (h : ∀ n : ℕ, (2 : ℝ) ^ n * ‖x‖ ≤ C) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖x‖) one_lt_two
  exact (not_lt_of_ge (h n)) ((div_lt_iff₀ (norm_pos_iff.mpr hx)).mp hn)

/-- `erratumTwoA` lies in $\mathrm{comm}^2(\mathrm{erratumTwoB})$. -/
theorem erratumTwoA_mem_doubleCommutant_erratumTwoB :
    erratumTwoA ∈ doubleCommutant erratumTwoB := by
  refine mem_doubleCommutant_iff.mpr fun c hc ↦ ?_
  have hbc : ∀ p : (ℕ →ᵇ ℂ) × ℂ, erratumTwoB (c p) = c (erratumTwoB p) := fun p ↦ by
    simpa [_root_.mul_apply_eq_comp] using DFunLike.congr_fun hc.eq p
  have hc01 : (c (0, 1)).1 = 0 := by
    set g := (c (0, 1)).1
    have hshift : natBCFLeftShift g = (2 : ℂ) • g := by
      have hbc01 := hbc (0, 1)
      have h02 : erratumTwoB (0, (1 : ℂ)) = (2 : ℂ) • (0, (1 : ℂ)) := by ext <;> simp
      rw [h02, map_smul, erratumTwoB_apply] at hbc01
      simpa [g] using congrArg Prod.fst hbc01
    have hg_pow : ∀ n : ℕ, g n = (2 : ℂ) ^ n * g 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := congrFun (congrArg DFunLike.coe hshift) n
        simp only [natBCFLeftShift_apply, smul_apply, smul_eq_mul] at hstep
        rw [hstep, ih, pow_succ']; ring
    have hg0 : g 0 = 0 := eq_zero_of_two_pow_mul_norm_le (C := ‖g‖) fun n ↦ by
      have hle := BoundedContinuousFunction.norm_coe_le_norm g n
      rwa [hg_pow n, norm_mul, norm_pow, Complex.norm_ofNat] at hle
    ext n; simp [hg_pow n, hg0]
  have hcf0 : ∀ f : ℕ →ᵇ ℂ, (c (f, 0)).2 = 0 := by
    intro f
    have hstep : ∀ g : ℕ →ᵇ ℂ, (c (natBCFLeftShift g, 0)).2 = 2 * (c (g, 0)).2 := fun g ↦ by
      simpa using (congrArg Prod.snd (hbc (g, 0))).symm
    have hpow : ∀ n : ℕ, (c ((natBCFLeftShift ^ n) f, 0)).2 = (2 : ℂ) ^ n * (c (f, 0)).2 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', _root_.mul_apply_eq_comp, hstep ((natBCFLeftShift ^ n) f), ih,
          pow_succ', mul_assoc]
    refine eq_zero_of_two_pow_mul_norm_le (C := ‖c‖ * ‖f‖) fun n ↦ ?_
    calc (2 : ℝ) ^ n * ‖(c (f, 0)).2‖
        = ‖(2 : ℂ) ^ n * (c (f, 0)).2‖ := by rw [norm_mul, norm_pow, Complex.norm_ofNat]
      _ = ‖(c ((natBCFLeftShift ^ n) f, 0)).2‖ := by rw [← hpow n]
      _ ≤ ‖c ((natBCFLeftShift ^ n) f, 0)‖ := norm_snd_le _
      _ ≤ ‖c‖ * ‖((natBCFLeftShift ^ n) f, (0 : ℂ))‖ := c.le_opNorm _
      _ = ‖c‖ * ‖(natBCFLeftShift ^ n) f‖ := by simp [Prod.norm_def]
      _ ≤ ‖c‖ * ‖f‖ := mul_le_mul_of_nonneg_left (norm_natBCFLeftShift_pow_le n f) (norm_nonneg c)
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have h0p : ((0 : ℕ →ᵇ ℂ), p.2) = p.2 • ((0 : ℕ →ᵇ ℂ), (1 : ℂ)) := by ext <;> simp
  have hp : p = (p.1, (0 : ℂ)) + p.2 • ((0 : ℕ →ᵇ ℂ), (1 : ℂ)) := by ext <;> simp
  rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, erratumTwoA_apply, erratumTwoA_apply,
    h0p, map_smul]
  refine Prod.ext (by simp [hc01]) ?_
  conv_lhs => rw [hp]
  rw [map_add, map_smul, Prod.snd_add, hcf0 p.1, zero_add]

/-- `erratumTwoA` is its own Drazin inverse of index $1$. -/
theorem isDrazinInverseOf_erratumTwoA : IsDrazinInverseOf erratumTwoA erratumTwoA 1 := by
  refine IsIdempotentElem.isDrazinInverseOf_self ?_
  exact ContinuousLinearMap.ext fun p ↦ by simp [_root_.mul_apply_eq_comp]

/-- `erratumTwoA` is its own generalized Drazin inverse. -/
theorem isGeneralizedDrazinInverseOf_erratumTwoA :
    IsGeneralizedDrazinInverseOf erratumTwoA erratumTwoA :=
  isDrazinInverseOf_erratumTwoA.isGeneralizedDrazinInverseOf

/-- `erratumTwoB * erratumTwoY = 1`. -/
theorem erratumTwoB_mul_erratumTwoY : erratumTwoB * erratumTwoY = 1 := by
  refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
  · ext n; simp [_root_.mul_apply_eq_comp]
  · simp [_root_.mul_apply_eq_comp]

/-- `erratumTwoY` is a right Drazin inverse of `erratumTwoB` of index $0$. -/
theorem isRightDrazinInverseOf_erratumTwoB_erratumTwoY :
    IsRightDrazinInverseOf erratumTwoB erratumTwoY 0 := by
  refine isRightDrazinInverseOf_iff.mpr ⟨?_, ?_, by simp [erratumTwoB_mul_erratumTwoY]⟩
  · rw [erratumTwoB_mul_erratumTwoY, one_mul, sq, mul_assoc,
      erratumTwoB_mul_erratumTwoY, mul_one]
  · rw [sq, ← mul_assoc, erratumTwoB_mul_erratumTwoY, one_mul]

/-- `erratumTwoY` is a right generalized Drazin inverse of `erratumTwoB`. -/
theorem isRightGeneralizedDrazinInverseOf_erratumTwoB_erratumTwoY :
    IsRightGeneralizedDrazinInverseOf erratumTwoB erratumTwoY := by
  have ⟨h1, h2, _⟩ := isRightDrazinInverseOf_iff.mp isRightDrazinInverseOf_erratumTwoB_erratumTwoY
  exact isRightGeneralizedDrazinInverseOf_iff.mpr ⟨h1, h2, by simp [erratumTwoB_mul_erratumTwoY]⟩

/-- For the operator counterexample, `(a * b) * (y * x)^2 ≠ y * x`. -/
theorem erratumTwo_counterexample_mul_sq_ne :
    (erratumTwoA * erratumTwoB) * (erratumTwoY * erratumTwoA) ^ 2 ≠
      erratumTwoY * erratumTwoA := by
  intro h
  have h0 := congrArg (fun T : ((ℕ →ᵇ ℂ) × ℂ) →L[ℂ] ((ℕ →ᵇ ℂ) × ℂ) ↦ (T (0, 1)).1 0) h
  simp [sq, _root_.mul_apply_eq_comp] at h0

/-- Disproof of the reversed-order `y * x` claim for right Drazin inverses under
$a \in \mathrm{comm}^2(b)$ in complex Banach algebras. -/
theorem not_thm_2_4_i_right_erratum :
    ¬ (∀ (A : Type) [NormedRing A] [CompleteSpace A] [NormedAlgebra ℂ A] (a b x y : A) (j k : ℕ),
      a ∈ doubleCommutant b → IsDrazinInverseOf a x j → IsRightDrazinInverseOf b y k →
        ∃ m : ℕ, IsRightDrazinInverseOf (a * b) (y * x) m) := fun h ↦
  let ⟨_, hm⟩ := h _ erratumTwoA erratumTwoB erratumTwoA erratumTwoY 1 0
    erratumTwoA_mem_doubleCommutant_erratumTwoB isDrazinInverseOf_erratumTwoA
    isRightDrazinInverseOf_erratumTwoB_erratumTwoY
  erratumTwo_counterexample_mul_sq_ne (isRightDrazinInverseOf_iff.mp hm).2.1

/-- Disproof of the reversed-order `y * x` claim for right generalized Drazin inverses under
$a \in \mathrm{comm}^2(b)$ in complex Banach algebras. -/
theorem not_thm_2_4_ii_right_erratum :
    ¬ (∀ (A : Type) [NormedRing A] [CompleteSpace A] [NormedAlgebra ℂ A] (a b x y : A),
      a ∈ doubleCommutant b → IsGeneralizedDrazinInverseOf a x →
        IsRightGeneralizedDrazinInverseOf b y →
          IsRightGeneralizedDrazinInverseOf (a * b) (y * x)) := fun h ↦
  erratumTwo_counterexample_mul_sq_ne
    (h _ erratumTwoA erratumTwoB erratumTwoA erratumTwoY
      erratumTwoA_mem_doubleCommutant_erratumTwoB isGeneralizedDrazinInverseOf_erratumTwoA
      isRightGeneralizedDrazinInverseOf_erratumTwoB_erratumTwoY).mul_sq

end ReverseOrderLaw

/-! ### Section 2.4: One-Sided Strong $\pi$-Regularity, Remark 2.7, and Corollary 2.8 -/

section OneSidedStronglyPiRegular

/-- An element $a$ of a semiring is left $\pi$-regular iff $x a^{2 n} = a^n$ for some $x$ and
$n \ge 1$. -/
theorem isLeftPiRegularElem_iff_exists_pow_two_mul {S : Type*} [Semiring S] {a : S} :
    IsLeftPiRegularElem a ↔ ∃ (x : S) (n : ℕ), 1 ≤ n ∧ x * a ^ (2 * n) = a ^ n := by
  rw [isLeftPiRegularElem_iff]
  refine ⟨fun ⟨x, n, hn, hx⟩ ↦ ⟨x ^ n, n, hn, ?_⟩,
    fun ⟨x, n, hn, hx⟩ ↦ ⟨x * a ^ (n - 1), n, hn, ?_⟩⟩
  · have hpow : ∀ k : ℕ, x ^ k * a ^ (n + k) = a ^ n := Nat.rec (by simp) fun k ih ↦ by
      rwa [pow_succ x k, mul_assoc, show n + (k + 1) = (n + 1) + k by omega, pow_add,
        ← mul_assoc x, hx, ← pow_add]
    simpa [two_mul] using hpow n
  · rw [mul_assoc, ← pow_add, show n - 1 + (n + 1) = 2 * n by omega, hx]

/-- An element $a$ of a semiring is right $\pi$-regular iff $a^{2 n} x = a^n$ for some $x$ and
$n \ge 1$. -/
theorem isRightPiRegularElem_iff_exists_pow_two_mul {S : Type*} [Semiring S] {a : S} :
    IsRightPiRegularElem a ↔ ∃ (x : S) (n : ℕ), 1 ≤ n ∧ a ^ (2 * n) * x = a ^ n := by
  rw [isRightPiRegularElem_iff]
  refine ⟨fun ⟨x, n, hn, hx⟩ ↦ ⟨x ^ n, n, hn, ?_⟩,
    fun ⟨x, n, hn, hx⟩ ↦ ⟨a ^ (n - 1) * x, n, hn, ?_⟩⟩
  · have hpow : ∀ k : ℕ, a ^ (n + k) * x ^ k = a ^ n := Nat.rec (by simp) fun k ih ↦ by
      rwa [pow_succ' x k, ← mul_assoc, show n + (k + 1) = k + (n + 1) by omega, pow_add,
        mul_assoc (a ^ k), hx, ← pow_add, Nat.add_comm k n]
    simpa [two_mul] using hpow n
  · rw [← mul_assoc, ← pow_add, show n + 1 + (n - 1) = 2 * n by omega, hx]

/-- An element of a semiring is strongly $\pi$-regular iff it is both left and right
$\pi$-regular. -/
theorem isStronglyPiRegularElem_iff_isLeftPiRegularElem_and_isRightPiRegularElem
    {S : Type*} [Semiring S] {a : S} :
    IsStronglyPiRegularElem a ↔ IsLeftPiRegularElem a ∧ IsRightPiRegularElem a := by
  refine ⟨fun h ↦ ⟨h.isLeftPiRegularElem, h.isRightPiRegularElem⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  obtain ⟨x, p, _, hx⟩ := isLeftPiRegularElem_iff.mp hL
  obtain ⟨y, q, _, hy⟩ := isRightPiRegularElem_iff.mp hR
  exact isStronglyPiRegularElem_iff.mpr ⟨⟨x, p, hx⟩, ⟨y, q, hy⟩⟩

/-- An element of a ring (in particular, of a Banach algebra) is left Drazin invertible if and
only if it is left strongly $\pi$-regular. -/
theorem isLeftDrazinInvertible_iff_isLeftStronglyPiRegularElem {R : Type*} [Ring R] (a : R) :
    IsLeftDrazinInvertible a ↔ IsLeftStronglyPiRegularElem a :=
  GeneralizedInverse.isLeftDrazinInvertible_iff_isLeftStronglyPiRegularElem

/-- An element of a ring (in particular, of a Banach algebra) is right Drazin invertible if and
only if it is right strongly $\pi$-regular. -/
theorem isRightDrazinInvertible_iff_isRightStronglyPiRegularElem {R : Type*} [Ring R] (a : R) :
    IsRightDrazinInvertible a ↔ IsRightStronglyPiRegularElem a :=
  GeneralizedInverse.isRightDrazinInvertible_iff_isRightStronglyPiRegularElem

/-- Explicit Azumaya-type formula for a left Drazin inverse: if $a x a = x a^2$ and
$x a^{p+1} = a^p$ in a ring, then $x^{p+1} a^p$ is a left Drazin inverse of $a$ of index
$p$. -/
theorem isLeftDrazinInverseOf_pow_succ_mul {R : Type*} [Ring R] {a x : R} {p : ℕ}
    (h1 : a * x * a = x * a ^ 2) (h2 : x * a ^ (p + 1) = a ^ p) :
    IsLeftDrazinInverseOf a (x ^ (p + 1) * a ^ p) p :=
  GeneralizedInverse.isLeftDrazinInverseOf_pow_succ_mul h1 h2

/-- Explicit Azumaya-type formula for a right Drazin inverse: if $a y a = a^2 y$ and
$a^{q+1} y = a^q$ in a ring, then $a^q y^{q+1}$ is a right Drazin inverse of $a$ of index
$q$. -/
theorem isRightDrazinInverseOf_pow_succ_mul {R : Type*} [Ring R] {a y : R} {q : ℕ}
    (h1 : a * y * a = a ^ 2 * y) (h2 : a ^ (q + 1) * y = a ^ q) :
    IsRightDrazinInverseOf a (a ^ q * y ^ (q + 1)) q :=
  GeneralizedInverse.isRightDrazinInverseOf_pow_succ_mul h1 h2

/-- Azumaya's six-way equivalence: in a ring of bounded nilpotency index, elementwise
$\pi$-regularity, right $\pi$-regularity, left $\pi$-regularity, strong $\pi$-regularity,
right strong $\pi$-regularity, and left strong $\pi$-regularity are all equivalent. -/
theorem hasBoundedNilpotency_piRegular_tfae {R : Type*} [Ring R] (hN : HasBoundedNilpotency R) :
    List.TFAE
      [∀ a : R, IsPiRegularElem a,
       ∀ a : R, IsRightPiRegularElem a,
       ∀ a : R, IsLeftPiRegularElem a,
       ∀ a : R, IsStronglyPiRegularElem a,
       ∀ a : R, IsRightStronglyPiRegularElem a,
       ∀ a : R, IsLeftStronglyPiRegularElem a] :=
  hN.piRegular_tfae

end OneSidedStronglyPiRegular

end Papers.arxiv_2504_18995

end
