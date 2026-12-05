module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Khairnar, Sanjay More, "On Generalized
   Rickart $*$-rings", arXiv:2508.20842 (v1), https://arxiv.org/abs/2508.20842. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import PaperLib.Algebra.Star.FormParameter
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Papers.arxiv_2508_20842.WeaklyGeneralized

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

/-!
# Local, Group-Algebra, Product, and Quaternion Generalized Rickart $*$-Ring Examples

This module formalizes the local-ring, polynomial-quotient, modular abelian $p$-group algebra,
direct-product, and $\mathbb{Z}/2\mathbb{Z}$-quaternion example families from Section 2 (lines
107–115) of Anil Khairnar and Sanjay More, *"On Generalized Rickart $*$-rings"*
(`arXiv:2508.20842v1`), in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_20842.isGenRickartStarRing_of_isUnit_or_isNilpotent`,
  `Papers.arxiv_2508_20842.not_isRickartStarRing_of_isUnit_or_isNilpotent`,
  `Papers.arxiv_2508_20842.IsGenRightProjAt.of_commute_le`,
  `Papers.arxiv_2508_20842.instIsGenRickartStarRingProd`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_prod_of_isRickart_left`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_prod_of_isRickart_right`,
  `Papers.arxiv_2508_20842.isRickartStarRing_prod_iff`: unit-or-nilpotent criterion for
  generalized Rickart $*$-rings, exponent stabilization under commutativity, and product permanence.
* `Papers.arxiv_2508_20842.ComplexPolyMaxIdeal`, `Papers.arxiv_2508_20842.ComplexPolyQuot`,
  `Papers.arxiv_2508_20842.isLocalRing_complexPolyQuot`,
  `Papers.arxiv_2508_20842.maximalIdeal_complexPolyQuot_eq`,
  `Papers.arxiv_2508_20842.maximalIdeal_nilpotency_complexPolyQuot`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_complexPolyQuot`,
  `Papers.arxiv_2508_20842.not_isRickartStarRing_complexPolyQuot`: the commutative local $*$-ring
  $\mathbb{C}[x, y]/(x, y)^n$ with coefficient conjugation and exact nilpotency index $n$.
* `Papers.arxiv_2508_20842.groupAlgebraAugHom`,
  `Papers.arxiv_2508_20842.isLocalRing_groupAlgebra`,
  `Papers.arxiv_2508_20842.maximalIdeal_groupAlgebra_eq`,
  `Papers.arxiv_2508_20842.maximalIdeal_pow_card_eq_bot_groupAlgebra`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_groupAlgebra`,
  `Papers.arxiv_2508_20842.not_isRickartStarRing_groupAlgebra`,
  `Papers.arxiv_2508_20842.maximalIdeal_pow_three_eq_bot_kleinFour`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_tripleProd`,
  `Papers.arxiv_2508_20842.not_isRickartStarRing_tripleProd`: modular abelian $p$-group algebras
  $\mathbb{F}_p[G]$, the Klein four-group nilpotency witness, and triple direct products
  $S \oplus T \oplus \mathbb{Z}/p^n\mathbb{Z}$.
* `Papers.arxiv_2508_20842.quaternionZMod2_mul_comm`,
  `Papers.arxiv_2508_20842.isUnit_or_isNilpotent_quaternionZMod2`,
  `Papers.arxiv_2508_20842.isLocalRing_quaternionZMod2`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_quaternionZMod2`,
  `Papers.arxiv_2508_20842.not_isRickartStarRing_quaternionZMod2`: Hamilton quaternions over
  $\mathbb{Z}/2\mathbb{Z}$.

## Source correspondence

* `OnGeneralizedRickartrings.tex` (`arXiv:2508.20842v1`):
  * Section 2, Example 2.1(i) (lines 108–109): `ComplexPolyQuot`, `isLocalRing_complexPolyQuot`,
    `maximalIdeal_complexPolyQuot_eq`, `maximalIdeal_nilpotency_complexPolyQuot`,
    `isGenRickartStarRing_complexPolyQuot`, `not_isRickartStarRing_complexPolyQuot`.
  * Section 2, Example 2.1(ii) (lines 110–111): `isLocalRing_groupAlgebra`,
    `maximalIdeal_groupAlgebra_eq`, `maximalIdeal_pow_card_eq_bot_groupAlgebra`,
    `isGenRickartStarRing_groupAlgebra`, `not_isRickartStarRing_groupAlgebra`, and nilpotency-index
    witness `maximalIdeal_pow_three_eq_bot_kleinFour`.
  * Section 2, Example 2.1(iii) (lines 112): `isGenRickartStarRing_zmod_prime_pow`,
    `not_isRickartStarRing_zmod_prime_pow`, `isGenRickartStarRing_tripleProd`,
    `not_isRickartStarRing_tripleProd`.
  * Section 2, Example 2.1(iv) (lines 113–114): `quaternionZMod2_mul_comm`,
    `isUnit_or_isNilpotent_quaternionZMod2`, `isLocalRing_quaternionZMod2`,
    `isGenRickartStarRing_quaternionZMod2`, `not_isRickartStarRing_quaternionZMod2`.

## Formalization Notes

* **Section 2, Example 2.1(ii) (`arXiv:2508.20842v1`, lines 110–111)**: For a finite abelian
  $p$-group $G$, $\mathrm{rad}(\mathbb{F}_p[G])^{|G|} = 0$ holds
  (`maximalIdeal_pow_card_eq_bot_groupAlgebra`), whereas the exact index of nilpotency equals the
  Jennings bound $1 + \sum_i (p^{e_i} - 1)$ and is strictly smaller than $|G|$ on non-cyclic
  groups: for $G = \mathbb{Z}_2 \times \mathbb{Z}_2$ ($|G| = 4$) over $\mathbb{F}_2$,
  $\mathrm{rad}(\mathbb{F}_2[G])^3 = 0$ (`maximalIdeal_pow_three_eq_bot_kleinFour`).
-/

@[expose] public section

namespace Papers.arxiv_2508_20842

/-! ### 1. Nilpotent-Maximal-Ideal Criterion, Exponent Stabilization, and Products -/
section UnitOrNilpotentAndProducts
private lemma one_sub_isUnit_of_isNilpotent {R : Type*} [Ring R] {x : R}
    (hx : IsNilpotent x) : IsUnit (1 - x) := by
  simpa only [sub_eq_add_neg, add_comm (1 : R)] using hx.neg.isUnit_add_one
private lemma isUnit_add_isNilpotent_of_commute {R : Type*} [Ring R] {u x : R}
    (hu : IsUnit u) (hx : IsNilpotent x) (hcomm : Commute u x) : IsUnit (u + x) := by
  rcases hu with ⟨u, rfl⟩; obtain ⟨k, hk⟩ := hx; have hnil : IsNilpotent ((u⁻¹ : Rˣ) * x) :=
    ⟨k, by rw [hcomm.units_inv_left.mul_pow, hk, mul_zero]⟩
  rw [show ((u : Rˣ) : R) + x = (u : Rˣ) * (1 + ((u⁻¹ : Rˣ) : R) * x) by
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]]
  exact u.isUnit.mul (by simpa only [add_comm (1 : R)] using hnil.isUnit_add_one)
/-- In a ring where every element is a unit or nilpotent, the only idempotents are $0$ and $1$. -/
theorem isIdempotentElem_eq_zero_or_one_of_isUnit_or_isNilpotent {R : Type*} [Ring R]
    (h : ∀ x : R, IsUnit x ∨ IsNilpotent x) {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases h e with hu | ⟨k, hk⟩
  · exact Or.inr (hu.mul_left_cancel (by simpa only [mul_one] using he.eq))
  · left; rcases k with _ | k
    · simp only [pow_zero] at hk; rw [← mul_one e, hk, mul_zero]
    · have hpow (m : ℕ) : e ^ (m + 1) = e := by
        induction m <;> simp_all [pow_succ, he.eq]
      exact (hpow k).symm.trans hk
private lemma isLocalRing_of_isUnit_or_isNilpotent {R : Type*} [Ring R] [Nontrivial R]
    (h : ∀ x : R, IsUnit x ∨ IsNilpotent x) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ (h a).imp id one_sub_isUnit_of_isNilpotent
/-- Every unital $*$-ring whose elements are all units or nilpotent is generalized Rickart. -/
theorem isGenRickartStarRing_of_isUnit_or_isNilpotent {R : Type*} [Ring R] [StarRing R]
    (h : ∀ x : R, IsUnit x ∨ IsNilpotent x) : IsGenRickartStarRing R where
  exists_ppow_rightAnnElem_eq x := by
    rcases h x with hu | ⟨k, hk⟩
    · refine ⟨1, 0, .zero R, ?_⟩; ext y; rw [Semigroup.ppow_one, mem_rightAnnElem_iff,
        Set.mem_range]
      exact ⟨fun hxy ↦ ⟨0, by rw [zero_mul]; exact (hu.mul_right_eq_zero.mp hxy).symm⟩,
        fun ⟨_, hz⟩ ↦ by rw [← hz, zero_mul, mul_zero]⟩
    · let n : ℕ+ := ⟨max k 1, lt_of_lt_of_le Nat.one_pos (le_max_right k 1)⟩
      refine ⟨n, 1, .one R, ?_⟩; ext y
      rw [show Semigroup.ppow x n = 0 by
        rw [Semigroup.ppow_eq_pow]; exact pow_eq_zero_of_le (le_max_left k 1) hk,
        mem_rightAnnElem_iff, zero_mul, Set.mem_range]
      exact ⟨fun _ ↦ ⟨y, one_mul y⟩, fun _ ↦ rfl⟩
/-- A nontrivial $*$-ring with only trivial idempotents and a nonzero nilpotent is not Rickart. -/
theorem not_isRickartStarRing_of_exists_ne_zero_isNilpotent {R : Type*} [Ring R] [StarRing R]
    [Nontrivial R] (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hx : ∃ x : R, x ≠ 0 ∧ IsNilpotent x) : ¬ IsRickartStarRing R := by
  intro hRic; obtain ⟨x, hx0, k, hk⟩ := hx
  obtain ⟨g, hg, hEq⟩ := IsRickartStarRing.exists_rightAnnElem_eq x
  rcases hidem g hg.isIdempotentElem with rfl | rfl
  · suffices ∀ m : ℕ, x ^ m = 0 → False from this k hk
    intro m hm; induction m with
    | zero => exact one_ne_zero (by simpa only [pow_zero] using hm)
    | succ m ih => obtain ⟨z, hz⟩ := hEq ▸ (mem_rightAnnElem_iff.mpr (by simpa [pow_succ'] using
                     hm)); exact ih (by simpa using hz.symm)
  · have h1 : (1 : R) ∈ rightAnnElem x := hEq.symm ▸ ⟨1, one_mul 1⟩
    rw [mem_rightAnnElem_iff, mul_one] at h1; exact hx0 h1
/-- Nontrivial unit-or-nilpotent $*$-ring with a nonzero nilpotent is not Rickart. -/
theorem not_isRickartStarRing_of_isUnit_or_isNilpotent {R : Type*} [Ring R] [StarRing R]
    [Nontrivial R] (h : ∀ x : R, IsUnit x ∨ IsNilpotent x)
    (hx : ∃ x : R, x ≠ 0 ∧ IsNilpotent x) : ¬ IsRickartStarRing R :=
  not_isRickartStarRing_of_exists_ne_zero_isNilpotent
    (fun _ he ↦ isIdempotentElem_eq_zero_or_one_of_isUnit_or_isNilpotent h he) hx
private lemma ppow_prod {A B : Type*} [Semigroup A] [Semigroup B] (x : A × B) (n : ℕ+) :
    Semigroup.ppow x n = (Semigroup.ppow x.1 n, Semigroup.ppow x.2 n) := by
  induction n using PNat.recOn with
  | one => rfl
  | succ k ih =>
    rw [Semigroup.ppow_succ, ih, Prod.mk_mul_mk, Semigroup.ppow_succ, Semigroup.ppow_succ]
private lemma ppow_mul_eq_of_le {R : Type*} [Ring R] [StarRing R] {x e : R} {m n : ℕ+}
    (h : IsGenRightProjAt x m e) (hmn : m ≤ n) : Semigroup.ppow x n * e = Semigroup.ppow x n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact h.ppow_mul
  · have hlt_nat : (m : ℕ) < (n : ℕ) := hlt
    let k : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
    rw [← show k + m = n from PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega),
      Semigroup.ppow_add, mul_assoc, h.ppow_mul]
private lemma ppow_mul_eq_zero_of_commute_mul {R : Type*} [Ring R] [StarRing R] {x e : R}
    (hcomm : Commute x e) {m : ℕ+} (hm : IsGenRightProjAt x m e) (r : ℕ+) {z : R}
    (hz : Semigroup.ppow x (r * m) * z = 0) : e * z = 0 := by
  induction r using PNat.recOn generalizing z with
  | one => rw [one_mul] at hz; exact hm.mul_eq_zero_of_ppow_mul hz
  | succ k ih =>
    rw [show (k + 1) * m = m + k * m from PNat.eq (by simp; ring), Semigroup.ppow_add, mul_assoc]
      at hz
    have ha : e * Semigroup.ppow x (k * m) = Semigroup.ppow x (k * m) := by
      rw [← (by rw [Semigroup.ppow_eq_pow]; exact hcomm.pow_left _ :
        Commute (Semigroup.ppow x (k * m)) e).eq,
        ppow_mul_eq_of_le hm (Nat.le_mul_of_pos_left (m : ℕ) k.pos)]
    have he := hm.mul_eq_zero_of_ppow_mul hz; rw [← mul_assoc, ha] at he; exact ih he
/-- Exponent stabilization under commutativity: `IsGenRightProjAt x m e` persists to `n ≥ m`. -/
theorem IsGenRightProjAt.of_commute_le {R : Type*} [Ring R] [StarRing R] {x e : R} {m n : ℕ+}
    (hm : IsGenRightProjAt x m e) (hcomm : Commute x e) (hmn : m ≤ n) : IsGenRightProjAt x n e := by
  refine ⟨hm.isStarProjection, ppow_mul_eq_of_le hm hmn, fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact hm.mul_eq_zero_of_ppow_mul hy
  · have hlt_nat : (m : ℕ) < (n : ℕ) := hlt
    let k : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
    rw [← show m + k = n from PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega),
      Semigroup.ppow_add, mul_assoc] at hy
    have hc : Commute (Semigroup.ppow x k) e := by
      rw [Semigroup.ppow_eq_pow]; exact hcomm.pow_left _
    have hke : Semigroup.ppow x k * (e * y) = 0 := by
      have := hm.mul_eq_zero_of_ppow_mul hy; rwa [← mul_assoc, hc.eq, mul_assoc]
    have hkm : Semigroup.ppow x (k * m) * (e * y) = 0 := by
      rcases eq_or_lt_of_le (show k ≤ k * m from Nat.le_mul_of_pos_right (k : ℕ) m.pos)
          with heq | h2
      · rw [← heq]; exact hke
      · have h2_nat : (k : ℕ) < ((k * m : ℕ+) : ℕ) := h2
        let d : ℕ+ := ⟨((k * m : ℕ+) : ℕ) - (k : ℕ), Nat.sub_pos_of_lt h2_nat⟩
        rw [← show d + k = k * m from PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega),
          Semigroup.ppow_add, mul_assoc, hke, mul_zero]
    have hee := ppow_mul_eq_zero_of_commute_mul hcomm hm k hkm
    rwa [← mul_assoc, hm.isStarProjection.isIdempotentElem.eq] at hee
/-- In an abelian gen. Rickart $*$-ring, every element has a stabilizing right projection. -/
theorem IsGenRickartStarRing.exists_isGenRightProjAt_forall_le_of_isIdempotentCentral
    {R : Type*} [Ring R] [StarRing R] [IsGenRickartStarRing R] [Ring.IsIdempotentCentral R]
    (x : R) : ∃ (n₀ : ℕ+) (e : R), ∀ n : ℕ+, n₀ ≤ n → IsGenRightProjAt x n e :=
  let ⟨n₀, e, he⟩ := exists_isGenRightProjAt_of_isGenRickartStarRing x
  ⟨n₀, e, fun _ hn ↦ he.of_commute_le (Ring.IsIdempotentCentral.commute_of_isIdempotentElem
    he.isStarProjection.isIdempotentElem x).symm hn⟩
/-- If elements in gen. Rickart $*$-rings $A, B$ have stabilizing projections, $A \times B$ is gen.
Rickart. -/
theorem isGenRickartStarRing_prod_of_eventually_grp {A B : Type*} [NonUnitalRing A] [StarRing A]
    [NonUnitalRing B] [StarRing B] [IsGenRickartStarRing A] [IsGenRickartStarRing B]
    (hA : ∀ a : A, ∃ (n₀ : ℕ+) (e : A), ∀ n : ℕ+, n₀ ≤ n → IsGenRightProjAt a n e)
    (hB : ∀ b : B, ∃ (n₀ : ℕ+) (e : B), ∀ n : ℕ+, n₀ ≤ n → IsGenRightProjAt b n e) :
    IsGenRickartStarRing (A × B) := by
  let _ : IsGenWeaklyRickartStarRing (A × B) := ⟨fun x ↦ by
    obtain ⟨nA, eA, heA⟩ := hA x.1; obtain ⟨nB, eB, heB⟩ := hB x.2; let n : ℕ+ := max nA nB
    have hAn := heA n (le_max_left nA nB); have hBn := heB n (le_max_right nA nB)
    refine ⟨(eA, eB), n, isGenRightProjAt_iff.mpr ⟨isStarProjection_iff'.mpr
      ⟨Prod.ext hAn.isStarProjection.isIdempotentElem.eq hBn.isStarProjection.isIdempotentElem.eq,
       Prod.ext hAn.isStarProjection.isSelfAdjoint.star_eq
         hBn.isStarProjection.isSelfAdjoint.star_eq⟩,
      by rw [ppow_prod]; exact Prod.ext hAn.ppow_mul hBn.ppow_mul, fun y hy ↦ ?_⟩⟩
    rw [ppow_prod, Prod.mk_mul_mk, Prod.ext_iff] at hy
    exact Prod.ext (hAn.mul_eq_zero_of_ppow_mul hy.1) (hBn.mul_eq_zero_of_ppow_mul hy.2)⟩
  obtain ⟨uA, _, huA⟩ := exists_unity_of_isGenRickartStarRing A
  obtain ⟨uB, _, huB⟩ := exists_unity_of_isGenRickartStarRing B
  exact (isGenRickartStarRing_iff_isGenWeaklyRickartStarRing_and_exists_unity (A × B)).mpr
    ⟨inferInstance, (uA, uB), fun z ↦ ⟨Prod.ext (huA z.1).1 (huB z.2).1,
      Prod.ext (huA z.1).2 (huB z.2).2⟩⟩
/-- Binary products of abelian generalized Rickart $*$-rings are generalized Rickart $*$-rings. -/
instance instIsGenRickartStarRingProd {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    [Ring.IsIdempotentCentral A] [Ring.IsIdempotentCentral B]
    [IsGenRickartStarRing A] [IsGenRickartStarRing B] : IsGenRickartStarRing (A × B) :=
  isGenRickartStarRing_prod_of_eventually_grp
    IsGenRickartStarRing.exists_isGenRightProjAt_forall_le_of_isIdempotentCentral
    IsGenRickartStarRing.exists_isGenRightProjAt_forall_le_of_isIdempotentCentral
private lemma prod_ann_pair {A B : Type*} [NonUnitalRing A] [StarRing A] [NonUnitalRing B]
    [StarRing B] (x : A × B) (n : ℕ+) {gA : A} {gB : B} (hgA : IsStarProjection gA)
    (hgB : IsStarProjection gB)
    (hEqA : rightAnnElem (Semigroup.ppow x.1 n) = Set.range (gA * ·))
    (hEqB : rightAnnElem (Semigroup.ppow x.2 n) = Set.range (gB * ·)) :
    IsStarProjection (gA, gB) ∧ rightAnnElem (Semigroup.ppow x n) = Set.range ((gA, gB) * ·) := by
  refine ⟨isStarProjection_iff'.mpr ⟨Prod.ext hgA.isIdempotentElem.eq hgB.isIdempotentElem.eq,
    Prod.ext hgA.isSelfAdjoint.star_eq hgB.isSelfAdjoint.star_eq⟩, ?_⟩
  ext ⟨y1, y2⟩; simp only [mem_rightAnnElem_iff, ppow_prod, Prod.mk_mul_mk, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, Set.mem_range, Prod.exists]
  have hyA := Set.ext_iff.mp hEqA y1; have hyB := Set.ext_iff.mp hEqB y2
  simp only [mem_rightAnnElem_iff, Set.mem_range] at hyA hyB; rw [hyA, hyB]
  exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩, fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
/-- Product of Rickart $A$ and generalized Rickart $B$ is generalized Rickart. -/
theorem isGenRickartStarRing_prod_of_isRickart_left {A B : Type*} [NonUnitalRing A] [StarRing A]
    [NonUnitalRing B] [StarRing B] [IsRickartStarRing A] [IsGenRickartStarRing B] :
    IsGenRickartStarRing (A × B) where
  exists_ppow_rightAnnElem_eq x := by
    obtain ⟨n, gB, hgB, hEqB⟩ := IsGenRickartStarRing.exists_ppow_rightAnnElem_eq x.2
    obtain ⟨gA, hgA, hEqA⟩ := IsRickartStarRing.exists_rightAnnElem_eq (Semigroup.ppow x.1 n)
    have h := prod_ann_pair x n hgA hgB hEqA hEqB; exact ⟨n, (gA, gB), h.1, h.2⟩
/-- Product of generalized Rickart $A$ and Rickart $B$ is generalized Rickart. -/
theorem isGenRickartStarRing_prod_of_isRickart_right {A B : Type*} [NonUnitalRing A] [StarRing A]
    [NonUnitalRing B] [StarRing B] [IsGenRickartStarRing A] [IsRickartStarRing B] :
    IsGenRickartStarRing (A × B) where
  exists_ppow_rightAnnElem_eq x := by
    obtain ⟨n, gA, hgA, hEqA⟩ := IsGenRickartStarRing.exists_ppow_rightAnnElem_eq x.1
    obtain ⟨gB, hgB, hEqB⟩ := IsRickartStarRing.exists_rightAnnElem_eq (Semigroup.ppow x.2 n)
    have h := prod_ann_pair x n hgA hgB hEqA hEqB; exact ⟨n, (gA, gB), h.1, h.2⟩
/-- A product $A \times B$ is a Rickart $*$-ring iff both $A$ and $B$ are Rickart $*$-rings. -/
theorem isRickartStarRing_prod_iff {A B : Type*} [NonUnitalRing A] [StarRing A]
    [NonUnitalRing B] [StarRing B] :
    IsRickartStarRing (A × B) ↔ IsRickartStarRing A ∧ IsRickartStarRing B := by
  refine ⟨fun hAB ↦ ⟨⟨fun a ↦ ?_⟩, ⟨fun b ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · obtain ⟨g, hg, hEq⟩ := @IsRickartStarRing.exists_rightAnnElem_eq (A × B) _ _ hAB (a, 0)
    refine ⟨g.1, isStarProjection_iff'.mpr ⟨congrArg Prod.fst (isStarProjection_iff'.mp hg).1,
      congrArg Prod.fst (isStarProjection_iff'.mp hg).2⟩, Set.ext fun y ↦ ?_⟩
    have hy := Set.ext_iff.mp hEq (y, 0)
    simp only [mem_rightAnnElem_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, zero_mul,
      Prod.fst_zero, Prod.snd_zero, and_true, Set.mem_range, Prod.exists] at hy
    rw [mem_rightAnnElem_iff, hy, Set.mem_range]
    exact ⟨fun ⟨u, _, hu, _⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, 0, hu, mul_zero g.2⟩⟩
  · obtain ⟨g, hg, hEq⟩ := @IsRickartStarRing.exists_rightAnnElem_eq (A × B) _ _ hAB (0, b)
    refine ⟨g.2, isStarProjection_iff'.mpr ⟨congrArg Prod.snd (isStarProjection_iff'.mp hg).1,
      congrArg Prod.snd (isStarProjection_iff'.mp hg).2⟩, Set.ext fun y ↦ ?_⟩
    have hy := Set.ext_iff.mp hEq (0, y)
    simp only [mem_rightAnnElem_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, zero_mul,
      Prod.fst_zero, Prod.snd_zero, true_and, Set.mem_range, Prod.exists] at hy
    rw [mem_rightAnnElem_iff, hy, Set.mem_range]
    exact ⟨fun ⟨_, v, _, hv⟩ ↦ ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨0, v, mul_zero g.1, hv⟩⟩
/-- If $A$ is not a Rickart $*$-ring, then $A \times B$ is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_prod_left {A B : Type*} [NonUnitalRing A] [StarRing A]
    [NonUnitalRing B] [StarRing B] (hA : ¬ IsRickartStarRing A) : ¬ IsRickartStarRing (A × B) :=
  fun h ↦ hA (isRickartStarRing_prod_iff.mp h).1
/-- If $B$ is not a Rickart $*$-ring, then $A \times B$ is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_prod_right {A B : Type*} [NonUnitalRing A] [StarRing A]
    [NonUnitalRing B] [StarRing B] (hB : ¬ IsRickartStarRing B) : ¬ IsRickartStarRing (A × B) :=
  fun h ↦ hB (isRickartStarRing_prod_iff.mp h).2
end UnitOrNilpotentAndProducts

/-! ### 2. Complex Polynomial Quotient $\mathbb{C}[x, y] / (x, y)^n$ -/
section ComplexPolyQuotSection
/-- Coefficient-conjugation $*$-ring structure on $\mathbb{C}[x, y]$. -/
@[instance_reducible]
noncomputable def complexMvPolyStarRing : StarRing (MvPolynomial (Fin 2) ℂ) where
  star p := MvPolynomial.map (starRingEnd ℂ) p
  star_involutive p := by
    change MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.map (starRingEnd ℂ) p) = p
    induction p using MvPolynomial.induction_on with
    | C a => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp]
  star_mul p q := by change MvPolynomial.map (starRingEnd ℂ) (p * q) = _; rw [map_mul, mul_comm]
  star_add p q := map_add _ p q
attribute [local instance] complexMvPolyStarRing
/-- The maximal ideal $(x, y) \subseteq \mathbb{C}[x, y]$. -/
noncomputable def ComplexPolyMaxIdeal : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
/-- Definitional unfolding of `ComplexPolyMaxIdeal`. -/
theorem complexPolyMaxIdeal_def :
    ComplexPolyMaxIdeal = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := rfl
/-- The ideal $(x, y) \subseteq \mathbb{C}[x, y]$ is closed under coefficient conjugation. -/
theorem isStarClosed_complexPolyMaxIdeal : ComplexPolyMaxIdeal.IsStarClosed := by
  rw [Ideal.isStarClosed_iff]; intro p hp
  rw [ComplexPolyMaxIdeal, Ideal.mem_span_pair] at hp ⊢; obtain ⟨a, b, rfl⟩ := hp
  refine ⟨star a, star b, ?_⟩
  change MvPolynomial.map (starRingEnd ℂ) a * MvPolynomial.X 0 +
      MvPolynomial.map (starRingEnd ℂ) b * MvPolynomial.X 1 =
    MvPolynomial.map (starRingEnd ℂ) (a * MvPolynomial.X 0 + b * MvPolynomial.X 1)
  simp only [map_add, map_mul, MvPolynomial.map_X]
attribute [local instance] isStarClosed_complexPolyMaxIdeal
private lemma isStarClosed_ideal_pow {R : Type*} [CommRing R] [StarRing R] (I : Ideal R)
    [I.IsStarClosed] (n : ℕ) : (I ^ n).IsStarClosed := by
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top, Ideal.isStarClosed_iff]; exact fun _ _ ↦ trivial
  | succ k ih =>
    rw [Submodule.pow_succ, Ideal.isStarClosed_iff]; intro x hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_)
      (fun _ _ hu hv ↦ by rw [star_add]; exact Submodule.add_mem _ hu hv)
    rw [star_mul, mul_comm (star b) (star a)]
    exact Ideal.mul_mem_mul (ih.star_mem' ha) (I.star_mem hb)
/-- Every power $(x, y)^n \subseteq \mathbb{C}[x, y]$ is closed under coefficient conjugation. -/
theorem isStarClosed_complexPolyMaxIdeal_pow (n : ℕ) : (ComplexPolyMaxIdeal ^ n).IsStarClosed :=
  isStarClosed_ideal_pow ComplexPolyMaxIdeal n
attribute [local instance] isStarClosed_complexPolyMaxIdeal_pow
/-- The quotient $*$-ring $\mathbb{C}[x, y] / (x, y)^n$. -/
abbrev ComplexPolyQuot (n : ℕ) : Type := MvPolynomial (Fin 2) ℂ ⧸ (ComplexPolyMaxIdeal ^ n)
private noncomputable def evalZeroPoly : MvPolynomial (Fin 2) ℂ →+* ℂ := MvPolynomial.eval 0
private lemma sub_C_eval_zero_mem_complexPolyMaxIdeal (p : MvPolynomial (Fin 2) ℂ) :
    p - MvPolynomial.C (evalZeroPoly p) ∈ ComplexPolyMaxIdeal := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalZeroPoly]
  | add p q hp hq =>
    rw [show evalZeroPoly (p + q) = evalZeroPoly p + evalZeroPoly q from map_add evalZeroPoly p q,
      map_add, add_sub_add_comm]; exact ComplexPolyMaxIdeal.add_mem hp hq
  | mul_X p i _ =>
    rw [show evalZeroPoly (p * MvPolynomial.X i) = 0 by simp [evalZeroPoly], map_zero, sub_zero]
    exact ComplexPolyMaxIdeal.mul_mem_left p (Ideal.subset_span (by fin_cases i <;> simp))
private lemma coeff_eq_zero_of_mem_complexPolyMaxIdeal_pow (n : ℕ) :
    ∀ p ∈ ComplexPolyMaxIdeal ^ n, ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < n → p.coeff m = 0 := by
  induction n with
  | zero => intro _ _ m hm; omega
  | succ k ih =>
    intro p hp m hm; rw [Submodule.pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ fun x y hx hy ↦ by
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
    intro a ha b hb; rw [ComplexPolyMaxIdeal, Ideal.mem_span_pair] at hb; obtain ⟨u, v, rfl⟩ := hb
    rw [show a * (u * MvPolynomial.X 0 + v * MvPolynomial.X 1) =
      MvPolynomial.X 0 * (a * u) + MvPolynomial.X 1 * (a * v) by ring]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X_mul']
    have hterm (j : Fin 2) (w : MvPolynomial (Fin 2) ℂ) :
        (if j ∈ m.support then (a * w).coeff (m - Finsupp.single j 1) else 0) = 0 := by
      split_ifs with hs
      · refine ih _ (Ideal.mul_mem_right w _ ha) _ ?_
        rw [Finsupp.mem_support_iff] at hs; simp only [Finsupp.coe_tsub, Pi.sub_apply]
        rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl <;>
          [change (m 0 - Finsupp.single (0 : Fin 2) 1 0) +
              (m 1 - Finsupp.single (0 : Fin 2) 1 1) < k;
           change (m 0 - Finsupp.single (1 : Fin 2) 1 0) +
              (m 1 - Finsupp.single (1 : Fin 2) 1 1) < k] <;>
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] <;>
          [change m 0 ≠ 0 at hs; change m 1 ≠ 0 at hs] <;> omega
      · rfl
    rw [hterm 0 u, hterm 1 v, add_zero]
private lemma not_mem_complexPolyMaxIdeal_pow_X0_pow {n k : ℕ} (hkn : k < n) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ k ∉ ComplexPolyMaxIdeal ^ n := fun hmem ↦ by
  have h0 := coeff_eq_zero_of_mem_complexPolyMaxIdeal_pow n _ hmem
    (Finsupp.single 0 k) (by simp [hkn])
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl] at h0
  exact one_ne_zero h0
/-- For $1 \le n$, `ComplexPolyQuot n` is nontrivial. -/
theorem nontrivial_complexPolyQuot {n : ℕ} (hn : 1 ≤ n) : Nontrivial (ComplexPolyQuot n) :=
  ⟨⟨1, 0, fun h ↦ (not_mem_complexPolyMaxIdeal_pow_X0_pow (n := n) (k := 0) hn)
    (by simpa [← Ideal.Quotient.eq_zero_iff_mem] using h)⟩⟩
/-- Constant-term projection $\mathbb{C}[x, y] / (x, y)^n \to+* \mathbb{C}$ for $1 \le n$. -/
noncomputable def quotEvalZero (n : ℕ) (hn : 1 ≤ n) : ComplexPolyQuot n →+* ℂ :=
  Ideal.Quotient.lift (ComplexPolyMaxIdeal ^ n) (MvPolynomial.eval 0) fun _ hp ↦ by
    have hker : ComplexPolyMaxIdeal ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℂ)) := by
      rw [ComplexPolyMaxIdeal, Ideal.span_le]; intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl <;> simp [RingHom.mem_ker]
    exact hker (Ideal.pow_le_self (by omega : n ≠ 0) hp)
/-- Surjectivity of `quotEvalZero`. -/
theorem quotEvalZero_surjective (n : ℕ) (hn : 1 ≤ n) : Function.Surjective (quotEvalZero n hn) :=
  fun c ↦ ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), by simp [quotEvalZero]⟩
/-- Every element of `ComplexPolyQuot n` is either a unit or nilpotent. -/
theorem isUnit_or_isNilpotent_complexPolyQuot (n : ℕ) :
    ∀ z : ComplexPolyQuot n, IsUnit z ∨ IsNilpotent z := by
  intro z; rcases eq_or_ne n 0 with rfl | hn0
  · left; have htop : ComplexPolyMaxIdeal ^ 0 = ⊤ := by rw [Submodule.pow_zero, Ideal.one_eq_top]
    have hz : z = 0 := Quotient.inductionOn' z fun _ ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)
    have h1 : (1 : ComplexPolyQuot 0) = 0 := Quotient.sound' (by
      rw [Submodule.quotientRel_def, htop]; exact Submodule.mem_top)
    rw [hz]; exact ⟨⟨0, 0, by simp [h1], by simp [h1]⟩, rfl⟩
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    let c := evalZeroPoly p; let u : ComplexPolyQuot n := Ideal.Quotient.mk _ (p - MvPolynomial.C c)
    have hu_nil : IsNilpotent u := ⟨n, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (sub_C_eval_zero_mem_complexPolyMaxIdeal p) n⟩
    rw [show Ideal.Quotient.mk (ComplexPolyMaxIdeal ^ n) p =
        Ideal.Quotient.mk (ComplexPolyMaxIdeal ^ n) (MvPolynomial.C c) + u by
      rw [← map_add, add_sub_cancel]]
    by_cases hc : c = 0
    · right; rwa [hc, map_zero, map_zero, zero_add]
    · exact Or.inl (isUnit_add_isNilpotent_of_commute
        (((IsUnit.mk0 c hc).map MvPolynomial.C).map (Ideal.Quotient.mk _)) hu_nil (mul_comm _ _))
/-- For $1 \le n$, `ComplexPolyQuot n` is a local ring. -/
theorem isLocalRing_complexPolyQuot {n : ℕ} (hn : 1 ≤ n) : IsLocalRing (ComplexPolyQuot n) :=
  let _ := nontrivial_complexPolyQuot hn
  isLocalRing_of_isUnit_or_isNilpotent (isUnit_or_isNilpotent_complexPolyQuot n)
/-- For $1 \le n$, the unique maximal ideal ($\mathrm{rad}$) of `ComplexPolyQuot n` is
$(\overline{x}, \overline{y})$. -/
theorem maximalIdeal_complexPolyQuot_eq {n : ℕ} (hn : 1 ≤ n) :
    Ring.jacobson (ComplexPolyQuot n) =
      Ideal.span {Ideal.Quotient.mk (ComplexPolyMaxIdeal ^ n) (MvPolynomial.X 0),
        Ideal.Quotient.mk (ComplexPolyMaxIdeal ^ n) (MvPolynomial.X 1)} := by
  let _ := isLocalRing_complexPolyQuot hn
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective _ (quotEvalZero_surjective n hn))]
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.mpr fun z hz ↦ by
    rcases hz with rfl | rfl <;> simp [RingHom.mem_ker, quotEvalZero])
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmem := sub_C_eval_zero_mem_complexPolyMaxIdeal p
  have hz0 : evalZeroPoly p = 0 := by simpa [quotEvalZero, evalZeroPoly] using hz
  rw [hz0, map_zero, sub_zero, ComplexPolyMaxIdeal, Ideal.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem; exact Ideal.mem_span_pair.mpr ⟨Ideal.Quotient.mk _ a,
    Ideal.Quotient.mk _ b, by rw [← map_mul, ← map_mul, ← map_add, ← hab]⟩
/-- For $1 \le n$, the unique maximal ideal ($\mathrm{rad}$) of `ComplexPolyQuot n` has exact
nilpotency index $n$. -/
theorem maximalIdeal_nilpotency_complexPolyQuot {n : ℕ} (hn : 1 ≤ n) :
    (Ring.jacobson (ComplexPolyQuot n)) ^ n = ⊥ ∧
      ∀ k : ℕ, k < n → (Ring.jacobson (ComplexPolyQuot n)) ^ k ≠ ⊥ := by
  rw [maximalIdeal_complexPolyQuot_eq hn]
  have hmap : Ideal.span {Ideal.Quotient.mk (ComplexPolyMaxIdeal ^ n) (MvPolynomial.X 0),
      Ideal.Quotient.mk (ComplexPolyMaxIdeal ^ n) (MvPolynomial.X 1)} =
      ComplexPolyMaxIdeal.map (Ideal.Quotient.mk (ComplexPolyMaxIdeal ^ n)) := by
    rw [ComplexPolyMaxIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  refine ⟨by rw [hmap, ← Ideal.map_pow, Ideal.map_quotient_self], fun k hkn hbot ↦ ?_⟩
  have hmem : (Ideal.Quotient.mk (ComplexPolyMaxIdeal ^ n) (MvPolynomial.X 0)) ^ k ∈
      (Ideal.span {Ideal.Quotient.mk (ComplexPolyMaxIdeal ^ n) (MvPolynomial.X 0),
        Ideal.Quotient.mk (ComplexPolyMaxIdeal ^ n) (MvPolynomial.X 1)}) ^ k :=
    Ideal.pow_mem_pow (Ideal.subset_span (by simp)) k
  rw [hbot, Submodule.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact not_mem_complexPolyMaxIdeal_pow_X0_pow hkn hmem
/-- For every $n \in \mathbb{N}$, `ComplexPolyQuot n` is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_complexPolyQuot (n : ℕ) : IsGenRickartStarRing (ComplexPolyQuot n) :=
  isGenRickartStarRing_of_isUnit_or_isNilpotent (isUnit_or_isNilpotent_complexPolyQuot n)
/-- At $n = 1$, `ComplexPolyQuot 1` is isomorphic to $\mathbb{C}$ and is a Rickart $*$-ring. -/
theorem isRickartStarRing_complexPolyQuot_one : IsRickartStarRing (ComplexPolyQuot 1) where
  exists_rightAnnElem_eq x := by
    by_cases hx : x = 0
    · subst hx; exact ⟨1, .one _, by ext y; simp⟩
    · have hu : IsUnit x :=
        (isUnit_or_isNilpotent_complexPolyQuot 1 x).resolve_right fun ⟨k, hk⟩ ↦ by
          rcases k with _ | k
          · rw [pow_zero] at hk; let _ := nontrivial_complexPolyQuot le_rfl; exact one_ne_zero hk
          · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
            have hp0 : evalZeroPoly p = 0 := by
              simpa [quotEvalZero, evalZeroPoly] using congrArg (quotEvalZero 1 le_rfl) hk
            have hsub := sub_C_eval_zero_mem_complexPolyMaxIdeal p
            rw [hp0, map_zero, sub_zero, ← pow_one ComplexPolyMaxIdeal] at hsub
            exact hx (Ideal.Quotient.eq_zero_iff_mem.mpr hsub)
      refine ⟨0, .zero _, ?_⟩; ext y; rw [mem_rightAnnElem_iff, Set.mem_range]
      exact ⟨fun hxy ↦ ⟨0, by rw [zero_mul]; exact (hu.mul_right_eq_zero.mp hxy).symm⟩,
        fun ⟨_, hz⟩ ↦ by rw [← hz, zero_mul, mul_zero]⟩
/-- For $2 \le n$, `ComplexPolyQuot n` is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_complexPolyQuot {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsRickartStarRing (ComplexPolyQuot n) := by
  let _ := nontrivial_complexPolyQuot (n := n) (by omega)
  refine not_isRickartStarRing_of_isUnit_or_isNilpotent
    (isUnit_or_isNilpotent_complexPolyQuot n) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), ?_, ⟨n, ?_⟩⟩
  · rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    simpa only [pow_one] using not_mem_complexPolyMaxIdeal_pow_X0_pow (n := n) (k := 1) (by omega)
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n
end ComplexPolyQuotSection

/-! ### 3. Modular Abelian $p$-Group Algebras and Direct Products -/
section GroupAlgebraAndTripleProd
open scoped GroupStarAlgebra
attribute [local instance] weaklyGenZModStarRing weaklyGenZModTrivialStar
  complexMvPolyStarRing isStarClosed_complexPolyMaxIdeal isStarClosed_complexPolyMaxIdeal_pow
private lemma charP_monoidAlgebra_zmod (p : ℕ) (G : Type*) [Monoid G] :
    CharP (MonoidAlgebra (ZMod p) G) p where
  cast_eq_zero_iff n := by
    rw [← map_natCast (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) G)),
      MonoidAlgebra.coe_algebraMap, Function.comp_apply, ← MonoidAlgebra.coeff_inj,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero, Finsupp.single_eq_zero]
    simp [ZMod.natCast_eq_zero_iff]
/-- Augmentation $\mathbb{F}_p$-algebra homomorphism $\mathbb{F}_p[G] \to \mathbb{F}_p$. -/
noncomputable def groupAlgebraAugHom (p : ℕ) (G : Type*) [CommGroup G] :
    MonoidAlgebra (ZMod p) G →ₐ[ZMod p] ZMod p :=
  MonoidAlgebra.lift (ZMod p) (ZMod p) G (1 : G →* ZMod p)
/-- Augmentation value on a monomial `MonoidAlgebra.single g r`. -/
@[simp, grind =] theorem groupAlgebraAugHom_single (p : ℕ) (G : Type*) [CommGroup G] (g : G)
    (r : ZMod p) : groupAlgebraAugHom p G (MonoidAlgebra.single g r) = r := by
  simp [groupAlgebraAugHom]
/-- Formula `groupAlgebraAugHom p G x = ∑ g : G, x.coeff g` on finite abelian groups. -/
theorem groupAlgebraAugHom_apply {p : ℕ} {G : Type*} [CommGroup G] [Fintype G]
    (x : MonoidAlgebra (ZMod p) G) : groupAlgebraAugHom p G x = ∑ g : G, x.coeff g := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp | add x y hx hy => simp [map_add, hx, hy, Finset.sum_add_distrib]
  | single g r => simp
private lemma monoidAlgebra_eq_sum_single {R G : Type*} [Semiring R] [Fintype G]
    (x : MonoidAlgebra R G) : x = ∑ g : G, MonoidAlgebra.single g (x.coeff g) := by
  classical
  ext h; rw [MonoidAlgebra.coeff_sum]; simp [MonoidAlgebra.coeff_single]
private lemma mem_ker_groupAlgebraAugHom_eq_sum {p : ℕ} {G : Type*} [CommGroup G] [Fintype G]
    {y : MonoidAlgebra (ZMod p) G} (hy : y ∈ RingHom.ker (groupAlgebraAugHom p G).toRingHom) :
    y = ∑ g : G, MonoidAlgebra.single 1 (y.coeff g) * (MonoidAlgebra.single g 1 - 1) := by
  have hmul : ∑ g : G, MonoidAlgebra.single 1 (y.coeff g) * (MonoidAlgebra.single g 1 - 1) =
      (∑ g : G, MonoidAlgebra.single g (y.coeff g)) -
        ∑ g : G, MonoidAlgebra.single 1 (y.coeff g) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  have hsum1 : ∑ g : G, MonoidAlgebra.single 1 (y.coeff g) =
      MonoidAlgebra.single (1 : G) (∑ g : G, y.coeff g) := by
    classical
    ext h; rw [MonoidAlgebra.coeff_sum]; simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hmul, hsum1, show ∑ g : G, y.coeff g = 0 from by rw [← groupAlgebraAugHom_apply]; exact hy,
    MonoidAlgebra.single_zero, sub_zero]
  exact monoidAlgebra_eq_sum_single y
/-- Every element in the augmentation ideal of $\mathbb{F}_p[G]$ ($G$ finite abelian $p$-group)
satisfies $y^{|G|} = 0$. -/
theorem pow_card_eq_zero_of_mem_ker_groupAlgebraAugHom {p : ℕ} [Fact p.Prime] {G : Type*}
    [CommGroup G] [Fintype G] (hG : IsPGroup p G) {y : MonoidAlgebra (ZMod p) G}
    (hy : y ∈ RingHom.ker (groupAlgebraAugHom p G).toRingHom) : y ^ Fintype.card G = 0 := by
  let _ := charP_monoidAlgebra_zmod p G
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG; rw [Nat.card_eq_fintype_card] at hk
  rw [hk, mem_ker_groupAlgebraAugHom_eq_sum hy, sum_pow_char_pow]
  refine Finset.sum_eq_zero fun g _ ↦ ?_; rw [mul_pow, sub_pow_char_pow, one_pow]
  rw [show (MonoidAlgebra.single g (1 : ZMod p)) ^ p ^ k = 1 by
    change (MonoidAlgebra.of (ZMod p) G g) ^ p ^ k = 1
    rw [← map_pow, show g ^ p ^ k = 1 from hk ▸ pow_card_eq_one, map_one], sub_self, mul_zero]
/-- Every element of $\mathbb{F}_p[G]$ ($G$ finite abelian $p$-group) is a unit or nilpotent. -/
theorem isUnit_or_isNilpotent_groupAlgebra {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G]
    [Finite G] (hG : IsPGroup p G) (x : MonoidAlgebra (ZMod p) G) : IsUnit x ∨ IsNilpotent x := by
  let _ := Fintype.ofFinite G; let c := groupAlgebraAugHom p G x
  let y := x - MonoidAlgebra.single 1 c
  have hy_nil : IsNilpotent y := ⟨Fintype.card G, pow_card_eq_zero_of_mem_ker_groupAlgebraAugHom hG
    (by simp [y, c, RingHom.mem_ker, map_sub])⟩
  rw [show x = MonoidAlgebra.single 1 c + y by simp [y]]
  by_cases hc : c = 0
  · right; rwa [hc, MonoidAlgebra.single_zero, zero_add]
  · exact Or.inl (isUnit_add_isNilpotent_of_commute ((IsUnit.mk0 c hc).map
      (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) G))) hy_nil (mul_comm _ _))
/-- $\mathbb{F}_p[G]$ is a local ring for every finite abelian $p$-group $G$. -/
theorem isLocalRing_groupAlgebra (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G] [Finite G]
    (hG : IsPGroup p G) : IsLocalRing (MonoidAlgebra (ZMod p) G) :=
  isLocalRing_of_isUnit_or_isNilpotent (isUnit_or_isNilpotent_groupAlgebra hG)
/-- The unique maximal ideal $\mathrm{rad}(\mathbb{F}_p[G])$ is the kernel of the augmentation map.
-/
theorem maximalIdeal_groupAlgebra_eq (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G] [Finite G]
    (hG : IsPGroup p G) :
    Ring.jacobson (MonoidAlgebra (ZMod p) G) =
      RingHom.ker (groupAlgebraAugHom p G).toRingHom := by
  let _ := isLocalRing_groupAlgebra p G hG
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun r ↦
    ⟨MonoidAlgebra.single 1 r, groupAlgebraAugHom_single p G 1 r⟩)).symm
/-- For every finite abelian $p$-group $G$, $\mathrm{rad}(\mathbb{F}_p[G])^{|G|} = 0$. -/
theorem maximalIdeal_pow_card_eq_bot_groupAlgebra (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    [Fintype G] (hG : IsPGroup p G) :
    (Ring.jacobson (MonoidAlgebra (ZMod p) G)) ^ Fintype.card G = ⊥ := by
  classical
  let _ := isLocalRing_groupAlgebra p G hG
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hmax : IsLocalRing.maximalIdeal (MonoidAlgebra (ZMod p) G) =
      RingHom.ker (groupAlgebraAugHom p G).toRingHom := by
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal, maximalIdeal_groupAlgebra_eq p G hG]
  set I := IsLocalRing.maximalIdeal (MonoidAlgebra (ZMod p) G)
  let gen := Finset.univ.image fun g : G ↦ MonoidAlgebra.single g (1 : ZMod p) - 1
  have hI_eq : I = Ideal.span (gen : Set (MonoidAlgebra (ZMod p) G)) := le_antisymm
    (fun y hy ↦ by
      change y ∈ I at hy; rw [hmax] at hy
      rw [mem_ker_groupAlgebraAugHom_eq_sum hy]
      exact Ideal.sum_mem _ fun g _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [gen])))
    (Ideal.span_le.mpr fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨g, _, rfl⟩
      change MonoidAlgebra.single g (1 : ZMod p) - 1 ∈ I
      rw [hmax, RingHom.mem_ker]; simp)
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := ⊥) (fun y hy ↦ ⟨Fintype.card G, by
    change y ∈ I at hy; rw [hmax] at hy
    simp [pow_card_eq_zero_of_mem_ker_groupAlgebraAugHom hG hy]⟩) ⟨gen, hI_eq.symm⟩
  let _ : FiniteDimensional (ZMod p) (MonoidAlgebra (ZMod p) G) :=
    (MonoidAlgebra.coeffLinearEquiv (ZMod p)).symm.finiteDimensional
  have hfin : Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) G) = Fintype.card G := by
    rw [(MonoidAlgebra.coeffLinearEquiv (ZMod p) :
      MonoidAlgebra (ZMod p) G ≃ₗ[ZMod p] G →₀ ZMod p).finrank_eq, Module.finrank_finsupp_self]
  have hstep : ∀ k : ℕ, 1 ≤ k → I ^ k ≠ ⊥ →
      Module.finrank (ZMod p) ((I ^ k).restrictScalars (ZMod p)) ≤ Fintype.card G - k := by
    intro k hk hne; induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · have hlt := Submodule.finrank_lt_finrank_of_lt (show I.restrictScalars (ZMod p) < ⊤ from
          (IsLocalRing.maximalIdeal.isMaximal _).lt_top)
        rw [finrank_top, hfin] at hlt; rw [pow_one]; omega
      · have hm_ne : I ^ m ≠ ⊥ := fun h0 ↦ hne (by rw [pow_succ, h0, Submodule.bot_mul])
        have ihm := ih (Nat.one_le_iff_ne_zero.mpr hm0) hm_ne
        have hlt_pow : I ^ (m + 1) < I ^ m := lt_of_le_of_ne (Ideal.pow_le_pow_right m.le_succ)
          fun heq ↦ hm_ne (by
            have hc (r : ℕ) : I ^ (m + r) = I ^ m := by
              induction r with
              | zero => simp
              | succ r ihr => rw [← Nat.add_assoc, pow_succ, ihr, ← pow_succ, heq]
            have hM0 : I ^ M = ⊥ := le_bot_iff.mp hM
            rw [← hc M, pow_add, hM0, Submodule.mul_bot])
        have := Submodule.finrank_lt_finrank_of_lt (show (I ^ (m + 1)).restrictScalars (ZMod p) <
          (I ^ m).restrictScalars (ZMod p) from hlt_pow); omega
  by_contra hne; have h0 := hstep (Fintype.card G) Fintype.card_pos hne
  rw [Nat.sub_self, Nat.le_zero, Submodule.finrank_eq_zero] at h0
  exact hne (Submodule.ext fun x ↦ by simpa using Submodule.ext_iff.mp h0 x)
/-- $\mathbb{F}_p[G]$ is a generalized Rickart $*$-ring for every finite abelian $p$-group $G$. -/
theorem isGenRickartStarRing_groupAlgebra (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    [Finite G] (hG : IsPGroup p G) : IsGenRickartStarRing (MonoidAlgebra (ZMod p) G) :=
  isGenRickartStarRing_of_isUnit_or_isNilpotent (isUnit_or_isNilpotent_groupAlgebra hG)
/-- For every nontrivial finite abelian $p$-group $G$, $\mathbb{F}_p[G]$ is not Rickart. -/
theorem not_isRickartStarRing_groupAlgebra (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    [Finite G] (hG : IsPGroup p G) [Nontrivial G] :
    ¬ IsRickartStarRing (MonoidAlgebra (ZMod p) G) := by
  classical
  let _ := Fintype.ofFinite G; obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine not_isRickartStarRing_of_isUnit_or_isNilpotent (isUnit_or_isNilpotent_groupAlgebra hG)
    ⟨MonoidAlgebra.single g 1 - 1, fun h0 ↦ ?_, ⟨Fintype.card G,
      pow_card_eq_zero_of_mem_ker_groupAlgebraAugHom hG (by rw [RingHom.mem_ker]; simp)⟩⟩
  have hc := congrArg (fun x : MonoidAlgebra (ZMod p) G ↦ x.coeff g) h0
  simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_zero, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at hc
  rw [Finsupp.single_apply, ite_eq_right hg.symm, sub_zero] at hc; exact one_ne_zero hc
/-- Multiplicative Klein four-group $\mathbb{Z}_2 \times \mathbb{Z}_2$. -/
abbrev KleinFourGroup : Type := Multiplicative (ZMod 2 × ZMod 2)
/-- Sharp nilpotency-index witness on $G = \mathbb{Z}_2 \times \mathbb{Z}_2$: $|G| = 4$, yet
every $y \in \mathrm{rad}(\mathbb{F}_2[G])$ has $y^2 = 0$ and $\mathrm{rad}(\mathbb{F}_2[G])^3 = 0$.
-/
theorem maximalIdeal_pow_three_eq_bot_kleinFour :
    Fintype.card KleinFourGroup = 4 ∧
      IsLocalRing (MonoidAlgebra (ZMod 2) KleinFourGroup) ∧
      (∀ y ∈ Ring.jacobson (MonoidAlgebra (ZMod 2) KleinFourGroup), y ^ 2 = 0) ∧
      (Ring.jacobson (MonoidAlgebra (ZMod 2) KleinFourGroup)) ^ 3 = ⊥ := by
  let G := KleinFourGroup
  have hG : IsPGroup 2 G := IsPGroup.iff_card.mpr ⟨2, by simp [G]⟩
  let _ := isLocalRing_groupAlgebra 2 G hG
  have hsq : ∀ y ∈ Ring.jacobson (MonoidAlgebra (ZMod 2) G), y ^ 2 = 0 := by
    intro y hy; rw [maximalIdeal_groupAlgebra_eq 2 G hG] at hy
    let _ := charP_monoidAlgebra_zmod 2 G
    let S : MonoidAlgebra (ZMod 2) G :=
      ∑ g : G, MonoidAlgebra.single 1 (y.coeff g) * (MonoidAlgebra.single g 1 - 1)
    rw [mem_ker_groupAlgebraAugHom_eq_sum hy]; change S ^ (2 ^ 1) = 0; rw [sum_pow_char_pow]
    refine Finset.sum_eq_zero fun g _ ↦ ?_; rw [mul_pow, sub_pow_char_pow, pow_one, one_pow]
    have hg2 : g ^ 2 = 1 := by
      rcases g with ⟨a, b⟩; change (2 • a, 2 • b) = (0, 0); fin_cases a <;> fin_cases b <;> rfl
    rw [← show (MonoidAlgebra.single g (1 : ZMod 2)) ^ 2 = 1 by
      change (MonoidAlgebra.of (ZMod 2) G g) ^ 2 = 1; rw [← map_pow, hg2, map_one],
      sub_self, mul_zero]
  refine ⟨by simp, inferInstance, hsq, ?_⟩
  let g₁ : G := Multiplicative.ofAdd ((1 : ZMod 2), 0)
  let g₂ : G := Multiplicative.ofAdd ((0 : ZMod 2), 1)
  let e₁ : MonoidAlgebra (ZMod 2) G := MonoidAlgebra.single g₁ 1 - 1
  let e₂ : MonoidAlgebra (ZMod 2) G := MonoidAlgebra.single g₂ 1 - 1
  have he_sq (g : G) : (MonoidAlgebra.single g (1 : ZMod 2) - 1) ^ 2 = 0 :=
    hsq _ (by rw [maximalIdeal_groupAlgebra_eq 2 G hG, RingHom.mem_ker]; simp)
  have hI_le : Ring.jacobson (MonoidAlgebra (ZMod 2) G) ≤ Ideal.span {e₁, e₂} := by
    intro y hy; rw [maximalIdeal_groupAlgebra_eq 2 G hG] at hy
    rw [mem_ker_groupAlgebraAugHom_eq_sum hy]
    refine Ideal.sum_mem _ fun g _ ↦ Ideal.mul_mem_left _ _ ?_
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd g).1 with ha | ha <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd g).2 with hb | hb <;>
      rw [show g = Multiplicative.ofAdd ((Multiplicative.toAdd g).1,
        (Multiplicative.toAdd g).2) from rfl, ha, hb]
    · change MonoidAlgebra.single (1 : G) (1 : ZMod 2) - 1 ∈ Ideal.span {e₁, e₂}
      rw [← MonoidAlgebra.one_def, sub_self]; exact zero_mem _
    · exact Ideal.subset_span (by simp [e₂, g₂])
    · exact Ideal.subset_span (by simp [e₁, g₁])
    · have hm : MonoidAlgebra.single g₁ (1 : ZMod 2) * MonoidAlgebra.single g₂ 1 =
          MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ZMod 2), 1)) 1 := by
        rw [MonoidAlgebra.single_mul_single, mul_one]; rfl
      rw [show MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ZMod 2), 1)) 1 -
          (1 : MonoidAlgebra (ZMod 2) G) = e₁ * e₂ + e₁ + e₂ by
        dsimp [e₁, e₂]; rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hm]; ring]
      exact add_mem (add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [e₁, g₁])))
        (Ideal.subset_span (by simp [e₁, g₁]))) (Ideal.subset_span (by simp [e₂, g₂]))
  refine le_bot_iff.mp (le_trans (Ideal.pow_right_mono hI_le 3) ?_)
  rw [pow_succ, pow_succ, pow_one]; intro z hz
  refine Submodule.mul_induction_on hz ?_ (fun _ _ hx hy ↦ add_mem hx hy)
  intro a ha b hb; refine Submodule.mul_induction_on ha ?_
    (fun _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
  intro u hu v hv; rw [Ideal.mem_span_pair] at hu hv hb
  rcases hu with ⟨u₁, u₂, rfl⟩; rcases hv with ⟨v₁, v₂, rfl⟩; rcases hb with ⟨b₁, b₂, rfl⟩
  have he1 : e₁ ^ 2 = 0 := he_sq g₁; have he2 : e₂ ^ 2 = 0 := he_sq g₂; rw [Submodule.mem_bot]
  linear_combination (u₁ * v₁ * b₁ * e₁ + u₁ * v₁ * b₂ * e₂ + u₁ * v₂ * b₁ * e₂ +
    u₂ * v₁ * b₁ * e₂) * he1 + (u₁ * v₂ * b₂ * e₁ + u₂ * v₁ * b₂ * e₁ + u₂ * v₂ * b₁ * e₁ +
    u₂ * v₂ * b₂ * e₂) * he2
/-- Every element of $\mathbb{Z}/p^n\mathbb{Z}$ ($p$ prime) is either a unit or nilpotent. -/
theorem isUnit_or_isNilpotent_zmod_prime_pow (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
    (x : ZMod (p ^ n)) : IsUnit x ∨ IsNilpotent x := by
  rcases eq_or_ne n 0 with rfl | hn
  · left; have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim x 1]; exact isUnit_one
  · by_cases hdvd : p ∣ x.val
    · right; obtain ⟨k, hk⟩ := hdvd
      exact ⟨n, by rw [show x = (p : ZMod (p ^ n)) * (k : ZMod (p ^ n)) by
        rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul], mul_pow, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul]⟩
    · left; have hu := (ZMod.isUnit_iff_coprime x.val (p ^ n)).mpr
        ((hp.1.coprime_iff_not_dvd.mpr hdvd).symm.pow_right n)
      rwa [ZMod.natCast_zmod_val] at hu
/-- For $1 \le n$ and prime $p$, $\mathbb{Z}/p^n\mathbb{Z}$ is a local ring. -/
theorem isLocalRing_zmod_prime_pow (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    IsLocalRing (ZMod (p ^ n)) := by
  let _ : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp.1.one_lt (by omega)⟩
  let _ := ZMod.nontrivial (p ^ n)
  exact isLocalRing_of_isUnit_or_isNilpotent (isUnit_or_isNilpotent_zmod_prime_pow p n)
/-- For every prime $p$ and $n \in \mathbb{N}$, $\mathbb{Z}/p^n\mathbb{Z}$ is gen. Rickart. -/
theorem isGenRickartStarRing_zmod_prime_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsGenRickartStarRing (ZMod (p ^ n)) :=
  isGenRickartStarRing_of_isUnit_or_isNilpotent (isUnit_or_isNilpotent_zmod_prime_pow p n)
/-- For every prime $p$ and $2 \le n$, $\mathbb{Z}/p^n\mathbb{Z}$ is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_zmod_prime_pow (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsRickartStarRing (ZMod (p ^ n)) := by
  let _ : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp.1.one_lt (by omega)⟩
  let _ := ZMod.nontrivial (p ^ n)
  refine not_isRickartStarRing_of_isUnit_or_isNilpotent (isUnit_or_isNilpotent_zmod_prime_pow p n)
    ⟨(p : ZMod (p ^ n)), fun hp0 ↦ ?_, ⟨n, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩⟩
  rw [ZMod.natCast_eq_zero_iff] at hp0
  have hp_lt : p < p ^ 2 := by have := hp.1.one_lt; nlinarith
  exact absurd (Nat.le_of_dvd hp.1.pos hp0) (not_le_of_gt
    (lt_of_lt_of_le hp_lt (Nat.pow_le_pow_right hp.1.pos hn)))
/-- Triple product $(\mathbb{C}[x,y]/(x,y)^m)\times \mathbb{F}_p[G]\times \mathbb{Z}/p^n\mathbb{Z}$
is generalized Rickart. -/
theorem isGenRickartStarRing_tripleProd (m : ℕ) (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    [Finite G] (hG : IsPGroup p G) (n : ℕ) :
    IsGenRickartStarRing (ComplexPolyQuot m × MonoidAlgebra (ZMod p) G × ZMod (p ^ n)) := by
  let _ := isGenRickartStarRing_complexPolyQuot m; let _ := isGenRickartStarRing_groupAlgebra p G hG
  let _ := isGenRickartStarRing_zmod_prime_pow p n; infer_instance
/-- Triple product $(\mathbb{C}[x,y]/(x,y)^m)\times \mathbb{F}_p[G]\times \mathbb{Z}/p^n\mathbb{Z}$
($2 \le m$) is not Rickart. -/
theorem not_isRickartStarRing_tripleProd {m : ℕ} (hm : 2 ≤ m) (p : ℕ)
    (G : Type*) [CommGroup G] (n : ℕ) :
    ¬ IsRickartStarRing (ComplexPolyQuot m × MonoidAlgebra (ZMod p) G × ZMod (p ^ n)) :=
  not_isRickartStarRing_prod_left (not_isRickartStarRing_complexPolyQuot hm)
end GroupAlgebraAndTripleProd

/-! ### 4. Hamilton Quaternions over $\mathbb{Z}/2\mathbb{Z}$ -/
section QuaternionZMod2
/-- Multiplication in `Quaternion (ZMod 2)` is commutative. -/
theorem quaternionZMod2_mul_comm (x y : Quaternion (ZMod 2)) : x * y = y * x := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    sub_eq_add_neg, ZMod.neg_eq_self_mod_two] <;> ring
/-- Every element $\alpha \in \mathbb{H}[\mathbb{Z}/2\mathbb{Z}]$ satisfies
$(\alpha - (a_0 + a_1 + a_2 + a_3))^2 = 0$. -/
theorem quaternionZMod2_sub_trace_sq_eq_zero (α : Quaternion (ZMod 2)) :
    (α - (↑(α.re + α.imI + α.imJ + α.imK) : Quaternion (ZMod 2))) ^ 2 = 0 := by
  rcases α with ⟨a, b, c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> (ext <;> decide)
/-- Every element of `Quaternion (ZMod 2)` is either a unit or nilpotent. -/
theorem isUnit_or_isNilpotent_quaternionZMod2 (α : Quaternion (ZMod 2)) :
    IsUnit α ∨ IsNilpotent α := by
  have hsq := quaternionZMod2_sub_trace_sq_eq_zero α
  rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) (α.re + α.imI + α.imJ + α.imK) with hs | hs
  · right; rw [hs, Quaternion.coe_zero, sub_zero] at hsq; exact ⟨2, hsq⟩
  · left; rw [hs, Quaternion.coe_one] at hsq
    have hα2 : α * α = 1 := by
      have h2 : (2 : Quaternion (ZMod 2)) = 0 := by
        rw [show (2 : Quaternion (ZMod 2)) = 1 + 1 from one_add_one_eq_two.symm]; ext <;> decide
      calc α * α = (α - 1) ^ 2 + 2 * α - 1 := by rw [sq]; noncomm_ring
        _ = 0 + 0 - 1 := by rw [hsq, h2, zero_mul]
        _ = 1 := by ext <;> decide
    exact ⟨⟨α, α, hα2, hα2⟩, rfl⟩
/-- `Quaternion (ZMod 2)` is a local ring. -/
theorem isLocalRing_quaternionZMod2 : IsLocalRing (Quaternion (ZMod 2)) :=
  isLocalRing_of_isUnit_or_isNilpotent isUnit_or_isNilpotent_quaternionZMod2
/-- `Quaternion (ZMod 2)` is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_quaternionZMod2 : IsGenRickartStarRing (Quaternion (ZMod 2)) :=
  isGenRickartStarRing_of_isUnit_or_isNilpotent isUnit_or_isNilpotent_quaternionZMod2
/-- `Quaternion (ZMod 2)` is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_quaternionZMod2 : ¬ IsRickartStarRing (Quaternion (ZMod 2)) :=
  not_isRickartStarRing_of_isUnit_or_isNilpotent isUnit_or_isNilpotent_quaternionZMod2
    ⟨⟨1, 1, 0, 0⟩, fun h0 ↦ one_ne_zero (congrArg QuaternionAlgebra.re h0),
      ⟨2, by rw [sq]; ext <;> decide⟩⟩
end QuaternionZMod2
end Papers.arxiv_2508_20842
