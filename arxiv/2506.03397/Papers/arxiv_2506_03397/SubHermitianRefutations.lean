module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, "Reinforcement Learning
   Enhanced Greedy Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$", arXiv:2506.03397
   (v1), https://arxiv.org/abs/2506.03397. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2506_03397.OnePointGoppaCodes
public import TauCeti.FieldTheory.Finite.PowAddSelf

/-!
# Affine Point Counts and Genuine-Carrier Refutations for Sections 3 and 4

This module formalizes finite-field affine point bounds, place-level finite-field obstructions, and
genuine-carrier refutations of the discrepant claims in Sections 3 and 4 of Vahid Nourozi,
*"Reinforcement Learning Enhanced Greedy Decoding for Quantum Stabilizer Codes over
$\mathbb{F}_q$"* (`arXiv:2506.03397v1`), under standard Lean axioms:

1. **Affine point count bounds on $\mathcal{X} : y^q + y = x^{q - 1}$ over $\mathbb{F}_{q^2}$**:
   over any finite field $K$ of cardinality $q^2$ ($q = p^n \ge 2$), every affine point $(a, b)$
   satisfies $a^{2q - 1} = a$, giving at most $(2q - 1)q = 2q^2 - q < q^3$ affine points
   (`card_subHermitianAffinePoints_le`, `card_subHermitianAffinePoints_lt_cube`), exact count
   $15 \neq 27$ over $\mathbb{F}_9 = \mathrm{GaloisField}\,3\,2$
   (`card_subHermitianAffinePoints_of_card_eq_nine`,
   `natCard_subHermitianAffinePoints_galoisField_three_two`), and exact count $3 + 1 = 4 \neq 7$
   over $\mathbb{F}_3 = \mathrm{ZMod}\,3$ (`card_subHermitianAffinePoints_zmod_three`).
2. **Place-level finite-field obstruction on genuine `Place K F` carriers**: over any finite field
   $K$ of order $q^2$ ($q = p^n \ge 2$), the function field $F / K$ of
   $\mathcal{X} : y^q + y = x^{q - 1}$ admits no $q^3$ pairwise distinct degree-$1$ places outside
   $P_\infty$ (`IsSubHermitianCoordinates.not_exists_cube_evaluationPlaces_of_card_eq_sq`), with
   non-vacuous witness over `GaloisField 3 2`
   (`exists_no_cube_evaluationPlaces_galoisField_three_two`).
3. **General-$q$ refutation of Theorem 3.5 / Theorem 4.2 $q$-power Hermitian self-orthogonality**:
   for every $q \ge 3$ and every $r \ge q^2 - 2$ (covering the entire Theorem 4.2 interval
   $q^2 - 2 \le r \le q^2 + q - 3$), the one-point code $C_r$ on $\mathcal{X}$ with $q^3$
   evaluation places is **not** $q$-power Hermitian self-orthogonal
   (`not_isHermitianSelfOrthogonal_subHermitianOnePointCode_of_sq_sub_two_le`,
   `IsSubHermitianCoordinates.not_isHermitianSelfOrthogonal_subHermitianOnePointCode_q3`, and
   non-vacuous witness `exists_not_isHermitianSelfOrthogonal_q3_r7`).
4. **Duality and dimension discrepancy witnesses at $q = 3$**:
   `IsSubHermitianCoordinates.finrank_euclideanDual_mul_degreeFactor_ne_q3_r1`,
   `IsSubHermitianCoordinates.finrank_subHermitianOnePointCode_discrepancy_q3`, and
   `prop_kr_discrepancy_q3`.

## Source correspondence

- `new.tex`, Sections 3 and 4 (`\label{2.12}`, `\label{prop:kr}`,
  `\label{thm:selfOrthogonal}`, `\label{qcode}`, lines 177–323): see
  `README.md#formalization-notes` and `Papers/arxiv-2506.03397/README.md`
  (`## Refuted Key Results`).
-/

public section

open Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2506_03397

/-! ### Part 1: Affine point count bounds on $\mathcal{X} : y^q + y = x^{q - 1}$ -/

/-- The finite set of affine points $\{(a, b) \in K^2 : b^q + b = a^{q - 1}\}$ of the curve
$\mathcal{X} : y^q + y = x^{q - 1}$ over a finite field $K$. -/
def subHermitianAffinePoints (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) :
    Finset (K × K) :=
  Finset.univ.filter fun p : K × K ↦ p.2 ^ q + p.2 = p.1 ^ (q - 1)

section AffinePoints
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Membership in `subHermitianAffinePoints K q`. -/
@[simp, grind =]
theorem mem_subHermitianAffinePoints_iff {q : ℕ} {p : K × K} :
    p ∈ subHermitianAffinePoints K q ↔ p.2 ^ q + p.2 = p.1 ^ (q - 1) := by
  simp [subHermitianAffinePoints]

/-- Over a finite field $K$ of cardinality $q^2$ where $q = p^n$, every affine solution
$(a, b) \in K^2$ of $b^q + b = a^{q - 1}$ satisfies $a^{2q - 1} = a$. -/
theorem fst_pow_two_mul_sub_one_eq_of_mem_subHermitianAffinePoints
    {p n : ℕ} [ExpChar K p] (hK : Fintype.card K = (p ^ n) ^ 2) {pt : K × K}
    (hpt : pt ∈ subHermitianAffinePoints K (p ^ n)) :
    pt.1 ^ (2 * p ^ n - 1) = pt.1 := by
  set q := p ^ n with hqdef
  have hq_pos : 0 < q := pow_pos (expChar_pos K p) n
  have hpow (z : K) : z ^ q ^ 2 = z := by rw [← hK]; exact FiniteField.pow_card z
  have heq : pt.2 ^ q + pt.2 = pt.1 ^ (q - 1) := mem_subHermitianAffinePoints_iff.mp hpt
  have htrace : (pt.1 ^ (q - 1)) ^ q = pt.1 ^ (q - 1) := by
    rw [← heq, hqdef, add_pow_expChar_pow, ← hqdef, ← pow_mul, ← sq, hpow, add_comm]
  have h1 : 2 * q - 1 = (q - 1) + q := by omega
  have h2 : (q - 1) * q + q = q ^ 2 := by
    rw [sq, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_self q)]
  calc
    pt.1 ^ (2 * q - 1) = pt.1 ^ (q - 1) * pt.1 ^ q := by rw [h1, pow_add]
    _ = (pt.1 ^ (q - 1)) ^ q * pt.1 ^ q := by rw [htrace]
    _ = pt.1 ^ ((q - 1) * q + q) := by rw [← pow_mul, ← pow_add]
    _ = pt.1 ^ (q ^ 2) := by rw [h2]
    _ = pt.1 := hpow pt.1

/-- **Upper bound on the affine $\mathbb{F}_{q^2}$-points of $\mathcal{X} : y^q + y = x^{q - 1}$**:
over a finite field $K$ of cardinality $q^2$ ($q = p^n \ge 2$), the affine curve
$y^q + y = x^{q - 1}$ has at most $(2q - 1)q = 2q^2 - q$ rational points in $K^2$. -/
theorem card_subHermitianAffinePoints_le {p n : ℕ} [ExpChar K p]
    (hK : Fintype.card K = (p ^ n) ^ 2) (hq : 2 ≤ p ^ n) :
    (subHermitianAffinePoints K (p ^ n)).card ≤ (2 * p ^ n - 1) * p ^ n := by
  set q := p ^ n with hqdef
  let A : Finset K := Finset.univ.filter fun a : K ↦ a ^ (2 * q - 1) = a
  let B : K → Finset K := fun a ↦ Finset.univ.filter fun b : K ↦ b ^ q + b = a ^ (q - 1)
  have hcard_le : (subHermitianAffinePoints K q).card ≤ (A.sigma B).card := by
    refine Finset.card_le_card_of_injOn (fun pt : K × K ↦ (⟨pt.1, pt.2⟩ : (_ : K) × K))
      (fun pt hpt ↦ ?_) (fun pt₁ _ pt₂ _ h ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_sigma]; rw [Finset.mem_coe] at hpt
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ pt.1,
        fst_pow_two_mul_sub_one_eq_of_mem_subHermitianAffinePoints hK hpt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ pt.2, mem_subHermitianAffinePoints_iff.mp hpt⟩⟩
    · exact Prod.ext (Sigma.mk.inj_iff.mp h).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hA : A.card ≤ 2 * q - 1 := by
    refine (Polynomial.card_le_degree_of_subset_roots (p := (X ^ (2 * q - 1) - X : K[X]))
      fun a ha ↦ ?_).trans (Polynomial.natDegree_X_pow_sub_X (R := K) (by omega)).le
    have ha' : a ^ (2 * q - 1) = a := (Finset.mem_filter.mp ha).2
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero (by omega))]; simp [ha']
  have hB : ∀ a : K, (B a).card ≤ q := by
    intro a
    have hdeg : (X ^ q + X - C (a ^ (q - 1)) : K[X]).natDegree = q := by
      rw [add_sub_assoc, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
      rw [degree_X_pow]
      exact (degree_X_sub_C_le _).trans_lt (by exact_mod_cast (by omega : 1 < q))
    refine (Polynomial.card_le_degree_of_subset_roots
      (p := (X ^ q + X - C (a ^ (q - 1)) : K[X])) fun b hb ↦ ?_).trans hdeg.le
    have hb' : b ^ q + b = a ^ (q - 1) := (Finset.mem_filter.mp hb).2
    rw [Polynomial.mem_roots (ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg]; omega))]; simp [hb']
  calc
    (subHermitianAffinePoints K q).card ≤ (A.sigma B).card := hcard_le
    _ = ∑ a ∈ A, (B a).card := Finset.card_sigma A B
    _ ≤ ∑ _a ∈ A, q := Finset.sum_le_sum fun a _ ↦ hB a
    _ = A.card * q := by simp
    _ ≤ (2 * q - 1) * q := Nat.mul_le_mul_right q hA

/-- For every $q = p^n \ge 2$, the number of affine $\mathbb{F}_{q^2}$-points on
$\mathcal{X} : y^q + y = x^{q - 1}$ is strictly less than $q^3$. -/
theorem card_subHermitianAffinePoints_lt_cube {p n : ℕ} [ExpChar K p]
    (hK : Fintype.card K = (p ^ n) ^ 2) (hq : 2 ≤ p ^ n) :
    (subHermitianAffinePoints K (p ^ n)).card < (p ^ n) ^ 3 := by
  have hle := card_subHermitianAffinePoints_le hK hq
  set q := p ^ n
  have h1 : 2 * q - 1 < 2 * q := by omega
  have h2 : 2 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq
  have hlt : (2 * q - 1) * q < q ^ 3 := by
    calc (2 * q - 1) * q < q ^ 2 * q := Nat.mul_lt_mul_of_pos_right (h1.trans_le h2) (by omega)
      _ = q ^ 3 := by ring
  exact hle.trans_lt hlt

/-- **Exact affine point count on $y^3 + y = x^2$ over $\mathbb{F}_9$**: over any finite field $K$
of cardinality $9$, the affine curve $y^3 + y = x^2$ has exactly $15 \neq 27 = 3^3$ rational
points. -/
theorem card_subHermitianAffinePoints_of_card_eq_nine [CharP K 3]
    (hK : Fintype.card K = 9) :
    (subHermitianAffinePoints K 3).card = 15 := by
  have : ExpChar K 3 := ExpChar.prime (by decide : Nat.Prime 3)
  have hK' : Fintype.card K = (3 ^ 1) ^ 2 := by simpa using hK
  have hKnat : Nat.card K = (3 ^ 1) ^ 2 := by rw [Nat.card_eq_fintype_card, hK']
  let A : Finset K := Finset.univ.filter fun a : K ↦ a ^ 5 = a
  let A' : Finset K := Finset.univ.filter fun a : K ↦ a ^ 4 + 1 = 0
  let B : K → Finset K := fun a ↦ Finset.univ.filter fun b : K ↦ b ^ 3 + b = a ^ 2
  have hcard_sigma : (subHermitianAffinePoints K 3).card = (A.sigma B).card := by
    refine Finset.card_bij (fun pt _ ↦ (⟨pt.1, pt.2⟩ : (_ : K) × K))
      (fun pt hpt ↦ ?_) (fun pt₁ _ pt₂ _ h ↦ ?_) (fun s hs ↦ ?_)
    · rw [Finset.mem_sigma]
      have hpt' : pt ∈ subHermitianAffinePoints K (3 ^ 1) := by
        simpa [mem_subHermitianAffinePoints_iff] using hpt
      have ha5 : pt.1 ^ 5 = pt.1 := by
        simpa using fst_pow_two_mul_sub_one_eq_of_mem_subHermitianAffinePoints hK' hpt'
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ pt.1, ha5⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ pt.2, mem_subHermitianAffinePoints_iff.mp hpt⟩⟩
    · exact Prod.ext (Sigma.mk.inj_iff.mp h).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    · rw [Finset.mem_sigma] at hs
      exact ⟨(s.1, s.2), mem_subHermitianAffinePoints_iff.mpr (Finset.mem_filter.mp hs.2).2, rfl⟩
  have hA_le : A.card ≤ 5 := by
    refine (Polynomial.card_le_degree_of_subset_roots (p := (X ^ 5 - X : K[X]))
      fun a ha ↦ ?_).trans (Polynomial.natDegree_X_pow_sub_X (R := K) (by decide)).le
    have ha' : a ^ 5 = a := (Finset.mem_filter.mp ha).2
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero (by decide))]; simp [ha']
  have hA'_le : A'.card ≤ 4 := by
    have hdeg : (X ^ 4 + 1 : K[X]).natDegree = 4 := by rw [← C_1, natDegree_X_pow_add_C]
    refine (Polynomial.card_le_degree_of_subset_roots (p := (X ^ 4 + 1 : K[X]))
      fun a ha ↦ ?_).trans hdeg.le
    have ha' : a ^ 4 + 1 = 0 := (Finset.mem_filter.mp ha).2
    rw [Polynomial.mem_roots (ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg]; decide))]
    simpa using ha'
  have huniv : (Finset.univ : Finset K) ⊆ A ∪ A' := by
    intro a _; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have ha9 : a ^ 9 - a = 0 := by rw [← hK, FiniteField.pow_card, sub_self]
    have hfac : (a ^ 5 - a) * (a ^ 4 + 1) = 0 := by
      calc (a ^ 5 - a) * (a ^ 4 + 1) = a ^ 9 - a := by ring
        _ = 0 := ha9
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl ⟨Finset.mem_univ a, sub_eq_zero.mp h1⟩
    · exact Or.inr ⟨Finset.mem_univ a, h2⟩
  have hA_card : A.card = 5 := by
    have h9 : 9 ≤ (A ∪ A').card := by
      rw [← hK, ← Finset.card_univ]; exact Finset.card_le_card huniv
    have hunion := Finset.card_union_le A A'; omega
  have hB_card : ∀ a ∈ A, (B a).card = 3 := by
    intro a ha
    have ha5 : a ^ 5 = a := (Finset.mem_filter.mp ha).2
    have hc : (a ^ 2) ^ (3 ^ 1) = a ^ 2 := by
      calc (a ^ 2) ^ (3 ^ 1) = a ^ 5 * a := by ring
        _ = a * a := by rw [ha5]
        _ = a ^ 2 := by ring
    have hcard := TauCeti.FiniteField.natCard_pow_add_self_eq (p := 3) (n := 1) hKnat hc
    rw [Nat.card_eq_fintype_card] at hcard
    simpa [pow_one, Fintype.card_subtype, B] using hcard
  rw [hcard_sigma, Finset.card_sigma, Finset.sum_congr rfl hB_card, Finset.sum_const,
    hA_card, smul_eq_mul]

end AffinePoints

/-- Concrete instantiation of `card_subHermitianAffinePoints_of_card_eq_nine` on
`GaloisField 3 2`: the affine curve $y^3 + y = x^2$ over $\mathbb{F}_9$ has $15 \neq 27$ points. -/
theorem natCard_subHermitianAffinePoints_galoisField_three_two :
    Nat.card {p : GaloisField 3 2 × GaloisField 3 2 // p.2 ^ 3 + p.2 = p.1 ^ 2} = 15 ∧
      Nat.card {p : GaloisField 3 2 × GaloisField 3 2 // p.2 ^ 3 + p.2 = p.1 ^ 2} ≠ 3 ^ 3 := by
  classical
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; decide
  have h15 := card_subHermitianAffinePoints_of_card_eq_nine hcard
  have hnat : Nat.card {p : GaloisField 3 2 × GaloisField 3 2 // p.2 ^ 3 + p.2 = p.1 ^ 2} =
      (subHermitianAffinePoints (GaloisField 3 2) 3).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, subHermitianAffinePoints]
  rw [hnat, h15]; exact ⟨rfl, by decide⟩

/-- On $\mathcal{X} : y^3 + y = x^2$ over $\mathbb{F}_3 = \mathrm{ZMod}\,3$, there are exactly $3$
affine $\mathbb{F}_3$-points, so including $P_\infty$ gives $|\mathcal{X}(\mathbb{F}_3)| = 4 \neq 7
= 3^2 - 3 + 1$. -/
theorem card_subHermitianAffinePoints_zmod_three :
    (subHermitianAffinePoints (ZMod 3) 3).card = 3 ∧
      (subHermitianAffinePoints (ZMod 3) 3).card + 1 = 4 ∧
      (subHermitianAffinePoints (ZMod 3) 3).card + 1 ≠ 3 ^ 2 - 3 + 1 := by
  decide

/-- Discrepancy witness for the one-point code dimension formulas at $q = 3$:
- For $q = 3, r = 7 \in (0, 27)$, the expression $r(q^2 - q + 1) - \frac{(q - 1)(q - 2)}{2}$
  evaluates to $48 > 27 = 3^3$, whereas $T(7) = 7$.
- For $q = 3, r = 10 > 3^3 - 3^2 - 3 \cdot 3 = 9$, $10 < 27 = 3^3$ and $T(10) = 10 \neq 27$. -/
theorem prop_kr_discrepancy_q3 :
    (7 : ℤ) * ((3 : ℤ) ^ 2 - 3 + 1) - ((3 - 1) * (3 - 2) / 2 : ℕ) = 48 ∧
      (3 : ℤ) ^ 3 < 48 ∧
      semigroupCount 3 7 = 7 ∧
      (3 : ℤ) ^ 3 - (3 : ℤ) ^ 2 - 3 * 3 < 10 ∧
      semigroupCount 3 10 = 10 ∧
      semigroupCount 3 10 ≠ 3 ^ 3 := by
  have h7 : semigroupCount 3 7 = 7 := by
    simpa using semigroupCount_natCast_eq_of_le (q := 3) (R := 7) (by decide) (by decide)
  have h10 : semigroupCount 3 10 = 10 := by
    simpa using semigroupCount_natCast_eq_of_le (q := 3) (R := 10) (by decide) (by decide)
  rw [h7, h10]
  decide

/-! ### Part 2: Genuine-carrier duality, dimension, Hermitian, and place-level refutations -/

namespace IsSubHermitianCoordinates

section DiscrepancyCounterexamples
variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] [Fintype ι]
variable {x y : F} (h : IsSubHermitianCoordinates K 3 x y)
include h

/-- **Genuine-carrier duality discrepancy for $G = r(q^2 - q + 1)P_\infty$ ($q = 3, r = 1$)**:
on $\mathcal{X} : y^3 + y = x^2$ with $(3 : K) = 0$ and $|\iota| = 27$ pairwise distinct rational
evaluation places outside $P_\infty$, $\dim_K C_{\mathcal{L}}(D, 7 P_\infty)^\perp = 20$ whereas
$\dim_K C_{|\iota| + 3^2 - 3 \cdot 3 - 1} = 26$, so the two codes are unequal. -/
theorem finrank_euclideanDual_mul_degreeFactor_ne_q3_r1 (hchar : (3 : K) = 0)
    {P : ι → Place K F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace (by decide)) (hcard : Fintype.card ι = 3 ^ 3) :
    Module.finrank K
        (Submodule.euclideanDual
          (h.subHermitianOnePointCode (by decide) hP hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1)))) = 20 ∧
      Module.finrank K
        (h.subHermitianOnePointCode (by decide) hP hPne
          ((Fintype.card ι : ℤ) + (3 : ℤ) ^ 2 - 3 * 3 - 1)) = 26 ∧
      Submodule.euclideanDual
        (h.subHermitianOnePointCode (by decide) hP hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1))) ≠
        h.subHermitianOnePointCode (by decide) hP hPne
          ((Fintype.card ι : ℤ) + (3 : ℤ) ^ 2 - 3 * 3 - 1) := by
  have hchar' : ((3 : ℕ) : K) = 0 := by simpa using hchar
  have hlt7 : (1 * ((3 : ℤ) ^ 2 - 3 + 1)) < Fintype.card ι := by rw [hcard]; decide
  have hdim7 : Module.finrank K
      (h.subHermitianOnePointCode (by decide) hP hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1))) = 7 := by
    rw [h.finrank_subHermitianOnePointCode_of_lt_card (by decide) hchar' hPinj hP hPne hlt7]
    exact semigroupCount_natCast_eq_of_le (q := 3) (R := 7) (by decide) (by decide)
  have hdual20 : Module.finrank K
      (Submodule.euclideanDual
        (h.subHermitianOnePointCode (by decide) hP hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1)))) = 20 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual
      (h.subHermitianOnePointCode (by decide) hP hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1)))
    rw [hcard, hdim7] at hsum; omega
  have h26_eq : (Fintype.card ι : ℤ) + (3 : ℤ) ^ 2 - 3 * 3 - 1 = 26 := by rw [hcard]; decide
  have hlt26 : (Fintype.card ι : ℤ) + (3 : ℤ) ^ 2 - 3 * 3 - 1 < Fintype.card ι := by
    rw [hcard]; decide
  have hdim26 : Module.finrank K
      (h.subHermitianOnePointCode (by decide) hP hPne
        ((Fintype.card ι : ℤ) + (3 : ℤ) ^ 2 - 3 * 3 - 1)) = 26 := by
    rw [h.finrank_subHermitianOnePointCode_of_lt_card (by decide) hchar' hPinj hP hPne hlt26,
      h26_eq]
    exact semigroupCount_natCast_eq_of_le (q := 3) (R := 26) (by decide) (by decide)
  refine ⟨hdual20, hdim26, fun heq ↦ by rw [heq] at hdual20; omega⟩

/-- **Genuine-carrier one-point code dimension discrepancy at $q = 3$**: on
$\mathcal{X} : y^3 + y = x^2$ with $(3 : K) = 0$ and $|\iota| = 27$ pairwise distinct rational
evaluation places outside $P_\infty$, $\dim_K C_7 = 7 \neq 48$ and $\dim_K C_{10} = 10 \neq 27$
despite $3^3 - 3^2 - 3 \cdot 3 < 10$. -/
theorem finrank_subHermitianOnePointCode_discrepancy_q3 (hchar : (3 : K) = 0)
    {P : ι → Place K F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace (by decide)) (hcard : Fintype.card ι = 3 ^ 3) :
    Module.finrank K (h.subHermitianOnePointCode (by decide) hP hPne 7) = 7 ∧
      Module.finrank K (h.subHermitianOnePointCode (by decide) hP hPne 7) ≠ 48 ∧
      (3 : ℤ) ^ 3 - (3 : ℤ) ^ 2 - 3 * 3 < 10 ∧
      Module.finrank K (h.subHermitianOnePointCode (by decide) hP hPne 10) = 10 ∧
      Module.finrank K (h.subHermitianOnePointCode (by decide) hP hPne 10) ≠ 3 ^ 3 := by
  have hchar' : ((3 : ℕ) : K) = 0 := by simpa using hchar
  have hlt7 : (7 : ℤ) < Fintype.card ι := by rw [hcard]; decide
  have hlt10 : (10 : ℤ) < Fintype.card ι := by rw [hcard]; decide
  have hdim7 : Module.finrank K (h.subHermitianOnePointCode (by decide) hP hPne 7) = 7 := by
    rw [h.finrank_subHermitianOnePointCode_of_lt_card (by decide) hchar' hPinj hP hPne hlt7]
    exact semigroupCount_natCast_eq_of_le (q := 3) (R := 7) (by decide) (by decide)
  have hdim10 : Module.finrank K (h.subHermitianOnePointCode (by decide) hP hPne 10) = 10 := by
    rw [h.finrank_subHermitianOnePointCode_of_lt_card (by decide) hchar' hPinj hP hPne hlt10]
    exact semigroupCount_natCast_eq_of_le (q := 3) (R := 10) (by decide) (by decide)
  rw [hdim7, hdim10]; decide

/-- **Failure of $3$-power Hermitian self-orthogonality of $C_r$ for every $r \ge 7$ at $q = 3$**:
on $\mathcal{X} : y^3 + y = x^2$ with $(3 : K) = 0$ and $|\iota| = 27$ pairwise distinct rational
evaluation places outside $P_\infty$ at which $x^9 - x$ vanishes, for every integer $r \ge 7$ (in
particular $r \in \{7, 8, 9\}$ with $r \le 3^2 + 3 - 3$), $C_r$ is not $3$-power Hermitian
self-orthogonal. -/
theorem not_isHermitianSelfOrthogonal_subHermitianOnePointCode_q3 (hchar : (3 : K) = 0)
    {P : ι → Place K F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace (by decide)) (hcard : Fintype.card ι = 3 ^ 3)
    (hroot : ∀ i, 1 ≤ (P i).ord (x ^ (3 ^ 2) - x)) {r : ℤ} (hr : 7 ≤ r) :
    ¬ IsHermitianSelfOrthogonal 3
      (h.subHermitianOnePointCode (by decide) hP hPne r : Set (ι → K)) :=
  fun horth_r ↦ by
  have hq : 2 ≤ 3 := by decide
  have hchar' : ((3 : ℕ) : K) = 0 := by simpa using hchar
  have hsub := h.subHermitianOnePointCode_mono hq hP hPne hr
  have horth7 : IsHermitianSelfOrthogonal 3
      (h.subHermitianOnePointCode hq hP hPne 7 : Set (ι → K)) := by
    rw [isHermitianSelfOrthogonal_iff] at horth_r ⊢
    exact fun a ha b hb ↦ horth_r a (hsub ha) b (hsub hb)
  have hf7 : x * y ^ 2 ∈ riemannRochSpace ((7 : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hq)) := by
    have h1 : x ^ 1 * y ^ 2 ∈ riemannRochSpace ((7 : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hq)) :=
      (h.pow_x_mul_pow_y_mem_riemannRochSpace_iff hq 7 1 2).mpr (by rw [poleWeight_def]; decide)
    rwa [pow_one] at h1
  have hf21 := h.pow_mem_riemannRochSpace_mul_inftyPlace hq 7 hf7
  set hG7 := h.coeff_zsmul_inftyPlace_eq_zero hq hPne 7
  set hG21 := h.coeff_zsmul_inftyPlace_eq_zero hq hPne 21
  let c : ι → K := Divisor.goppaEvalLinearMap hP hG7 ⟨x * y ^ 2, hf7⟩
  have hc7 : c ∈ h.subHermitianOnePointCode hq hP hPne 7 := by
    rw [subHermitianOnePointCode_def]
    exact Divisor.mem_goppaEvalCode_iff.mpr ⟨⟨x * y ^ 2, hf7⟩, rfl⟩
  have hpow_mem : powVec 3 c ∈ Submodule.euclideanDual (h.subHermitianOnePointCode hq hP hPne 7) :=
    (isHermitianSelfOrthogonal_iff_powVec_mem_euclideanDual 3 _).mp horth7 c hc7
  have hdual := h.euclideanDual_subHermitianOnePointCode_eq hq hchar' hPinj hP hPne hcard hroot 7
  have hnum : (Fintype.card ι : ℤ) + ((3 : ℕ) : ℤ) ^ 2 - 3 * ((3 : ℕ) : ℤ) - 7 = 20 := by
    rw [hcard]; decide
  rw [hdual, hnum, subHermitianOnePointCode_def] at hpow_mem
  obtain ⟨g, hg⟩ := Divisor.mem_goppaEvalCode_iff.mp hpow_mem
  have hg21 : g.1 ∈ riemannRochSpace ((21 : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hq)) :=
    riemannRochSpace_mono
      (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by decide : (20 : ℤ) ≤ 21)) g.2
  have heval_eq : Divisor.goppaEvalLinearMap hP hG21 ⟨(x * y ^ 2) ^ 3, hf21⟩ =
      Divisor.goppaEvalLinearMap hP hG21 ⟨g.1, hg21⟩ := by
    ext i
    have hi : Divisor.goppaEvalLinearMap hP hG21 ⟨g.1, hg21⟩ i = powVec 3 c i := by
      rw [← hg, Divisor.goppaEvalLinearMap_apply, Divisor.goppaEvalLinearMap_apply]
    rw [hi, powVec_apply, Divisor.goppaEvalLinearMap_apply]; dsimp only [c]
    rw [Divisor.goppaEvalLinearMap_apply, ← map_pow]; rfl
  have hdeg21 : Divisor.degree ((21 : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hq)) <
      Fintype.card ι := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq,
      Nat.cast_one, mul_one, hcard]; decide
  have hinj21 := Divisor.goppaEvalLinearMap_injective_of_degree_lt (h.isFunctionField hq)
    hPinj hP hG21 hdeg21
  have hf20 : x ^ 3 * y ^ 6 ∈
      riemannRochSpace ((20 : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hq)) := by
    have hval : (x * y ^ 2) ^ 3 = g.1 := congrArg Subtype.val (hinj21 heval_eq)
    rw [show x ^ 3 * y ^ 6 = (x * y ^ 2) ^ 3 by ring, hval]; exact g.2
  have h21_le_20 := (h.pow_x_mul_pow_y_mem_riemannRochSpace_iff hq 20 3 6).mp hf20
  rw [poleWeight_def] at h21_le_20; omega

end DiscrepancyCounterexamples

section GeneralDisproofs

/-- **General-$q$ refutation of $q$-power Hermitian self-orthogonality for $r \ge q^2 - 2$**
(Theorem 3.5 `\label{thm:selfOrthogonal}` and Theorem 4.2 `\label{qcode}`): on
$\mathcal{X} : y^q + y = x^{q - 1}$ with $q \ge 3$, $(q : K) = 0$, and $|\iota| = q^3$ pairwise
distinct rational evaluation places outside $P_\infty$ at which $x^{q^2} - x$ vanishes, for every
integer $r \ge q^2 - 2$ (covering the entire Theorem 4.2 interval $q^2 - 2 \le r \le q^2 + q - 3$),
the one-point code $C_r$ is **not** $q$-power Hermitian self-orthogonal (witnessed by
$f = x^{q - 2} y^2 \in \mathcal{L}((q^2 - 2)P_\infty)$, whose $q$-th power has pole order
$q^3 - 2q > q^3 - 3q + 2$). -/
theorem not_isHermitianSelfOrthogonal_subHermitianOnePointCode_of_sq_sub_two_le
    {K F ι : Type*} [Field K] [Field F] [Algebra K F] [Fintype ι]
    {q : ℕ} {x y : F} (h : IsSubHermitianCoordinates K q x y)
    (hq3 : 3 ≤ q) (hchar : (q : K) = 0)
    {P : ι → Place K F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace (by omega)) (hcard : Fintype.card ι = q ^ 3)
    (hroot : ∀ i, 1 ≤ (P i).ord (x ^ (q ^ 2) - x)) {r : ℤ}
    (hr : (q : ℤ) ^ 2 - 2 ≤ r) :
    ¬ IsHermitianSelfOrthogonal q
      (h.subHermitianOnePointCode (by omega) hP hPne r : Set (ι → K)) := by
  intro horth_r
  have hq : 2 ≤ q := by omega
  set r₀ : ℤ := (q : ℤ) ^ 2 - 2
  have hsub := h.subHermitianOnePointCode_mono hq hP hPne hr
  have horth0 : IsHermitianSelfOrthogonal q
      (h.subHermitianOnePointCode hq hP hPne r₀ : Set (ι → K)) := by
    rw [isHermitianSelfOrthogonal_iff] at horth_r ⊢
    exact fun a ha b hb ↦ horth_r a (hsub ha) b (hsub hb)
  have hpw : ((poleWeight q (q - 2, 2) : ℕ) : ℤ) = r₀ := by
    rw [poleWeight_def]
    have h1 : (q - 2) * q + 2 * (q - 1) = q ^ 2 - 2 := by
      zify [show 2 ≤ q by omega, show 1 ≤ q by omega, show 2 ≤ q ^ 2 by nlinarith]
      ring
    rw [h1, Nat.cast_sub (by nlinarith : 2 ≤ q ^ 2), Nat.cast_pow, Nat.cast_ofNat]
  have hf0 : x ^ (q - 2) * y ^ 2 ∈
      riemannRochSpace (r₀ • WeilDivisor.ofPoint (h.inftyPlace hq)) :=
    (h.pow_x_mul_pow_y_mem_riemannRochSpace_iff hq r₀ (q - 2) 2).mpr (by rw [hpw])
  have hfq := h.pow_mem_riemannRochSpace_mul_inftyPlace hq r₀ hf0
  set hG0 := h.coeff_zsmul_inftyPlace_eq_zero hq hPne r₀
  set hGq := h.coeff_zsmul_inftyPlace_eq_zero hq hPne ((q : ℤ) * r₀)
  let c : ι → K := Divisor.goppaEvalLinearMap hP hG0 ⟨x ^ (q - 2) * y ^ 2, hf0⟩
  have hc0 : c ∈ h.subHermitianOnePointCode hq hP hPne r₀ := by
    rw [subHermitianOnePointCode_def]
    exact Divisor.mem_goppaEvalCode_iff.mpr ⟨⟨x ^ (q - 2) * y ^ 2, hf0⟩, rfl⟩
  have hpow_mem : powVec q c ∈
      Submodule.euclideanDual (h.subHermitianOnePointCode hq hP hPne r₀) :=
    (isHermitianSelfOrthogonal_iff_powVec_mem_euclideanDual q _).mp horth0 c hc0
  have hdual := h.euclideanDual_subHermitianOnePointCode_eq hq hchar hPinj hP hPne hcard hroot r₀
  set d₀ : ℤ := (Fintype.card ι : ℤ) + (q : ℤ) ^ 2 - 3 * q - r₀
  rw [hdual, subHermitianOnePointCode_def] at hpow_mem
  obtain ⟨g, hg⟩ := Divisor.mem_goppaEvalCode_iff.mp hpow_mem
  have hd₀_lt : d₀ < (q : ℤ) * r₀ := by
    have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
    have hcardZ : (Fintype.card ι : ℤ) = (q : ℤ) ^ 3 := by rw [hcard, Nat.cast_pow]
    dsimp only [d₀, r₀]
    rw [hcardZ]
    linarith
  have hgq : g.1 ∈ riemannRochSpace (((q : ℤ) * r₀) • WeilDivisor.ofPoint (h.inftyPlace hq)) :=
    riemannRochSpace_mono (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) hd₀_lt.le) g.2
  have heval_eq :
      Divisor.goppaEvalLinearMap hP hGq ⟨(x ^ (q - 2) * y ^ 2) ^ q, hfq⟩ =
        Divisor.goppaEvalLinearMap hP hGq ⟨g.1, hgq⟩ := by
    ext i
    have hi : Divisor.goppaEvalLinearMap hP hGq ⟨g.1, hgq⟩ i = powVec q c i := by
      rw [← hg, Divisor.goppaEvalLinearMap_apply, Divisor.goppaEvalLinearMap_apply]
    rw [hi, powVec_apply, Divisor.goppaEvalLinearMap_apply]; dsimp only [c]
    rw [Divisor.goppaEvalLinearMap_apply, ← map_pow]; rfl
  have hdeg_lt :
      Divisor.degree (((q : ℤ) * r₀) • WeilDivisor.ofPoint (h.inftyPlace hq)) < Fintype.card ι := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq, Nat.cast_one, mul_one,
      hcard, Nat.cast_pow]
    have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
    dsimp only [r₀]
    nlinarith
  have hinj := Divisor.goppaEvalLinearMap_injective_of_degree_lt (h.isFunctionField hq)
    hPinj hP hGq hdeg_lt
  have hval : (x ^ (q - 2) * y ^ 2) ^ q = g.1 := congrArg Subtype.val (hinj heval_eq)
  have hfg : x ^ ((q - 2) * q) * y ^ (2 * q) ∈
      riemannRochSpace (d₀ • WeilDivisor.ofPoint (h.inftyPlace hq)) := by
    rw [show x ^ ((q - 2) * q) * y ^ (2 * q) = (x ^ (q - 2) * y ^ 2) ^ q by
      rw [mul_pow, ← pow_mul, ← pow_mul], hval]
    exact g.2
  have hpwq := (h.pow_x_mul_pow_y_mem_riemannRochSpace_iff hq d₀ ((q - 2) * q) (2 * q)).mp hfg
  have hpwq_eq : ((poleWeight q ((q - 2) * q, 2 * q) : ℕ) : ℤ) = (q : ℤ) * r₀ := by
    rw [poleWeight_def]
    push_cast
    rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub (by omega : 1 ≤ q)]
    dsimp only [r₀]
    ring
  rw [hpwq_eq] at hpwq
  linarith

/-- **Place-level finite-field obstruction on $\mathcal{X} : y^q + y = x^{q - 1}$ over
$\mathbb{F}_{q^2}$** (Section 3 setup and Theorem 4.2 `\label{qcode}`): over any finite field $K$
of cardinality $q^2$ ($q = p^n \ge 2$), the function field $F / K$ of $\mathcal{X}$ does **not**
admit $q^3$ pairwise distinct degree-$1$ places outside $P_\infty$ (at most $(2q - 1) q < q^3$
exist). -/
theorem not_exists_cube_evaluationPlaces_of_card_eq_sq
    {K F ι : Type*} [Field K] [Fintype K] [Field F] [Algebra K F] [Fintype ι]
    {p n : ℕ} [ExpChar K p] (hK : Fintype.card K = (p ^ n) ^ 2) (hq : 2 ≤ p ^ n)
    {x y : F} (h : IsSubHermitianCoordinates K (p ^ n) x y) :
    ¬ ∃ (P : ι → Place K F),
      Fintype.card ι = (p ^ n) ^ 3 ∧
      Function.Injective P ∧
      (∀ i, (P i).degree = 1) ∧
      (∀ i, P i ≠ h.inftyPlace hq) := by
  classical
  rintro ⟨P, hcard, hPinj, hP, hPne⟩
  set q := p ^ n with hqdef
  have hF := h.isFunctionField hq
  have hx_mem : ∀ i, x ∈ (P i).integers := fun i ↦
    (P i).mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg_of_ne_inftyPlace hq (hPne i))
  have hy_mem : ∀ i, y ∈ (P i).integers := fun i ↦
    (P i).mem_integers_iff_ord_nonneg.mpr (h.ord_y_nonneg_of_ne_inftyPlace hq (hPne i))
  let a : ι → K := fun i ↦ (P i).evalAtRational (hP i) ⟨x, hx_mem i⟩
  let b : ι → K := fun i ↦ (P i).evalAtRational (hP i) ⟨y, hy_mem i⟩
  have hab : ∀ i, (a i, b i) ∈ subHermitianAffinePoints K q := fun i ↦ by
    rw [mem_subHermitianAffinePoints_iff]
    have hrel : (⟨y, hy_mem i⟩ : (P i).integers) ^ q + ⟨y, hy_mem i⟩ =
        (⟨x, hx_mem i⟩ : (P i).integers) ^ (q - 1) := by
      apply Subtype.ext
      exact h.equation
    have hmap := congrArg ((P i).evalAtRational (hP i)) hrel
    rw [map_add, map_pow, map_pow] at hmap
    exact hmap
  have ha_root : ∀ i, (a i) ^ (2 * q - 1) = a i := fun i ↦
    fst_pow_two_mul_sub_one_eq_of_mem_subHermitianAffinePoints hK (hab i)
  have hu_ne : ∀ c : K, x - algebraMap K F c ≠ 0 := fun c hc ↦ by
    have hx_eq : x = algebraMap K F c := sub_eq_zero.mp hc
    exact h.transcendental_x (hx_eq ▸ isAlgebraic_algebraMap c)
  let u : K → Fˣ := fun c ↦ Units.mk0 (x - algebraMap K F c) (hu_ne c)
  have hord_infty : ∀ c : K, (h.inftyPlace hq).ord (u c : F) = -(q : ℤ) := fun c ↦ by
    change (h.inftyPlace hq).ord (x - algebraMap K F c) = -(q : ℤ)
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [map_zero, sub_zero]
      exact h.ord_inftyPlace_x hq
    · have hcF : -algebraMap K F c ≠ 0 :=
        neg_ne_zero.mpr ((map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr hc0)
      have hlt : (h.inftyPlace hq).ord x < (h.inftyPlace hq).ord (-algebraMap K F c) := by
        rw [Place.ord_neg, Place.ord_algebraMap, h.ord_inftyPlace_x hq]
        omega
      rw [sub_eq_add_neg,
        (h.inftyPlace hq).ord_add_eq_min_of_ord_ne h.transcendental_x.ne_zero hcF hlt.ne,
        min_eq_left hlt.le, h.ord_inftyPlace_x hq]
  have hord_other : ∀ (c : K) (Q : Place K F), Q ≠ h.inftyPlace hq → 0 ≤ Q.ord (u c : F) :=
    fun c Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp
      (sub_mem (Q.mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg_of_ne_inftyPlace hq hQ))
        (Q.algebraMap_mem_integers c))
  have hpoles : ∀ c : K, Divisor.poles hF (u c) = (q : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hq) :=
    fun c ↦ Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF
      (hord_infty c) (fun Q hQ ↦ hord_other c Q hQ)
  have hzeros_card : ∀ c : K, (Divisor.zeros hF (u c)).support.card ≤ q := fun c ↦ by
    have hdeg : Divisor.degree (Divisor.zeros hF (u c)) = q := by
      rw [Divisor.degree_zeros_eq_degree_poles hF (u c), hpoles c, Divisor.degree_zsmul,
        Divisor.degree_ofPoint, h.degree_inftyPlace hq, Nat.cast_one, mul_one]
    rw [Divisor.degree_eq_sum_support] at hdeg
    have hle : ((Divisor.zeros hF (u c)).support.card : ℤ) ≤
        ∑ Q ∈ (Divisor.zeros hF (u c)).support, (Divisor.zeros hF (u c)) Q * (Q.degree : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun Q hQ ↦ ?_
      have hpos := (Divisor.mem_support_zeros_iff hF).mp hQ
      have hZ1 : 1 ≤ (Divisor.zeros hF (u c)) Q := by
        change 1 ≤ (Divisor.zeros hF (u c)).coeff Q
        rw [Divisor.coeff_zeros]; omega
      have hdeg1 : (1 : ℤ) ≤ (Q.degree : ℤ) := by
        exact_mod_cast Q.one_le_degree_of_isFunctionField hF
      rw [Nat.cast_one]
      nlinarith
    omega
  have hPi_mem : ∀ i, P i ∈ (Divisor.zeros hF (u (a i))).support := fun i ↦ by
    rw [Divisor.mem_support_zeros_iff hF]
    change 0 < (P i).ord (x - algebraMap K F (a i))
    have h1 : 1 ≤ (P i).ord (x - algebraMap K F (a i)) :=
      (P i).one_le_ord_sub_evalAtRational (hP i) (z := ⟨x, hx_mem i⟩) (hu_ne (a i))
    omega
  let A : Finset K := Finset.univ.filter fun c : K ↦ c ^ (2 * q - 1) = c
  have hA : A.card ≤ 2 * q - 1 := by
    refine (Polynomial.card_le_degree_of_subset_roots (p := (X ^ (2 * q - 1) - X : K[X]))
      fun c hc ↦ ?_).trans (Polynomial.natDegree_X_pow_sub_X (R := K) (by omega)).le
    have hc' : c ^ (2 * q - 1) = c := (Finset.mem_filter.mp hc).2
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero (by omega))]; simp [hc']
  let S := A.sigma fun c ↦ (Divisor.zeros hF (u c)).support
  have hle_S : Fintype.card ι ≤ S.card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun i : ι ↦ (⟨a i, P i⟩ : (_ : K) × Place K F))
      (fun i _ ↦ ?_) (fun i₁ _ i₂ _ hij ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_sigma]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ (a i), ha_root i⟩, hPi_mem i⟩
    · exact hPinj (eq_of_heq (Sigma.mk.inj_iff.mp hij).2)
  have hS_le : S.card ≤ (2 * q - 1) * q := by
    calc S.card = ∑ c ∈ A, (Divisor.zeros hF (u c)).support.card := Finset.card_sigma _ _
      _ ≤ ∑ _c ∈ A, q := Finset.sum_le_sum fun c _ ↦ hzeros_card c
      _ = A.card * q := by simp
      _ ≤ (2 * q - 1) * q := Nat.mul_le_mul_right q hA
  have hlt : (2 * q - 1) * q < q ^ 3 := by
    have h1 : 2 * q - 1 < 2 * q := by omega
    have h2 : 2 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq
    calc (2 * q - 1) * q < q ^ 2 * q := Nat.mul_lt_mul_of_pos_right (h1.trans_le h2) (by omega)
      _ = q ^ 3 := by ring
  omega

end GeneralDisproofs

end IsSubHermitianCoordinates

/-- **Non-vacuous finite-field refutation over $\mathbb{F}_9 = \mathrm{GaloisField}\,3\,2$**:
there exists a genuine function field $F / \mathbb{F}_9$ with `IsSubHermitianCoordinates` on
$y^3 + y = x^2$, and it admits no $27$ pairwise distinct $\mathbb{F}_9$-rational places outside
$P_\infty$. -/
theorem exists_no_cube_evaluationPlaces_galoisField_three_two :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 3 2) F) (x y : F)
      (h : IsSubHermitianCoordinates (GaloisField 3 2) 3 x y),
      ¬ ∃ (P : Fin 27 → Place (GaloisField 3 2) F),
        Function.Injective P ∧
        (∀ i, (P i).degree = 1) ∧
        (∀ i, P i ≠ h.inftyPlace (by decide)) := by
  classical
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : ExpChar (GaloisField 3 2) 3 := ExpChar.prime Nat.prime_three
  have hK : Fintype.card (GaloisField 3 2) = (3 ^ 1) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; decide
  obtain ⟨F, hField, hAlg, x, y, h⟩ :=
    exists_isSubHermitianCoordinates (GaloisField 3 2) (q := 3) (by decide)
  refine ⟨F, hField, hAlg, x, y, h, fun ⟨P, hPinj, hP, hPne⟩ ↦ ?_⟩
  exact h.not_exists_cube_evaluationPlaces_of_card_eq_sq (p := 3) (n := 1) hK (by decide)
    ⟨P, by decide, hPinj, hP, hPne⟩

/-- **Concrete witness separating Euclidean self-orthogonality from $3$-power Hermitian
self-orthogonality at $q = 3, r = 7$**: over $K = \overline{\mathbb{F}_3}$, $C_7$ on
$y^3 + y = x^2$ satisfies $C_7 \le C_7^\perp$ while $C_7 \not\subseteq C_7^{\perp H}$. -/
theorem exists_not_isHermitianSelfOrthogonal_q3_r7 :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (AlgebraicClosure (ZMod 3)) F) (x y : F)
      (h : IsSubHermitianCoordinates (AlgebraicClosure (ZMod 3)) 3 x y)
      (P : Fin 27 → Place (AlgebraicClosure (ZMod 3)) F) (hP : ∀ i, (P i).degree = 1)
      (hPne : ∀ i, P i ≠ h.inftyPlace (by decide)),
      Function.Injective P ∧ (∀ i, 1 ≤ (P i).ord (x ^ 9 - x)) ∧
      h.subHermitianOnePointCode (by decide) hP hPne 7 ≤
        Submodule.euclideanDual (h.subHermitianOnePointCode (by decide) hP hPne 7) ∧
      ¬ IsHermitianSelfOrthogonal 3
        (h.subHermitianOnePointCode (by decide) hP hPne 7 :
          Set (Fin 27 → AlgebraicClosure (ZMod 3))) := by
  obtain ⟨F, hField, hAlg, x, y, h, P, hP, hPne, hPinj, hroot, -, -, hself⟩ :=
    exists_subHermitianOnePointCode_witness_q3
  have hchar : (3 : AlgebraicClosure (ZMod 3)) = 0 := by
    have h0 : ((3 : ℕ) : AlgebraicClosure (ZMod 3)) = 0 := by
      rw [← map_natCast (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))),
        CharP.cast_eq_zero (ZMod 3) 3, map_zero]
    simpa using h0
  exact ⟨F, hField, hAlg, x, y, h, P, hP, hPne, hPinj, hroot, hself,
    h.not_isHermitianSelfOrthogonal_subHermitianOnePointCode_q3 hchar hPinj hP hPne
      (by decide) hroot le_rfl⟩

end Papers.arxiv_2506_03397
