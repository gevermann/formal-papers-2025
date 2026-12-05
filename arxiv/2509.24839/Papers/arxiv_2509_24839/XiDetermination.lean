module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Björn Kriepke, Gohar Kyureghyan,
   "There are siblings of χ which are permutations for n even", arXiv:2509.24839 (v1),
   https://arxiv.org/abs/2509.24839. Original paper copyright (c) 2025 Björn Kriepke and
   Gohar Kyureghyan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Papers.arxiv_2509_24839.GlobalPermutations

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part II): Determination of `ξ(f)`, Remark 1, and Corollary 2

Formalizes Theorem 3, Remark 1, and Corollary 2 of Kriepke and Kyureghyan (`arXiv:2509.24839v1`):

- **Theorem 3 (`thm:determination_of_xi`)**:
  - `not_bijective_evalGammas_iff`: for $F \in \mathbb{F}_2[X]$ with $F(0) = 1$, `evalGammas n F`
    fails to be a permutation on $\mathbb{F}_2^n$ ($n \ge 1$) iff $2\mathrm{ord}(g) \mid n$ for
    some irreducible factor $g$ of $F$.
  - `isGenSetForNonInv_evalGammas`, `xiMinSet_evalGammas_eq`,
    `xiMinSet_evalGammas_eq_of_antichain`, `finite_xiMinSet_evalGammas`, `infinite_polyInvSet`:
    $\{2\mathrm{ord}(g_i)\}$ generates $\mathbb{N}_{\ge 1} \setminus \mathrm{inv}(f)$, the unique
    minimal generating set $\xi(f)$ is its divisibility-minimal elements (matching
    $\{2\mathrm{ord}(g_i)\}$ whenever the orders form an antichain), $\xi(f)$ is finite, and
    $\mathrm{inv}(f)$ is infinite.
  - `theorem3_antichain_counterexample`: counterexample at $F = 1 + X^3$ showing $\{2, 6\}$ is not
    the minimal generating set $\xi(f) = \{2\}$ when the antichain condition is omitted.
- **Remark 1 & Corollary 2**:
  - `exists_irreducible_polyOrder_eq`, `exists_evalGammas_isGenSet_of_finset`,
    `exists_evalGammas_xiMinSet_of_antichain`, `remark1_counterexample_two_six`: realization of
    odd-halved divisibility antichains $T = \{2t_1, \dots, 2t_u\}$ as $\xi(f)$, and counterexample
    at $T = \{2, 6\}$.
  - `xiMinSet_evalGammas_subset_two_mul_dvd` (`cor:xi_is_subset`):
    $\xi(f) \subseteq \{2\ell : \ell \mid 2^{\deg g_i} - 1\}$ for $F(0) = 1$.
  - `corollary2_counterexample_X`: counterexample at $F(X) = X$ showing $F(0) = 1$ ($f \in G$)
    is required in Corollary 2.

## Main declarations

- `Papers.«arxiv-2509.24839».not_bijective_evalGammas_iff`,
  `Papers.«arxiv-2509.24839».isGenSetForNonInv_evalGammas`,
  `Papers.«arxiv-2509.24839».xiMinSet_evalGammas_eq`: Theorem 3 (`thm:determination_of_xi`).
- `Papers.«arxiv-2509.24839».theorem3_antichain_counterexample`: Theorem 3 counterexample.
- `Papers.«arxiv-2509.24839».exists_evalGammas_xiMinSet_of_antichain`: Remark 1.
- `Papers.«arxiv-2509.24839».xiMinSet_evalGammas_subset_two_mul_dvd`: Corollary 2.
- `Papers.«arxiv-2509.24839».corollary2_counterexample_X`: Corollary 2 counterexample.

## Source correspondence

- `siblings_chi_n_even.tex` (`arXiv:2509.24839v1`): Section 3
  (Theorem 3, Remark 1, and Corollary 2).
-/

@[expose] public section

namespace Papers.arxiv_2509_24839

open BooleanFunction Polynomial

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma poly_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

private lemma zmod2_poly_ne_zero_of_eval_zero_eq_one {P : (ZMod 2)[X]} (hP : P.eval 0 = 1) :
    P ≠ 0 := fun h ↦ by
  rw [h, eval_zero] at hP
  exact absurd hP (by decide)

private lemma eq_of_associated_zmod2 {a b : (ZMod 2)[X]} (h : Associated a b) : a = b := by
  rcases h with ⟨v, rfl⟩
  have hvu := v.isUnit
  rw [Polynomial.isUnit_iff] at hvu
  rcases hvu with ⟨r, hr, hr_eq⟩
  rcases zmod2_eq_zero_or_one r with rfl | rfl
  · simp at hr
  · rw [← hr_eq, map_one, mul_one]

private lemma poly_add_sq (P Q : (ZMod 2)[X]) : (P + Q) ^ 2 = P ^ 2 + Q ^ 2 := by
  have hself : P * Q + P * Q = 0 := by
    ext k
    rw [coeff_add, coeff_zero]
    rcases zmod2_eq_zero_or_one ((P * Q).coeff k) with h | h <;> rw [h] <;> decide
  calc (P + Q) ^ 2 = P ^ 2 + (P * Q + P * Q) + Q ^ 2 := by ring
    _ = P ^ 2 + 0 + Q ^ 2 := by rw [hself]
    _ = P ^ 2 + Q ^ 2 := by ring

private lemma eval_zero_eq_one_of_dvd {F g : (ZMod 2)[X]} (hF0 : F.eval 0 = 1)
    (hdvd : g ∣ F) : g.eval 0 = 1 := by
  rcases hdvd with ⟨Q, rfl⟩
  rw [eval_mul] at hF0
  rcases zmod2_eq_zero_or_one (g.eval 0) with h | h
  · simp [h] at hF0
  · exact h

private lemma mem_normalizedFactors_of_dvd' {a p : (ZMod 2)[X]} (ha : a ≠ 0)
    (hp : Irreducible p) (hdvd : p ∣ a) :
    p ∈ UniqueFactorizationMonoid.normalizedFactors a := by
  obtain ⟨u, huM, hassoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd ha hp hdvd
  rwa [eq_of_associated_zmod2 hassoc]

private lemma isCoprime_multiset_prod_left {R : Type*} [CommRing R] (M : Multiset R) (c : R) :
    IsCoprime M.prod c ↔ ∀ g ∈ M, IsCoprime g c := by
  induction M using Multiset.induction_on with
  | empty => simp [isCoprime_one_left]
  | cons a s ih =>
    rw [Multiset.prod_cons, IsCoprime.mul_left_iff, ih]
    simp

/-! ### Theorem 3: Determination of `ξ(f)` and `inv(f)` for `f ∈ G` -/

section Theorem3

/-- For any $F \in \mathbb{F}_2[X]$ with $F(0) = 1$ and any $n \ge 1$, `evalGammas n F` fails to be
a permutation on $\mathbb{F}_2^n$ if and only if $n$ is divisible by $2\mathrm{ord}(g)$ for
some irreducible factor $g$ of $F$. -/
theorem not_bijective_evalGammas_iff {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1)
    {n : ℕ} (hn : 0 < n) :
    ¬ Function.Bijective (evalGammas n F) ↔
      ∃ g ∈ (UniqueFactorizationMonoid.normalizedFactors F).toFinset, 2 * polyOrder g ∣ n := by
  have hF_ne : F ≠ 0 := zmod2_poly_ne_zero_of_eval_zero_eq_one hF0
  let M := UniqueFactorizationMonoid.normalizedFactors F
  have hMF : M.prod = F :=
    eq_of_associated_zmod2 (UniqueFactorizationMonoid.prod_normalizedFactors hF_ne)
  rcases Nat.even_or_odd n with heven | hodd
  · set s := n.factorization 2
    set m := n / 2 ^ s
    have hs : 1 ≤ s :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.ne' (even_iff_two_dvd.mp heven)
    have hnm : n = 2 ^ s * m := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
    have hbij_iff : Function.Bijective (evalGammas n F) ↔
        EuclideanDomain.gcd F (1 + X ^ m) = 1 :=
      (bijective_evalGammas_iff heven hn hF0).1.trans
        ((bijective_evalGammas_iff heven hn hF0).2.1.trans
          (bijective_evalGammas_iff heven hn hF0).2.2)
    have hcop_F : IsCoprime F (1 + X ^ m) ↔ ∀ g ∈ M, IsCoprime g (1 + X ^ m) := by
      rw [← hMF, isCoprime_multiset_prod_left]
    rw [hbij_iff, ← isCoprime_zmod2_poly_iff_gcd_eq_one, hcop_F]
    push Not
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hgM, hnotcop⟩
      have hgirr : Irreducible g :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor g hgM
      have hgdvdF : g ∣ F := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hgM
      have hg0 : g.eval 0 = 1 := eval_zero_eq_one_of_dvd hF0 hgdvdF
      have hgdvd_m : g ∣ X ^ m + 1 := by
        rw [add_comm]
        by_contra hdvd
        exact hnotcop ((hgirr.coprime_iff_not_dvd).mpr hdvd)
      have hord_m : polyOrder g ∣ m := (dvd_X_pow_add_one_iff_polyOrder_dvd hg0 m).mp hgdvd_m
      have hord_n : 2 * polyOrder g ∣ n := by
        rw [hnm]
        exact mul_dvd_mul (dvd_pow_self 2 (by omega)) hord_m
      exact ⟨g, Multiset.mem_toFinset.mpr hgM, hord_n⟩
    · rintro ⟨g, hgfin, h2ord⟩
      have hgM : g ∈ M := Multiset.mem_toFinset.mp hgfin
      have hgirr : Irreducible g :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor g hgM
      have hgdvdF : g ∣ F := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hgM
      have hg0 : g.eval 0 = 1 := eval_zero_eq_one_of_dvd hF0 hgdvdF
      have hgodd : Odd (polyOrder g) := odd_polyOrder_of_irreducible hgirr hg0
      have hord_m : polyOrder g ∣ m := by
        have h1 : polyOrder g ∣ 2 ^ s * m := dvd_trans (dvd_mul_left (polyOrder g) 2)
          (by rwa [← hnm])
        exact (hgodd.coprime_two_left.pow_left s).symm.dvd_of_dvd_mul_left h1
      have hgdvd_m : g ∣ 1 + X ^ m := by
        rw [add_comm]
        exact (dvd_X_pow_add_one_iff_polyOrder_dvd hg0 m).mpr hord_m
      exact ⟨g, hgM, fun hcop ↦ (hgirr.coprime_iff_not_dvd).mp hcop hgdvd_m⟩
  · constructor
    · intro hnot
      exact absurd (bijective_evalGammas_of_odd hodd hF0) hnot
    · rintro ⟨g, _, ⟨q, hq⟩⟩
      rcases hodd with ⟨k, rfl⟩
      have hev : Even (2 * k + 1) := ⟨polyOrder g * q, by rw [hq, mul_assoc, two_mul]⟩
      exact absurd hev (by intro ⟨m, hm⟩; omega)

/-- For $F \in \mathbb{F}_2[X]$ with
$F(0) = 1$, the set $\{2\mathrm{ord}(g) : g \text{ irreducible factor of } F\}$ generates
$\mathbb{N}_{\ge 1} \setminus \mathrm{inv}(\psi([F]))$. -/
theorem isGenSetForNonInv_evalGammas {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    IsGenSetForNonInv (fun n ↦ evalGammas n F)
      (((UniqueFactorizationMonoid.normalizedFactors F).toFinset.image
        fun g ↦ 2 * polyOrder g : Finset ℕ) : Set ℕ) := by
  refine ⟨?_, fun n hn ↦ ?_⟩
  · intro d hd
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset] at hd
    rcases hd with ⟨g, hgM, rfl⟩
    have hg0 : g.eval 0 = 1 :=
      eval_zero_eq_one_of_dvd hF0 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hgM)
    have hdpos : 0 < 2 * polyOrder g := by
      have := polyOrder_pos hg0
      omega
    refine ⟨hdpos, fun hbij ↦ ?_⟩
    have hnot := (not_bijective_evalGammas_iff hF0 hdpos).mpr
      ⟨g, Multiset.mem_toFinset.mpr hgM, dvd_rfl⟩
    exact hnot hbij.2
  · simp only [mem_invSet_iff, hn, true_and, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, Multiset.mem_toFinset]
    rw [not_bijective_evalGammas_iff hF0 hn]
    constructor
    · rintro ⟨g, hgfin, hdvd⟩
      exact ⟨2 * polyOrder g, ⟨g, Multiset.mem_toFinset.mp hgfin, rfl⟩, hdvd⟩
    · rintro ⟨d, ⟨g, hgM, rfl⟩, hdvd⟩
      exact ⟨g, Multiset.mem_toFinset.mpr hgM, hdvd⟩

/-- For $F \in \mathbb{F}_2[X]$ with $F(0) = 1$,
the unique minimal generating set $\xi(\psi([F]))$ equals the divisibility-minimal elements of
$\{2\mathrm{ord}(g) : g \text{ irreducible factor of } F\}$. -/
theorem xiMinSet_evalGammas_eq {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    xiMinSet (fun n ↦ evalGammas n F) =
      minimalDivElements
        (((UniqueFactorizationMonoid.normalizedFactors F).toFinset.image
          fun g ↦ 2 * polyOrder g : Finset ℕ) : Set ℕ) :=
  xiMinSet_eq_minimalDivElements_of_isGenSet (isGenSetForNonInv_evalGammas hF0)

/-- When the irreducible factors of $F$ have pairwise non-divisible orders (an antichain under
divisibility), $\xi(\psi([F])) = \{2\mathrm{ord}(g_i)\}$. -/
theorem xiMinSet_evalGammas_eq_of_antichain {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1)
    (hanti : IsDivAntichain
      (((UniqueFactorizationMonoid.normalizedFactors F).toFinset.image
        fun g ↦ 2 * polyOrder g : Finset ℕ) : Set ℕ)) :
    xiMinSet (fun n ↦ evalGammas n F) =
      (((UniqueFactorizationMonoid.normalizedFactors F).toFinset.image
        fun g ↦ 2 * polyOrder g : Finset ℕ) : Set ℕ) :=
  (eq_xiMinSet_of_isGenSet_of_isDivAntichain (isGenSetForNonInv_evalGammas hF0) hanti).symm

/-- For $F = g^e$ ($e \ge 1$) with $g$ irreducible and $g(0) = 1$, $\xi(\psi([g^e])) =
\{2\mathrm{ord}(g)\}$. -/
theorem xiMinSet_evalGammas_of_irreducible_pow {g : (ZMod 2)[X]} (hg : Irreducible g)
    (hg0 : g.eval 0 = 1) {e : ℕ} (he : 1 ≤ e) :
    xiMinSet (fun n ↦ evalGammas n (g ^ e)) = {2 * polyOrder g} := by
  have hpow0 : (g ^ e).eval 0 = 1 := by simp [hg0]
  have hgmem : g ∈ (UniqueFactorizationMonoid.normalizedFactors (g ^ e)).toFinset :=
    Multiset.mem_toFinset.mpr (mem_normalizedFactors_of_dvd'
      (zmod2_poly_ne_zero_of_eval_zero_eq_one hpow0) hg (dvd_pow_self g (by omega)))
  have hgen : IsGenSetForNonInv (fun n ↦ evalGammas n (g ^ e)) {2 * polyOrder g} := by
    refine ⟨?_, fun n hn ↦ ?_⟩
    · intro d hd
      rw [Set.mem_singleton_iff.mp hd]
      have hdpos : 0 < 2 * polyOrder g := by have := polyOrder_pos hg0; omega
      exact ⟨hdpos, fun hbij ↦ (not_bijective_evalGammas_iff hpow0 hdpos).mpr
        ⟨g, hgmem, dvd_rfl⟩ hbij.2⟩
    · simp only [mem_invSet_iff, hn, true_and, Set.mem_singleton_iff, exists_eq_left]
      rw [not_bijective_evalGammas_iff hpow0 hn]
      constructor
      · rintro ⟨q, hqfin, hqdvd⟩
        have hqM := Multiset.mem_toFinset.mp hqfin
        have hqirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqM
        have hqdvd_g : q ∣ g := hqirr.prime.dvd_of_dvd_pow
          (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqM)
        rw [← eq_of_associated_zmod2 (hqirr.associated_of_dvd hg hqdvd_g)]
        exact hqdvd
      · exact fun hdvd ↦ ⟨g, hgmem, hdvd⟩
  have hanti : IsDivAntichain ({2 * polyOrder g} : Set ℕ) := fun a ha b hb _ ↦ by
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  exact (eq_xiMinSet_of_isGenSet_of_isDivAntichain hgen hanti).symm

/-- For every $F \in \mathbb{F}_2[X]$ with $F(0) = 1$,
$\xi(\psi([F]))$ is finite. -/
theorem finite_xiMinSet_evalGammas {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    (xiMinSet (fun n ↦ evalGammas n F)).Finite := by
  rw [xiMinSet_evalGammas_eq hF0]
  exact (Finset.finite_toSet _).subset fun _ hd ↦ hd.1

/-- For every $F \in \mathbb{F}_2[X]$ with
$F(0) = 1$, $\mathrm{inv}(\psi([F]))$ is infinite (since it contains all odd positive integers). -/
theorem infinite_polyInvSet {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    (polyInvSet F).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ 2 * k + 1) (fun a b h ↦ by dsimp at h; omega) fun k ↦ ?_
  exact ⟨by omega, bijective_evalGammas_of_odd ⟨k, rfl⟩ hF0⟩

private lemma natDegree_one_add_X_add_X_sq :
    (1 + X + X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
  have h1X : (1 + X : (ZMod 2)[X]).natDegree ≤ 1 := (natDegree_add_le 1 X).trans (by simp)
  have hlt : (1 + X : (ZMod 2)[X]).natDegree < (X ^ 2 : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]

/-- $1 + X + X^2$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_one_add_X_add_X_sq :
    Irreducible (1 + X + X ^ 2 : (ZMod 2)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
  · rw [natDegree_one_add_X_add_X_sq]
    decide
  · simp only [IsRoot, eval_add, eval_one, eval_pow, eval_X]
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

/-- The multiplicative order of $1 + X + X^2$ in $\mathbb{F}_2[X]$ is $3$. -/
theorem polyOrder_one_add_X_add_X_sq :
    polyOrder (1 + X + X ^ 2 : (ZMod 2)[X]) = 3 := by
  have h1XX0 : (1 + X + X ^ 2 : (ZMod 2)[X]).eval 0 = 1 := by simp
  have hprod : (1 + X ^ 3 : (ZMod 2)[X]) = (1 + X) * (1 + X + X ^ 2) := by
    apply sub_eq_zero.mp
    calc (1 + X ^ 3 : (ZMod 2)[X]) - (1 + X) * (1 + X + X ^ 2)
        = 2 * (-X - X ^ 2) := by ring
      _ = 0 := by rw [poly_two_eq_zero, zero_mul]
  have hdvd3 : (1 + X + X ^ 2 : (ZMod 2)[X]) ∣ X ^ 3 + 1 :=
    ⟨1 + X, by rw [mul_comm, ← hprod, add_comm]⟩
  have hle3 : polyOrder (1 + X + X ^ 2 : (ZMod 2)[X]) ≤ 3 :=
    Nat.le_of_dvd (by decide) ((dvd_X_pow_add_one_iff_polyOrder_dvd h1XX0 3).mp hdvd3)
  have hpos := polyOrder_pos h1XX0
  have hne1 : polyOrder (1 + X + X ^ 2 : (ZMod 2)[X]) ≠ 1 := by
    intro h1
    have hdvd1 := polyOrder_dvd_X_pow_add_one h1XX0
    rw [h1, pow_one] at hdvd1
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd1 (fun h0 ↦ by
      have := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h0
      simp at this)
    rw [natDegree_one_add_X_add_X_sq] at hdeg
    have hdegX1 : (X + C 1 : (ZMod 2)[X]).natDegree = 1 := natDegree_X_add_C 1
    simp only [map_one] at hdegX1
    omega
  have hne2 : polyOrder (1 + X + X ^ 2 : (ZMod 2)[X]) ≠ 2 := by
    intro h2
    have hdvd2 := polyOrder_dvd_X_pow_add_one h1XX0
    rw [h2] at hdvd2
    have hsq : (X ^ 2 + 1 : (ZMod 2)[X]) = (1 + X) ^ 2 := by
      rw [poly_add_sq, one_pow, add_comm]
    rw [hsq] at hdvd2
    have hdvd1X : (1 + X + X ^ 2 : (ZMod 2)[X]) ∣ 1 + X :=
      irreducible_one_add_X_add_X_sq.prime.dvd_of_dvd_pow hdvd2
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd1X (fun h0 ↦ by
      have := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h0
      simp at this)
    rw [natDegree_one_add_X_add_X_sq] at hdeg
    have hdeg1X : (1 + X : (ZMod 2)[X]).natDegree = 1 := by
      rw [add_comm, ← map_one C]
      exact natDegree_X_add_C 1
    omega
  omega

/-- **Source Erratum Counterexample for Theorem 3** ($F = 1 + X^3$):
over $\mathbb{F}_2$, $1 + X^3 = (1 + X)(1 + X + X^2)$ factors into two distinct irreducibles
$g_1 = 1 + X$ ($\mathrm{ord}(g_1) = 1$, $2\mathrm{ord}(g_1) = 2$) and
$g_2 = 1 + X + X^2$ ($\mathrm{ord}(g_2) = 3$, $2\mathrm{ord}(g_2) = 6$), yet the
unique minimal generating set is $\xi(\psi([1 + X^3])) = \{2\} \ne \{2, 6\}$. -/
theorem theorem3_antichain_counterexample :
    (1 + X ^ 3 : (ZMod 2)[X]) = (1 + X) * (1 + X + X ^ 2) ∧
    Irreducible (1 + X : (ZMod 2)[X]) ∧
    Irreducible (1 + X + X ^ 2 : (ZMod 2)[X]) ∧
    2 * polyOrder (1 + X : (ZMod 2)[X]) = 2 ∧
    2 * polyOrder (1 + X + X ^ 2 : (ZMod 2)[X]) = 6 ∧
    xiMinSet (fun n ↦ evalGammas n (1 + X ^ 3)) = {2} ∧
    6 ∉ xiMinSet (fun n ↦ evalGammas n (1 + X ^ 3)) := by
  have hprod : (1 + X ^ 3 : (ZMod 2)[X]) = (1 + X) * (1 + X + X ^ 2) := by
    apply sub_eq_zero.mp
    calc (1 + X ^ 3 : (ZMod 2)[X]) - (1 + X) * (1 + X + X ^ 2)
        = 2 * (-X - X ^ 2) := by ring
      _ = 0 := by rw [poly_two_eq_zero, zero_mul]
  have hirr1 : Irreducible (1 + X : (ZMod 2)[X]) := by
    refine Polynomial.irreducible_of_degree_eq_one ?_
    have hne : (1 + X : (ZMod 2)[X]) ≠ 0 := by
      intro h
      have := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h
      simp at this
    rw [Polynomial.degree_eq_natDegree hne, add_comm, ← map_one C, natDegree_X_add_C]
    rfl
  have hirr2 : Irreducible (1 + X + X ^ 2 : (ZMod 2)[X]) :=
    irreducible_one_add_X_add_X_sq
  have h1X0 : (1 + X : (ZMod 2)[X]).eval 0 = 1 := by simp
  have hF0 : (1 + X ^ 3 : (ZMod 2)[X]).eval 0 = 1 := by simp
  have hord1 : polyOrder (1 + X : (ZMod 2)[X]) = 1 := by
    refine le_antisymm (Nat.le_of_dvd (by decide)
      ((dvd_X_pow_add_one_iff_polyOrder_dvd h1X0 1).mp ?_)) (polyOrder_pos h1X0)
    rw [pow_one, add_comm]
  have hord2 : polyOrder (1 + X + X ^ 2 : (ZMod 2)[X]) = 3 := polyOrder_one_add_X_add_X_sq
  have hg1mem : (1 + X : (ZMod 2)[X]) ∈
      (UniqueFactorizationMonoid.normalizedFactors (1 + X ^ 3)).toFinset :=
    Multiset.mem_toFinset.mpr (mem_normalizedFactors_of_dvd'
      (zmod2_poly_ne_zero_of_eval_zero_eq_one hF0) hirr1 ⟨1 + X + X ^ 2, hprod⟩)
  have hgen : IsGenSetForNonInv (fun n ↦ evalGammas n (1 + X ^ 3)) {2} := by
    refine ⟨?_, fun n hn ↦ ?_⟩
    · intro d hd
      rw [Set.mem_singleton_iff.mp hd]
      exact ⟨by decide, fun hbij ↦ (not_bijective_evalGammas_iff hF0 (by decide : 0 < 2)).mpr
        ⟨1 + X, hg1mem, by rw [hord1]⟩ hbij.2⟩
    · simp only [mem_invSet_iff, hn, true_and, Set.mem_singleton_iff, exists_eq_left]
      rw [not_bijective_evalGammas_iff hF0 hn]
      constructor
      · rintro ⟨g, hgfin, hgdvd⟩
        have hgM := Multiset.mem_toFinset.mp hgfin
        have hgirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hgM
        have hgdvdF := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hgM
        rw [hprod] at hgdvdF
        rcases hgirr.prime.dvd_mul.mp hgdvdF with hg1 | hg2
        · rw [eq_of_associated_zmod2 (hgirr.associated_of_dvd hirr1 hg1), hord1, mul_one] at hgdvd
          exact hgdvd
        · rw [eq_of_associated_zmod2 (hgirr.associated_of_dvd hirr2 hg2), hord2] at hgdvd
          exact dvd_trans (by decide : 2 ∣ 2 * 3) hgdvd
      · exact fun h2n ↦ ⟨1 + X, hg1mem, by rwa [hord1, mul_one]⟩
  have hanti : IsDivAntichain ({2} : Set ℕ) := fun a ha b hb _ ↦ by
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  have hxi : xiMinSet (fun n ↦ evalGammas n (1 + X ^ 3)) = {2} :=
    (eq_xiMinSet_of_isGenSet_of_isDivAntichain hgen hanti).symm
  refine ⟨hprod, hirr1, hirr2, by rw [hord1], by rw [hord2], hxi, ?_⟩
  rw [hxi]
  simp

end Theorem3

/-! ### Remark 1 and Corollary 2 -/

section Remark1AndCorollary2

private lemma prime_dvd_finset_prod {R ι : Type*} [CommRing R] {p : R}
    (hp : Prime p) (s : Finset ι) (f : ι → R) (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (isUnit_iff_dvd_one.mpr h) hp.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, his, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem his, hpi⟩

/-- Every odd positive integer $t$ is realized as $\mathrm{ord}(g)$ for some irreducible
polynomial $g \in \mathbb{F}_2[X]$ with $g(0) = 1$ (via `GaloisField 2 m`). -/
theorem exists_irreducible_polyOrder_eq {t : ℕ} (ht : Odd t) :
    ∃ g : (ZMod 2)[X], Irreducible g ∧ g.eval 0 = 1 ∧ polyOrder g = t := by
  classical
  have htpos : 0 < t := by obtain ⟨k, rfl⟩ := ht; omega
  have hcop : Nat.Coprime 2 t := ht.coprime_two_left
  set m := Nat.totient t
  have hmpos : 0 < m := Nat.totient_pos.mpr htpos
  have hdvd_pow : t ∣ 2 ^ m - 1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp (Nat.ModEq.pow_totient hcop).symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 m)ˣ)
  have hord_gen : orderOf gen = 2 ^ m - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_units,
      GaloisField.card 2 m hmpos.ne']
  rcases hdvd_pow with ⟨q, hq⟩
  have hqp : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hp
    · simp at hq
      have : 2 ≤ 2 ^ m := Nat.le_self_pow hmpos.ne' 2
      omega
    · exact hp
  let u : (GaloisField 2 m)ˣ := gen ^ q
  have hord_u : orderOf u = t := by
    rw [orderOf_pow, hord_gen, hq,
      show (t * q).gcd q = q from Nat.gcd_eq_right (dvd_mul_left q t),
      Nat.mul_div_left t hqp]
  let α : GaloisField 2 m := u.1
  let g : (ZMod 2)[X] := minpoly (ZMod 2) α
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  have hgirr : Irreducible g := minpoly.irreducible hint
  have hg0 : g.eval 0 = 1 := by
    rcases zmod2_eq_zero_or_one (g.eval 0) with h0 | h0
    · exfalso
      have hdvdX : X ∣ g := by
        have := dvd_iff_isRoot.mpr h0
        simpa using this
      rcases hdvdX with ⟨Q, hQ⟩
      have haev : aeval α (X * Q) = 0 := by rw [← hQ]; exact minpoly.aeval (ZMod 2) α
      rw [map_mul, aeval_X] at haev
      rcases mul_eq_zero.mp haev with hα | hQ0
      · exact u.ne_zero hα
      · have hdvdQ : g ∣ Q := minpoly.dvd_iff.mpr hQ0
        have hdeg := Polynomial.natDegree_le_of_dvd hdvdQ (fun h ↦ by
          rw [h, mul_zero] at hQ
          exact hgirr.ne_zero hQ)
        have hQne : Q ≠ 0 := fun h ↦ by rw [h, mul_zero] at hQ; exact hgirr.ne_zero hQ
        have hdeg_mul : (X * Q).natDegree = 1 + Q.natDegree := by
          rw [mul_comm, natDegree_mul_X hQne, add_comm]
        rw [← hQ] at hdeg_mul
        omega
    · exact h0
  have hord_g : polyOrder g = t := by
    have hdvd_iff : ∀ l : ℕ, g ∣ X ^ l + 1 ↔ t ∣ l := by
      intro l
      rw [minpoly.dvd_iff, map_add, map_pow, map_one, aeval_X]
      have hα_iff : (α ^ l + 1 = 0) ↔ u ^ l = 1 := by
        rw [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one]
        change α ^ l + 1 = 0 ↔ α ^ l = 1
        have h2 : (1 + 1 : GaloisField 2 m) = 0 := by
          rw [← map_one (algebraMap (ZMod 2) (GaloisField 2 m)), ← map_add,
            show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
        constructor
        · intro h
          calc α ^ l = α ^ l + (1 + 1) := by rw [h2, add_zero]
            _ = (α ^ l + 1) + 1 := by ring
            _ = 1 := by rw [h, zero_add]
        · intro h
          rwa [h]
      rw [hα_iff, ← orderOf_dvd_iff_pow_eq_one, hord_u]
    refine le_antisymm (Nat.le_of_dvd htpos
      ((dvd_X_pow_add_one_iff_polyOrder_dvd hg0 t).mp ((hdvd_iff t).mpr dvd_rfl))) ?_
    exact Nat.le_of_dvd (polyOrder_pos hg0)
      ((hdvd_iff (polyOrder g)).mp (polyOrder_dvd_X_pow_add_one hg0))
  exact ⟨g, hgirr, hg0, hord_g⟩

/-- For any finite set of odd numbers $S$, there exists
$F \in \mathbb{F}_2[X]$ with $F(0) = 1$ such that $\{2t : t \in S\}$ is a generating set for
$\mathbb{N}_{\ge 1} \setminus \mathrm{inv}(\psi([F]))$. -/
theorem exists_evalGammas_isGenSet_of_finset {S : Finset ℕ} (hS : ∀ t ∈ S, Odd t) :
    ∃ F : (ZMod 2)[X], F.eval 0 = 1 ∧
      IsGenSetForNonInv (fun n ↦ evalGammas n F)
        ((S.image fun t ↦ 2 * t : Finset ℕ) : Set ℕ) := by
  classical
  have hchoice : ∀ t : ℕ, ∃ g : (ZMod 2)[X],
      Odd t → Irreducible g ∧ g.eval 0 = 1 ∧ polyOrder g = t := fun t ↦ by
    by_cases ht : Odd t
    · obtain ⟨g, hg1, hg2, hg3⟩ := exists_irreducible_polyOrder_eq ht
      exact ⟨g, fun _ ↦ ⟨hg1, hg2, hg3⟩⟩
    · exact ⟨1, fun h ↦ absurd h ht⟩
  choose g hg using hchoice
  let F : (ZMod 2)[X] := ∏ t ∈ S, g t
  have hF0 : F.eval 0 = 1 := by
    rw [← coe_evalRingHom, map_prod]
    exact Finset.prod_eq_one fun t ht ↦ (hg t (hS t ht)).2.1
  have hFne : F ≠ 0 := zmod2_poly_ne_zero_of_eval_zero_eq_one hF0
  have hgen : IsGenSetForNonInv (fun n ↦ evalGammas n F)
      ((S.image fun t ↦ 2 * t : Finset ℕ) : Set ℕ) := by
    refine ⟨?_, fun n hn ↦ ?_⟩
    · intro d hd
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hd
      rcases hd with ⟨t, htS, rfl⟩
      obtain ⟨ht_irr, ht_0, ht_ord⟩ := hg t (hS t htS)
      have hdpos : 0 < 2 * t := by have := polyOrder_pos ht_0; omega
      refine ⟨hdpos, fun hbij ↦ ?_⟩
      have hgmem := Multiset.mem_toFinset.mpr
        (mem_normalizedFactors_of_dvd' hFne ht_irr (Finset.dvd_prod_of_mem g htS))
      exact (not_bijective_evalGammas_iff hF0 hdpos).mpr
        ⟨g t, hgmem, by rw [ht_ord]⟩ hbij.2
    · simp only [mem_invSet_iff, hn, true_and, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      rw [not_bijective_evalGammas_iff hF0 hn]
      constructor
      · rintro ⟨q, hqfin, hqdvd⟩
        have hqM := Multiset.mem_toFinset.mp hqfin
        have hqirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqM
        have hqdvdF := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqM
        obtain ⟨t, htS, hqdvd_gt⟩ := prime_dvd_finset_prod hqirr.prime S g hqdvdF
        obtain ⟨ht_irr, _, ht_ord⟩ := hg t (hS t htS)
        rw [eq_of_associated_zmod2 (hqirr.associated_of_dvd ht_irr hqdvd_gt), ht_ord] at hqdvd
        exact ⟨2 * t, ⟨t, htS, rfl⟩, hqdvd⟩
      · rintro ⟨d, ⟨t, htS, rfl⟩, htdvd⟩
        obtain ⟨ht_irr, _, ht_ord⟩ := hg t (hS t htS)
        have hgmem := Multiset.mem_toFinset.mpr
          (mem_normalizedFactors_of_dvd' hFne ht_irr (Finset.dvd_prod_of_mem g htS))
        exact ⟨g t, hgmem, by rwa [ht_ord]⟩
  exact ⟨F, hF0, hgen⟩

/-- For any finite divisibility antichain
$T = \{2t_1, \dots, 2t_u\}$ with odd $t_i$, there exists $F \in \mathbb{F}_2[X]$ with $F(0) = 1$
such that $\xi(\psi([F])) = T$. -/
theorem exists_evalGammas_xiMinSet_of_antichain {T : Finset ℕ}
    (hTeven : ∀ x ∈ T, ∃ t, Odd t ∧ x = 2 * t) (hTanti : IsDivAntichain (T : Set ℕ)) :
    ∃ F : (ZMod 2)[X], F.eval 0 = 1 ∧ xiMinSet (fun n ↦ evalGammas n F) = (T : Set ℕ) := by
  let S : Finset ℕ := T.image (· / 2)
  have hSodd : ∀ t ∈ S, Odd t := by
    intro t ht
    rw [Finset.mem_image] at ht
    rcases ht with ⟨x, hxT, rfl⟩
    rcases hTeven x hxT with ⟨t', ht'odd, rfl⟩
    simpa using ht'odd
  have himg : (S.image fun t ↦ 2 * t) = T := by
    ext x
    simp only [Finset.mem_image, S]
    constructor
    · rintro ⟨t, ⟨y, hyT, rfl⟩, rfl⟩
      rcases hTeven y hyT with ⟨t', _, rfl⟩
      simpa using hyT
    · intro hxT
      rcases hTeven x hxT with ⟨t', _, rfl⟩
      exact ⟨t', ⟨2 * t', hxT, by simp⟩, rfl⟩
  obtain ⟨F, hF0, hgen⟩ := exists_evalGammas_isGenSet_of_finset hSodd
  rw [himg] at hgen
  exact ⟨F, hF0, (eq_xiMinSet_of_isGenSet_of_isDivAntichain hgen hTanti).symm⟩

/-- Counterexample for $T = \{2, 6\}$: the set $T = \{2 \cdot 1, 2 \cdot 3\} = \{2, 6\}$ has
elements $2 t_i$ with $t_i$ odd, yet because $2 \mid 6$, $T$ is not a divisibility antichain and
cannot equal the minimal generating set $\xi(f)$ of any family $f$. -/
theorem remark1_counterexample_two_six :
    ¬ ∃ f : (∀ n, (Fin n → ZMod 2) → (Fin n → ZMod 2)),
      xiMinSet f = ({2, 6} : Set ℕ) := by
  rintro ⟨f, hf⟩
  have hanti := isDivAntichain_xiMinSet f
  rw [hf] at hanti
  have h26 : (2 : ℕ) = 6 := hanti 2 (by simp) 6 (by simp) (by decide)
  omega

/-- For $F \in \mathbb{F}_2[X]$ with $F(0) = 1$, every element of $\xi(\psi([F]))$ has the form
$2\ell$ where $\ell \mid 2^{\deg g_i} - 1$ for some irreducible factor $g_i$ of $F$. -/
theorem xiMinSet_evalGammas_subset_two_mul_dvd {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    xiMinSet (fun n ↦ evalGammas n F) ⊆
      { m : ℕ | ∃ g ∈ (UniqueFactorizationMonoid.normalizedFactors F).toFinset,
        ∃ l : ℕ, l ∣ 2 ^ g.natDegree - 1 ∧ m = 2 * l } := by
  intro m hm
  rw [xiMinSet_evalGammas_eq hF0] at hm
  have hm_gen := hm.1
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset] at hm_gen
  rcases hm_gen with ⟨g, hgM, rfl⟩
  have hgirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hgM
  have hg0 : g.eval 0 = 1 :=
    eval_zero_eq_one_of_dvd hF0 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hgM)
  exact ⟨g, Multiset.mem_toFinset.mpr hgM, polyOrder g,
    polyOrder_dvd_two_pow_sub_one_of_irreducible hgirr hg0, rfl⟩

/-- Counterexample when $F(0) = 1$ ($f \in G$) is omitted: for the irreducible polynomial
$F(X) = X$ ($\deg X = 1$), $\psi([X]) = \gamma_2$ is non-bijective for every $n \ge 1$ because
$\gamma_2(0) = \gamma_2(\mathbf{1}) = 0$, so $\xi(\psi([X])) = \{1\} \not\subseteq \{2\}$. -/
theorem corollary2_counterexample_X :
    Irreducible (X : (ZMod 2)[X]) ∧
    (X : (ZMod 2)[X]).natDegree = 1 ∧
    xiMinSet (fun n ↦ evalGammas n X) = ({1} : Set ℕ) ∧
    ¬ (xiMinSet (fun n ↦ evalGammas n X) ⊆
      { m : ℕ | ∃ l : ℕ, l ∣ 2 ^ (X : (ZMod 2)[X]).natDegree - 1 ∧ m = 2 * l }) := by
  have hnot_bij : ∀ n : ℕ, 0 < n → ¬ Function.Bijective (evalGammas n X) := by
    intro n hn hbij
    rw [evalGammas_X] at hbij
    have h0 : gamma n 2 0 = 0 := gamma_two_mul_map_zero n 1
    have h1 : gamma n 2 (fun _ ↦ 1) = 0 := gamma_two_mul_map_one n le_rfl
    have heq : (0 : Fin n → ZMod 2) = fun _ ↦ 1 := hbij.injective (h0.trans h1.symm)
    have h01 := congrFun heq ⟨0, hn⟩
    simp at h01
  have hxi : xiMinSet (fun n ↦ evalGammas n X) = ({1} : Set ℕ) := by
    ext d
    simp only [mem_xiMinSet_iff, mem_invSet_iff, not_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hd0, _⟩, hdmin⟩
      exact (hdmin 1 (by decide) (fun _ h ↦ hnot_bij 1 (by decide) h) (one_dvd d)).symm
    · rintro rfl
      exact ⟨⟨by decide, fun _ h ↦ hnot_bij 1 (by decide) h⟩,
        fun d' hd' _ hd'1 ↦ Nat.eq_one_of_dvd_one hd'1⟩
  refine ⟨Polynomial.irreducible_X, Polynomial.natDegree_X, hxi, ?_⟩
  rw [hxi, Polynomial.natDegree_X]
  intro hsub
  have h1mem : (1 : ℕ) ∈ ({1} : Set ℕ) := Set.mem_singleton 1
  obtain ⟨l, hl1, hl2⟩ := hsub h1mem
  have hl_eq : l = 1 := Nat.eq_one_of_dvd_one hl1
  omega

end Remark1AndCorollary2

end Papers.arxiv_2509_24839
