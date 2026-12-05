module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Funani Sinethemba, Ndiweni Odilo, Nkonkobe
   Sithembele, "Higher Order r-Dowling polynomials", arXiv:2510.20684,
   https://arxiv.org/abs/2510.20684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

/-!
# Hsu--Chu Partition Weights and Falling-Factorial Power Expansions

Formalization of the Hsu--Chu partition weights $W(n, e)$ (`\label{result1}`,
`Dowling.tex:590-595`), the excess-partition bijection (`partitionExcessEquiv`), the bridge to
partial ordinary Bell polynomials (`ordBellPoly`), the exact finite falling-factorial expansion of
$[X^n] f(X)^\lambda$, and explicit evaluations of $W(n, e)$ for $0 \le e \le 4$
(`Dowling.tex:623-670`), together with formal counterexamples to the printed `W(n, 4)` factorial
typo in Section 5 of *Higher Order $r$-Dowling polynomials* (`arXiv:2510.20684`).

## Main declarations

- `Papers.arxiv_2510_20684.hsuChuWeight`: Hsu--Chu partition weights $W(n, e)$ defined over
  `Nat.Partition n`.
- `Papers.arxiv_2510_20684.partitionExcessEquiv`: bijection between partitions of $n$ with $n - e$
  parts and partitions of $e$ with at most $n - e$ parts.
- `Papers.arxiv_2510_20684.hsuChuWeight_eq_sum_excess`: summation formula over partitions of $e$.
- `Papers.arxiv_2510_20684.factorial_mul_hsuChuWeight_eq_ordBellPoly`: bridge
  $k!\, W(n, n - k) = \widehat{B}_{n, k}(m_1, m_2, \dots)$ to `ordBellPoly`.
- `Papers.arxiv_2510_20684.coeff_pow_eq_sum_hsuChuWeight`,
  `Papers.arxiv_2510_20684.coeff_pow_div_descFactorial_eq_sum`: exact finite falling-factorial
  expansions of $[X^n] f(X)^\lambda$.
- `Papers.arxiv_2510_20684.hsuChuWeight_zero`, `Papers.arxiv_2510_20684.hsuChuWeight_one`,
  `Papers.arxiv_2510_20684.hsuChuWeight_two`, `Papers.arxiv_2510_20684.hsuChuWeight_three`,
  `Papers.arxiv_2510_20684.hsuChuWeight_four`: explicit formulas for $W(n, e)$ ($0 \le e \le 4$).
- `Papers.arxiv_2510_20684.hsuChuWeight_four_erratum_counterexample`: counterexample to the
  spurious $1/2!$ factor on the $(n - 6)!$ cross term at `Dowling.tex:663`.
-/

public section

namespace Papers.arxiv_2510_20684

open Finset PowerSeries

/-! ### Hsu--Chu partition weights `W(n, e)` (`Dowling.tex:590-595`) -/

section HsuChuWeight

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Hsu--Chu partition weight $W(n, e)$ (`\label{result1}`, `Dowling.tex:593`):
$$W(n, e) = \sum_{p \in \sigma(n, n - e)} \prod_{i=1}^n \frac{m_i^{g_i}}{g_i!},$$
where $g_i$ is the multiplicity of $i$ in the partition $p$ of $n$ into $n - e$ parts. -/
def hsuChuWeight (m : ℕ → R) (n e : ℕ) : R :=
  ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.parts.card = n - e),
    ∏ i ∈ Finset.Icc 1 n,
      algebraMap ℚ R ((p.parts.count i).factorial : ℚ)⁻¹ * (m i) ^ (p.parts.count i)

/-- Unfolding identity for `hsuChuWeight`. -/
theorem hsuChuWeight_def (m : ℕ → R) (n e : ℕ) :
    hsuChuWeight m n e =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.parts.card = n - e),
        ∏ i ∈ Finset.Icc 1 n,
          algebraMap ℚ R ((p.parts.count i).factorial : ℚ)⁻¹ * (m i) ^ (p.parts.count i) := by
  rfl

/-- `hsuChuWeight m n e` depends only on `m 1, ..., m n`. -/
theorem hsuChuWeight_congr {m₁ m₂ : ℕ → R} {n e : ℕ} (h : ∀ i, 1 ≤ i → i ≤ n → m₁ i = m₂ i) :
    hsuChuWeight m₁ n e = hsuChuWeight m₂ n e := by
  rw [hsuChuWeight_def, hsuChuWeight_def]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; rw [h i hi.1 hi.2]

/-- Base evaluation $W(0, 0) = 1$. -/
@[simp, grind =] theorem hsuChuWeight_zero_zero (m : ℕ → R) : hsuChuWeight m 0 0 = 1 := by
  rw [hsuChuWeight_def]
  have hf : Finset.univ.filter (fun p : Nat.Partition 0 ↦ p.parts.card = 0 - 0) = {default} := by
    ext p; simp [Unique.uniq]
  rw [hf, Finset.sum_singleton, Finset.Icc_eq_empty (by decide), Finset.prod_empty]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `hsuChuWeight`. -/
theorem RingHom.map_hsuChuWeight {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (m : ℕ → R) (n e : ℕ) :
    f (hsuChuWeight m n e) = hsuChuWeight (fun i ↦ f (m i)) n e := by
  simp only [hsuChuWeight_def, map_sum, map_prod, map_mul, map_pow, RingHom.map_rat_algebraMap]

end HsuChuWeight

/-- Nonnegativity of `hsuChuWeight` over `ℝ` for nonnegative weights on `1 ≤ i ≤ n`. -/
theorem hsuChuWeight_nonneg {m : ℕ → ℝ} {n e : ℕ} (hm : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ m i) :
    0 ≤ hsuChuWeight m n e := by
  rw [hsuChuWeight_def]
  refine Finset.sum_nonneg fun p _ ↦ Finset.prod_nonneg fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; exact mul_nonneg (by positivity) (pow_nonneg (hm i hi.1 hi.2) _)

/-! ### Excess-partition bijection and relation to `ordBellPoly` -/

private lemma multiset_filter_eq_one_replicate (s : Multiset ℕ) :
    s.filter (· = 1) = Multiset.replicate (s.count 1) 1 := by
  rw [Multiset.filter_eq']

private lemma multiset_sum_add_card_eq (s : Multiset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have h1 := ih fun i hi ↦ hs i (Multiset.mem_cons_of_mem hi)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons]; omega

private lemma multiset_sum_map_succ (s : Multiset ℕ) :
    (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons, ih]; omega

private lemma multiset_count_map_add_one (s : Multiset ℕ) (j : ℕ) :
    (s.map (· + 1)).count (j + 1) = s.count j :=
  Multiset.count_map_eq_count' (· + 1) s (fun _ _ h ↦ Nat.succ.inj h) j

/-- Bijection between partitions of $n$ with $n - e$ parts and partitions of $e$ with at most
$n - e$ parts (`e ≤ n`), mapping a partition $p$ to `(p.parts.filter (· ≠ 1)).map (· - 1)`. -/
def partitionExcessEquiv {n e : ℕ} (he : e ≤ n) :
    {p : Nat.Partition n // p.parts.card = n - e} ≃
      {q : Nat.Partition e // q.parts.card + e ≤ n} where
  toFun p :=
    let s := p.1.parts.filter (· ≠ 1)
    have hs_ge2 : ∀ i ∈ s, 2 ≤ i := fun i hi ↦ by
      have hpos := p.1.parts_pos (Multiset.mem_filter.mp hi).1
      have hne := (Multiset.mem_filter.mp hi).2; omega
    have hsplit : p.1.parts.count 1 + s.card = n - e := by
      have hfilt := congrArg Multiset.card (Multiset.filter_add_not (· = 1) p.1.parts)
      rw [Multiset.card_add, multiset_filter_eq_one_replicate, Multiset.card_replicate] at hfilt
      simpa [s, p.2] using hfilt
    have hsum_split : p.1.parts.count 1 + s.sum = n := by
      have hfilt := congrArg Multiset.sum (Multiset.filter_add_not (· = 1) p.1.parts)
      rw [Multiset.sum_add, multiset_filter_eq_one_replicate, Multiset.sum_replicate,
        smul_eq_mul, mul_one] at hfilt
      simpa [s, p.1.parts_sum] using hfilt
    have hq_sum : (s.map (· - 1)).sum = e := by
      have hsub := multiset_sum_add_card_eq s fun i hi ↦ le_trans (by decide) (hs_ge2 i hi); omega
    ⟨⟨s.map (· - 1), fun {j} hj ↦ by
      rcases Multiset.mem_map.mp hj with ⟨i, hi, rfl⟩; have := hs_ge2 i hi; omega, hq_sum⟩,
      by dsimp; rw [Multiset.card_map]; omega⟩
  invFun q :=
    ⟨⟨Multiset.replicate (n - e - q.1.parts.card) 1 + q.1.parts.map (· + 1),
      fun {i} hi ↦ by
        rcases Multiset.mem_add.mp hi with hi | hi
        · rw [Multiset.eq_of_mem_replicate hi]; decide
        · rcases Multiset.mem_map.mp hi with ⟨j, _, rfl⟩; omega,
      by
        have hq_le : q.1.parts.card ≤ n - e := by omega
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
          multiset_sum_map_succ, q.1.parts_sum]; omega⟩,
      by
        have hq_le : q.1.parts.card ≤ n - e := by omega
        dsimp; rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_map]; omega⟩
  left_inv p := by
    ext1; apply Nat.Partition.ext; dsimp
    set s := p.1.parts.filter (· ≠ 1)
    have hsplit : p.1.parts.count 1 + s.card = n - e := by
      have hfilt := congrArg Multiset.card (Multiset.filter_add_not (· = 1) p.1.parts)
      rw [Multiset.card_add, multiset_filter_eq_one_replicate, Multiset.card_replicate] at hfilt
      simpa [s, p.2] using hfilt
    have hmap_eq : (s.map (· - 1)).map (· + 1) = s := by
      rw [Multiset.map_map]
      refine (Multiset.map_congr rfl fun i hi ↦ ?_).trans (Multiset.map_id s)
      have hpos := p.1.parts_pos (Multiset.mem_filter.mp hi).1; dsimp; omega
    rw [show n - e - (s.map (· - 1)).card = p.1.parts.count 1 by rw [Multiset.card_map]; omega,
      hmap_eq, ← multiset_filter_eq_one_replicate]
    exact Multiset.filter_add_not (· = 1) p.1.parts
  right_inv q := by
    ext1; apply Nat.Partition.ext; dsimp
    have hfilt : (Multiset.replicate (n - e - q.1.parts.card) 1 +
        q.1.parts.map (· + 1)).filter (· ≠ 1) = q.1.parts.map (· + 1) := by
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun i hi ↦ by
        rw [Multiset.eq_of_mem_replicate hi]; decide), zero_add, Multiset.filter_eq_self.mpr]
      intro i hi; rcases Multiset.mem_map.mp hi with ⟨j, hj, rfl⟩
      have hjpos := q.1.parts_pos hj; omega
    rw [hfilt, Multiset.map_map]
    exact (Multiset.map_congr rfl fun j _ ↦ Nat.succ_sub_one j).trans (Multiset.map_id q.1.parts)

@[simp] theorem partitionExcessEquiv_apply_parts {n e : ℕ} (he : e ≤ n)
    (p : {p : Nat.Partition n // p.parts.card = n - e}) :
    (partitionExcessEquiv he p).1.parts = (p.1.parts.filter (· ≠ 1)).map (· - 1) := by rfl

@[simp] theorem partitionExcessEquiv_symm_apply_parts {n e : ℕ} (he : e ≤ n)
    (q : {q : Nat.Partition e // q.parts.card + e ≤ n}) :
    ((partitionExcessEquiv he).symm q).1.parts =
      Multiset.replicate (n - e - q.1.parts.card) 1 + q.1.parts.map (· + 1) := by rfl

/-- Number of `1`-parts in `(partitionExcessEquiv he).symm q`. -/
theorem partitionExcessEquiv_symm_count_one {n e : ℕ} (he : e ≤ n)
    (q : {q : Nat.Partition e // q.parts.card + e ≤ n}) :
    ((partitionExcessEquiv he).symm q).1.parts.count 1 = n - e - q.1.parts.card := by
  rw [partitionExcessEquiv_symm_apply_parts, Multiset.count_add, Multiset.count_replicate,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Multiset.count_eq_zero.mpr, add_zero]
  intro hmem; rcases Multiset.mem_map.mp hmem with ⟨j, hj, hj1⟩
  have hjpos := q.1.parts_pos hj; omega

/-- Multiplicity of `j + 1` (`j ≥ 1`) in `(partitionExcessEquiv he).symm q`. -/
theorem partitionExcessEquiv_symm_count_succ {n e : ℕ} (he : e ≤ n)
    (q : {q : Nat.Partition e // q.parts.card + e ≤ n}) {j : ℕ} (hj : 1 ≤ j) :
    ((partitionExcessEquiv he).symm q).1.parts.count (j + 1) = q.1.parts.count j := by
  rw [partitionExcessEquiv_symm_apply_parts, Multiset.count_add, Multiset.count_replicate,
    ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, multiset_count_map_add_one]

private lemma prod_Icc_one_eq_mul_prod_Icc_two {M : Type*} [CommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → M) :
    ∏ i ∈ Finset.Icc 1 n, f i = f 1 * ∏ i ∈ Finset.Icc 2 n, f i := by
  have h1 : (Finset.Icc 1 n) = insert 1 (Finset.Icc 2 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.prod_insert (by simp)]

/-- Excess-partition summation formula for `hsuChuWeight` when `e ≤ n`. -/
theorem hsuChuWeight_eq_sum_excess {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ → R)
    {n e : ℕ} (he : e ≤ n) :
    hsuChuWeight m n e =
      ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition e ↦ q.parts.card + e ≤ n),
        (algebraMap ℚ R ((n - e - q.parts.card).factorial : ℚ)⁻¹ *
            m 1 ^ (n - e - q.parts.card)) *
          ∏ j ∈ Finset.Icc 1 e,
            algebraMap ℚ R ((q.parts.count j).factorial : ℚ)⁻¹ *
              m (j + 1) ^ (q.parts.count j) := by
  rw [hsuChuWeight_def]; symm
  refine Finset.sum_bij
    (fun q hq ↦ ((partitionExcessEquiv he).symm ⟨q, (Finset.mem_filter.mp hq).2⟩).1)
    (fun q hq ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((partitionExcessEquiv he).symm ⟨q, (Finset.mem_filter.mp hq).2⟩).2⟩)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ congrArg Subtype.val
      ((partitionExcessEquiv he).symm.injective (Subtype.ext heq)))
    (fun p hp ↦ ⟨(partitionExcessEquiv he ⟨p, (Finset.mem_filter.mp hp).2⟩).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (partitionExcessEquiv he ⟨p, (Finset.mem_filter.mp hp).2⟩).2⟩,
      congrArg Subtype.val ((partitionExcessEquiv he).symm_apply_apply _)⟩) ?_
  intro q hq
  let q' : {q : Nat.Partition e // q.parts.card + e ≤ n} := ⟨q, (Finset.mem_filter.mp hq).2⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : e = 0 := by omega
    simp
  · rw [prod_Icc_one_eq_mul_prod_Icc_two hn, partitionExcessEquiv_symm_count_one he q']
    congr 1
    have hshift :
        (∏ i ∈ Finset.Icc 2 n,
          algebraMap ℚ R ((((partitionExcessEquiv he).symm q').1.parts.count i).factorial : ℚ)⁻¹ *
            m i ^ (((partitionExcessEquiv he).symm q').1.parts.count i)) =
        ∏ j ∈ Finset.Icc 1 (n - 1),
          algebraMap ℚ R ((q.parts.count j).factorial : ℚ)⁻¹ *
            m (j + 1) ^ (q.parts.count j) := by
      refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, add_tsub_cancel_right j 1⟩
      · intro i hi; rw [Finset.mem_Icc] at hi
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
        rw [show j + 2 - 1 = j + 1 by omega, partitionExcessEquiv_symm_count_succ he q' (by omega)]
    rw [hshift]
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · simp
    · have hq_le : q.parts.card + e ≤ n := (Finset.mem_filter.mp hq).2
      have hcardpos : 1 ≤ q.parts.card := by
        by_contra hlt
        have hsum := q.parts_sum
        rw [(Multiset.card_eq_zero (s := q.parts)).mp (by omega), Multiset.sum_zero] at hsum; omega
      rw [← Finset.prod_subset (Finset.Icc_subset_Icc_right (by omega : e ≤ n - 1))]
      intro j hj hjnot; rw [Finset.mem_Icc] at hj hjnot
      have hnotmem : j ∉ q.parts := fun hmem ↦
        absurd (Nat.Partition.le_of_mem_parts hmem) (not_le_of_gt (by omega : e < j))
      simp [Multiset.count_eq_zero.mpr hnotmem]

private lemma sum_Icc_mul_count_eq_sum {n : ℕ} (s : Multiset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i ∧ i ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, i * s.count i = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    simp_rw [Multiset.count_cons, mul_add, Finset.sum_add_distrib,
      ih (fun i hi ↦ hs i (Multiset.mem_cons_of_mem hi)), Multiset.sum_cons]
    have hsingle : ∑ i ∈ Finset.Icc 1 n, i * (if i = a then 1 else 0) = a := by
      rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [hia])
        (fun ha' ↦ absurd (Finset.mem_Icc.mpr ha) ha')]; simp
    rw [hsingle, add_comm]

private lemma sum_Icc_count_eq_card {n : ℕ} (s : Multiset ℕ) (hs : ∀ i ∈ s, 1 ≤ i ∧ i ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, s.count i = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    simp_rw [Multiset.count_cons, Finset.sum_add_distrib,
      ih (fun i hi ↦ hs i (Multiset.mem_cons_of_mem hi)), Multiset.card_cons]
    have hsingle : ∑ i ∈ Finset.Icc 1 n, (if i = a then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [hia])
        (fun ha' ↦ absurd (Finset.mem_Icc.mpr ha) ha')]; simp
    rw [hsingle, add_comm]

/-- Bridge to `PaperLib`'s partial ordinary Bell polynomials `ordBellPoly` (`k ≤ n`):
$k!\, W(n, n - k) = \widehat{B}_{n, k}(m_1, m_2, \dots)$. -/
theorem factorial_mul_hsuChuWeight_eq_ordBellPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ → R) {n k : ℕ} (hk : k ≤ n) :
    (k.factorial : R) * hsuChuWeight m n (n - k) = ordBellPoly n k m := by
  rw [← Polynomial.coeff_pow_sum_Icc_of_le m (le_refl n) k, Finset.sum_pow_eq_sum_piAntidiag,
    ← Polynomial.lcoeff_apply (R := R) n, map_sum (Polynomial.lcoeff R n)]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ g : ℕ → ℕ,
      (∏ i ∈ Finset.Icc 1 n, (Polynomial.C (m i) * Polynomial.X ^ i) ^ g i) =
        Polynomial.C (∏ i ∈ Finset.Icc 1 n, (m i) ^ g i) *
          Polynomial.X ^ (∑ i ∈ Finset.Icc 1 n, i * g i) := fun g ↦ by
    simp only [mul_pow, ← Polynomial.C_pow, ← pow_mul, Finset.prod_mul_distrib,
      ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum]
  have hcoeff : ∀ g : ℕ → ℕ,
      ((Nat.multinomial (Finset.Icc 1 n) g : Polynomial R) *
        ∏ i ∈ Finset.Icc 1 n, (Polynomial.C (m i) * Polynomial.X ^ i) ^ g i).coeff n =
        if ∑ i ∈ Finset.Icc 1 n, i * g i = n then
          (Nat.multinomial (Finset.Icc 1 n) g : R) * ∏ i ∈ Finset.Icc 1 n, m i ^ g i
        else 0 := fun g ↦ by
    rw [hterm g, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
  simp_rw [hcoeff, ← Finset.sum_filter]
  rw [hsuChuWeight_def, Nat.sub_sub_self hk, Finset.mul_sum]
  refine Finset.sum_bij
    (fun p _ ↦ fun i ↦ if i ∈ Finset.Icc 1 n then p.parts.count i else 0) ?_ ?_ ?_ ?_
  · intro p hp
    have hcard : p.parts.card = k := (Finset.mem_filter.mp hp).2
    have hmem : ∀ i ∈ p.parts, 1 ≤ i ∧ i ≤ n := fun i hi ↦
      ⟨p.parts_pos hi, Nat.Partition.le_of_mem_parts hi⟩
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun i hi ↦ by
      by_contra hnot; exact hi (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)⟩, ?_⟩
    · calc ∑ i ∈ Finset.Icc 1 n, (if i ∈ Finset.Icc 1 n then p.parts.count i else 0)
          = ∑ i ∈ Finset.Icc 1 n, p.parts.count i :=
            Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
        _ = k := (sum_Icc_count_eq_card p.parts hmem).trans hcard
    · calc ∑ i ∈ Finset.Icc 1 n, i * (if i ∈ Finset.Icc 1 n then p.parts.count i else 0)
          = ∑ i ∈ Finset.Icc 1 n, i * p.parts.count i :=
            Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        _ = n := (sum_Icc_mul_count_eq_sum p.parts hmem).trans p.parts_sum
  · intro p₁ _ p₂ _ heq
    apply Nat.Partition.ext; ext i
    by_cases hi : i ∈ Finset.Icc 1 n
    · simpa [hi] using congr_fun heq i
    · have hnot : ∀ p : Nat.Partition n, p.parts.count i = 0 := fun p ↦
        Multiset.count_eq_zero.mpr fun h ↦ hi (Finset.mem_Icc.mpr
          ⟨p.parts_pos h, Nat.Partition.le_of_mem_parts h⟩)
      rw [hnot p₁, hnot p₂]
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hg
    let parts : Multiset ℕ := ∑ i ∈ Finset.Icc 1 n, Multiset.replicate (g i) i
    have hparts_pos : ∀ {j}, j ∈ parts → 0 < j := by
      intro j hj; rw [Multiset.mem_sum] at hj
      rcases hj with ⟨i, hi, hij⟩; rw [Multiset.eq_of_mem_replicate hij]
      exact (Finset.mem_Icc.mp hi).1
    have hparts_sum : parts.sum = n := by
      dsimp [parts]; rw [Multiset.sum_sum]; simpa [mul_comm] using hg.2
    have hparts_card : parts.card = k := by
      dsimp [parts]; rw [Multiset.card_sum]; simpa using hg.1.1
    refine ⟨⟨parts, hparts_pos, hparts_sum⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hparts_card⟩, ?_⟩
    funext j
    by_cases hj : j ∈ Finset.Icc 1 n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      dsimp [parts]; rw [Multiset.count_sum']
      have hsingle : ∀ i ∈ Finset.Icc 1 n, (Multiset.replicate (g i) i).count j =
          if i = j then g j else 0 := fun i _ ↦ by
        rw [Multiset.count_replicate]; split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']; simp [hj]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      by_contra hne; exact hj (hg.1.2 j (Ne.symm hne))
  · intro p hp
    have hcard : p.parts.card = k := (Finset.mem_filter.mp hp).2
    let g : ℕ → ℕ := fun i ↦ if i ∈ Finset.Icc 1 n then p.parts.count i else 0
    have hmem : ∀ i ∈ p.parts, 1 ≤ i ∧ i ≤ n := fun i hi ↦
      ⟨p.parts_pos hi, Nat.Partition.le_of_mem_parts hi⟩
    have hg_sum : ∑ i ∈ Finset.Icc 1 n, g i = k :=
      (Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h).trans
        ((sum_Icc_count_eq_card p.parts hmem).trans hcard)
    have hpow : ∏ i ∈ Finset.Icc 1 n, m i ^ g i =
        ∏ i ∈ Finset.Icc 1 n, m i ^ (p.parts.count i) :=
      Finset.prod_congr rfl fun i hi ↦ by dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    rw [Finset.prod_mul_distrib, hpow, ← mul_assoc]; congr 1
    have hspec : (∏ i ∈ Finset.Icc 1 n, (p.parts.count i).factorial) *
        Nat.multinomial (Finset.Icc 1 n) g = k.factorial := by
      have h1 := Nat.multinomial_spec (Finset.Icc 1 n) g
      have hprod : ∏ i ∈ Finset.Icc 1 n, (g i).factorial =
          ∏ i ∈ Finset.Icc 1 n, (p.parts.count i).factorial :=
        Finset.prod_congr rfl fun i hi ↦ by dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      rwa [hprod, hg_sum] at h1
    have hq : (k.factorial : ℚ) *
        ∏ i ∈ Finset.Icc 1 n, ((p.parts.count i).factorial : ℚ)⁻¹ =
          (Nat.multinomial (Finset.Icc 1 n) g : ℚ) := by
      have hspecQ : (∏ i ∈ Finset.Icc 1 n, ((p.parts.count i).factorial : ℚ)) *
          (Nat.multinomial (Finset.Icc 1 n) g : ℚ) = (k.factorial : ℚ) := by exact_mod_cast hspec
      have hne : (∏ i ∈ Finset.Icc 1 n, ((p.parts.count i).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← hspecQ, Finset.prod_inv_distrib]; field_simp [hne]
    simpa only [map_mul, map_natCast, map_prod] using congrArg (algebraMap ℚ R) hq

/-- Exact finite expansion of $[X^n] f(X)^\lambda$ in descending factorials and Hsu--Chu
weights (`Dowling.tex:590-601`): for any $f \in R\llbracket X \rrbracket$ with $f(0) = 1$,
$$[X^n] f(X)^\lambda = \sum_{e=0}^n (\lambda)_{n - e}\, W(n, e).$$ -/
theorem coeff_pow_eq_sum_hsuChuWeight {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : R⟦X⟧} (hf0 : constantCoeff f = 1) (m : ℕ → R) {n : ℕ}
    (hm : ∀ i, 1 ≤ i → i ≤ n → coeff i f = m i) (lam : ℕ) :
    coeff n (f ^ lam) =
      ∑ e ∈ Finset.range (n + 1), (lam.descFactorial (n - e) : R) * hsuChuWeight m n e := by
  let g : R⟦X⟧ := f - 1
  have hg0 : constantCoeff g = 0 := by simp [g, hf0]
  rw [show f = g + 1 by simp [g], add_pow, map_sum]
  have hcoeff_pow : ∑ k ∈ Finset.range (lam + 1),
      coeff n (g ^ k * (1 : R⟦X⟧) ^ (lam - k) * (lam.choose k : R⟦X⟧)) =
      ∑ k ∈ Finset.range (lam + 1), (lam.choose k : R) * ordBellPoly n k m := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_comm _ (lam.choose k : R⟦X⟧), ← map_natCast C, coeff_C_mul,
      PowerSeries.coeff_pow_of_constantCoeff_eq_zero hg0]
    congr 1; refine ordBellPoly_congr fun i hi1 hin ↦ ?_
    have hi0 : i ≠ 0 := by omega
    simp [g, hi0, hm i hi1 hin]
  rw [hcoeff_pow]
  have hmin :
      ∑ k ∈ Finset.range (lam + 1), (lam.choose k : R) * ordBellPoly n k m =
        ∑ k ∈ Finset.range (n + 1), (lam.choose k : R) * ordBellPoly n k m := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left lam n))),
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right lam n)))]
    · intro k hk hknot; rw [Finset.mem_range] at hk hknot
      rw [Nat.choose_eq_zero_of_lt (by omega : lam < k), Nat.cast_zero, zero_mul]
    · intro k hk hknot; rw [Finset.mem_range] at hk hknot
      rw [ordBellPoly_eq_zero_of_lt (by omega : n < k), mul_zero]
  rw [hmin]
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro e he; rw [Finset.mem_range] at he
    exact ⟨n - e, Finset.mem_range.mpr (by omega), Nat.sub_sub_self (by omega)⟩
  · intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.sub_sub_self hkn, ← factorial_mul_hsuChuWeight_eq_ordBellPoly m hkn, ← mul_assoc,
      ← Nat.cast_mul, mul_comm (lam.choose k) k.factorial,
      ← Nat.descFactorial_eq_factorial_mul_choose]

/-- Field division form of `coeff_pow_eq_sum_hsuChuWeight` for `n ≤ lam` over any `ℚ`-field:
$$\frac{[X^n] f(X)^\lambda}{(\lambda)_n} =
\sum_{e=0}^n \frac{W(n, e)}{(\lambda - n + e)_e}.$$ -/
theorem coeff_pow_div_descFactorial_eq_sum {K : Type*} [Field K] [Algebra ℚ K]
    {f : K⟦X⟧} (hf0 : constantCoeff f = 1) (m : ℕ → K) {n : ℕ}
    (hm : ∀ i, 1 ≤ i → i ≤ n → coeff i f = m i) {lam : ℕ} (hnl : n ≤ lam) :
    coeff n (f ^ lam) / (lam.descFactorial n : K) =
      ∑ e ∈ Finset.range (n + 1),
        hsuChuWeight m n e / ((lam - n + e).descFactorial e : K) := by
  rw [coeff_pow_eq_sum_hsuChuWeight hf0 m hm lam, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hen : e ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have hfac_nat : (lam - n + e).descFactorial e * lam.descFactorial (n - e) =
      lam.descFactorial n := by
    have h1 := Nat.descFactorial_mul_descFactorial (k := n - e) (m := n) (n := lam) (Nat.sub_le n e)
    rw [show lam - (n - e) = lam - n + e by omega, Nat.sub_sub_self hen] at h1; exact h1
  have hneK : ∀ a : ℕ, 0 < a → (a : K) ≠ 0 := fun a ha ↦ by
    rw [← map_natCast (algebraMap ℚ K)]
    exact (map_ne_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mpr
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ha))
  have hfacK : ((lam - n + e).descFactorial e : K) * (lam.descFactorial (n - e) : K) =
      (lam.descFactorial n : K) := by rw [← Nat.cast_mul, hfac_nat]
  field_simp [hneK _ (Nat.descFactorial_pos.mpr hnl),
    hneK _ (Nat.descFactorial_pos.mpr (by omega : e ≤ lam - n + e))]
  linear_combination hsuChuWeight m n e * hfacK

/-! ### Explicit evaluations of $W(n, e)$ for $0 \le e \le 4$ (`Dowling.tex:623-670`) -/

private lemma card_le_sum_of_pos (s : Multiset ℕ) (hs : ∀ j ∈ s, 1 ≤ j) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have := hs a (Multiset.mem_cons_self a s)
    have := ih fun j hj ↦ hs j (Multiset.mem_cons_of_mem hj)
    rw [Multiset.card_cons, Multiset.sum_cons]; omega

private lemma multiset_pos_sum_zero (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) (hsum : s.sum = 0) :
    s = 0 := by
  cases s using Multiset.induction_on with
  | empty => rfl
  | @cons a t _ => have := hs a (Multiset.mem_cons_self a t); rw [Multiset.sum_cons] at hsum; omega

private lemma multiset_pos_sum_one (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) (hsum : s.sum = 1) :
    s = {1} := by
  cases s using Multiset.induction_on with
  | empty => simp at hsum
  | @cons a t _ =>
    have := hs a (Multiset.mem_cons_self a t); rw [Multiset.sum_cons] at hsum
    obtain rfl : a = 1 := by omega
    rw [multiset_pos_sum_zero t (fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)) (by omega)]; rfl

private lemma multiset_pos_sum_two (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) (hsum : s.sum = 2) :
    s = {2} ∨ s = {1, 1} := by
  cases s using Multiset.induction_on with
  | empty => simp at hsum
  | @cons a t _ =>
    have := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, 0 < b := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.sum_cons] at hsum
    by_cases ha2 : a = 2
    · subst ha2; rw [multiset_pos_sum_zero t ht (by omega)]; exact Or.inl rfl
    · obtain rfl : a = 1 := by omega
      rw [multiset_pos_sum_one t ht (by omega)]; exact Or.inr rfl

private lemma multiset_pos_sum_three (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) (hsum : s.sum = 3) :
    s = {3} ∨ s = {1, 2} ∨ s = {1, 1, 1} := by
  cases s using Multiset.induction_on with
  | empty => simp at hsum
  | @cons a t _ =>
    have := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, 0 < b := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.sum_cons] at hsum
    by_cases ha3 : a = 3
    · subst ha3; rw [multiset_pos_sum_zero t ht (by omega)]; exact Or.inl rfl
    · by_cases ha2 : a = 2
      · subst ha2; rw [multiset_pos_sum_one t ht (by omega)]
        exact Or.inr (Or.inl (Multiset.cons_swap 2 1 0))
      · obtain rfl : a = 1 := by omega
        rcases multiset_pos_sum_two t ht (by omega) with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

private lemma multiset_pos_sum_four (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) (hsum : s.sum = 4) :
    s = {4} ∨ s = {2, 2} ∨ s = {1, 3} ∨ s = {1, 1, 2} ∨ s = {1, 1, 1, 1} := by
  cases s using Multiset.induction_on with
  | empty => simp at hsum
  | @cons a t _ =>
    have := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, 0 < b := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.sum_cons] at hsum
    by_cases ha4 : a = 4
    · subst ha4; rw [multiset_pos_sum_zero t ht (by omega)]; exact Or.inl rfl
    · by_cases ha3 : a = 3
      · subst ha3; rw [multiset_pos_sum_one t ht (by omega)]
        exact Or.inr (Or.inr (Or.inl (Multiset.cons_swap 3 1 0)))
      · by_cases ha2 : a = 2
        · subst ha2
          rcases multiset_pos_sum_two t ht (by omega) with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ((Multiset.cons_swap 2 1 {1}).trans
                (congrArg (1 ::ₘ ·) (Multiset.cons_swap 2 1 0))))))
        · obtain rfl : a = 1 := by omega
          rcases multiset_pos_sum_three t ht (by omega) with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma filter_partition_eq_univ {e n : ℕ} (hen : 2 * e ≤ n) :
    Finset.univ.filter (fun q : Nat.Partition e ↦ q.parts.card + e ≤ n) = Finset.univ := by
  ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have hcard : q.parts.card ≤ e := by
    have := card_le_sum_of_pos q.parts fun j hj ↦ q.parts_pos hj; rwa [q.parts_sum] at this
  omega

private lemma prod_Icc_two {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 2, f j = f 1 * f 2 := by
  have h : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h, Finset.prod_pair (by decide)]

private lemma prod_Icc_three {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 3, f j = f 1 * (f 2 * f 3) := by
  have h : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]

private lemma prod_Icc_four {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 4, f j = f 1 * (f 2 * (f 3 * f 4)) := by
  have h : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (by decide)]

/-- Explicit formula for $W(n, 0)$ (`Dowling.tex:623`):
$W(n, 0) = \frac{1}{n!} m_1^n$. -/
theorem hsuChuWeight_zero {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ → R) (n : ℕ) :
    hsuChuWeight m n 0 = algebraMap ℚ R (n.factorial : ℚ)⁻¹ * m 1 ^ n := by
  rw [hsuChuWeight_eq_sum_excess m (Nat.zero_le n)]
  let q0 : Nat.Partition 0 := ⟨0, by simp, by simp⟩
  have huniv : Finset.univ.filter (fun q : Nat.Partition 0 ↦ q.parts.card + 0 ≤ n) = {q0} := by
    ext q; simp [Unique.uniq]
  rw [huniv, Finset.sum_singleton]; simp [q0]

/-- Explicit formula for $W(n, 1)$ for $n \ge 2$ (`Dowling.tex:623`):
$W(n, 1) = \frac{1}{(n-2)!} m_1^{n-2} m_2$. -/
theorem hsuChuWeight_one {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ → R) {n : ℕ} (hn : 2 ≤ n) :
    hsuChuWeight m n 1 =
      algebraMap ℚ R ((n - 2).factorial : ℚ)⁻¹ * m 1 ^ (n - 2) * m 2 := by
  rw [hsuChuWeight_eq_sum_excess m (by omega), filter_partition_eq_univ (by omega)]
  let q1 : Nat.Partition 1 := ⟨{1}, by simp, by simp⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {q1} := by
    ext q; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Nat.Partition.ext (multiset_pos_sum_one q.parts (fun _ hj ↦ q.parts_pos hj) q.parts_sum)
  rw [huniv, Finset.sum_singleton]; simp [q1, show n - 1 - 1 = n - 2 by omega]

/-- Explicit formula for $W(n, 2)$ for $n \ge 4$ (`Dowling.tex:625`):
$W(n, 2) = \frac{1}{(n-3)!} m_1^{n-3} m_3 + \frac{1}{2!(n-4)!} m_1^{n-4} m_2^2$. -/
theorem hsuChuWeight_two {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ → R) {n : ℕ} (hn : 4 ≤ n) :
    hsuChuWeight m n 2 =
      algebraMap ℚ R ((n - 3).factorial : ℚ)⁻¹ * m 1 ^ (n - 3) * m 3 +
        algebraMap ℚ R (2 : ℚ)⁻¹ * algebraMap ℚ R ((n - 4).factorial : ℚ)⁻¹ *
          m 1 ^ (n - 4) * m 2 ^ 2 := by
  rw [hsuChuWeight_eq_sum_excess m (by omega), filter_partition_eq_univ (by omega)]
  let q21 : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
  let q22 : Nat.Partition 2 := ⟨{1, 1}, by simp, by simp⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 2)) = {q21, q22} := by
    ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases multiset_pos_sum_two q.parts (fun _ hj ↦ q.parts_pos hj) q.parts_sum with h | h
    · exact Or.inl (Nat.Partition.ext h)
    · exact Or.inr (Nat.Partition.ext h)
  rw [huniv, Finset.sum_pair (by simp [Nat.Partition.ext_iff, q21, q22]),
    prod_Icc_two, prod_Icc_two]
  simp only [q21, q22, Multiset.card_singleton, Multiset.insert_eq_cons, Multiset.card_cons,
    Multiset.count_singleton, Multiset.count_cons]
  norm_num [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega]; ring

/-- Explicit formula for $W(n, 3)$ for $n \ge 6$ (`Dowling.tex:626-640`, correcting the printed
$D(5; \alpha)/2!$ typo at `Dowling.tex:639` to $D(2; \alpha)/2!$):
$W(n, 3) = \frac{1}{(n-4)!} m_1^{n-4} m_4 + \frac{1}{(n-5)!} m_1^{n-5} m_2 m_3 +
\frac{1}{3!(n-6)!} m_1^{n-6} m_2^3$. -/
theorem hsuChuWeight_three {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ → R)
    {n : ℕ} (hn : 6 ≤ n) :
    hsuChuWeight m n 3 =
      algebraMap ℚ R ((n - 4).factorial : ℚ)⁻¹ * m 1 ^ (n - 4) * m 4 +
        algebraMap ℚ R ((n - 5).factorial : ℚ)⁻¹ * m 1 ^ (n - 5) * m 2 * m 3 +
        algebraMap ℚ R (6 : ℚ)⁻¹ * algebraMap ℚ R ((n - 6).factorial : ℚ)⁻¹ *
          m 1 ^ (n - 6) * m 2 ^ 3 := by
  rw [hsuChuWeight_eq_sum_excess m (by omega), filter_partition_eq_univ (by omega)]
  let q31 : Nat.Partition 3 := ⟨{3}, by simp, by simp⟩
  let q32 : Nat.Partition 3 := ⟨{1, 2}, by simp, by simp⟩
  let q33 : Nat.Partition 3 := ⟨{1, 1, 1}, by simp, by simp⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 3)) = {q31, q32, q33} := by
    ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases multiset_pos_sum_three q.parts (fun _ hj ↦ q.parts_pos hj) q.parts_sum with h | h | h
    · exact Or.inl (Nat.Partition.ext h)
    · exact Or.inr (Or.inl (Nat.Partition.ext h))
    · exact Or.inr (Or.inr (Nat.Partition.ext h))
  rw [huniv, Finset.sum_insert (by simp [Nat.Partition.ext_iff, q31, q32, q33]),
    Finset.sum_pair (by simp [Nat.Partition.ext_iff, q32, q33]),
    prod_Icc_three, prod_Icc_three, prod_Icc_three]
  simp only [q31, q32, q33, Multiset.card_singleton, Multiset.insert_eq_cons, Multiset.card_cons,
    Multiset.count_singleton, Multiset.count_cons]
  norm_num [show n - 3 - 1 = n - 4 by omega, show n - 3 - 2 = n - 5 by omega,
    show n - 3 - 3 = n - 6 by omega]; ring

private def part4_1 : Nat.Partition 4 := ⟨{4}, by simp, by simp⟩
private def part4_2 : Nat.Partition 4 := ⟨{2, 2}, by simp, by simp⟩
private def part4_3 : Nat.Partition 4 := ⟨{1, 3}, by simp, by simp⟩
private def part4_4 : Nat.Partition 4 := ⟨{1, 1, 2}, by simp, by simp⟩
private def part4_5 : Nat.Partition 4 := ⟨{1, 1, 1, 1}, by simp, by simp⟩

private lemma part4_ne_of_count (p q : Nat.Partition 4) (k : ℕ)
    (hk : p.parts.count k ≠ q.parts.count k) : p ≠ q :=
  fun h ↦ hk (congrArg (fun r : Nat.Partition 4 ↦ r.parts.count k) h)

private lemma univ_partition_four :
    (Finset.univ : Finset (Nat.Partition 4)) = {part4_1, part4_2, part4_3, part4_4, part4_5} := by
  ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases multiset_pos_sum_four q.parts (fun _ hj ↦ q.parts_pos hj) q.parts_sum with
    h | h | h | h | h
  · exact Or.inl (Nat.Partition.ext h)
  · exact Or.inr (Or.inl (Nat.Partition.ext h))
  · exact Or.inr (Or.inr (Or.inl (Nat.Partition.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.Partition.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.Partition.ext h))))

/-- Explicit formula for $W(n, 4)$ for $n \ge 8$ (`Dowling.tex:644-670`, correcting the spurious
$1/2!$ factor on the $(n-6)!$ cross term at `Dowling.tex:663`):
$W(n, 4) = \frac{1}{(n-5)!} m_1^{n-5} m_5 + \frac{1}{2!(n-6)!} m_1^{n-6} m_3^2 +
\frac{1}{(n-6)!} m_1^{n-6} m_2 m_4 + \frac{1}{2!(n-7)!} m_1^{n-7} m_2^2 m_3 +
\frac{1}{4!(n-8)!} m_1^{n-8} m_2^4$. -/
theorem hsuChuWeight_four {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ → R)
    {n : ℕ} (hn : 8 ≤ n) :
    hsuChuWeight m n 4 =
      algebraMap ℚ R ((n - 5).factorial : ℚ)⁻¹ * m 1 ^ (n - 5) * m 5 +
        algebraMap ℚ R (2 : ℚ)⁻¹ * algebraMap ℚ R ((n - 6).factorial : ℚ)⁻¹ *
          m 1 ^ (n - 6) * m 3 ^ 2 +
        algebraMap ℚ R ((n - 6).factorial : ℚ)⁻¹ * m 1 ^ (n - 6) * m 2 * m 4 +
        algebraMap ℚ R (2 : ℚ)⁻¹ * algebraMap ℚ R ((n - 7).factorial : ℚ)⁻¹ *
          m 1 ^ (n - 7) * m 2 ^ 2 * m 3 +
        algebraMap ℚ R (24 : ℚ)⁻¹ * algebraMap ℚ R ((n - 8).factorial : ℚ)⁻¹ *
          m 1 ^ (n - 8) * m 2 ^ 4 := by
  rw [hsuChuWeight_eq_sum_excess m (by omega), filter_partition_eq_univ (by omega),
    univ_partition_four]
  rw [Finset.sum_insert (by simp [part4_ne_of_count part4_1 part4_2 4 (by simp [part4_1, part4_2]),
        part4_ne_of_count part4_1 part4_3 4 (by simp [part4_1, part4_3]),
        part4_ne_of_count part4_1 part4_4 4 (by simp [part4_1, part4_4]),
        part4_ne_of_count part4_1 part4_5 4 (by simp [part4_1, part4_5])]),
    Finset.sum_insert (by simp [part4_ne_of_count part4_2 part4_3 2 (by simp [part4_2, part4_3]),
        part4_ne_of_count part4_2 part4_4 2 (by simp [part4_2, part4_4]),
        part4_ne_of_count part4_2 part4_5 2 (by simp [part4_2, part4_5])]),
    Finset.sum_insert (by simp [part4_ne_of_count part4_3 part4_4 3 (by simp [part4_3, part4_4]),
        part4_ne_of_count part4_3 part4_5 3 (by simp [part4_3, part4_5])]),
    Finset.sum_pair (part4_ne_of_count part4_4 part4_5 2 (by simp [part4_4, part4_5])),
    prod_Icc_four, prod_Icc_four, prod_Icc_four, prod_Icc_four, prod_Icc_four]
  simp only [part4_1, part4_2, part4_3, part4_4, part4_5, Multiset.card_singleton,
    Multiset.insert_eq_cons, Multiset.card_cons, Multiset.count_singleton, Multiset.count_cons]
  norm_num [show n - 4 - 1 = n - 5 by omega, show n - 4 - 2 = n - 6 by omega,
    show n - 4 - 3 = n - 7 by omega, show n - 4 - 4 = n - 8 by omega]; ring

/-- Counterexample to the `Dowling.tex:663` typo printing a spurious $1/2!$ factor on the
$(n - 6)!$ cross term of $W(n, 4)$ (`Dowling.tex:644-670`): at $n = 8$ (in the domain $8 \le n$ of
all five terms) and $m_k = 1$, the true weight is $W(8, 4) = \frac{35}{24}$, whereas the literal
five-term printed expression evaluates to $\frac{29}{24}$. -/
theorem hsuChuWeight_four_erratum_counterexample :
    let m : ℕ → ℚ := fun _ ↦ 1
    let printed :=
      (((8 - 5 : ℕ).factorial : ℚ)⁻¹ * m 1 ^ (8 - 5) * m 5) +
        (((2 : ℕ).factorial * (8 - 6 : ℕ).factorial : ℚ)⁻¹ * m 1 ^ (8 - 6) * m 3 ^ 2) +
        (((2 : ℕ).factorial * (8 - 7 : ℕ).factorial : ℚ)⁻¹ * m 1 ^ (8 - 7) * m 2 ^ 2 * m 3) +
        (((4 : ℕ).factorial * (8 - 8 : ℕ).factorial : ℚ)⁻¹ * m 1 ^ (8 - 8) * m 2 ^ 4) +
        (((2 : ℕ).factorial * (8 - 6 : ℕ).factorial : ℚ)⁻¹ * m 1 ^ (8 - 6) * m 2 * m 4)
    hsuChuWeight m 8 4 = 35 / 24 ∧ printed = 29 / 24 ∧ printed ≠ hsuChuWeight m 8 4 := by
  intro m printed
  rw [hsuChuWeight_four m (by decide : 8 ≤ 8)]
  simp only [m, printed]
  norm_num

end Papers.arxiv_2510_20684
