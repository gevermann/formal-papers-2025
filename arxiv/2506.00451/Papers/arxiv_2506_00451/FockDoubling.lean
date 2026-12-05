module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuhui Zhang, Jian Zhou, "A Formula for
   Connected Bosonic \(n\)-Point Functions for the BKP Hierarchy", arXiv:2506.00451 (v1),
   https://arxiv.org/abs/2506.00451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_00451.FockTau

import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# DJKM82 Doubling Identity and Glauber Reduction for BKP Tau-Functions

This module establishes the two core fermionic Fock-space identities of `Zhang_Type_B.tex`
(Section 2.2 `\eqref{tauKPBKP}` and Section 3 lines 457--496, Theorem `\ref{CNPFBKP}` (1)):

1. **DJKM82 doubling identity (`oddRestrict_tauKPDoubled`, `oddRestrict_logTauKPDoubled`)**:
   using odd-mode Hamiltonian splitting `fermJ K k = hamiltonianB K k + hamiltonianBHat K k`,
   binomial expansion of commuting boson monomials and truncated exponentials, and
   even-subalgebra Wick vacuum factorization, we prove
   `oddRestrict K (tauKPDoubled K aBKP) = tauBKP K aBKP ^ 2` and
   `oddRestrict K (logTauKPDoubled K aBKP) = (2 : K) • logTauBKP K aBKP`.
2. **Glauber reduction (`tauKP_affKPOfBKP`, `logTauKP_affKPOfBKP`, `oddRestrict_tauKP_affKPOfBKP`,
   `oddRestrict_logTauKP_affKPOfBKP`)**: decomposing the doubled Bogoliubov operator
   `akpBkpDoubledTrunc K aBKP (N + 1) = X + Y` with central commutator `C = ⁅X, Y⁆` and
   `Y (fermVacuum K) = 0`, we prove the finite polynomial Glauber identity and conclude
   `tauKP K (affKPOfBKP K aBKP) = tauKPDoubled K aBKP`.

## Main declarations

* `Papers.«arxiv-2506.00451».bosonMonomialOpBHat`
* `Papers.«arxiv-2506.00451».fermJ_eq_hamiltonianB_add_hamiltonianBHat`,
  `Papers.«arxiv-2506.00451».bosonMonomialOp_eq_sum_antidiagonal`
* `Papers.«arxiv-2506.00451».oddRestrict_tauKPDoubled`,
  `Papers.«arxiv-2506.00451».oddRestrict_logTauKPDoubled`
* `Papers.«arxiv-2506.00451».tauKP_affKPOfBKP`, `Papers.«arxiv-2506.00451».logTauKP_affKPOfBKP`,
  `Papers.«arxiv-2506.00451».oddRestrict_tauKP_affKPOfBKP`,
  `Papers.«arxiv-2506.00451».oddRestrict_logTauKP_affKPOfBKP`

## Source correspondence

* `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Section 2.2
  (`\eqref{tauKPBKP}`) and Section 3 (lines 457--496, `Theorem \ref{CNPFBKP}` (1)).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_00451

open LaurentSeries MvPowerSeries

/-! ### Section 1: Odd-Mode Hamiltonian Decomposition and Commuting Boson Monomials -/

section Doubling

/-- Companion type-B differential-mode monomial operator in the $\hat{\phi}$-modes. -/
def bosonMonomialOpBHat (K : Type*) [Field K] (α : ℕ+ →₀ ℕ) : Module.End K (FermionFock K) :=
  ((∏ k ∈ α.support, ((α k).factorial : K))⁻¹) •
    ((α.support.sort (· ≤ ·)).map fun k : ℕ+ ↦ hamiltonianBHat K ((k : ℕ) : ℤ) ^ α k).prod

/-- Definitional unfolding of `bosonMonomialOpBHat`. -/
lemma bosonMonomialOpBHat_def (K : Type*) [Field K] (α : ℕ+ →₀ ℕ) :
    bosonMonomialOpBHat K α = ((∏ k ∈ α.support, ((α k).factorial : K))⁻¹) •
      ((α.support.sort (· ≤ ·)).map fun k : ℕ+ ↦ hamiltonianBHat K ((k : ℕ) : ℤ) ^ α k).prod := by
  rfl

@[simp, grind =]
lemma bosonMonomialOpBHat_zero (K : Type*) [Field K] :
    bosonMonomialOpBHat K (0 : ℕ+ →₀ ℕ) = 1 := by simp [bosonMonomialOpBHat_def]

private lemma mem_support_finset_sum_fock {ι R : Type*} [CommRing R] {s : Finset ι}
    {f : ι → FermionFock R} {S : MayaState} (h : S ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, S ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · exact (ih h2).imp fun i ⟨hi, hfi⟩ ↦ ⟨Finset.mem_insert_of_mem hi, hfi⟩

private lemma aBKP_zero_zero_eq_zero {K : Type*} [Field K] [CharZero K] {aBKP : ℕ → ℕ → K}
    (hskew : ∀ m n, aBKP n m = -aBKP m n) : aBKP 0 0 = 0 :=
  (mul_eq_zero.mp (show (2 : K) * aBKP 0 0 = 0 by linear_combination hskew 0 0)).resolve_left
    two_ne_zero

private lemma phiPair_add_phiHatPair (K : Type*) [Field K] [CharZero K] (m n : ℤ) :
    phiPair K m n + phiHatPair K m n =
      (n.negOnePow : K) • (fermCreate K (-m - 1) * fermAnnih K (n - 1)) +
        (m.negOnePow : K) • (fermAnnih K (m - 1) * fermCreate K (-n - 1)) := by
  rw [phiPair_def, phiHatPair_def]
  set A := fermCreate K (-m - 1); set B := fermAnnih K (m - 1)
  set C := fermCreate K (-n - 1); set D := fermAnnih K (n - 1)
  set sm : K := (m.negOnePow : K); set sn : K := (n.negOnePow : K)
  have h1 : (A + sm • B) * (C + sn • D) =
      A * C + sn • (A * D) + sm • (B * C) + (sm * sn) • (B * D) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      mul_comm sn sm]; abel
  have h2 : (A - sm • B) * (C - sn • D) =
      A * C - sn • (A * D) - sm • (B * C) + (sm * sn) • (B * D) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      mul_comm sn sm]; abel
  have htwo : (2⁻¹ : K) + (2⁻¹ : K) = 1 := by
    have h20 : (2 : K) ≠ 0 := two_ne_zero; field_simp; norm_num
  rw [h1, h2, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  have hdiff : (A * C + sn • (A * D) + sm • (B * C) + (sm * sn) • (B * D)) -
      (A * C - sn • (A * D) - sm • (B * C) + (sm * sn) • (B * D)) =
      (sn • (A * D) + sm • (B * C)) + (sn • (A * D) + sm • (B * C)) := by abel
  rw [hdiff, smul_add, ← add_smul, htwo, one_smul]

/-- For every odd positive integer `k`, the type-A current mode `fermJ K k` splits as
`hamiltonianB K k + hamiltonianBHat K k`. -/
theorem fermJ_eq_hamiltonianB_add_hamiltonianBHat (K : Type*) [Field K] [CharZero K]
    {k : ℤ} (hk : 0 < k) (hodd : Odd k) :
    fermJ K k = hamiltonianB K k + hamiltonianBHat K k := by
  have hk0 : k ≠ 0 := hk.ne'
  refine Finsupp.lhom_ext fun S c ↦ ?_
  rw [LinearMap.add_apply]
  set B : ℕ := mayaBound S + k.natAbs + 3 with hB_def
  rw [hamiltonianB_single_eq_sum_Ico K hk0 S c
      (a := -(B : ℤ)) (b := (B : ℤ)) (by omega) (by omega),
    hamiltonianBHat_single_eq_sum_Ico K hk0 S c (a := -(B : ℤ)) (b := (B : ℤ))
      (by omega) (by omega), ← smul_add, ← Finset.sum_add_distrib]
  have hpair (j : ℤ) :
      ((j - 1).negOnePow : K) • (phiPair K j (-j - k) + phiHatPair K j (-j - k)) =
        fermCreate K (-j - 1) * fermAnnih K (-j - k - 1) +
          fermCreate K (j + k - 1) * fermAnnih K (j - 1) := by
    rw [phiPair_add_phiHatPair]
    have hcar := fermCreate_mul_fermAnnih_add K (-(-j - k) - 1) (j - 1)
    rw [ite_eq_right (by omega), show -(-j - k) - 1 = j + k - 1 by ring] at hcar
    rw [show -(-j - k) - 1 = j + k - 1 by ring, eq_neg_of_add_eq_zero_right hcar, smul_add,
      smul_smul, smul_smul, smul_neg]
    have hs1 : (((j - 1).negOnePow : K) * ((-j - k).negOnePow : K)) = 1 := by
      rcases hodd with ⟨m, rfl⟩
      rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
        Int.negOnePow_even _ ⟨-(m + 1), by ring⟩, Units.val_one, Int.cast_one]
    have hs2 : (((j - 1).negOnePow : K) * (j.negOnePow : K)) = -1 := by
      rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
        Int.negOnePow_odd _ ⟨j - 1, by ring⟩, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one]
    rw [hs1, hs2, one_smul, neg_one_smul, neg_neg]
  have hsum_eq :
      (∑ j ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
          (((j - 1).negOnePow : K) • phiPair K j (-j - k) (Finsupp.single S c) +
            ((j - 1).negOnePow : K) • phiHatPair K j (-j - k) (Finsupp.single S c))) =
        (∑ j ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
          fermNormalPair K ((-j - k - 1) + k) (-j - k - 1) (Finsupp.single S c)) +
        (∑ j ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
          fermNormalPair K ((j - 1) + k) (j - 1) (Finsupp.single S c)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnp1 : fermNormalPair K ((-j - k - 1) + k) (-j - k - 1) =
        fermCreate K (-j - 1) * fermAnnih K (-j - k - 1) := by
      rw [fermNormalPair_def, ite_eq_right (by omega), show (-j - k - 1) + k = -j - 1 by ring]
    have hnp2 : fermNormalPair K ((j - 1) + k) (j - 1) =
        fermCreate K (j + k - 1) * fermAnnih K (j - 1) := by
      rw [fermNormalPair_def, ite_eq_right (by omega), show (j - 1) + k = j + k - 1 by ring]
    rw [← smul_add, ← LinearMap.add_apply, ← LinearMap.smul_apply, hpair j,
      LinearMap.add_apply, hnp1, hnp2]
  have hsum1 :
      (∑ j ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
          fermNormalPair K ((-j - k - 1) + k) (-j - k - 1) (Finsupp.single S c)) =
        fermJ K k (Finsupp.single S c) := by
    rw [fermJ_single_eq_sum_Ico K k S c (a := -(B : ℤ) - k) (b := (B : ℤ) - k)
      (by omega) (by omega) (by omega)]
    exact Finset.sum_bij (fun j _ ↦ -j - k - 1)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨-n - k - 1, by rw [Finset.mem_Ico] at hn ⊢; omega, by ring⟩) (fun _ _ ↦ rfl)
  have hsum2 :
      (∑ j ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
          fermNormalPair K ((j - 1) + k) (j - 1) (Finsupp.single S c)) =
        fermJ K k (Finsupp.single S c) := by
    rw [fermJ_single_eq_sum_Ico K k S c (a := -(B : ℤ) - 1) (b := (B : ℤ) - 1)
      (by omega) (by omega) (by omega)]
    exact Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨n + 1, by rw [Finset.mem_Ico] at hn ⊢; omega, by ring⟩) (fun _ _ ↦ rfl)
  rw [hsum_eq, hsum1, hsum2, ← two_smul K, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private lemma inv_factorial_smul_add_pow {K A : Type*} [Field K] [CharZero K] [Ring A]
    [Algebra K A] {x y : A} (hxy : Commute x y) (n : ℕ) :
    ((n.factorial : K)⁻¹) • (x + y) ^ n =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        (((ab.1.factorial : K)⁻¹) • x ^ ab.1) * (((ab.2.factorial : K)⁻¹) • y ^ ab.2) := by
  rw [hxy.add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (((i.factorial : K)⁻¹) • x ^ i) * (((j.factorial : K)⁻¹) • y ^ j)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul K,
    smul_smul]
  congr 1
  have hfac := congrArg (Nat.cast (R := K)) (Nat.choose_mul_factorial_mul_factorial hle)
  push_cast at hfac
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp; linear_combination hfac

private lemma sort_subset_eq_filter {s t : Finset ℕ+} (hst : s ⊆ t) :
    s.sort (· ≤ ·) = (t.sort (· ≤ ·)).filter (fun x ↦ decide (x ∈ s)) := by
  have hlt (u : Finset ℕ+) : (u.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((u.pairwise_sort (· ≤ ·)).and (u.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (hlt s) ((hlt t).filter _) fun x ↦ ?_
  simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun hx ↦ ⟨hst hx, hx⟩, fun h ↦ h.2⟩

private lemma list_prod_filter_eq_of_eq_one {M : Type*} [Monoid M] (l : List ℕ+)
    (p : ℕ+ → Bool) (h : ℕ+ → M) (h1 : ∀ k ∈ l, p k = false → h k = 1) :
    ((l.filter p).map h).prod = (l.map h).prod := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    cases hp : p k
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.prod_cons, h1 k List.mem_cons_self hp, one_mul]
      exact ih fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx)
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.prod_cons]
      rw [ih fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx)]

private lemma list_prod_commute_right {M : Type*} [Monoid M] {x : M} {l : List M}
    (hl : ∀ y ∈ l, Commute x y) : Commute x l.prod := by
  induction l with
  | nil => exact Commute.one_right x
  | cons y l ih =>
    rw [List.prod_cons]
    exact (hl y List.mem_cons_self).mul_right (ih fun z hz ↦ hl z (List.mem_cons_of_mem _ hz))

private lemma list_prod_binomial_antidiagonal (K A : Type*) [Field K] [CharZero K] [Ring A]
    [Algebra K A] (f g : ℕ+ → A) :
    ∀ (l : List ℕ+), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, Commute (f a) (g b)) →
      ∀ (α : ℕ+ →₀ ℕ), (∀ k ∈ α.support, k ∈ l) →
        ((∏ k ∈ l.toFinset, ((α k).factorial : K))⁻¹) •
            (l.map fun k ↦ (f k + g k) ^ α k).prod =
          ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal α,
            (((∏ k ∈ l.toFinset, ((pq.1 k).factorial : K))⁻¹) •
              (l.map fun k ↦ f k ^ pq.1 k).prod) *
            (((∏ k ∈ l.toFinset, ((pq.2 k).factorial : K))⁻¹) •
              (l.map fun k ↦ g k ^ pq.2 k).prod) := by
  intro l; induction l with
  | nil =>
    intro _ _ α hα
    have hα0 : α = 0 := by
      ext k; by_contra hk; exact List.not_mem_nil (hα k (Finsupp.mem_support_iff.mpr hk))
    subst hα0; simp
  | cons k l ih =>
    intro hnodup hcomm α hα
    obtain ⟨hknot, hlnodup⟩ := List.nodup_cons.mp hnodup
    have hkfin : k ∉ l.toFinset := by simpa using hknot
    let α' : ℕ+ →₀ ℕ := α.erase k
    have hα'_supp : ∀ x ∈ α'.support, x ∈ l := fun x hx ↦ by
      have hne : x ≠ k := fun heq ↦ by
        subst heq; exact Finsupp.mem_support_iff.mp hx (Finsupp.erase_same (f := α))
      exact (List.mem_cons.mp (hα x (by
        rw [Finsupp.mem_support_iff] at hx ⊢; rwa [Finsupp.erase_ne hne] at hx))).resolve_left hne
    have hα_eq : ∀ x ∈ l, α x = α' x := fun x hx ↦
      (Finsupp.erase_ne (show x ≠ k from fun heq ↦ hknot (heq ▸ hx))).symm
    have hlhs :
        ((∏ x ∈ (k :: l).toFinset, ((α x).factorial : K))⁻¹) •
            ((k :: l).map fun x ↦ (f x + g x) ^ α x).prod =
          (((α k).factorial : K)⁻¹ • (f k + g k) ^ α k) *
            (((∏ x ∈ l.toFinset, ((α' x).factorial : K))⁻¹) •
              (l.map fun x ↦ (f x + g x) ^ α' x).prod) := by
      rw [List.toFinset_cons, Finset.prod_insert hkfin, mul_inv, List.map_cons, List.prod_cons,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      · congr 2; exact Finset.prod_congr rfl fun x hx ↦ by rw [hα_eq x (List.mem_toFinset.mp hx)]
      · congr 1; exact congrArg List.prod (List.map_congr_left fun x hx ↦ by rw [hα_eq x hx])
    rw [hlhs, inv_factorial_smul_add_pow (hcomm k List.mem_cons_self k List.mem_cons_self) (α k),
      ih hlnodup (fun a ha b hb ↦ hcomm a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)) α' hα'_supp,
      Finset.sum_mul, Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun x _ ↦ (Finsupp.single k x.1.1 + x.2.1, Finsupp.single k x.1.2 + x.2.2))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun pq hpq ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      ext y; by_cases hy : y = k
      · subst hy
        have h12 : x.2.1 y + x.2.2 y = 0 := by simpa [α'] using DFunLike.congr_fun hx.2 y
        simp [hx.1, show x.2.1 y = 0 by omega, show x.2.2 y = 0 by omega]
      · have hne : k ≠ y := Ne.symm hy
        simpa [Finsupp.single_apply, ite_eq_right hne, α', Finsupp.erase_ne hy] using
          DFunLike.congr_fun hx.2 y
    · simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      have hz (p q : ℕ+ →₀ ℕ) (h : p + q = α') : p k = 0 ∧ q k = 0 := by
        have := DFunLike.congr_fun h k
        simp only [Finsupp.add_apply, α', Finsupp.erase_same] at this; omega
      have hz1 := hz _ _ hx₁.2; have hz2 := hz _ _ hx₂.2; have hp1 := Prod.mk.inj heq
      refine Prod.ext (Prod.ext (by simpa [hz1.1, hz2.1] using DFunLike.congr_fun hp1.1 k)
        (by simpa [hz1.2, hz2.2] using DFunLike.congr_fun hp1.2 k)) (Prod.ext ?_ ?_)
      · ext y; by_cases hy : y = k
        · subst hy; rw [hz1.1, hz2.1]
        · have hne : k ≠ y := Ne.symm hy
          simpa [Finsupp.single_apply, ite_eq_right hne] using DFunLike.congr_fun hp1.1 y
      · ext y; by_cases hy : y = k
        · subst hy; rw [hz1.2, hz2.2]
        · have hne : k ≠ y := Ne.symm hy
          simpa [Finsupp.single_apply, ite_eq_right hne] using DFunLike.congr_fun hp1.2 y
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      refine ⟨((pq.1 k, pq.2 k), (pq.1.erase k, pq.2.erase k)), ?_,
        Prod.ext (Finsupp.single_add_erase _ _) (Finsupp.single_add_erase _ _)⟩
      simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
      refine ⟨by simpa using DFunLike.congr_fun hpq k, ?_⟩
      ext y; by_cases hy : y = k
      · subst hy; simp [α']
      · simpa [α', Finsupp.erase_ne hy] using DFunLike.congr_fun hpq y
    · simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hzero : x.2.1 k = 0 ∧ x.2.2 k = 0 := by
        have := DFunLike.congr_fun hx.2 k
        simp only [Finsupp.add_apply, α', Finsupp.erase_same] at this; omega
      have hcomm_gk : Commute (g k ^ x.1.2) ((l.map fun y ↦ f y ^ x.2.1 y).prod) := by
        refine list_prod_commute_right fun z hz ↦ ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact ((hcomm y (List.mem_cons_of_mem _ hy) k
          List.mem_cons_self).symm.pow_left _).pow_right _
      have hmul :
          ((((x.1.1.factorial : K)⁻¹) • f k ^ x.1.1) *
              (((x.1.2.factorial : K)⁻¹) • g k ^ x.1.2)) *
            ((((∏ y ∈ l.toFinset, ((x.2.1 y).factorial : K))⁻¹) •
                (l.map fun y ↦ f y ^ x.2.1 y).prod) *
              (((∏ y ∈ l.toFinset, ((x.2.2 y).factorial : K))⁻¹) •
                (l.map fun y ↦ g y ^ x.2.2 y).prod)) =
          ((((x.1.1.factorial : K) * ∏ y ∈ l.toFinset, ((x.2.1 y).factorial : K))⁻¹) •
              (f k ^ x.1.1 * (l.map fun y ↦ f y ^ x.2.1 y).prod)) *
            ((((x.1.2.factorial : K) * ∏ y ∈ l.toFinset, ((x.2.2 y).factorial : K))⁻¹) •
              (g k ^ x.1.2 * (l.map fun y ↦ g y ^ x.2.2 y).prod)) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv]
        congr 1
        · ring
        · calc (f k ^ x.1.1 * g k ^ x.1.2) *
                ((l.map fun y ↦ f y ^ x.2.1 y).prod * (l.map fun y ↦ g y ^ x.2.2 y).prod)
              = f k ^ x.1.1 * (g k ^ x.1.2 * (l.map fun y ↦ f y ^ x.2.1 y).prod) *
                  (l.map fun y ↦ g y ^ x.2.2 y).prod := by simp only [mul_assoc]
            _ = f k ^ x.1.1 * ((l.map fun y ↦ f y ^ x.2.1 y).prod * g k ^ x.1.2) *
                  (l.map fun y ↦ g y ^ x.2.2 y).prod := by rw [hcomm_gk.eq]
            _ = (f k ^ x.1.1 * (l.map fun y ↦ f y ^ x.2.1 y).prod) *
                  (g k ^ x.1.2 * (l.map fun y ↦ g y ^ x.2.2 y).prod) := by simp only [mul_assoc]
      rw [hmul, List.toFinset_cons, Finset.prod_insert hkfin, Finset.prod_insert hkfin,
        List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
      have h1l : ∀ y ∈ l, (Finsupp.single k x.1.1 + x.2.1) y = x.2.1 y := fun y hy ↦ by
        rw [Finsupp.add_apply, Finsupp.single_apply,
          ite_eq_right (fun h : k = y ↦ hknot (h ▸ hy)), zero_add]
      have h2l : ∀ y ∈ l, (Finsupp.single k x.1.2 + x.2.2) y = x.2.2 y := fun y hy ↦ by
        rw [Finsupp.add_apply, Finsupp.single_apply,
          ite_eq_right (fun h : k = y ↦ hknot (h ▸ hy)), zero_add]
      rw [show (Finsupp.single k x.1.1 + x.2.1) k = x.1.1 by simp [hzero.1],
        show (Finsupp.single k x.1.2 + x.2.2) k = x.1.2 by simp [hzero.2]]
      congr 1
      · congr 1
        · congr 2; exact Finset.prod_congr rfl fun y hy ↦ by rw [h1l y (List.mem_toFinset.mp hy)]
        · congr 2; exact List.map_congr_left fun y hy ↦ by rw [h1l y hy]
      · congr 1
        · congr 2; exact Finset.prod_congr rfl fun y hy ↦ by rw [h2l y (List.mem_toFinset.mp hy)]
        · congr 2; exact List.map_congr_left fun y hy ↦ by rw [h2l y hy]

/-- Binomial convolution expansion of `bosonMonomialOp K α` on odd-supported multi-indices. -/
theorem bosonMonomialOp_eq_sum_antidiagonal (K : Type*) [Field K] [CharZero K]
    (α : ℕ+ →₀ ℕ) (hodd : ∀ k ∈ α.support, Odd (k : ℕ)) :
    bosonMonomialOp K α =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal α,
        bosonMonomialOpB K pq.1 * bosonMonomialOpBHat K pq.2 := by
  let l := α.support.sort (· ≤ ·)
  have hl_fin : l.toFinset = α.support := Finset.ext fun x ↦ by simp [l]
  have hl_eq :
      bosonMonomialOp K α = ((∏ k ∈ l.toFinset, ((α k).factorial : K))⁻¹) •
        (l.map fun k : ℕ+ ↦
          (hamiltonianB K ((k : ℕ) : ℤ) + hamiltonianBHat K ((k : ℕ) : ℤ)) ^ α k).prod := by
    rw [bosonMonomialOp_def, hl_fin]; congr 2
    refine List.map_congr_left fun k hk ↦ ?_
    rcases hodd k ((Finset.mem_sort _).mp hk) with ⟨m, hm⟩
    rw [fermJ_eq_hamiltonianB_add_hamiltonianBHat K (Int.natCast_pos.mpr k.pos)
      ⟨m, by exact_mod_cast hm⟩]
  rw [hl_eq, list_prod_binomial_antidiagonal K _ (fun k : ℕ+ ↦ hamiltonianB K ((k : ℕ) : ℤ))
    (fun k : ℕ+ ↦ hamiltonianBHat K ((k : ℕ) : ℤ)) l (α.support.sort_nodup (· ≤ ·))
    (fun a _ b _ ↦ commute_hamiltonianB_hamiltonianBHat K (Int.natCast_pos.mpr a.pos).ne'
      (Int.natCast_pos.mpr b.pos).ne') α (fun k hk ↦ (Finset.mem_sort _).mpr hk)]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  have hsub (β : ℕ+ →₀ ℕ) (hβ : β.support ⊆ α.support)
      (h : ℕ+ → Module.End K (FermionFock K)) :
      ((∏ k ∈ l.toFinset, ((β k).factorial : K))⁻¹) • (l.map fun k ↦ h k ^ β k).prod =
        ((∏ k ∈ β.support, ((β k).factorial : K))⁻¹) •
          ((β.support.sort (· ≤ ·)).map fun k ↦ h k ^ β k).prod := by
    rw [hl_fin, Finset.prod_subset hβ (fun k _ hk ↦ by
        rw [Finsupp.notMem_support_iff.mp hk, Nat.factorial_zero, Nat.cast_one]),
      sort_subset_eq_filter hβ,
      list_prod_filter_eq_of_eq_one l (fun x ↦ decide (x ∈ β.support)) (fun k ↦ h k ^ β k)
        (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp (of_decide_eq_false hk), pow_zero])]
  rw [hsub pq.1 (fun k hk ↦ by
      simp only [Finsupp.mem_support_iff, ← hpq, Finsupp.add_apply] at hk ⊢; omega) _,
    hsub pq.2 (fun k hk ↦ by
      simp only [Finsupp.mem_support_iff, ← hpq, Finsupp.add_apply] at hk ⊢; omega) _,
    bosonMonomialOpB_def, bosonMonomialOpBHat_def]

/-! ### Section 2: Even-Subalgebra Wick Vacuum Factorization and DJKM82 Doubling -/

private def fMode (R : Type*) [CommRing R] (σ : R) (m : ℤ) : Module.End R (FermionFock R) :=
  fermCreate R (-m - 1) + (σ * (m.negOnePow : R)) • fermAnnih R (m - 1)

private lemma fMode_anticomm (R : Type*) [CommRing R] (σ₁ σ₂ : R) (m n : ℤ) :
    fMode R σ₁ m * fMode R σ₂ n + fMode R σ₂ n * fMode R σ₁ m =
      if m + n = 0 then ((σ₁ + σ₂) * (m.negOnePow : R)) • 1 else 0 := by
  have hcc := fermCreate_mul_fermCreate_add R (-m - 1) (-n - 1)
  have haa := fermAnnih_mul_fermAnnih_add R (m - 1) (n - 1)
  have hca1 := fermCreate_mul_fermAnnih_add R (-m - 1) (n - 1)
  have hca2 := fermCreate_mul_fermAnnih_add R (-n - 1) (m - 1)
  simp only [show (-m - 1 = n - 1) ↔ m + n = 0 by omega] at hca1
  simp only [show (-n - 1 = m - 1) ↔ m + n = 0 by omega] at hca2
  have halg (A B C D : Module.End R (FermionFock R)) (r s : R) :
      (A + r • B) * (C + s • D) + (C + s • D) * (A + r • B) =
      (A * C + C * A) + (r * s) • (B * D + D * B) + s • (A * D + D * A) +
        r • (B * C + C * B) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_comm s r]
    abel
  rw [fMode, fMode, halg, hcc, haa, smul_zero, add_zero, zero_add, hca1,
    add_comm (fermAnnih R _ * _), hca2]
  by_cases hmn : m + n = 0
  · rw [ite_eq_left hmn, ite_eq_left hmn, eq_neg_of_add_eq_zero_right hmn, Int.negOnePow_neg,
      ← add_smul]; congr 1; ring
  · rw [ite_eq_right hmn, ite_eq_right hmn, smul_zero, smul_zero, add_zero]

private lemma fMode_sq_zero (R : Type*) [CommRing R] (σ : R) :
    fMode R σ 0 * fMode R σ 0 = σ • 1 := by
  have hcc : fermCreate R (-1) * fermCreate R (-1) = 0 := by rw [← sq]; exact fermCreate_sq R (-1)
  have haa : fermAnnih R (-1) * fermAnnih R (-1) = 0 := by rw [← sq]; exact fermAnnih_sq R (-1)
  have hca := fermCreate_mul_fermAnnih_add R (-1) (-1)
  rw [ite_eq_left rfl] at hca
  simp only [fMode, neg_zero, zero_sub, Int.negOnePow_zero, Units.val_one, Int.cast_one, mul_one,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc, haa, smul_zero, add_zero, zero_add,
    ← smul_add]
  rw [add_comm, hca]

private lemma fMode_vacuum_of_neg (R : Type*) [CommRing R] (σ : R) {m : ℤ} (hm : m < 0) :
    fMode R σ m (fermVacuum R) = 0 := by
  rw [fMode, LinearMap.add_apply, LinearMap.smul_apply, fermVacuum_def, fermCreate_single,
    fermAnnih_single]
  have h1 : MayaState.vacuum.occ (-m - 1) = true := by rw [MayaState.vacuum_occ]; simp; omega
  have h2 : MayaState.vacuum.occ (m - 1) = false := by rw [MayaState.vacuum_occ]; simp; omega
  simp [h1, h2]

private lemma vacuumPairing_fMode_of_pos (R : Type*) [CommRing R] (σ : R) {m : ℤ} (hm : 0 < m)
    (v : FermionFock R) : vacuumPairing R (fMode R σ m v) = 0 := by
  by_contra hne
  have hmem : MayaState.vacuum ∈ (fMode R σ m v).support := by
    rwa [Finsupp.mem_support_iff, ← vacuumPairing_def]
  rw [fMode, LinearMap.add_apply, LinearMap.smul_apply] at hmem
  rcases Finset.mem_union.mp (Finsupp.support_add hmem) with h1 | h2
  · obtain ⟨S, _, hdeg, _⟩ := fermCreate_mayaDeg_charge h1; rw [mayaDeg_vacuum] at hdeg; omega
  · obtain ⟨S, _, hdeg, _⟩ := fermAnnih_mayaDeg_charge (Finsupp.support_smul h2)
    rw [mayaDeg_vacuum] at hdeg; omega

private lemma phiPair_eq_fMode (K : Type*) [Field K] (m n : ℤ) :
    phiPair K m n = (2⁻¹ : K) • (fMode K 1 m * fMode K 1 n) := by
  simp only [phiPair_def, fMode, one_mul]

private lemma phiHatPair_eq_fMode (K : Type*) [Field K] (m n : ℤ) :
    phiHatPair K m n = (-(2⁻¹ : K)) • (fMode K (-1) m * fMode K (-1) n) := by
  simp only [phiHatPair_def, fMode, neg_mul, one_mul, neg_smul, sub_eq_add_neg]

private lemma prod_append_pair_swap (R : Type*) [CommRing R] (σ : R)
    (l₁ : List ℤ) (a b : ℤ) (l₂ : List ℤ) :
    ((l₁ ++ a :: b :: l₂).map (fMode R σ)).prod =
      -(((l₁ ++ b :: a :: l₂).map (fMode R σ)).prod) +
        if a + b = 0 then (σ * (2 * (a.negOnePow : R))) • ((l₁ ++ l₂).map (fMode R σ)).prod
        else 0 := by
  have hcar : fMode R σ a * fMode R σ b = -(fMode R σ b * fMode R σ a) +
      if a + b = 0 then (σ * (2 * (a.negOnePow : R))) • 1 else 0 := by
    have h := fMode_anticomm R σ σ a b
    rw [show (σ + σ) * (a.negOnePow : R) = σ * (2 * (a.negOnePow : R)) by ring, add_comm] at h
    exact eq_neg_add_of_add_eq h
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← mul_assoc (fMode R σ a), hcar, add_mul, mul_add, neg_mul, mul_neg]
  congr 1
  · split_ifs
    · simp only [smul_mul_assoc, mul_smul_comm, one_mul]
    · simp only [zero_mul, mul_zero]

private lemma vacuumPairing_fMode_prod_even (R : Type*) [CommRing R] (σ : R) :
    ∀ (r : ℕ) (w : List ℤ), w.length = 2 * r →
      ∀ (v : FermionFock R), (∀ m : ℤ, m < 0 → fMode R σ m v = 0) →
        vacuumPairing R ((w.map (fMode R σ)).prod v) =
          σ ^ r * vacuumPairing R ((w.map (fMode R 1)).prod (fermVacuum R)) *
            vacuumPairing R v := by
  intro r; induction r with
  | zero =>
    intro w hw v _
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0; simp
  | succ r ih =>
    intro w hw v hv
    by_cases hpos : ∃ m ∈ w, 0 < m
    · obtain ⟨m, hm_mem, hm⟩ := hpos; obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm_mem
      have hmove : ∀ (a b : List ℤ), (a ++ m :: b).length = 2 * (r + 1) →
          vacuumPairing R (((a ++ m :: b).map (fMode R σ)).prod v) =
            σ ^ (r + 1) * vacuumPairing R (((a ++ m :: b).map (fMode R 1)).prod (fermVacuum R)) *
              vacuumPairing R v := by
        intro a; induction a using List.reverseRecOn with
        | nil =>
          intro b _
          simp only [List.nil_append, List.map_cons, List.prod_cons, mul_apply_eq_comp,
            vacuumPairing_fMode_of_pos R σ hm, vacuumPairing_fMode_of_pos R 1 hm, mul_zero,
            zero_mul]
        | append_singleton a x iha =>
          intro b hab
          have hlen1 : (a ++ m :: x :: b).length = 2 * (r + 1) := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hab ⊢; omega
          have hlen2 : (a ++ b).length = 2 * r := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hab ⊢; omega
          rw [show (a ++ [x]) ++ m :: b = a ++ x :: m :: b by simp,
            prod_append_pair_swap R σ a x m b, prod_append_pair_swap R 1 a x m b,
            LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg, LinearMap.add_apply,
            LinearMap.neg_apply, map_add, map_neg, iha (x :: b) hlen1]
          split_ifs
          · rw [LinearMap.smul_apply, map_smul, smul_eq_mul, LinearMap.smul_apply, map_smul,
              smul_eq_mul, ih (a ++ b) hlen2 v hv, pow_succ]; ring
          · simp only [LinearMap.zero_apply, map_zero, add_zero]; ring
      exact hmove l₁ l₂ hw
    · by_cases hneg : ∃ m ∈ w, m < 0
      · obtain ⟨m, hm_mem, hm⟩ := hneg; obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm_mem
        have hmove : ∀ (b a : List ℤ), (a ++ m :: b).length = 2 * (r + 1) →
            vacuumPairing R (((a ++ m :: b).map (fMode R σ)).prod v) =
              σ ^ (r + 1) * vacuumPairing R (((a ++ m :: b).map (fMode R 1)).prod (fermVacuum R)) *
                vacuumPairing R v := by
          intro b; induction b with
          | nil =>
            intro a _
            simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
              List.prod_cons, List.prod_nil, mul_one, mul_apply_eq_comp, hv m hm,
              fMode_vacuum_of_neg R 1 hm, map_zero, mul_zero, zero_mul]
          | cons y b ihb =>
            intro a hab
            have hlen1 : ((a ++ [y]) ++ m :: b).length = 2 * (r + 1) := by
              simp only [List.length_append, List.length_cons, List.length_nil] at hab ⊢; omega
            have hlen2 : (a ++ b).length = 2 * r := by
              simp only [List.length_append, List.length_cons] at hab ⊢; omega
            rw [prod_append_pair_swap R σ a m y b, prod_append_pair_swap R 1 a m y b,
              LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg, LinearMap.add_apply,
              LinearMap.neg_apply, map_add, map_neg,
              show a ++ y :: m :: b = (a ++ [y]) ++ m :: b by simp, ihb (a ++ [y]) hlen1]
            split_ifs
            · rw [LinearMap.smul_apply, map_smul, smul_eq_mul, LinearMap.smul_apply, map_smul,
                smul_eq_mul, ih (a ++ b) hlen2 v hv, pow_succ]; ring
            · simp only [LinearMap.zero_apply, map_zero, add_zero]; ring
        exact hmove l₂ l₁ hw
      · push Not at hpos hneg
        rcases w with _ | ⟨a, _ | ⟨b, w'⟩⟩
        · simp at hw
        · simp at hw; omega
        · have ha : a = 0 := le_antisymm (hpos a (by simp)) (hneg a (by simp))
          have hb : b = 0 := le_antisymm (hpos b (by simp)) (hneg b (by simp))
          subst ha; subst hb
          simp only [List.map_cons, List.prod_cons, ← mul_assoc, fMode_sq_zero, smul_mul_assoc,
            one_mul, LinearMap.smul_apply, map_smul, smul_eq_mul, one_smul]
          rw [ih w' (by simp at hw; omega) v hv, pow_succ]; ring

private def evenPairSubalg (K : Type*) [Field K] :
    Subalgebra K (Module.End K (FermionFock K) × Module.End K (FermionFock K)) :=
  Algebra.adjoin K (Set.range fun p : ℤ × ℤ ↦ (phiPair K p.1 p.2, phiHatPair K p.1 p.2))

private lemma evenPairSubalg_commute_fMode_neg (K : Type*) [Field K]
    {P : Module.End K (FermionFock K) × Module.End K (FermionFock K)}
    (hP : P ∈ evenPairSubalg K) (m : ℤ) : Commute (fMode K (-1) m) P.1 := by
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx; dsimp only; rw [phiPair_eq_fMode]; refine Commute.smul_right ?_ _
    have hanti (q : ℤ) : fMode K (-1) m * fMode K 1 q = -(fMode K 1 q * fMode K (-1) m) := by
      have h := fMode_anticomm K (-1) 1 m q
      rw [neg_add_cancel, zero_mul, zero_smul, ite_self] at h
      exact eq_neg_of_add_eq_zero_left h
    rw [commute_iff_eq, ← mul_assoc, hanti p.1, neg_mul, mul_assoc, hanti p.2, mul_neg, neg_neg,
      ← mul_assoc]
  | algebraMap c =>
    rw [commute_iff_eq]; change fMode K (-1) m * (c • 1) = (c • 1) * fMode K (-1) m; simp
  | add x y _ _ hx hy => exact hx.add_right hy
  | mul x y _ _ hx hy => exact hx.mul_right hy

private lemma list_pair_prod_eq_fMode (K : Type*) [Field K] (σ c : K)
    (op : ℤ → ℤ → Module.End K (FermionFock K))
    (hop : ∀ m n, op m n = c • (fMode K σ m * fMode K σ n)) (L : List (ℤ × ℤ)) :
    (L.map fun p ↦ op p.1 p.2).prod =
      (c ^ L.length) • ((L.flatMap fun p ↦ [p.1, p.2]).map (fMode K σ)).prod := by
  induction L with
  | nil => simp
  | cons p L' ihL =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', List.flatMap_cons,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one]
    rw [ihL, hop, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]

private lemma vacuumPairing_evenPairSubalg (K : Type*) [Field K]
    {P : Module.End K (FermionFock K) × Module.End K (FermionFock K)}
    (hP : P ∈ evenPairSubalg K) {v : FermionFock K}
    (hv : ∀ m : ℤ, m < 0 → fMode K (-1) m v = 0) :
    vacuumPairing K (P.2 v) = vacuumPairing K (P.1 (fermVacuum K)) * vacuumPairing K v := by
  have hmem : P ∈ Submodule.span K
      (Submonoid.closure (Set.range fun p : ℤ × ℤ ↦ (phiPair K p.1 p.2, phiHatPair K p.1 p.2)) :
        Set (Module.End K (FermionFock K) × Module.End K (FermionFock K))) := by
    rwa [← Algebra.adjoin_eq_span]
  clear hP
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    have hex : ∃ L : List (ℤ × ℤ),
        x.1 = (L.map fun p ↦ phiPair K p.1 p.2).prod ∧
        x.2 = (L.map fun p ↦ phiHatPair K p.1 p.2).prod := by
      induction hx using Submonoid.closure_induction with
      | mem y hy => obtain ⟨p, rfl⟩ := hy; exact ⟨[p], by simp, by simp⟩
      | one => exact ⟨[], by simp, by simp⟩
      | mul y z _ _ hy hz =>
        obtain ⟨L₁, h11, h12⟩ := hy; obtain ⟨L₂, h21, h22⟩ := hz
        exact ⟨L₁ ++ L₂, by simp [h11, h21], by simp [h12, h22]⟩
    obtain ⟨L, h1, h2⟩ := hex
    rw [h1, h2, list_pair_prod_eq_fMode K 1 (2⁻¹) (phiPair K) (phiPair_eq_fMode K),
      list_pair_prod_eq_fMode K (-1) (-(2⁻¹)) (phiHatPair K) (phiHatPair_eq_fMode K)]
    let w : List ℤ := L.flatMap fun p ↦ [p.1, p.2]
    have hw_len : w.length = 2 * L.length := by
      dsimp only [w]; induction L with | nil => simp | cons _ _ ihL => simp; omega
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul, LinearMap.smul_apply, map_smul, smul_eq_mul,
      vacuumPairing_fMode_prod_even K (-1) L.length w hw_len v hv]
    have hsign : (-(2⁻¹ : K)) ^ L.length * (-1 : K) ^ L.length = (2⁻¹ : K) ^ L.length := by
      rw [← mul_pow, neg_mul_neg, mul_one]
    linear_combination (vacuumPairing K ((w.map (fMode K 1)).prod (fermVacuum K)) *
      vacuumPairing K v) * hsign
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Prod.snd_add, Prod.fst_add, LinearMap.add_apply, map_add, hx, hy, add_mul]
  | smul c x _ hx =>
    simp only [Prod.smul_snd, Prod.smul_fst, LinearMap.smul_apply, map_smul, smul_eq_mul, hx,
      mul_assoc]

private lemma pair_mem_evenPairSubalg (K : Type*) [Field K] (m n : ℤ) :
    (phiPair K m n, phiHatPair K m n) ∈ evenPairSubalg K :=
  Algebra.subset_adjoin ⟨(m, n), rfl⟩

private lemma exists_evenPairSubalg_hamiltonianB (K : Type*) [Field K] {k : ℤ} (hk : k ≠ 0)
    (v₁ v₂ : FermionFock K) :
    ∃ P ∈ evenPairSubalg K, P.1 v₁ = hamiltonianB K k v₁ ∧ P.2 v₂ = hamiltonianBHat K k v₂ := by
  let M : ℕ := max (v₁.support.sup mayaBound) (v₂.support.sup mayaBound) + k.natAbs + 2
  let P : Module.End K (FermionFock K) × Module.End K (FermionFock K) :=
    (2⁻¹ : K) • ∑ j ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      ((j - 1).negOnePow : K) • (phiPair K j (-j - k), phiHatPair K j (-j - k))
  have hP : P ∈ evenPairSubalg K := Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun j _ ↦
    Subalgebra.smul_mem _ (pair_mem_evenPairSubalg K j (-j - k)) _) _
  have hP1 : P.1 = (2⁻¹ : K) • ∑ j ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      ((j - 1).negOnePow : K) • phiPair K j (-j - k) := by simp [P, Prod.fst_sum]
  have hP2 : P.2 = (2⁻¹ : K) • ∑ j ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      ((j - 1).negOnePow : K) • phiHatPair K j (-j - k) := by simp [P, Prod.snd_sum]
  refine ⟨P, hP, ?_, ?_⟩
  · rw [hamiltonianB_apply_eq_sum_Ico hk v₁ (a := -(M : ℤ)) (b := (M : ℤ))
      (fun S hS ↦ by have := Finset.le_sup (f := mayaBound) hS; dsimp only [M]; omega)
      (fun S hS ↦ by have := Finset.le_sup (f := mayaBound) hS; dsimp only [M]; omega), hP1,
      LinearMap.smul_apply, LinearMap.sum_apply]; rfl
  · rw [hamiltonianBHat_apply_eq_sum_Ico hk v₂ (a := -(M : ℤ)) (b := (M : ℤ))
      (fun S hS ↦ by have := Finset.le_sup (f := mayaBound) hS; dsimp only [M]; omega)
      (fun S hS ↦ by have := Finset.le_sup (f := mayaBound) hS; dsimp only [M]; omega), hP2,
      LinearMap.smul_apply, LinearMap.sum_apply]; rfl

private lemma exists_evenPairSubalg_bosonMonomialOp (K : Type*) [Field K] (γ : ℕ+ →₀ ℕ)
    (v₁ v₂ : FermionFock K) :
    ∃ P ∈ evenPairSubalg K,
      P.1 v₁ = bosonMonomialOpB K γ v₁ ∧ P.2 v₂ = bosonMonomialOpBHat K γ v₂ := by
  have hpow (k : ℕ+) : ∀ (m : ℕ) (w₁ w₂ : FermionFock K), ∃ P ∈ evenPairSubalg K,
      P.1 w₁ = (hamiltonianB K ((k : ℕ) : ℤ) ^ m) w₁ ∧
      P.2 w₂ = (hamiltonianBHat K ((k : ℕ) : ℤ) ^ m) w₂ := by
    intro m; induction m with
    | zero => intro w₁ w₂; exact ⟨1, Subalgebra.one_mem _, rfl, rfl⟩
    | succ m ih =>
      intro w₁ w₂
      obtain ⟨Q, hQ, hQ1, hQ2⟩ := ih w₁ w₂
      obtain ⟨R, hR, hR1, hR2⟩ := exists_evenPairSubalg_hamiltonianB K
        (Int.natCast_pos.mpr k.pos).ne' ((hamiltonianB K ((k : ℕ) : ℤ) ^ m) w₁)
        ((hamiltonianBHat K ((k : ℕ) : ℤ) ^ m) w₂)
      exact ⟨R * Q, Subalgebra.mul_mem _ hR hQ,
        by rw [Prod.fst_mul, mul_apply_eq_comp, hQ1, hR1, pow_succ', mul_apply_eq_comp],
        by rw [Prod.snd_mul, mul_apply_eq_comp, hQ2, hR2, pow_succ', mul_apply_eq_comp]⟩
  have hlist : ∀ (l : List ℕ+) (w₁ w₂ : FermionFock K), ∃ P ∈ evenPairSubalg K,
      P.1 w₁ = ((l.map fun k : ℕ+ ↦ hamiltonianB K ((k : ℕ) : ℤ) ^ γ k).prod) w₁ ∧
      P.2 w₂ = ((l.map fun k : ℕ+ ↦ hamiltonianBHat K ((k : ℕ) : ℤ) ^ γ k).prod) w₂ := by
    intro l; induction l with
    | nil => intro w₁ w₂; exact ⟨1, Subalgebra.one_mem _, rfl, rfl⟩
    | cons k l ih =>
      intro w₁ w₂
      obtain ⟨Q, hQ, hQ1, hQ2⟩ := ih w₁ w₂
      obtain ⟨R, hR, hR1, hR2⟩ := hpow k (γ k)
        (((l.map fun j : ℕ+ ↦ hamiltonianB K ((j : ℕ) : ℤ) ^ γ j).prod) w₁)
        (((l.map fun j : ℕ+ ↦ hamiltonianBHat K ((j : ℕ) : ℤ) ^ γ j).prod) w₂)
      refine ⟨R * Q, Subalgebra.mul_mem _ hR hQ, ?_, ?_⟩
      · rw [Prod.fst_mul, mul_apply_eq_comp, hQ1, hR1, List.map_cons, List.prod_cons,
          mul_apply_eq_comp]
      · rw [Prod.snd_mul, mul_apply_eq_comp, hQ2, hR2, List.map_cons, List.prod_cons,
          mul_apply_eq_comp]
  obtain ⟨P, hP, h1, h2⟩ := hlist (γ.support.sort (· ≤ ·)) v₁ v₂
  let c : K := (∏ k ∈ γ.support, ((γ k).factorial : K))⁻¹
  exact ⟨c • P, Subalgebra.smul_mem _ hP c,
    by rw [bosonMonomialOpB_def, Prod.smul_fst, LinearMap.smul_apply, LinearMap.smul_apply, h1],
    by rw [bosonMonomialOpBHat_def, Prod.smul_snd, LinearMap.smul_apply, LinearMap.smul_apply, h2]⟩

private lemma expTrunc_pair_mem_evenPairSubalg (K : Type*) [Field K] (aBKP : ℕ → ℕ → K)
    (N W : ℕ) :
    (expTrunc K (abkpTrunc K aBKP N) W, expTrunc K (abkpHatTrunc K aBKP N) W) ∈
      evenPairSubalg K := by
  have hab : (abkpTrunc K aBKP N, abkpHatTrunc K aBKP N) ∈ evenPairSubalg K := by
    have heq : (abkpTrunc K aBKP N, abkpHatTrunc K aBKP N) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          aBKP n m • (phiPair K (m : ℤ) (n : ℤ), phiHatPair K (m : ℤ) (n : ℤ)) := by
      ext1 <;> simp [abkpTrunc_def, abkpHatTrunc_def, Prod.fst_sum, Prod.snd_sum]
    rw [heq]
    exact Subalgebra.sum_mem _ fun m _ ↦ Subalgebra.sum_mem _ fun n _ ↦
      Subalgebra.smul_mem _ (pair_mem_evenPairSubalg K m n) _
  have heq : (expTrunc K (abkpTrunc K aBKP N) W, expTrunc K (abkpHatTrunc K aBKP N) W) =
      ∑ r ∈ Finset.range (W + 1),
        ((r.factorial : K)⁻¹) • (abkpTrunc K aBKP N, abkpHatTrunc K aBKP N) ^ r := by
    ext1 <;> simp [expTrunc_def, Prod.fst_sum, Prod.snd_sum]
  rw [heq]
  exact Subalgebra.sum_mem _ fun r _ ↦ Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hab r) _

private lemma abkpHatTrunc_mayaDeg {K : Type*} [Field K] (aBKP : ℕ → ℕ → K) (h00 : aBKP 0 0 = 0)
    (N : ℕ) (v : FermionFock K) {S' : MayaState}
    (hS' : S' ∈ (abkpHatTrunc K aBKP N v).support) :
    ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S' := by
  rw [abkpHatTrunc_def, LinearMap.sum_apply] at hS'
  obtain ⟨m, _, hm⟩ := mem_support_finset_sum_fock hS'
  rw [LinearMap.sum_apply] at hm
  obtain ⟨n, _, hn⟩ := mem_support_finset_sum_fock hm
  by_cases hmn : m = 0 ∧ n = 0
  · rw [hmn.1, hmn.2, h00, zero_smul, LinearMap.zero_apply, Finsupp.support_zero] at hn
    exact absurd hn (Finset.notMem_empty _)
  · rw [LinearMap.smul_apply] at hn
    obtain ⟨S, hSv, hdeg⟩ := phiHatPair_mayaDeg (Finsupp.support_smul hn)
    exact ⟨S, hSv, by omega⟩

private lemma pow_mayaDeg_ge {K : Type*} [Field K] {A : Module.End K (FermionFock K)} {d : ℕ}
    (hA : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (A v).support →
      ∃ S ∈ v.support, mayaDeg S + d ≤ mayaDeg S')
    (r : ℕ) (v : FermionFock K) {S' : MayaState} (hS' : S' ∈ ((A ^ r) v).support) :
    ∃ S ∈ v.support, mayaDeg S + r * d ≤ mayaDeg S' := by
  induction r generalizing v S' with
  | zero => rw [pow_zero, one_apply_eq_self] at hS'; exact ⟨S', hS', by simp⟩
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp] at hS'
    obtain ⟨S₁, hS₁, _⟩ := hA _ hS'; obtain ⟨S, hSv, _⟩ := ih v hS₁
    exact ⟨S, hSv, by rw [Nat.succ_mul]; omega⟩

private lemma expTrunc_add_eq_sum_pairs {K A : Type*} [Field K] [CharZero K] [Ring A]
    [Algebra K A] {X Y : A} (hXY : Commute X Y) (W : ℕ) :
    (∑ r ∈ Finset.range (W + 1), ((r.factorial : K)⁻¹) • (X + Y) ^ r) =
      ∑ p ∈ (Finset.range (W + 1) ×ˢ Finset.range (W + 1)).filter (fun p ↦ p.1 + p.2 ≤ W),
        (((p.1.factorial : K)⁻¹) • X ^ p.1) * (((p.2.factorial : K)⁻¹) • Y ^ p.2) := by
  simp_rw [inv_factorial_smul_add_pow (K := K) hXY]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ x.2)
    (fun x hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_filter, Finset.mem_product] at hx ⊢; omega)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      exact Sigma.ext (by rw [← hx₁.2, ← hx₂.2, heq]) (heq_of_eq heq))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨⟨p.1 + p.2, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma expTrunc_add_eq_mul_modulo_mayaDeg {K : Type*} [Field K] [CharZero K]
    {A B : Module.End K (FermionFock K)} (hAB : Commute A B)
    (hA : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (A v).support →
      ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S')
    (hB : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (B v).support →
      ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S')
    (W : ℕ) {S' : MayaState}
    (hS' : S' ∈ ((expTrunc K A W * expTrunc K B W - expTrunc K (A + B) W)
      (fermVacuum K)).support) : W < mayaDeg S' := by
  have h2 : expTrunc K A W * expTrunc K B W =
      ∑ p ∈ Finset.range (W + 1) ×ˢ Finset.range (W + 1),
        (((p.1.factorial : K)⁻¹) • A ^ p.1) * (((p.2.factorial : K)⁻¹) • B ^ p.2) := by
    rw [expTrunc_def, expTrunc_def, Finset.sum_mul, Finset.sum_congr rfl fun _ _ ↦
      Finset.mul_sum _ _ _, ← Finset.sum_product']
  have hsub : expTrunc K A W * expTrunc K B W - expTrunc K (A + B) W =
      ∑ p ∈ (Finset.range (W + 1) ×ˢ Finset.range (W + 1)).filter (fun p ↦ ¬ p.1 + p.2 ≤ W),
        (((p.1.factorial : K)⁻¹) • A ^ p.1) * (((p.2.factorial : K)⁻¹) • B ^ p.2) := by
    rw [expTrunc_def K (A + B), expTrunc_add_eq_sum_pairs hAB W, h2,
      ← Finset.sum_sdiff_eq_sub (Finset.filter_subset _ _)]
    refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_sdiff, Finset.mem_filter, not_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩
  rw [hsub, LinearMap.sum_apply] at hS'
  obtain ⟨p, hp, hpS⟩ := mem_support_finset_sum_fock hS'
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_le] at hp
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, LinearMap.smul_apply, mul_apply_eq_comp] at hpS
  obtain ⟨S₁, hS₁, hdeg1⟩ := pow_mayaDeg_ge hA p.1 _ (Finsupp.support_smul hpS)
  obtain ⟨S₀, hS₀, hdeg0⟩ := pow_mayaDeg_ge hB p.2 (fermVacuum K) hS₁
  rw [fermVacuum_def] at hS₀
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hS₀)
  rw [mayaDeg_vacuum, zero_add] at hdeg0; omega

private lemma commute_bosonMonomialOpB_expTrunc_abkpHatTrunc (K : Type*) [Field K]
    (aBKP : ℕ → ℕ → K) (β : ℕ+ →₀ ℕ) (N W : ℕ) :
    Commute (bosonMonomialOpB K β) (expTrunc K (abkpHatTrunc K aBKP N) W) := by
  have hham (k : ℕ+) : Commute (hamiltonianB K ((k : ℕ) : ℤ)) (abkpHatTrunc K aBKP N) := by
    rw [abkpHatTrunc_def]
    exact Commute.sum_right _ _ _ fun m _ ↦ Commute.sum_right _ _ _ fun n _ ↦
      (commute_hamiltonianB_phiHatPair K (Int.natCast_pos.mpr k.pos).ne' m n).smul_right _
  have hmon : Commute (bosonMonomialOpB K β) (abkpHatTrunc K aBKP N) := by
    rw [bosonMonomialOpB_def]
    refine Commute.smul_left (list_prod_commute_right fun x hx ↦ ?_).symm _
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact ((hham k).pow_left _).symm
  rw [expTrunc_def]
  exact Commute.sum_right _ _ _ fun r _ ↦ (hmon.pow_right r).smul_right _

private lemma commute_bosonMonomialOpB_bosonMonomialOpBHat (K : Type*) [Field K]
    (β γ : ℕ+ →₀ ℕ) : Commute (bosonMonomialOpB K β) (bosonMonomialOpBHat K γ) := by
  rw [bosonMonomialOpB_def, bosonMonomialOpBHat_def]
  refine (Commute.smul_left (list_prod_commute_right fun x hx ↦ ?_).symm _).smul_right _
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  refine (list_prod_commute_right fun y hy ↦ ?_).symm
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
  exact ((commute_hamiltonianB_hamiltonianBHat K (Int.natCast_pos.mpr j.pos).ne'
    (Int.natCast_pos.mpr k.pos).ne').pow_left _).pow_right _

/-- **DJKM82 doubling identity**: restricting the doubled KP tau-function to odd time variables
yields the square of the BKP tau-function. -/
theorem oddRestrict_tauKPDoubled (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m n, aBKP n m = -aBKP m n) :
    oddRestrict K (tauKPDoubled K aBKP) = tauBKP K aBKP ^ 2 := by
  have h00 : aBKP 0 0 = 0 := aBKP_zero_zero_eq_zero hskew
  ext α
  rw [coeff_oddRestrict, sq, MvPowerSeries.coeff_mul]
  by_cases hodd : ∀ k ∈ α.support, Odd (k : ℕ)
  · rw [ite_eq_left hodd]
    let W := bosonWeight α; let N := W + 2
    let A := abkpTrunc K aBKP N; let B := abkpHatTrunc K aBKP N
    have hcoeff : MvPowerSeries.coeff α (tauKPDoubled K aBKP) =
        vacuumPairing K (bosonMonomialOp K α
          ((expTrunc K A W * expTrunc K B W) (fermVacuum K))) := by
      rw [coeff_tauKPDoubled]
      change vacuumPairing K (bosonMonomialOp K α (expTrunc K (akpBkpDoubledTrunc K aBKP N) W
        (fermVacuum K))) = _
      rw [akpBkpDoubledTrunc_eq_add]; symm; refine eq_of_sub_eq_zero ?_
      rw [← map_sub, ← map_sub, ← LinearMap.sub_apply]
      exact vacuumPairing_bosonMonomialOp_eq_zero_of_mayaDeg_gt α fun S' hS' ↦
        expTrunc_add_eq_mul_modulo_mayaDeg (commute_abkpTrunc_abkpHatTrunc K aBKP N)
          (abkpTrunc_mayaDeg aBKP h00 N) (abkpHatTrunc_mayaDeg aBKP h00 N) W hS'
    rw [hcoeff, bosonMonomialOp_eq_sum_antidiagonal K α hodd, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    have hodd1 : ∀ k ∈ pq.1.support, Odd (k : ℕ) := fun k hk ↦ hodd k (by
      simp only [Finsupp.mem_support_iff, ← hpq, Finsupp.add_apply] at hk ⊢; omega)
    have hodd2 : ∀ k ∈ pq.2.support, Odd (k : ℕ) := fun k hk ↦ hodd k (by
      simp only [Finsupp.mem_support_iff, ← hpq, Finsupp.add_apply] at hk ⊢; omega)
    have hsumW : bosonWeight pq.1 + bosonWeight pq.2 = W := by rw [← bosonWeight_add, hpq]
    rw [coeff_tauBKP, ite_eq_left hodd1, coeff_tauBKP, ite_eq_left hodd2,
      ← tauBKP_cutoff_eq K aBKP h00 pq.1 (M := W) (N := N) (by omega) (by omega),
      ← tauBKP_cutoff_eq K aBKP h00 pq.2 (M := W) (N := N) (by omega) (by omega)]
    have hAB : Commute (expTrunc K A W) (expTrunc K B W) := by
      rw [expTrunc_def, expTrunc_def]
      exact Commute.sum_left _ _ _ fun r _ ↦ Commute.sum_right _ _ _ fun s _ ↦
        (((commute_abkpTrunc_abkpHatTrunc K aBKP N).pow_left r).pow_right s).smul_left _
          |>.smul_right _
    have hreord :
        (bosonMonomialOpB K pq.1 * bosonMonomialOpBHat K pq.2) *
          (expTrunc K A W * expTrunc K B W) =
        (bosonMonomialOpBHat K pq.2 * expTrunc K B W) *
          (bosonMonomialOpB K pq.1 * expTrunc K A W) := by
      have h1 := (commute_bosonMonomialOpB_bosonMonomialOpBHat K pq.1 pq.2).mul_right
        (commute_bosonMonomialOpB_expTrunc_abkpHatTrunc K aBKP pq.1 N W)
      rw [hAB.eq, ← mul_assoc, mul_assoc (bosonMonomialOpB K pq.1), h1.eq, mul_assoc]
    rw [← mul_apply_eq_comp, hreord, mul_apply_eq_comp]
    set Pvec := (bosonMonomialOpB K pq.1 * expTrunc K A W) (fermVacuum K)
    have hE : (expTrunc K A W, expTrunc K B W) ∈ evenPairSubalg K :=
      expTrunc_pair_mem_evenPairSubalg K aBKP N W
    obtain ⟨H, hH, hH1, _⟩ :=
      exists_evenPairSubalg_bosonMonomialOp K pq.1 (expTrunc K A W (fermVacuum K)) (fermVacuum K)
    have hPvec_neg : ∀ m : ℤ, m < 0 → fMode K (-1) m Pvec = 0 := fun m hm ↦ by
      have hcomm := evenPairSubalg_commute_fMode_neg K (Subalgebra.mul_mem _ hH hE) m
      rw [Prod.fst_mul] at hcomm
      rw [show Pvec = (H.1 * expTrunc K A W) (fermVacuum K) by
          simp only [Pvec, mul_apply_eq_comp, hH1], ← mul_apply_eq_comp, hcomm.eq,
        mul_apply_eq_comp, fMode_vacuum_of_neg K (-1) hm, map_zero]
    obtain ⟨G, hG, hG1, hG2⟩ :=
      exists_evenPairSubalg_bosonMonomialOp K pq.2 (expTrunc K A W (fermVacuum K))
        (expTrunc K B W Pvec)
    have hfac := vacuumPairing_evenPairSubalg K (Subalgebra.mul_mem _ hG hE) hPvec_neg
    rw [Prod.snd_mul, Prod.fst_mul, mul_apply_eq_comp, mul_apply_eq_comp, hG1, hG2] at hfac
    rw [mul_apply_eq_comp, hfac, mul_comm]; rfl
  · rw [ite_eq_right hodd]; symm
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    have hnot : ¬ ((∀ k ∈ pq.1.support, Odd (k : ℕ)) ∧ (∀ k ∈ pq.2.support, Odd (k : ℕ))) := by
      rintro ⟨h1, h2⟩; apply hodd; intro k hk; rw [← hpq] at hk
      exact (Finset.mem_union.mp (Finsupp.support_add hk)).elim (h1 k) (h2 k)
    rw [coeff_tauBKP, coeff_tauBKP]
    by_cases h1 : ∀ k ∈ pq.1.support, Odd (k : ℕ)
    · rw [ite_eq_left h1, ite_eq_right (fun h2 ↦ hnot ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private def oddSubstVec (K : Type*) [CommRing K] : ℕ+ → MvPowerSeries ℕ+ K :=
  fun k ↦ if Odd (k : ℕ) then MvPowerSeries.X k else 0

private lemma hasSubst_oddSubstVec (K : Type*) [CommRing K] :
    MvPowerSeries.HasSubst (oddSubstVec K) where
  const_coeff k := by dsimp only [oddSubstVec]; split_ifs <;> simp
  coeff_zero d := (MvPowerSeries.HasSubst.X (σ := ℕ+) (S := K).coeff_zero d).subset fun k hk ↦ by
    change MvPowerSeries.coeff d (oddSubstVec K k) ≠ 0 at hk
    change MvPowerSeries.coeff d (MvPowerSeries.X k) ≠ 0
    dsimp only [oddSubstVec] at hk
    split_ifs at hk
    · exact hk
    · simp at hk

private lemma oddRestrict_eq_subst (K : Type*) [CommRing K] (f : MvPowerSeries ℕ+ K) :
    oddRestrict K f = MvPowerSeries.subst (oddSubstVec K) f := by
  have hprod_X : ∀ d : ℕ+ →₀ ℕ,
      (d.prod fun k e ↦ (MvPowerSeries.X k : MvPowerSeries ℕ+ K) ^ e) =
        MvPowerSeries.monomial d 1 := by
    intro d; induction d using Finsupp.induction with
    | zero => ext e; simp [MvPowerSeries.coeff_one]
    | single_add k m d' hk hm ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun j e ↦ (MvPowerSeries.X j : MvPowerSeries ℕ+ K) ^ e)
          (pow_zero _),
        ih, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul]
  ext α
  rw [coeff_oddRestrict, MvPowerSeries.coeff_subst (hasSubst_oddSubstVec K) f α]
  have hterm (d : ℕ+ →₀ ℕ) :
      MvPowerSeries.coeff α (d.prod fun k e ↦ oddSubstVec K k ^ e) =
        if (∀ k ∈ d.support, Odd (k : ℕ)) ∧ α = d then 1 else 0 := by
    by_cases hd : ∀ k ∈ d.support, Odd (k : ℕ)
    · have hpeq : (d.prod fun k e ↦ oddSubstVec K k ^ e) = MvPowerSeries.monomial d 1 := by
        rw [← hprod_X d]
        exact Finset.prod_congr rfl fun k hk ↦ by simp [oddSubstVec, hd k hk]
      rw [hpeq, MvPowerSeries.coeff_monomial]
      by_cases hαd : α = d
      · subst hαd; rw [ite_eq_left rfl, ite_eq_left ⟨hd, rfl⟩]
      · rw [ite_eq_right hαd, ite_eq_right (fun h ↦ hαd h.2)]
    · push Not at hd; obtain ⟨k, hk, hnot⟩ := hd
      have hzero : (d.prod fun j e ↦ oddSubstVec K j ^ e) = 0 :=
        Finset.prod_eq_zero hk
          (by simp [oddSubstVec, hnot, zero_pow (Finsupp.mem_support_iff.mp hk)])
      rw [hzero, map_zero, ite_eq_right
        (by rintro ⟨h1, _⟩; exact Nat.not_even_iff_odd.mpr (h1 k hk) hnot)]
  simp_rw [hterm]
  rw [finsum_eq_single _ α]
  · by_cases hodd : ∀ k ∈ α.support, Odd (k : ℕ)
    · rw [ite_eq_left hodd, ite_eq_left ⟨hodd, rfl⟩, smul_eq_mul, mul_one]
    · rw [ite_eq_right hodd, ite_eq_right (fun h ↦ hodd h.1), smul_zero]
  · intro d hd; rw [ite_eq_right (fun h ↦ hd h.2.symm), smul_zero]

/-- Logarithmic DJKM82 doubling identity: restricting `logTauKPDoubled` to odd time variables
yields `2 • logTauBKP`. -/
theorem oddRestrict_logTauKPDoubled (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m n, aBKP n m = -aBKP m n) :
    oddRestrict K (logTauKPDoubled K aBKP) = (2 : K) • logTauBKP K aBKP := by
  have hu : IsNilpotent (MvPowerSeries.constantCoeff (tauKPDoubled K aBKP - 1)) := by
    rw [map_sub, map_one, constantCoeff_tauKPDoubled, sub_self]; exact IsNilpotent.zero
  rw [logTauKPDoubled_def, oddRestrict_eq_subst,
    MvPowerSeries.subst_formalLog (hasSubst_oddSubstVec K) hu, ← oddRestrict_eq_subst,
    oddRestrict_tauKPDoubled K aBKP hskew, sq,
    MvPowerSeries.formalLog_mul (constantCoeff_tauBKP K aBKP) (constantCoeff_tauBKP K aBKP),
    ← two_smul K, logTauBKP_def]

end Doubling

/-! ### Section 3: Finite Polynomial Glauber Identity and KP--BKP Reduction -/

section Glauber

private lemma lie_fermCreate_mul_fermAnnih_eq (R : Type*) [CommRing R] (a b c d : ℤ) :
    ⁅fermCreate R a * fermAnnih R b, fermCreate R c * fermAnnih R d⁆ =
      (if b = c then fermCreate R a * fermAnnih R d else 0) -
        (if a = d then fermCreate R c * fermAnnih R b else 0) := by
  let A := fermCreate R a; let B := fermAnnih R b
  let C := fermCreate R c; let D := fermAnnih R d
  have hBC : B * C = (if b = c then 1 else 0) - C * B := by
    simpa only [@eq_comm _ c b] using eq_sub_of_add_eq' (fermCreate_mul_fermAnnih_add R c b)
  have hAD : A * D = (if a = d then 1 else 0) - D * A :=
    eq_sub_of_add_eq (fermCreate_mul_fermAnnih_add R a d)
  have hAC : A * C = -(C * A) := eq_neg_of_add_eq_zero_left (fermCreate_mul_fermCreate_add R a c)
  have hBD : B * D = -(D * B) := eq_neg_of_add_eq_zero_left (fermAnnih_mul_fermAnnih_add R b d)
  have hmid : A * (C * B * D) = C * (A * D) * B := by
    rw [show A * (C * B * D) = (A * C) * (B * D) by simp only [mul_assoc], hAC, hBD, neg_mul_neg]
    simp only [mul_assoc]
  have hCAD : C * (A * D) * B = (if a = d then C * B else 0) - C * D * (A * B) := by
    rw [hAD]; split_ifs <;> simp [sub_mul, mul_sub, mul_assoc]
  have hBAD : A * ((if b = c then (1 : Module.End R (FermionFock R)) else 0) * D) =
      if b = c then A * D else 0 := by split_ifs <;> simp
  change (A * B) * (C * D) - (C * D) * (A * B) = _
  rw [mul_assoc A B (C * D), ← mul_assoc B C D, hBC, sub_mul, mul_sub, hmid, hCAD, hBAD,
    sub_sub_eq_add_sub, add_sub_right_comm, add_sub_cancel_right]

private lemma glauber_mul_pow {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {X Y C : A} (hC : X * Y - Y * X = C) (hXC : Commute X C) :
    ∀ a : ℕ, Y * X ^ (a + 1) = X ^ (a + 1) * Y - ((a + 1 : ℕ) : K) • (X ^ a * C) := by
  intro a; induction a with
  | zero =>
    simp only [zero_add, pow_one, Nat.cast_one, one_smul, pow_zero, one_mul]; rw [← hC]; abel
  | succ a ih =>
    have hYX : Y * X = X * Y - C := by rw [← hC]; abel
    rw [pow_succ X (a + 1), ← mul_assoc, ih, sub_mul, mul_assoc (X ^ (a + 1)), hYX, mul_sub,
      ← mul_assoc (X ^ (a + 1)), ← pow_succ, smul_mul_assoc, mul_assoc (X ^ a), ← hXC.eq,
      ← mul_assoc (X ^ a), ← pow_succ, sub_sub, Nat.cast_succ (a + 1), add_smul, one_smul,
      add_comm (X ^ (a + 1) * C)]

private def glauberIdx (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
    fun t ↦ t.1 + t.2.1 + 2 * t.2.2 = k

private lemma mem_glauberIdx {k : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ glauberIdx k ↔ t.1 + t.2.1 + 2 * t.2.2 = k := by
  simp only [glauberIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega, by omega⟩, h⟩⟩

private def glauberAtom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (X Y C : A) (t : ℕ × ℕ × ℕ) : A :=
  ((((t.1.factorial * t.2.1.factorial * t.2.2.factorial : ℕ) : K)⁻¹) *
    (-(2⁻¹ : K)) ^ t.2.2) • (X ^ t.1 * C ^ t.2.2 * Y ^ t.2.1)

private lemma glauber_recurrence {K A : Type*} [Field K] [CharZero K]
    [Ring A] [Algebra K A] {X Y C : A} (hC : X * Y - Y * X = C)
    (hXC : Commute X C) (hYC : Commute Y C) (k : ℕ) :
    ((k + 1 : ℕ) : K) • ∑ t ∈ glauberIdx (k + 1), glauberAtom (K := K) X Y C t =
      (X + Y) * ∑ t ∈ glauberIdx k, glauberAtom (K := K) X Y C t := by
  have hfac (m : ℕ) :
      ((m + 1 : ℕ) : K) * (((m + 1).factorial : K)⁻¹) = ((m.factorial : K)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_mul]
  have hfilt {s : Finset (ℕ × ℕ × ℕ)} (p : ℕ × ℕ × ℕ → ℕ) (f : ℕ × ℕ × ℕ → A)
      (h0 : ∀ t, p t = 0 → f t = 0) :
      ∑ t ∈ s, f t = ∑ t ∈ s.filter (fun t ↦ 1 ≤ p t), f t := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_
    simp only [Finset.mem_filter, ht, true_and, not_le] at hnot; exact h0 t (by omega)
  rw [Finset.smul_sum, add_mul, Finset.mul_sum, Finset.mul_sum]
  have hsplit :
      (∑ t ∈ glauberIdx (k + 1), ((k + 1 : ℕ) : K) • glauberAtom (K := K) X Y C t) =
        (∑ t ∈ glauberIdx (k + 1), (t.1 : K) • glauberAtom (K := K) X Y C t) +
        (∑ t ∈ glauberIdx (k + 1), (t.2.1 : K) • glauberAtom (K := K) X Y C t) +
        (∑ t ∈ glauberIdx (k + 1), ((2 * t.2.2 : ℕ) : K) • glauberAtom (K := K) X Y C t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [mem_glauberIdx] at ht; rw [← add_smul, ← add_smul, ← Nat.cast_add, ← Nat.cast_add, ht]
  have hXsum :
      (∑ t ∈ glauberIdx (k + 1), (t.1 : K) • glauberAtom (K := K) X Y C t) =
        ∑ t ∈ glauberIdx k, X * glauberAtom (K := K) X Y C t := by
    rw [hfilt Prod.fst _ (fun t ht ↦ by rw [ht, Nat.cast_zero, zero_smul])]
    refine Finset.sum_bij (fun t _ ↦ (t.1 - 1, t.2.1, t.2.2))
      (fun ⟨a, b, c⟩ ht ↦ by
        rw [Finset.mem_filter, mem_glauberIdx] at ht; rw [mem_glauberIdx]; dsimp at ht ⊢; omega)
      (fun ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq ↦ by
        rw [Finset.mem_filter] at h1 h2; dsimp at h1 h2
        simp only [Prod.mk.injEq] at heq ⊢; omega)
      (fun ⟨a, b, c⟩ ht ↦ ⟨(a + 1, b, c), Finset.mem_filter.mpr
        ⟨mem_glauberIdx.mpr (by rw [mem_glauberIdx] at ht; dsimp at ht ⊢; omega),
          by dsimp; omega⟩, by simp⟩)
      (fun ⟨a', b, c⟩ ht ↦ ?_)
    rw [Finset.mem_filter] at ht
    obtain ⟨a, rfl⟩ : ∃ a, a' = a + 1 := ⟨a' - 1, by dsimp at ht; omega⟩
    simp only [glauberAtom, Nat.add_sub_cancel, smul_smul, mul_smul_comm]
    congr 1
    · push_cast; rw [mul_inv, mul_inv, mul_inv, mul_inv]
      have hfa := hfac a; push_cast at hfa; rw [← hfa]; ring
    · simp only [pow_succ', mul_assoc]
  have hYterm : ∀ t : ℕ × ℕ × ℕ,
      Y * glauberAtom (K := K) X Y C t =
        ((t.2.1 + 1 : ℕ) : K) • glauberAtom (K := K) X Y C (t.1, t.2.1 + 1, t.2.2) +
          if 1 ≤ t.1 then
            ((2 * (t.2.2 + 1) : ℕ) : K) • glauberAtom (K := K) X Y C (t.1 - 1, t.2.1, t.2.2 + 1)
          else 0 := by
    rintro ⟨a', b, c⟩
    have hYC_pow : Commute Y (C ^ c) := hYC.pow_right c
    rcases a' with _ | a
    · rw [ite_eq_right (by omega), add_zero]
      simp only [glauberAtom, pow_zero, one_mul, Nat.factorial_zero, mul_smul_comm, smul_smul]
      congr 1
      · push_cast; rw [mul_inv, mul_inv, ← hfac b]; push_cast; ring
      · rw [← mul_assoc, hYC_pow.eq, mul_assoc, ← pow_succ']
    · rw [ite_eq_left (by omega)]
      simp only [glauberAtom, Nat.add_sub_cancel, mul_smul_comm, smul_smul]
      rw [← mul_assoc, ← mul_assoc, glauber_mul_pow (K := K) hC hXC a, sub_mul, sub_mul, smul_sub,
        sub_eq_add_neg, mul_assoc (X ^ (a + 1)), hYC_pow.eq, mul_assoc (X ^ (a + 1)),
        mul_assoc (C ^ c), ← pow_succ', ← mul_assoc (X ^ (a + 1)), smul_mul_assoc, smul_mul_assoc,
        smul_smul, ← neg_smul, mul_assoc (X ^ a), ← pow_succ']
      congr 1
      · congr 1; push_cast; rw [mul_inv, mul_inv, mul_inv, mul_inv, ← hfac b]; push_cast; ring
      · congr 1
        push_cast; rw [mul_inv, mul_inv, mul_inv, mul_inv, pow_succ]
        have h2 : (2 : K) * (-(2⁻¹ : K)) = -1 := by
          have h20 : (2 : K) ≠ 0 := two_ne_zero; field_simp
        have hfa := hfac a; have hfc := hfac c; push_cast at hfa hfc
        calc -((((a + 1).factorial : K)⁻¹ * (b.factorial : K)⁻¹ * (c.factorial : K)⁻¹ *
              (-(2⁻¹ : K)) ^ c) * ((a : K) + 1))
            = -((((a : K) + 1) * ((a + 1).factorial : K)⁻¹) * (b.factorial : K)⁻¹ *
                (((c : K) + 1) * ((c + 1).factorial : K)⁻¹) * (-(2⁻¹ : K)) ^ c) := by
              rw [hfc]; ring
          _ = (2 * ((c : K) + 1)) * (((a.factorial : K)⁻¹ * (b.factorial : K)⁻¹) *
                ((c + 1).factorial : K)⁻¹ * ((-(2⁻¹ : K)) ^ c * (-(2⁻¹ : K)))) := by
              rw [hfa]
              linear_combination -((a.factorial : K)⁻¹ * (b.factorial : K)⁻¹ *
                ((c + 1).factorial : K)⁻¹ * ((c : K) + 1) * (-(2⁻¹ : K)) ^ c) * h2
  have hY1 :
      (∑ t ∈ glauberIdx (k + 1), (t.2.1 : K) • glauberAtom (K := K) X Y C t) =
        ∑ t ∈ glauberIdx k,
          ((t.2.1 + 1 : ℕ) : K) • glauberAtom (K := K) X Y C (t.1, t.2.1 + 1, t.2.2) := by
    rw [hfilt (fun t ↦ t.2.1) _ (fun t ht ↦ by rw [ht, Nat.cast_zero, zero_smul])]
    refine Finset.sum_bij (fun t _ ↦ (t.1, t.2.1 - 1, t.2.2))
      (fun ⟨a, b, c⟩ ht ↦ by
        rw [Finset.mem_filter, mem_glauberIdx] at ht; rw [mem_glauberIdx]; dsimp at ht ⊢; omega)
      (fun ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq ↦ by
        rw [Finset.mem_filter] at h1 h2
        simp only [Prod.mk.injEq] at heq ⊢; dsimp at h1 h2; omega)
      (fun ⟨a, b, c⟩ ht ↦ ⟨(a, b + 1, c), Finset.mem_filter.mpr
        ⟨mem_glauberIdx.mpr (by rw [mem_glauberIdx] at ht; dsimp at ht ⊢; omega),
          by dsimp; omega⟩, by simp⟩)
      (fun ⟨a, b, c⟩ ht ↦ by
        rw [Finset.mem_filter] at ht; dsimp at ht ⊢; rw [Nat.sub_add_cancel ht.2])
  have hY2 :
      (∑ t ∈ glauberIdx (k + 1), ((2 * t.2.2 : ℕ) : K) • glauberAtom (K := K) X Y C t) =
        ∑ t ∈ glauberIdx k,
          if 1 ≤ t.1 then
            ((2 * (t.2.2 + 1) : ℕ) : K) • glauberAtom (K := K) X Y C (t.1 - 1, t.2.1, t.2.2 + 1)
          else 0 := by
    rw [hfilt (fun t ↦ t.2.2) _ (fun t ht ↦ by rw [ht, mul_zero, Nat.cast_zero, zero_smul]),
      ← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ ↦ (t.1 + 1, t.2.1, t.2.2 - 1))
      (fun ⟨a, b, c⟩ ht ↦ by
        rw [Finset.mem_filter, mem_glauberIdx] at ht; dsimp at ht
        exact Finset.mem_filter.mpr ⟨mem_glauberIdx.mpr (by dsimp; omega), by dsimp; omega⟩)
      (fun ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq ↦ by
        rw [Finset.mem_filter] at h1 h2; dsimp at h1 h2
        simp only [Prod.mk.injEq] at heq ⊢; omega)
      (fun ⟨a, b, c⟩ ht ↦ by
        rw [Finset.mem_filter, mem_glauberIdx] at ht; dsimp at ht
        exact ⟨(a - 1, b, c + 1), Finset.mem_filter.mpr ⟨mem_glauberIdx.mpr (by dsimp; omega),
          by dsimp; omega⟩, Prod.ext (by dsimp; omega) (Prod.ext rfl rfl)⟩)
      (fun ⟨a, b, c⟩ ht ↦ by
        rw [Finset.mem_filter] at ht; dsimp at ht ⊢; rw [Nat.sub_add_cancel ht.2])
  rw [hsplit, hXsum, hY1, hY2, add_assoc, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ (hYterm t).symm

private lemma inv_factorial_smul_add_pow_glauber {K A : Type*} [Field K] [CharZero K]
    [Ring A] [Algebra K A] {X Y C : A} (hC : X * Y - Y * X = C)
    (hXC : Commute X C) (hYC : Commute Y C) :
    ∀ k : ℕ, ((k.factorial : K)⁻¹) • (X + Y) ^ k =
      ∑ t ∈ glauberIdx k, glauberAtom (K := K) X Y C t := by
  intro k; induction k with
  | zero =>
    have hidx : glauberIdx 0 = {(0, 0, 0)} := by
      ext ⟨a, b, c⟩; simp only [mem_glauberIdx, Finset.mem_singleton, Prod.mk.injEq]; omega
    rw [hidx, Finset.sum_singleton]; simp [glauberAtom]
  | succ k ih =>
    have hrec := glauber_recurrence (K := K) hC hXC hYC k
    rw [← ih, mul_smul_comm, ← pow_succ'] at hrec
    have hinv := congrArg ((((k + 1 : ℕ) : K)⁻¹) • ·) hrec
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_smul, smul_smul,
      ← mul_inv, ← Nat.cast_mul, ← Nat.factorial_succ] at hinv
    exact hinv.symm

private lemma expTrunc_glauber_vacuum_eq {K : Type*} [Field K] [CharZero K]
    {X Y C : Module.End K (FermionFock K)} (hC : X * Y - Y * X = C)
    (hXC : Commute X C) (hYC : Commute Y C) (hYvac : Y (fermVacuum K) = 0)
    (hX : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (X v).support →
      ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S')
    (hCdeg : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (C v).support →
      ∃ S ∈ v.support, mayaDeg S + 2 ≤ mayaDeg S')
    (M : ℕ) {S' : MayaState}
    (hS' : S' ∈ ((expTrunc K (X - (2⁻¹ : K) • C) M - expTrunc K (X + Y) M)
      (fermVacuum K)).support) : M < mayaDeg S' := by
  have hXY_vac :
      expTrunc K (X + Y) M (fermVacuum K) =
        ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 + 2 * p.2 ≤ M),
          ((((p.1.factorial : K)⁻¹) • X ^ p.1) *
            (((p.2.factorial : K)⁻¹) • ((-(2⁻¹ : K)) • C) ^ p.2)) (fermVacuum K) := by
    rw [expTrunc_def, LinearMap.sum_apply]
    simp_rw [inv_factorial_smul_add_pow_glauber (K := K) hC hXC hYC, LinearMap.sum_apply]
    rw [Finset.sum_sigma' (Finset.range (M + 1)) glauberIdx
      (fun _ t ↦ glauberAtom (K := K) X Y C t (fermVacuum K))]
    have hfilt :
        (∑ x ∈ (Finset.range (M + 1)).sigma glauberIdx,
            glauberAtom (K := K) X Y C x.2 (fermVacuum K)) =
          ∑ x ∈ ((Finset.range (M + 1)).sigma glauberIdx).filter (fun x ↦ x.2.2.1 = 0),
            glauberAtom (K := K) X Y C x.2 (fermVacuum K) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
      simp only [Finset.mem_filter, hx, true_and] at hnot
      obtain ⟨b, hb⟩ : ∃ b, x.2.2.1 = b + 1 := ⟨x.2.2.1 - 1, by omega⟩
      simp only [glauberAtom, hb, LinearMap.smul_apply, pow_succ, mul_apply_eq_comp, hYvac,
        map_zero, smul_zero]
    rw [hfilt]
    refine Finset.sum_bij (fun x _ ↦ (x.2.1, x.2.2.2))
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, mem_glauberIdx,
          Finset.mem_product] at hx ⊢; omega)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, mem_glauberIdx] at hx₁ hx₂
        have h := Prod.mk.inj heq
        exact Sigma.ext (by omega) (heq_of_eq (Prod.ext h.1 (Prod.ext (by omega) h.2))))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact ⟨⟨p.1 + 2 * p.2, (p.1, 0, p.2)⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
            mem_glauberIdx.mpr rfl⟩, rfl⟩, rfl⟩)
      (fun x hx ↦ by
        simp only [Finset.mem_filter] at hx
        simp only [glauberAtom, hx.2, pow_zero, mul_one, Nat.factorial_zero, smul_pow,
          smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_inv]
        congr 2; ring)
  have hsub_set :
      (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 + 2 * p.2 ≤ M) ⊆
        (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 + p.2 ≤ M) :=
    fun p hp ↦ by simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, by omega⟩
  rw [LinearMap.sub_apply, sub_eq_add_neg X, ← neg_smul, expTrunc_def,
    expTrunc_add_eq_sum_pairs (hXC.smul_right _) M, LinearMap.sum_apply, hXY_vac,
    ← Finset.sum_sdiff_eq_sub hsub_set] at hS'
  obtain ⟨p, hp, hpS⟩ := mem_support_finset_sum_fock hS'
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and,
    not_le] at hp
  have hgt : M < p.1 + 2 * p.2 := hp.2 hp.1.1
  rw [smul_pow, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
    LinearMap.smul_apply, mul_apply_eq_comp] at hpS
  obtain ⟨S₁, hS₁, hdeg1⟩ := pow_mayaDeg_ge hX p.1 _ (Finsupp.support_smul hpS)
  obtain ⟨S₀, hS₀, hdeg0⟩ := pow_mayaDeg_ge hCdeg p.2 (fermVacuum K) hS₁
  rw [fermVacuum_def] at hS₀
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hS₀)
  rw [mayaDeg_vacuum, zero_add] at hdeg0; omega

private lemma sum_lie_eq {ι A : Type*} [Ring A] (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_sum_eq {ι A : Type*} [Ring A] (x : A) (s : Finset ι) (f : ι → A) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma smul_lie_eq {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (c : K) (x y : A) :
    ⁅c • x, y⁆ = c • ⁅x, y⁆ := by simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma lie_smul_eq {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (x : A) (c : K)
    (y : A) : ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private def glauberX (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    Module.End K (FermionFock K) :=
  ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range N,
    (2 * (((n : ℤ) + 1).negOnePow : K) * aBKP (n + 1) m) •
      (fermCreate K (-(m : ℤ) - 1) * fermAnnih K (n : ℤ))

private def glauberY (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    Module.End K (FermionFock K) :=
  ∑ m ∈ Finset.range N,
    (2 * aBKP 0 (m + 1)) • (fermCreate K (-((m + 1 : ℕ) : ℤ) - 1) * fermAnnih K (-1))

private def glauberC (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    Module.End K (FermionFock K) :=
  ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
    (-(4 * (((n : ℤ) + 1).negOnePow : K) * aBKP (n + 1) 0 * aBKP 0 (m + 1))) •
      (fermCreate K (-((m + 1 : ℕ) : ℤ) - 1) * fermAnnih K (n : ℤ))

private lemma akpBkpDoubledTrunc_eq_glauberX_add_glauberY (K : Type*) [Field K] [CharZero K]
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m n, aBKP n m = -aBKP m n) (N : ℕ) :
    akpBkpDoubledTrunc K aBKP (N + 1) = glauberX K aBKP N + glauberY K aBKP N := by
  have h00 : aBKP 0 0 = 0 := aBKP_zero_zero_eq_zero hskew
  rw [akpBkpDoubledTrunc_def]
  simp_rw [phiPair_add_phiHatPair, smul_add, smul_smul, Finset.sum_add_distrib]
  have h2 :
      (∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          (aBKP n m * ((m : ℤ).negOnePow : K)) •
            (fermAnnih K ((m : ℤ) - 1) * fermCreate K (-(n : ℤ) - 1))) =
        ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          (aBKP n m * ((n : ℤ).negOnePow : K)) •
            (fermCreate K (-(m : ℤ) - 1) * fermAnnih K ((n : ℤ) - 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hmn : m = 0 ∧ n = 0
    · rw [hmn.1, hmn.2, h00, zero_mul, zero_smul, zero_smul]
    · have hcar := fermCreate_mul_fermAnnih_add K (-(m : ℤ) - 1) ((n : ℤ) - 1)
      rw [ite_eq_right (by omega)] at hcar
      rw [eq_neg_of_add_eq_zero_right hcar, hskew m n, smul_neg, neg_mul, neg_smul]
  rw [h2, ← Finset.sum_add_distrib]
  have h3 :
      (∑ m ∈ Finset.range (N + 1),
          ((∑ n ∈ Finset.range (N + 1),
              (aBKP n m * ((n : ℤ).negOnePow : K)) •
                (fermCreate K (-(m : ℤ) - 1) * fermAnnih K ((n : ℤ) - 1))) +
            ∑ n ∈ Finset.range (N + 1),
              (aBKP n m * ((n : ℤ).negOnePow : K)) •
                (fermCreate K (-(m : ℤ) - 1) * fermAnnih K ((n : ℤ) - 1)))) =
        ∑ m ∈ Finset.range (N + 1),
          ((∑ n ∈ Finset.range N,
              (2 * (((n : ℤ) + 1).negOnePow : K) * aBKP (n + 1) m) •
                (fermCreate K (-(m : ℤ) - 1) * fermAnnih K (n : ℤ))) +
            (2 * aBKP 0 m) • (fermCreate K (-(m : ℤ) - 1) * fermAnnih K (-1))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_range_succ']
    congr 1
    · exact Finset.sum_congr rfl fun n _ ↦ by
        rw [← add_smul]; simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; congr 1; ring
    · rw [← add_smul]; simp only [Nat.cast_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
        mul_one, zero_sub]; congr 1; ring
  rw [h3, Finset.sum_add_distrib, glauberX, glauberY]; congr 1
  rw [Finset.sum_range_succ', h00, mul_zero, zero_smul, add_zero]

private lemma glauberX_mul_glauberY_sub (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    glauberX K aBKP N * glauberY K aBKP N - glauberY K aBKP N * glauberX K aBKP N =
      glauberC K aBKP N := by
  change ⁅glauberX K aBKP N, glauberY K aBKP N⁆ = glauberC K aBKP N
  rw [glauberX, glauberY, glauberC, sum_lie_eq]
  simp_rw [sum_lie_eq, lie_sum_eq, smul_lie_eq, lie_smul_eq, lie_fermCreate_mul_fermAnnih_eq]
  rw [Finset.sum_range_succ']
  have hzero :
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ∑ p ∈ Finset.range N,
          (2 * (((n : ℤ) + 1).negOnePow : K) * aBKP (n + 1) (m + 1)) • (2 * aBKP 0 (p + 1)) •
            ((if (n : ℤ) = -((p + 1 : ℕ) : ℤ) - 1 then
                fermCreate K (-((m + 1 : ℕ) : ℤ) - 1) * fermAnnih K (-1) else 0) -
             (if -((m + 1 : ℕ) : ℤ) - 1 = (-1 : ℤ) then
                fermCreate K (-((p + 1 : ℕ) : ℤ) - 1) * fermAnnih K (n : ℤ) else 0))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, smul_zero, smul_zero]
  rw [hzero, zero_add, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_sub, smul_neg, smul_neg, smul_smul,
    ← neg_smul]; congr 1; ring

private lemma commute_glauberX_glauberC (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    Commute (glauberX K aBKP N) (glauberC K aBKP N) := by
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, glauberX, glauberC, sum_lie_eq]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_; rw [sum_lie_eq]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_; rw [lie_sum_eq]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_; rw [lie_sum_eq]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [smul_lie_eq, lie_smul_eq, lie_fermCreate_mul_fermAnnih_eq, ite_eq_right (by omega),
    ite_eq_right (by omega), sub_zero, smul_zero, smul_zero]

private lemma commute_glauberY_glauberC (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    Commute (glauberY K aBKP N) (glauberC K aBKP N) := by
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, glauberY, glauberC, sum_lie_eq]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_; rw [lie_sum_eq]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_; rw [lie_sum_eq]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [smul_lie_eq, lie_smul_eq, lie_fermCreate_mul_fermAnnih_eq, ite_eq_right (by omega),
    ite_eq_right (by omega), sub_zero, smul_zero, smul_zero]

private lemma glauberY_vacuum (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    glauberY K aBKP N (fermVacuum K) = 0 := by
  rw [glauberY, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, fermVacuum_def, fermAnnih_single]
  have hocc : MayaState.vacuum.occ (-1 : ℤ) = false := by simp
  rw [ite_eq_right (by simp [hocc]), map_zero, smul_zero]

private lemma sum_create_annih_mayaDeg {K : Type*} [Field K] {s₁ s₂ : Finset ℕ}
    {f : ℕ → ℕ → K} {a b : ℕ → ℤ} {d : ℕ}
    (hd : ∀ m ∈ s₁, ∀ n ∈ s₂, (d : ℤ) ≤ b n - a m) (v : FermionFock K) {S' : MayaState}
    (hS' : S' ∈ ((∑ m ∈ s₁, ∑ n ∈ s₂,
      f m n • (fermCreate K (a m) * fermAnnih K (b n))) v).support) :
    ∃ S ∈ v.support, mayaDeg S + d ≤ mayaDeg S' := by
  rw [LinearMap.sum_apply] at hS'
  obtain ⟨m, hm1, hm⟩ := mem_support_finset_sum_fock hS'
  rw [LinearMap.sum_apply] at hm
  obtain ⟨n, hn2, hn⟩ := mem_support_finset_sum_fock hm
  rw [LinearMap.smul_apply, mul_apply_eq_comp] at hn
  obtain ⟨S₁, hS₁, _, _⟩ := fermCreate_mayaDeg_charge (Finsupp.support_smul hn)
  obtain ⟨S, hSv, _, _⟩ := fermAnnih_mayaDeg_charge hS₁
  have := hd m hm1 n hn2; exact ⟨S, hSv, by omega⟩

private lemma glauberX_sub_half_glauberC_eq (K : Type*) [Field K] [CharZero K]
    (aBKP : ℕ → ℕ → K) (N : ℕ) :
    glauberX K aBKP N - (2⁻¹ : K) • glauberC K aBKP N =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range N,
        affKPOfBKP K aBKP n m • (fermCreate K (-(m : ℤ) - 1) * fermAnnih K (n : ℤ)) := by
  have hhalf4 : (2⁻¹ : K) * (4 : K) = 2 := by
    have h20 : (2 : K) ≠ 0 := two_ne_zero; field_simp; norm_num
  rw [glauberX, glauberC, Finset.sum_range_succ', Finset.sum_range_succ', sub_eq_add_neg,
    Finset.smul_sum, ← Finset.sum_neg_distrib, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul, ← neg_smul, ← add_smul, affKPOfBKP_succ]
    congr 1
    linear_combination -((((n : ℤ) + 1).negOnePow : K) * aBKP (n + 1) 0 * aBKP 0 (m + 1)) * hhalf4
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [affKPOfBKP_zero]

private lemma expTrunc_sub_mayaDeg {K : Type*} [Field K]
    {A B : Module.End K (FermionFock K)} {d M : ℕ}
    (hA : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (A v).support →
      ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S')
    (hB : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (B v).support →
      ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S')
    (hBA : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ ((B - A) v).support →
      ∃ S ∈ v.support, mayaDeg S + d ≤ mayaDeg S')
    {S' : MayaState} (hS' : S' ∈ ((expTrunc K B M - expTrunc K A M) (fermVacuum K)).support) :
    d ≤ mayaDeg S' := by
  have hpow : ∀ (r : ℕ) (v : FermionFock K) {T : MayaState},
      T ∈ ((B ^ r - A ^ r) v).support → ∃ S ∈ v.support, mayaDeg S + d ≤ mayaDeg T := by
    intro r; induction r with
    | zero => intro v T hT; simp at hT
    | succ r ih =>
      intro v T hT
      have hid : B ^ (r + 1) - A ^ (r + 1) = B ^ r * (B - A) + (B ^ r - A ^ r) * A := by
        rw [pow_succ, pow_succ, mul_sub, sub_mul, sub_add_sub_cancel]
      rw [hid, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp] at hT
      rcases Finset.mem_union.mp (Finsupp.support_add hT) with h1 | h2
      · obtain ⟨S₁, hS₁, _⟩ := pow_mayaDeg_ge hB r ((B - A) v) h1
        obtain ⟨S, hSv, _⟩ := hBA v hS₁; exact ⟨S, hSv, by omega⟩
      · obtain ⟨S₁, hS₁, _⟩ := ih (A v) h2
        obtain ⟨S, hSv, _⟩ := hA v hS₁; exact ⟨S, hSv, by omega⟩
  have hdiff : expTrunc K B M - expTrunc K A M =
      ∑ r ∈ Finset.range (M + 1), ((r.factorial : K)⁻¹) • (B ^ r - A ^ r) := by
    rw [expTrunc_def, expTrunc_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (smul_sub _ _ _).symm
  rw [hdiff, LinearMap.sum_apply] at hS'
  obtain ⟨r, _, hr⟩ := mem_support_finset_sum_fock hS'
  rw [LinearMap.smul_apply] at hr
  obtain ⟨S, hSvac, hdeg⟩ := hpow r (fermVacuum K) (Finsupp.support_smul hr)
  rw [fermVacuum_def] at hSvac
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hSvac)
  rw [mayaDeg_vacuum, zero_add] at hdeg; exact hdeg

/-- **Glauber reduction**: the KP tau-function with induced affine coordinates `affKPOfBKP K aBKP`
coincides with the doubled BKP tau-function `tauKPDoubled K aBKP`. -/
theorem tauKP_affKPOfBKP (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m n, aBKP n m = -aBKP m n) :
    tauKP K (affKPOfBKP K aBKP) = tauKPDoubled K aBKP := by
  have h00 : aBKP 0 0 = 0 := aBKP_zero_zero_eq_zero hskew
  ext α
  let W := bosonWeight α; let N := W + 1
  rw [← tauKP_cutoff_eq K (affKPOfBKP K aBKP) α (M := W) (N := N) le_rfl (by omega),
    ← tauKPDoubled_cutoff_eq K aBKP h00 α (M := W) (N := N + 1) le_rfl (by omega),
    akpBkpDoubledTrunc_eq_glauberX_add_glauberY K aBKP hskew N]
  have hdiff_deg : ∀ v : FermionFock K, ∀ {T : MayaState},
      T ∈ (((glauberX K aBKP N - (2⁻¹ : K) • glauberC K aBKP N) -
        akpTrunc K (affKPOfBKP K aBKP) N) v).support →
      ∃ S ∈ v.support, mayaDeg S + (N + 1) ≤ mayaDeg T := fun v T h ↦ by
    rw [glauberX_sub_half_glauberC_eq, akpTrunc_def, Finset.sum_range_succ, add_sub_cancel_left,
      LinearMap.sum_apply] at h
    obtain ⟨n, _, hn⟩ := mem_support_finset_sum_fock h
    rw [LinearMap.smul_apply, mul_apply_eq_comp] at hn
    obtain ⟨S₁, hS₁, _, _⟩ := fermCreate_mayaDeg_charge (Finsupp.support_smul hn)
    obtain ⟨S, hSv, _, _⟩ := fermAnnih_mayaDeg_charge hS₁
    exact ⟨S, hSv, by omega⟩
  have h1 : vacuumPairing K (bosonMonomialOp K α
      (expTrunc K (glauberX K aBKP N - (2⁻¹ : K) • glauberC K aBKP N) W (fermVacuum K))) =
      vacuumPairing K (bosonMonomialOp K α
        (expTrunc K (akpTrunc K (affKPOfBKP K aBKP) N) W (fermVacuum K))) := by
    refine eq_of_sub_eq_zero ?_; rw [← map_sub, ← map_sub, ← LinearMap.sub_apply]
    refine vacuumPairing_bosonMonomialOp_eq_zero_of_mayaDeg_gt α fun S' hS' ↦ ?_
    have hge := expTrunc_sub_mayaDeg
      (fun v _ h ↦ (akpTrunc_mayaDeg_charge (affKPOfBKP K aBKP) N v h).imp
        fun S ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
      (fun v _ h ↦ by
        rw [glauberX_sub_half_glauberC_eq] at h
        exact sum_create_annih_mayaDeg (d := 1) (fun _ _ _ _ ↦ by omega) v h)
      (fun v _ h ↦ hdiff_deg v h) hS'
    omega
  have h2 : vacuumPairing K (bosonMonomialOp K α
      (expTrunc K (glauberX K aBKP N - (2⁻¹ : K) • glauberC K aBKP N) W (fermVacuum K))) =
      vacuumPairing K (bosonMonomialOp K α
        (expTrunc K (glauberX K aBKP N + glauberY K aBKP N) W (fermVacuum K))) := by
    refine eq_of_sub_eq_zero ?_; rw [← map_sub, ← map_sub, ← LinearMap.sub_apply]
    exact vacuumPairing_bosonMonomialOp_eq_zero_of_mayaDeg_gt α fun S' hS' ↦
      expTrunc_glauber_vacuum_eq (glauberX_mul_glauberY_sub K aBKP N)
        (commute_glauberX_glauberC K aBKP N) (commute_glauberY_glauberC K aBKP N)
        (glauberY_vacuum K aBKP N)
        (fun v _ h ↦ sum_create_annih_mayaDeg (d := 1) (fun _ _ _ _ ↦ by omega) v h)
        (fun v _ h ↦ sum_create_annih_mayaDeg (d := 2) (fun _ _ _ _ ↦ by omega) v h) W hS'
  rw [← h1, h2]

/-- Logarithmic Glauber reduction: `logTauKP K (affKPOfBKP K aBKP) = logTauKPDoubled K aBKP`. -/
theorem logTauKP_affKPOfBKP (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m n, aBKP n m = -aBKP m n) :
    logTauKP K (affKPOfBKP K aBKP) = logTauKPDoubled K aBKP := by
  rw [logTauKP_def, logTauKPDoubled_def, tauKP_affKPOfBKP K aBKP hskew]

/-- Odd-variable restriction of `tauKP K (affKPOfBKP K aBKP)` equals `tauBKP K aBKP ^ 2`. -/
theorem oddRestrict_tauKP_affKPOfBKP (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m n, aBKP n m = -aBKP m n) :
    oddRestrict K (tauKP K (affKPOfBKP K aBKP)) = tauBKP K aBKP ^ 2 := by
  rw [tauKP_affKPOfBKP K aBKP hskew, oddRestrict_tauKPDoubled K aBKP hskew]

/-- Odd-variable restriction of `logTauKP K (affKPOfBKP K aBKP)` equals `2 • logTauBKP K aBKP`. -/
theorem oddRestrict_logTauKP_affKPOfBKP (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m n, aBKP n m = -aBKP m n) :
    oddRestrict K (logTauKP K (affKPOfBKP K aBKP)) = (2 : K) • logTauBKP K aBKP := by
  rw [logTauKP_affKPOfBKP K aBKP hskew, oddRestrict_logTauKPDoubled K aBKP hskew]
end Glauber
end Papers.arxiv_2506_00451
end
