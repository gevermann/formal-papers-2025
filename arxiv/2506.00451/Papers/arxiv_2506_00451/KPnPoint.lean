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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Partition.Finpartition
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Sign

/-!
# Truncated Bogoliubov Nilpotency, Fermion Conjugation, and Tau-Function Derivatives

This module proves the nilpotency of the truncated KP Bogoliubov generator `akpTrunc`, the
invertibility of `expTrunc` on `akpTrunc`, the exact Hadamard conjugation formulas identifying
`expTrunc (-akpTrunc) * fermCreate * expTrunc akpTrunc` and
`expTrunc (-akpTrunc) * fermAnnih * expTrunc akpTrunc` with the linear Bogoliubov fermions
`psiTilde` and `psiStarTilde`, their canonical anticommutation relations, their Dirac-sea
two-point vacuum expectations, the normal-ordered and `Finpartition` expansions of iterated
bosonic derivatives of `tauKP`, and the cycle-partition expansion of principal minors.

## Main declarations

* `Papers.«arxiv-2506.00451».akpTrunc_pow_succ_eq_zero`: `akpTrunc K aKP N ^ (N + 1) = 0`.
* `Papers.«arxiv-2506.00451».expTrunc_neg_mul_expTrunc`,
  `Papers.«arxiv-2506.00451».expTrunc_mul_expTrunc_neg`: exact inverse identities for `expTrunc`.
* `Papers.«arxiv-2506.00451».psiTilde`, `Papers.«arxiv-2506.00451».psiStarTilde`,
  `Papers.«arxiv-2506.00451».expTrunc_neg_mul_fermCreate_mul_expTrunc`,
  `Papers.«arxiv-2506.00451».expTrunc_neg_mul_fermAnnih_mul_expTrunc`: exact Bogoliubov conjugation.
* `Papers.«arxiv-2506.00451».psiTilde_mul_psiTilde_add`,
  `Papers.«arxiv-2506.00451».psiStarTilde_mul_psiStarTilde_add`,
  `Papers.«arxiv-2506.00451».psiTilde_mul_psiStarTilde_add`: CAR for `psiTilde` and `psiStarTilde`.
* `Papers.«arxiv-2506.00451».vacuumPairing_psiTilde_mul_psiStarTilde_vacuum`,
  `Papers.«arxiv-2506.00451».neg_vacuumPairing_psiStarTilde_mul_psiTilde_vacuum`: two-point vacuum
  expectations of `psiTilde` and `psiStarTilde`.
* `Papers.«arxiv-2506.00451».iterPderiv_formalExp`,
  `Papers.«arxiv-2506.00451».constantCoeff_iterPderiv_tauKP`: `Finpartition` cumulant expansion.
* `Papers.«arxiv-2506.00451».det_submatrix_eq_sum_finpartition`: determinant cycle-partition
  expansion (Zhou 2015a, Proposition 5.2).

## Source correspondence

* `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Sections 2.1 and 2.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_00451

open LaurentSeries MvPowerSeries

/-! ### Window Occupation Counts, `akpTrunc` Nilpotency, and `expTrunc` Inverses -/

section Conjugation

private lemma vacuumPairing_eq_zero_of_mayaDeg_pos {K : Type*} [CommRing K] {v : FermionFock K}
    (hv : ∀ S ∈ v.support, 0 < mayaDeg S) : vacuumPairing K v = 0 := by
  rw [vacuumPairing_def, Finsupp.notMem_support_iff.mp]; intro hmem
  have h0 := hv MayaState.vacuum hmem; simp only [mayaDeg_vacuum, lt_self_iff_false] at h0

private lemma mem_support_sum {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : ι → FermionFock K) {S : MayaState} (hS : S ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, S ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hS
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hS
    exact (Finset.mem_union.mp (Finsupp.support_add hS)).elim
      (fun h1 ↦ ⟨a, Finset.mem_insert_self a s, h1⟩)
      fun h2 ↦ (ih h2).imp fun i ⟨hi, hfi⟩ ↦ ⟨Finset.mem_insert_of_mem hi, hfi⟩

private lemma mem_support_akpTrunc {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ)
    (v : FermionFock K) {S' : MayaState} (hS' : S' ∈ (akpTrunc K aKP N v).support) :
    ∃ S ∈ v.support, ∃ m < N, ∃ n < N,
      S.occ (-(m : ℤ) - 1) = false ∧ S.occ (n : ℤ) = true ∧
      S' = (S.eraseSite (n : ℤ)).insertSite (-(m : ℤ) - 1) := by
  rw [akpTrunc_def, LinearMap.sum_apply] at hS'
  obtain ⟨m, hm, hm'⟩ := mem_support_sum _ _ hS'; rw [LinearMap.sum_apply] at hm'
  obtain ⟨n, hn, hn'⟩ := mem_support_sum _ _ hm'
  rw [LinearMap.smul_apply, mul_apply_eq_comp] at hn'
  obtain ⟨S₁, hS₁, hm_occ, rfl⟩ := mem_support_fermCreate (Finsupp.support_smul hn')
  obtain ⟨S, hSv, hn_occ, rfl⟩ := mem_support_fermAnnih hS₁
  rw [MayaState.occ_eraseSite_of_ne _ (by omega)] at hm_occ
  exact ⟨S, hSv, m, Finset.mem_range.mp hm, n, Finset.mem_range.mp hn, hm_occ, hn_occ, rfl⟩

private def negWinCount (N : ℕ) (S : MayaState) : ℕ := (S.neg ∩ Finset.Ico (-(N : ℤ)) 0).card
private def holesWinCount (N : ℕ) (S : MayaState) : ℕ := (S.holes ∩ Finset.Ico 0 (N : ℤ)).card

private lemma negWinCount_le (N : ℕ) (S : MayaState) : negWinCount N S ≤ N :=
  (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Int.card_Ico]; omega)

private lemma holesWinCount_le (N : ℕ) (S : MayaState) : holesWinCount N S ≤ N :=
  (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Int.card_Ico]; omega)

private lemma negWinCount_akpTrunc_pow {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (N r : ℕ)
    (v : FermionFock K) {S' : MayaState} (hS' : S' ∈ ((akpTrunc K aKP N ^ r) v).support) :
    ∃ S ∈ v.support, negWinCount N S + r ≤ negWinCount N S' ∧
      holesWinCount N S + r ≤ holesWinCount N S' := by
  induction r generalizing S' with
  | zero => simp only [pow_zero, one_apply_eq_self] at hS'; exact ⟨S', hS', le_rfl, le_rfl⟩
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp] at hS'
    obtain ⟨S₁, hS₁, m, hm, n, hn, hm0, hn0, hS'_eq⟩ := mem_support_akpTrunc aKP N _ hS'
    obtain ⟨S, hS, hneg, hholes⟩ := ih hS₁
    have hm_not : -(m : ℤ) - 1 ∉ S₁.neg ∩ Finset.Ico (-(N : ℤ)) 0 := fun hmem ↦
      ((S₁.occ_eq_false_iff _).mp hm0).elim (fun h ↦ h.2 (Finset.mem_inter.mp hmem).1)
        (fun _ ↦ by omega)
    have hn_not : (n : ℤ) ∉ S₁.holes ∩ Finset.Ico 0 (N : ℤ) := fun hmem ↦
      ((S₁.occ_iff _).mp hn0).elim (fun _ ↦ by omega) (·.2 (Finset.mem_inter.mp hmem).1)
    have hneg_eq : S'.neg ∩ Finset.Ico (-(N : ℤ)) 0 =
        insert (-(m : ℤ) - 1) (S₁.neg ∩ Finset.Ico (-(N : ℤ)) 0) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Ico]
      have hx : ∀ T : MayaState, x ∈ T.neg ↔ x < 0 ∧ T.occ x = true := fun T ↦
        ⟨fun hx ↦ ⟨T.neg_lt x hx, (T.occ_iff x).mpr (Or.inl ⟨T.neg_lt x hx, hx⟩)⟩,
          fun ⟨_, hocc⟩ ↦ ((T.occ_iff x).mp hocc).elim (·.2) (fun _ ↦ by omega)⟩
      rw [hx S', hx S₁, hS'_eq, MayaState.occ_insertSite, MayaState.occ_eraseSite]
      by_cases hxm : x = -(m : ℤ) - 1
      · subst hxm; simp; omega
      · by_cases hxn : x = (n : ℤ) <;> [(subst hxn; simp [hxm]); simp [hxm, hxn]]
    have hholes_eq : S'.holes ∩ Finset.Ico 0 (N : ℤ) =
        insert (n : ℤ) (S₁.holes ∩ Finset.Ico 0 (N : ℤ)) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Ico]
      have hx : ∀ T : MayaState, x ∈ T.holes ↔ 0 ≤ x ∧ T.occ x = false := fun T ↦
        ⟨fun hx ↦ ⟨T.holes_nonneg x hx,
            (T.occ_eq_false_iff x).mpr (Or.inr ⟨T.holes_nonneg x hx, hx⟩)⟩,
          fun ⟨_, hocc⟩ ↦ ((T.occ_eq_false_iff x).mp hocc).elim (fun _ ↦ by omega) (·.2)⟩
      rw [hx S', hx S₁, hS'_eq, MayaState.occ_insertSite, MayaState.occ_eraseSite]
      by_cases hxm : x = -(m : ℤ) - 1
      · subst hxm; simp; omega
      · by_cases hxn : x = (n : ℤ) <;> [(subst hxn; simp [hxm]; omega); simp [hxm, hxn]]
    have hneg_card : negWinCount N S' = negWinCount N S₁ + 1 := by
      simp only [negWinCount, hneg_eq, Finset.card_insert_of_notMem hm_not]
    have hholes_card : holesWinCount N S' = holesWinCount N S₁ + 1 := by
      simp only [holesWinCount, hholes_eq, Finset.card_insert_of_notMem hn_not]
    exact ⟨S, hS, by omega, by omega⟩

/-- Nilpotency of the truncated Bogoliubov generator: `akpTrunc K aKP N ^ (N + 1) = 0`. -/
theorem akpTrunc_pow_succ_eq_zero (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) :
    akpTrunc K aKP N ^ (N + 1) = 0 := by
  ext v S'; change ((akpTrunc K aKP N ^ (N + 1)) (Finsupp.single v 1)) S' = 0
  rw [← Finsupp.notMem_support_iff]; intro hS'
  obtain ⟨_, _, hneg, _⟩ := negWinCount_akpTrunc_pow aKP N (N + 1) _ hS'
  have hle := negWinCount_le N S'; omega

private lemma akpTrunc_pow_mul_fermCreate_eq_zero {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K)
    {N m : ℕ} (hm : m < N) : akpTrunc K aKP N ^ N * fermCreate K (-(m : ℤ) - 1) = 0 := by
  ext v S'
  change ((akpTrunc K aKP N ^ N * fermCreate K (-(m : ℤ) - 1)) (Finsupp.single v 1)) S' = 0
  rw [← Finsupp.notMem_support_iff, mul_apply_eq_comp]; intro hS'
  obtain ⟨S₁, hS₁, hneg, _⟩ := negWinCount_akpTrunc_pow aKP N N _ hS'
  obtain ⟨S, _, _, hS₁_eq⟩ := mem_support_fermCreate hS₁
  have hm_mem : -(m : ℤ) - 1 ∈ S₁.neg ∩ Finset.Ico (-(N : ℤ)) 0 := by
    rw [hS₁_eq, MayaState.insertSite_def]; simp only [Finset.mem_inter, Finset.mem_Ico]
    split_ifs <;> [exact ⟨Finset.mem_insert_self _ _, by omega⟩; omega]
  have h1 : 1 ≤ negWinCount N S₁ := Finset.card_pos.mpr ⟨_, hm_mem⟩
  have hle := negWinCount_le N S'; omega

private lemma fermAnnih_mul_akpTrunc_pow_eq_zero {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K)
    {N n : ℕ} (hn : n < N) : fermAnnih K (n : ℤ) * akpTrunc K aKP N ^ N = 0 := by
  ext v S'; change ((fermAnnih K (n : ℤ) * akpTrunc K aKP N ^ N) (Finsupp.single v 1)) S' = 0
  rw [← Finsupp.notMem_support_iff, mul_apply_eq_comp]; intro hS'
  obtain ⟨S₁, hS₁, hn0, hS'⟩ := mem_support_fermAnnih hS'
  obtain ⟨_, _, _, hholes⟩ := negWinCount_akpTrunc_pow aKP N N _ hS₁
  have hn_not : (n : ℤ) ∉ S₁.holes ∩ Finset.Ico 0 (N : ℤ) := fun hmem ↦
    ((S₁.occ_iff _).mp hn0).elim (fun _ ↦ by omega) (·.2 (Finset.mem_inter.mp hmem).1)
  have hholes_eq : S'.holes ∩ Finset.Ico 0 (N : ℤ) =
      insert (n : ℤ) (S₁.holes ∩ Finset.Ico 0 (N : ℤ)) := by
    rw [hS', MayaState.eraseSite_def]; ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Ico]
    split_ifs with hlt
    · omega
    · by_cases hxn : x = (n : ℤ) <;> [subst hxn; skip] <;> simp [*]
  have hcard : holesWinCount N S' = holesWinCount N S₁ + 1 := by
    simp only [holesWinCount, hholes_eq, Finset.card_insert_of_notMem hn_not]
  have hle := holesWinCount_le N S'; omega

private lemma neg_pow_end {K : Type*} [CommRing K] (X : Module.End K (FermionFock K)) (a : ℕ) :
    (-X) ^ a = (-1 : K) ^ a • X ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ (-X), ih, pow_succ (-1 : K), pow_succ X, smul_mul_assoc, mul_neg,
      ← neg_one_smul K (X ^ a * X), smul_smul]

private lemma expTrunc_neg_mul_expTrunc_of_pow_eq_zero {K : Type*} [Field K] [CharZero K]
    {X : Module.End K (FermionFock K)} {N M : ℕ} (hNM : N ≤ M) (hX : X ^ (N + 1) = 0) :
    expTrunc K (-X) M * expTrunc K X M = 1 := by
  let w (a b : ℕ) : K := (a.factorial : K)⁻¹ * (-1 : K) ^ a * (b.factorial : K)⁻¹
  rw [expTrunc_def, expTrunc_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, neg_pow_end, smul_smul, smul_mul_smul_comm, ← pow_add]
  have hpow0 : ∀ k : ℕ, N + 1 ≤ k → X ^ k = 0 := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [pow_add, hX, zero_mul]
  have hsum : ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), w a b • X ^ (a + b) =
      ∑ k ∈ Finset.range (2 * M + 1), (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        if a + b = k then w a b else 0) • X ^ k := by
    have hsplit : ∀ a ∈ Finset.range (M + 1), ∀ b ∈ Finset.range (M + 1),
        w a b • X ^ (a + b) = ∑ k ∈ Finset.range (2 * M + 1),
          (if a + b = k then w a b else 0) • X ^ k := fun a ha b hb ↦ by
      rw [Finset.mem_range] at ha hb; rw [Finset.sum_eq_single (a + b)]
      · simp
      · exact fun k _ hk ↦ by simp [Ne.symm hk]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
    calc ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), _
        = ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
            ∑ k ∈ Finset.range (2 * M + 1), _ :=
          Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hsplit a ha b hb
      _ = ∑ k ∈ Finset.range (2 * M + 1),
            ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), _ := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.sum_smul]
  change ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), w a b • X ^ (a + b) = 1
  rw [hsum, Finset.sum_eq_single 0]
  · rw [pow_zero, Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp [w]
      · exact fun b _ hb0 ↦ ite_eq_right (by omega)
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos M)) hnot
    · exact fun a _ ha0 ↦ Finset.sum_eq_zero fun b _ ↦ ite_eq_right (by omega)
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos M)) hnot
  · intro k _ hk0; rcases le_or_gt (N + 1) k with hkN | hkN
    · rw [hpow0 k hkN, smul_zero]
    · have hkM : k ≤ M := by omega
      suffices hc : (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          if a + b = k then w a b else 0) = 0 by rw [hc, zero_smul]
      have hinner : ∀ a ∈ Finset.range (M + 1),
          (∑ b ∈ Finset.range (M + 1), if a + b = k then w a b else 0) =
            if a ≤ k then w a (k - a) else 0 := fun a _ ↦ by
        by_cases hak : a ≤ k
        · rw [ite_eq_left hak, Finset.sum_eq_single (k - a)]
          · rw [ite_eq_left (by omega)]
          · exact fun b _ hb ↦ ite_eq_right (by omega)
          · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [ite_eq_right hak]; exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (by omega)
      have hsub : ∑ a ∈ Finset.range (M + 1), (if a ≤ k then w a (k - a) else 0) =
          (k.factorial : K)⁻¹ * ∑ a ∈ Finset.range (k + 1), (k.choose a : K) * (-1 : K) ^ a := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ M + 1)) fun a ha hnot ↦ by
            rw [Finset.mem_range] at ha hnot; exact ite_eq_right (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hak : a ≤ k := by rw [Finset.mem_range] at ha; omega
        rw [ite_eq_left hak]; dsimp only [w]
        have hchK : (k.choose a : K) * (a.factorial : K) * ((k - a).factorial : K) =
            (k.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hak
        have : (a.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
        have : ((k - a).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - a))
        have : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp; rw [← hchK]; ring
      have hbin := add_pow (-1 : K) (1 : K) k
      simp only [neg_add_cancel, one_pow, mul_one, zero_pow hk0] at hbin
      rw [Finset.sum_congr rfl hinner, hsub, show ∑ a ∈ Finset.range (k + 1),
        (k.choose a : K) * (-1 : K) ^ a = 0 by simpa [mul_comm (k.choose _ : K)] using hbin.symm,
        mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Left-inverse identity `expTrunc (-akpTrunc) M * expTrunc akpTrunc M = 1` for `N ≤ M`. -/
lemma expTrunc_neg_mul_expTrunc (K : Type*) [Field K] [CharZero K] (aKP : ℕ → ℕ → K)
    {N M : ℕ} (hNM : N ≤ M) :
    expTrunc K (-akpTrunc K aKP N) M * expTrunc K (akpTrunc K aKP N) M = 1 :=
  expTrunc_neg_mul_expTrunc_of_pow_eq_zero hNM (akpTrunc_pow_succ_eq_zero K aKP N)

/-- Right-inverse identity `expTrunc akpTrunc M * expTrunc (-akpTrunc) M = 1` for `N ≤ M`. -/
lemma expTrunc_mul_expTrunc_neg (K : Type*) [Field K] [CharZero K] (aKP : ℕ → ℕ → K)
    {N M : ℕ} (hNM : N ≤ M) :
    expTrunc K (akpTrunc K aKP N) M * expTrunc K (-akpTrunc K aKP N) M = 1 := by
  have h := expTrunc_neg_mul_expTrunc_of_pow_eq_zero hNM
    (show (-akpTrunc K aKP N) ^ (N + 1) = 0 by
      rw [neg_pow_end, akpTrunc_pow_succ_eq_zero, smul_zero])
  rwa [neg_neg] at h

private lemma vacuumPairing_akpTrunc_eq_zero {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K)
    (N : ℕ) (v : FermionFock K) : vacuumPairing K (akpTrunc K aKP N v) = 0 :=
  vacuumPairing_eq_zero_of_mayaDeg_pos fun _ hS' ↦ by
    obtain ⟨_, _, hdeg, _⟩ := akpTrunc_mayaDeg_charge aKP N v hS'; omega

/-- The Dirac-sea vacuum bra is invariant under `expTrunc K (-akpTrunc K aKP N) M`. -/
lemma vacuumPairing_expTrunc_neg_akpTrunc (K : Type*) [Field K] (aKP : ℕ → ℕ → K)
    (N M : ℕ) (v : FermionFock K) :
    vacuumPairing K (expTrunc K (-akpTrunc K aKP N) M v) = vacuumPairing K v := by
  rw [expTrunc_def, LinearMap.sum_apply, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr0; obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    rw [LinearMap.smul_apply, map_smul, pow_succ', neg_mul, LinearMap.neg_apply, map_neg,
      mul_apply_eq_comp, vacuumPairing_akpTrunc_eq_zero, neg_zero, smul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos M)) hnot

/-! ### Bogoliubov Fermions `psiTilde` and `psiStarTilde` -/

/-- Exact linear Bogoliubov creation operator $\tilde{\psi}_{k+1/2} = e^{-A_N} \psi_{k+1/2}
e^{A_N}$ truncated at `N`. -/
def psiTilde (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (k : ℤ) :
    Module.End K (FermionFock K) :=
  if 0 ≤ k ∧ k < (N : ℤ) then
    fermCreate K k - ∑ m ∈ Finset.range N, aKP k.toNat m • fermCreate K (-(m : ℤ) - 1)
  else fermCreate K k

/-- Definitional unfolding of `psiTilde`. -/
lemma psiTilde_def (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (k : ℤ) :
    psiTilde K aKP N k =
      if 0 ≤ k ∧ k < (N : ℤ) then
        fermCreate K k - ∑ m ∈ Finset.range N, aKP k.toNat m • fermCreate K (-(m : ℤ) - 1)
      else fermCreate K k := by rfl

/-- Exact linear Bogoliubov annihilation operator $\tilde{\psi}^*_{-l-1/2} = e^{-A_N}
\psi^*_{-l-1/2} e^{A_N}$ truncated at `N`. -/
def psiStarTilde (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (l : ℤ) :
    Module.End K (FermionFock K) :=
  if -(N : ℤ) ≤ l ∧ l < 0 then
    fermAnnih K l + ∑ n ∈ Finset.range N, aKP n (-l - 1).toNat • fermAnnih K (n : ℤ)
  else fermAnnih K l

/-- Definitional unfolding of `psiStarTilde`. -/
lemma psiStarTilde_def (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (l : ℤ) :
    psiStarTilde K aKP N l =
      if -(N : ℤ) ≤ l ∧ l < 0 then
        fermAnnih K l + ∑ n ∈ Finset.range N, aKP n (-l - 1).toNat • fermAnnih K (n : ℤ)
      else fermAnnih K l := by rfl

private lemma sum_ring_lie {R : Type*} [Ring R] {ι : Type*} (s : Finset ι) (f : ι → R) (y : R) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma ring_lie_sum {R : Type*} [Ring R] {ι : Type*} (x : R) (s : Finset ι) (f : ι → R) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

private lemma smul_ring_lie {K R : Type*} [CommRing K] [Ring R] [Algebra K R] (c : K) (x y : R) :
    ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma ring_lie_smul {K R : Type*} [CommRing K] [Ring R] [Algebra K R] (c : K) (x y : R) :
    ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma lie_akpTerm_fermCreate {K : Type*} [CommRing K] (m n : ℕ) (k : ℤ) :
    ⁅fermCreate K (-(m : ℤ) - 1) * fermAnnih K (n : ℤ), fermCreate K k⁆ =
      if k = (n : ℤ) then fermCreate K (-(m : ℤ) - 1) else 0 := by
  have h1 : fermCreate K k * fermCreate K (-(m : ℤ) - 1) =
      -(fermCreate K (-(m : ℤ) - 1) * fermCreate K k) :=
    eq_neg_of_add_eq_zero_left (fermCreate_mul_fermCreate_add K _ _)
  have h2 : fermAnnih K (n : ℤ) * fermCreate K k =
      (if k = (n : ℤ) then 1 else 0) - fermCreate K k * fermAnnih K (n : ℤ) :=
    eq_sub_of_add_eq' (fermCreate_mul_fermAnnih_add K k (n : ℤ))
  rw [Ring.lie_def, mul_assoc, h2, ← mul_assoc (fermCreate K k), h1, mul_sub]
  split_ifs <;> simp [mul_assoc]

private lemma lie_akpTerm_fermAnnih {K : Type*} [CommRing K] (m n : ℕ) (l : ℤ) :
    ⁅fermCreate K (-(m : ℤ) - 1) * fermAnnih K (n : ℤ), fermAnnih K l⁆ =
      if l = -(m : ℤ) - 1 then -fermAnnih K (n : ℤ) else 0 := by
  have h1 : fermAnnih K (n : ℤ) * fermAnnih K l = -(fermAnnih K l * fermAnnih K (n : ℤ)) :=
    eq_neg_of_add_eq_zero_left (fermAnnih_mul_fermAnnih_add K _ _)
  have h2 : fermCreate K (-(m : ℤ) - 1) * fermAnnih K l =
      (if l = -(m : ℤ) - 1 then 1 else 0) - fermAnnih K l * fermCreate K (-(m : ℤ) - 1) := by
    simpa only [@eq_comm ℤ (-(m : ℤ) - 1) l] using
      eq_sub_of_add_eq (fermCreate_mul_fermAnnih_add K (-(m : ℤ) - 1) l)
  rw [Ring.lie_def, mul_assoc, h1, mul_neg, ← mul_assoc (fermCreate K _), h2, sub_mul]
  split_ifs <;> simp [mul_assoc]

private lemma lie_akpTrunc_fermCreate {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (k : ℤ) :
    ⁅akpTrunc K aKP N, fermCreate K k⁆ =
      if 0 ≤ k ∧ k < (N : ℤ) then
        ∑ m ∈ Finset.range N, aKP k.toNat m • fermCreate K (-(m : ℤ) - 1)
      else 0 := by
  rw [akpTrunc_def, sum_ring_lie]; simp_rw [sum_ring_lie, smul_ring_lie, lie_akpTerm_fermCreate]
  by_cases hk : 0 ≤ k ∧ k < (N : ℤ)
  · rw [ite_eq_left hk]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single k.toNat]
    · rw [ite_eq_left (by omega)]
    · exact fun n _ hne ↦ by rw [ite_eq_right (by omega), smul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_range] at hn; rw [ite_eq_right (by omega), smul_zero]

private lemma lie_akpTrunc_fermAnnih {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (l : ℤ) :
    ⁅akpTrunc K aKP N, fermAnnih K l⁆ =
      if -(N : ℤ) ≤ l ∧ l < 0 then
        -(∑ n ∈ Finset.range N, aKP n (-l - 1).toNat • fermAnnih K (n : ℤ))
      else 0 := by
  rw [akpTrunc_def, sum_ring_lie]; simp_rw [sum_ring_lie, smul_ring_lie, lie_akpTerm_fermAnnih]
  by_cases hl : -(N : ℤ) ≤ l ∧ l < 0
  · rw [ite_eq_left hl, ← Finset.sum_neg_distrib, Finset.sum_eq_single (-l - 1).toNat]
    · exact Finset.sum_congr rfl fun n _ ↦ by rw [ite_eq_left (by omega), smul_neg]
    · exact fun m _ hne ↦ Finset.sum_eq_zero fun n _ ↦ by rw [ite_eq_right (by omega), smul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hl]
    exact Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [Finset.mem_range] at hm; rw [ite_eq_right (by omega), smul_zero]

private lemma hadamard_conj_of_comm {K : Type*} [Field K] [CharZero K]
    {A d C : Module.End K (FermionFock K)} {N M : ℕ} (hNM : N ≤ M)
    (hinv : expTrunc K (-A) M * expTrunc K A M = 1)
    (hlie : ⁅A, d⁆ = C) (hAC : Commute A C) (hNC : A ^ N * C = 0) :
    expTrunc K (-A) M * d * expTrunc K A M = d - C := by
  have hd_pow : ∀ r : ℕ, d * A ^ r = A ^ r * d - (r : K) • (A ^ (r - 1) * C) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have hstep : d * A = A * d - C := by rw [← hlie, Ring.lie_def]; abel
      rw [pow_succ, ← mul_assoc, ih, sub_mul, mul_assoc, hstep, mul_sub, ← mul_assoc, ← pow_succ,
        smul_mul_assoc, mul_assoc (A ^ (r - 1)) C A, ← hAC.eq, ← mul_assoc (A ^ (r - 1)) A C]
      cases r with
      | zero => simp
      | succ r' =>
        simp only [Nat.add_sub_cancel]; rw [← pow_succ A r']; push_cast
        simp only [add_smul, one_smul]; abel
  have hmul : d * expTrunc K A M = expTrunc K A M * (d - C) := by
    rw [expTrunc_def, Finset.mul_sum]; simp_rw [mul_smul_comm, hd_pow, smul_sub]
    rw [Finset.sum_sub_distrib, show ∑ x ∈ Finset.range (M + 1), (x.factorial : K)⁻¹ • (A ^ x * d) =
        (∑ x ∈ Finset.range (M + 1), (x.factorial : K)⁻¹ • A ^ x) * d by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_mul_assoc _ _ _).symm,
      ← expTrunc_def, mul_sub]
    congr 1; cases M with
    | zero =>
      obtain rfl : N = 0 := by omega
      simp only [pow_zero, one_mul] at hNC; simp [hNC, expTrunc_def]
    | succ M' =>
      have hshift : ∑ r ∈ Finset.range (M' + 2),
          (r.factorial : K)⁻¹ • (r : K) • (A ^ (r - 1) * C) =
          ∑ r ∈ Finset.range (M' + 1), (r.factorial : K)⁻¹ • (A ^ r * C) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hr1 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        congr 1; field_simp
      have htop : ((M' + 1).factorial : K)⁻¹ • A ^ (M' + 1) * C = 0 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hNM
        rw [smul_mul_assoc, hd, add_comm N d, pow_add, mul_assoc, hNC, mul_zero, smul_zero]
      rw [hshift]
      conv_rhs => rw [expTrunc_def, Finset.sum_range_succ, add_mul, htop, add_zero, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (smul_mul_assoc _ _ _).symm
  rw [mul_assoc, hmul, ← mul_assoc, hinv, one_mul]

/-- Exact Bogoliubov conjugation of `fermCreate K k` by `expTrunc K (akpTrunc K aKP N) M` for
any `M ≥ N` and `k : ℤ`. -/
theorem expTrunc_neg_mul_fermCreate_mul_expTrunc (K : Type*) [Field K] [CharZero K]
    (aKP : ℕ → ℕ → K) {N M : ℕ} (hNM : N ≤ M) (k : ℤ) :
    expTrunc K (-akpTrunc K aKP N) M * fermCreate K k * expTrunc K (akpTrunc K aKP N) M =
      psiTilde K aKP N k := by
  let C := ⁅akpTrunc K aKP N, fermCreate K k⁆
  have hAC : Commute (akpTrunc K aKP N) C := by
    rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def]; dsimp only [C]; rw [lie_akpTrunc_fermCreate]
    split_ifs
    · rw [ring_lie_sum]; exact Finset.sum_eq_zero fun m _ ↦ by
        rw [ring_lie_smul, lie_akpTrunc_fermCreate, ite_eq_right (by omega), smul_zero]
    · simp [Ring.lie_def]
  have hNC : akpTrunc K aKP N ^ N * C = 0 := by
    dsimp only [C]; rw [lie_akpTrunc_fermCreate]
    split_ifs
    · rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun m hm ↦ by
        rw [mul_smul_comm, akpTrunc_pow_mul_fermCreate_eq_zero aKP (Finset.mem_range.mp hm),
          smul_zero]
    · rw [mul_zero]
  rw [hadamard_conj_of_comm hNM (expTrunc_neg_mul_expTrunc K aKP hNM) rfl hAC hNC, psiTilde_def,
    lie_akpTrunc_fermCreate]; split_ifs <;> simp

/-- Exact Bogoliubov conjugation of `fermAnnih K l` by `expTrunc K (akpTrunc K aKP N) M` for
any `M ≥ N` and `l : ℤ`. -/
theorem expTrunc_neg_mul_fermAnnih_mul_expTrunc (K : Type*) [Field K] [CharZero K]
    (aKP : ℕ → ℕ → K) {N M : ℕ} (hNM : N ≤ M) (l : ℤ) :
    expTrunc K (-akpTrunc K aKP N) M * fermAnnih K l * expTrunc K (akpTrunc K aKP N) M =
      psiStarTilde K aKP N l := by
  let C := ⁅akpTrunc K aKP N, fermAnnih K l⁆
  have hAC : Commute (akpTrunc K aKP N) C := by
    rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def]; dsimp only [C]; rw [lie_akpTrunc_fermAnnih]
    split_ifs
    · have hneg : ∀ x y : Module.End K (FermionFock K), ⁅x, -y⁆ = -⁅x, y⁆ := fun x y ↦ by
        simp only [Ring.lie_def, mul_neg, neg_mul]; abel
      rw [hneg, ring_lie_sum, Finset.sum_eq_zero fun n _ ↦ by
        rw [ring_lie_smul, lie_akpTrunc_fermAnnih, ite_eq_right (by omega), smul_zero], neg_zero]
    · simp [Ring.lie_def]
  have hNC : akpTrunc K aKP N ^ N * C = 0 := by
    rw [(hAC.pow_left N).eq]; dsimp only [C]; rw [lie_akpTrunc_fermAnnih]
    split_ifs
    · rw [neg_mul, Finset.sum_mul, Finset.sum_eq_zero fun n hn ↦ by
        rw [smul_mul_assoc, fermAnnih_mul_akpTrunc_pow_eq_zero aKP (Finset.mem_range.mp hn),
          smul_zero], neg_zero]
    · rw [zero_mul]
  rw [hadamard_conj_of_comm hNM (expTrunc_neg_mul_expTrunc K aKP hNM) rfl hAC hNC,
    psiStarTilde_def, lie_akpTrunc_fermAnnih]; split_ifs <;> simp [sub_neg_eq_add]

/-! ### Canonical Anticommutation Relations for `psiTilde` and `psiStarTilde` -/

private lemma conj_mul_conj {K : Type*} [Field K] [CharZero K] (aKP : ℕ → ℕ → K) {N M : ℕ}
    (hNM : N ≤ M) (X Y : Module.End K (FermionFock K)) :
    (expTrunc K (-akpTrunc K aKP N) M * X * expTrunc K (akpTrunc K aKP N) M) *
        (expTrunc K (-akpTrunc K aKP N) M * Y * expTrunc K (akpTrunc K aKP N) M) =
      expTrunc K (-akpTrunc K aKP N) M * (X * Y) * expTrunc K (akpTrunc K aKP N) M := by
  calc _ = expTrunc K (-akpTrunc K aKP N) M * X *
          (expTrunc K (akpTrunc K aKP N) M * expTrunc K (-akpTrunc K aKP N) M) * Y *
          expTrunc K (akpTrunc K aKP N) M := by simp only [mul_assoc]
    _ = _ := by rw [expTrunc_mul_expTrunc_neg K aKP hNM, mul_one, mul_assoc _ X Y]

/-- Canonical anticommutation relation for `psiTilde`. -/
theorem psiTilde_mul_psiTilde_add (K : Type*) [Field K] [CharZero K] (aKP : ℕ → ℕ → K)
    (N : ℕ) (m n : ℤ) :
    psiTilde K aKP N m * psiTilde K aKP N n + psiTilde K aKP N n * psiTilde K aKP N m = 0 := by
  rw [← expTrunc_neg_mul_fermCreate_mul_expTrunc K aKP le_rfl m,
    ← expTrunc_neg_mul_fermCreate_mul_expTrunc K aKP le_rfl n, conj_mul_conj aKP le_rfl,
    conj_mul_conj aKP le_rfl, ← add_mul, ← mul_add, fermCreate_mul_fermCreate_add, mul_zero,
    zero_mul]

/-- Canonical anticommutation relation for `psiStarTilde`. -/
theorem psiStarTilde_mul_psiStarTilde_add (K : Type*) [Field K] [CharZero K] (aKP : ℕ → ℕ → K)
    (N : ℕ) (m n : ℤ) :
    psiStarTilde K aKP N m * psiStarTilde K aKP N n +
      psiStarTilde K aKP N n * psiStarTilde K aKP N m = 0 := by
  rw [← expTrunc_neg_mul_fermAnnih_mul_expTrunc K aKP le_rfl m,
    ← expTrunc_neg_mul_fermAnnih_mul_expTrunc K aKP le_rfl n, conj_mul_conj aKP le_rfl,
    conj_mul_conj aKP le_rfl, ← add_mul, ← mul_add, fermAnnih_mul_fermAnnih_add, mul_zero,
    zero_mul]

/-- Canonical anticommutation relation between `psiTilde` and `psiStarTilde`. -/
theorem psiTilde_mul_psiStarTilde_add (K : Type*) [Field K] [CharZero K] (aKP : ℕ → ℕ → K)
    (N : ℕ) (c l : ℤ) :
    psiTilde K aKP N c * psiStarTilde K aKP N l +
      psiStarTilde K aKP N l * psiTilde K aKP N c = if c = l then 1 else 0 := by
  rw [← expTrunc_neg_mul_fermCreate_mul_expTrunc K aKP le_rfl c,
    ← expTrunc_neg_mul_fermAnnih_mul_expTrunc K aKP le_rfl l, conj_mul_conj aKP le_rfl,
    conj_mul_conj aKP le_rfl, ← add_mul, ← mul_add, fermCreate_mul_fermAnnih_add]
  split_ifs <;> [rw [mul_one, expTrunc_neg_mul_expTrunc K aKP le_rfl]; rw [mul_zero, zero_mul]]

/-- Exact Bogoliubov conjugation of a normal-ordered fermion pair `fermNormalPair K c l` by
`expTrunc K (akpTrunc K aKP N) M` for `N ≤ M`. -/
lemma expTrunc_neg_mul_fermNormalPair_mul_expTrunc (K : Type*) [Field K] [CharZero K]
    (aKP : ℕ → ℕ → K) {N M : ℕ} (hNM : N ≤ M) (c l : ℤ) :
    expTrunc K (-akpTrunc K aKP N) M * fermNormalPair K c l * expTrunc K (akpTrunc K aKP N) M =
      psiTilde K aKP N c * psiStarTilde K aKP N l -
        (if c = l ∧ 0 ≤ l then (1 : K) else 0) • 1 := by
  rw [fermNormalPair_eq_sub, mul_sub, sub_mul,
    ← expTrunc_neg_mul_fermCreate_mul_expTrunc K aKP hNM c,
    ← expTrunc_neg_mul_fermAnnih_mul_expTrunc K aKP hNM l, conj_mul_conj aKP hNM]
  congr 1; by_cases hcl : c = l ∧ 0 ≤ l <;> simp [hcl, expTrunc_neg_mul_expTrunc K aKP hNM]

/-! ### Vacuum Annihilation and Two-Point Expectations -/

@[simp]
lemma fermCreate_vacuum_of_nonneg (K : Type*) [CommRing K] {c : ℤ} (hc : 0 ≤ c) :
    fermCreate K c (fermVacuum K) = 0 := by
  rw [fermVacuum_def, fermCreate_single, MayaState.vacuum_occ, ite_eq_right (by simp [hc])]

@[simp]
lemma fermAnnih_vacuum_of_lt_zero (K : Type*) [CommRing K] {l : ℤ} (hl : l < 0) :
    fermAnnih K l (fermVacuum K) = 0 := by
  rw [fermVacuum_def, fermAnnih_single, MayaState.vacuum_occ,
    ite_eq_right (by simp [not_le.mpr hl])]

lemma vacuumPairing_fermCreate_eq_zero_of_lt_zero (K : Type*) [CommRing K] {c : ℤ}
    (hc : c < 0) (v : FermionFock K) : vacuumPairing K (fermCreate K c v) = 0 := by
  rw [vacuumPairing_def, Finsupp.notMem_support_iff.mp]; intro hmem
  obtain ⟨S, _, _, hvac⟩ := mem_support_fermCreate hmem
  have h1 := congrArg (fun T : MayaState ↦ T.occ c) hvac
  simp [MayaState.occ_insertSite_self, MayaState.vacuum_occ, not_le.mpr hc] at h1

lemma vacuumPairing_fermAnnih_eq_zero_of_nonneg (K : Type*) [CommRing K] {l : ℤ}
    (hl : 0 ≤ l) (v : FermionFock K) : vacuumPairing K (fermAnnih K l v) = 0 :=
  vacuumPairing_eq_zero_of_mayaDeg_pos fun _ hS' ↦ by
    obtain ⟨_, _, hocc, rfl⟩ := mem_support_fermAnnih hS'
    have := mayaDeg_eraseSite hocc; exact (Nat.cast_pos (α := ℤ)).mp (by omega)

/-- Nonpositive current modes `fermJ K k` (`k ≤ 0`) annihilate the Dirac-sea vacuum bra. -/
lemma vacuumPairing_fermJ_of_nonpos (K : Type*) [CommRing K] {k : ℤ} (hk : k ≤ 0)
    (v : FermionFock K) : vacuumPairing K (fermJ K k v) = 0 := by
  rcases hk.lt_or_eq with hklt | rfl
  · refine vacuumPairing_eq_zero_of_mayaDeg_pos fun _ hS' ↦ ?_
    obtain ⟨_, _, hdeg, _⟩ := fermJ_mayaDeg_charge hS'
    exact (Nat.cast_pos (α := ℤ)).mp (by omega)
  · classical
    let w := v - Finsupp.single MayaState.vacuum (v MayaState.vacuum)
    have hv : v = (v MayaState.vacuum) • fermVacuum K + w := by
      rw [fermVacuum_def, Finsupp.smul_single, smul_eq_mul, mul_one, add_sub_cancel]
    have hw_not : MayaState.vacuum ∉ w.support := by simp [w]
    have hw0 : vacuumPairing K (fermJ K 0 w) = 0 := by
      rw [vacuumPairing_def, Finsupp.notMem_support_iff.mp]; intro hmem
      obtain ⟨S, hSw, hdeg, hch⟩ := fermJ_mayaDeg_charge hmem
      rw [mayaDeg_vacuum, Nat.cast_zero, sub_zero] at hdeg; rw [MayaState.vacuum_charge] at hch
      exact hw_not (eq_vacuum_of_mayaDeg_eq_zero_of_charge_eq_zero
        (Int.ofNat.inj hdeg.symm) hch.symm ▸ hSw)
    have hvac0 : fermJ K 0 (fermVacuum K) = 0 := by
      rw [fermVacuum_def, fermJ_def, Finsupp.linearCombination_single, one_smul]
      exact Finset.sum_eq_zero fun n _ ↦ by
        rw [add_zero, ← fermVacuum_def, fermNormalPair_diag_vacuum]
    rw [hv, map_add, map_add, map_smul, hvac0, smul_zero, map_zero, zero_add, hw0]

lemma vacuumPairing_fermCreate_mul_fermAnnih_vacuum (K : Type*) [CommRing K] (c l : ℤ) :
    vacuumPairing K ((fermCreate K c * fermAnnih K l) (fermVacuum K)) =
      if c = l ∧ 0 ≤ c then 1 else 0 := by
  by_cases hc : 0 ≤ c
  · have hcar := congrArg (fun f : Module.End K (FermionFock K) ↦
        vacuumPairing K (f (fermVacuum K))) (fermCreate_mul_fermAnnih_add K c l)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, fermCreate_vacuum_of_nonneg K hc,
      map_zero, add_zero] at hcar
    rw [mul_apply_eq_comp, hcar]; by_cases hcl : c = l <;> [subst hcl; skip] <;> simp [*]
  · rw [mul_apply_eq_comp, vacuumPairing_fermCreate_eq_zero_of_lt_zero K (not_le.mp hc),
      ite_eq_right (fun h ↦ hc h.2)]

lemma vacuumPairing_fermAnnih_mul_fermCreate_vacuum (K : Type*) [CommRing K] (c l : ℤ) :
    vacuumPairing K ((fermAnnih K l * fermCreate K c) (fermVacuum K)) =
      if c = l ∧ c < 0 then 1 else 0 := by
  by_cases hc : c < 0
  · have hcar := congrArg (fun f : Module.End K (FermionFock K) ↦
        vacuumPairing K (f (fermVacuum K))) (fermCreate_mul_fermAnnih_add K c l)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, map_add,
      vacuumPairing_fermCreate_eq_zero_of_lt_zero K hc, zero_add] at hcar
    rw [mul_apply_eq_comp, hcar]; by_cases hcl : c = l <;> [subst hcl; skip] <;> simp [*]
  · rw [mul_apply_eq_comp, fermCreate_vacuum_of_nonneg K (not_lt.mp hc), map_zero, map_zero,
      ite_eq_right (fun h ↦ hc h.2)]

private lemma psiTilde_eq_sub {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (c : ℤ) :
    psiTilde K aKP N c = fermCreate K c -
      ∑ m ∈ Finset.range N,
        (if 0 ≤ c ∧ c < (N : ℤ) then aKP c.toNat m else 0) • fermCreate K (-(m : ℤ) - 1) := by
  rw [psiTilde_def]; split_ifs <;> [rfl; simp [Finset.sum_const_zero]]

private lemma psiStarTilde_eq_add {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (l : ℤ) :
    psiStarTilde K aKP N l = fermAnnih K l +
      ∑ n ∈ Finset.range N,
        (if -(N : ℤ) ≤ l ∧ l < 0 then aKP n (-l - 1).toNat else 0) • fermAnnih K (n : ℤ) := by
  rw [psiStarTilde_def]; split_ifs <;> [rfl; simp [Finset.sum_const_zero]]

/-- Two-point Dirac-sea vacuum expectation $\langle 0 \mid \tilde{\psi}_c \tilde{\psi}^*_l
\mid 0 \rangle$. -/
lemma vacuumPairing_psiTilde_mul_psiStarTilde_vacuum (K : Type*) [CommRing K]
    (aKP : ℕ → ℕ → K) (N : ℕ) (c l : ℤ) :
    vacuumPairing K ((psiTilde K aKP N c * psiStarTilde K aKP N l) (fermVacuum K)) =
      if 0 ≤ c then
        if 0 ≤ l then (if c = l then 1 else 0)
        else if c < (N : ℤ) ∧ -(N : ℤ) ≤ l then aKP c.toNat (-l - 1).toNat else 0
      else 0 := by
  rw [psiTilde_eq_sub, psiStarTilde_eq_add, sub_mul, mul_add, mul_add]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add, Finset.sum_mul,
    Finset.mul_sum, LinearMap.sum_apply, map_sum, smul_mul_assoc, mul_smul_comm,
    LinearMap.smul_apply, map_smul, vacuumPairing_fermCreate_mul_fermAnnih_vacuum]
  have hzeroL : ∀ (m : ℕ) (x : ℤ),
      (if -(m : ℤ) - 1 = x ∧ 0 ≤ -(m : ℤ) - 1 then (1 : K) else 0) = 0 := fun _ _ ↦
    ite_eq_right (by omega)
  simp only [hzeroL, smul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  have hsum : ∑ n ∈ Finset.range N,
      (if -(N : ℤ) ≤ l ∧ l < 0 then aKP n (-l - 1).toNat else 0) •
        (if c = (n : ℤ) ∧ 0 ≤ c then (1 : K) else 0) =
      if 0 ≤ c ∧ c < (N : ℤ) ∧ -(N : ℤ) ≤ l ∧ l < 0 then aKP c.toNat (-l - 1).toNat else 0 := by
    by_cases hc : 0 ≤ c ∧ c < (N : ℤ)
    · rw [Finset.sum_eq_single c.toNat]
      · rw [ite_eq_left (by omega : c = (c.toNat : ℤ) ∧ 0 ≤ c), smul_eq_mul, mul_one]
        by_cases hl : -(N : ℤ) ≤ l ∧ l < 0 <;> simp [hc, hl]
      · exact fun n _ hne ↦ by rw [ite_eq_right (by omega : ¬ (c = (n : ℤ) ∧ 0 ≤ c)), smul_zero]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
    · rw [ite_eq_right (by tauto)]; exact Finset.sum_eq_zero fun n hn ↦ by
        rw [Finset.mem_range] at hn
        rw [ite_eq_right (by omega : ¬ (c = (n : ℤ) ∧ 0 ≤ c)), smul_zero]
  rw [hsum]; split_ifs <;> first | (ring; done) | (exfalso; omega)

/-- Negated reverse two-point Dirac-sea vacuum expectation
$-\langle 0 \mid \tilde{\psi}^*_l \tilde{\psi}_c \mid 0 \rangle$. -/
lemma neg_vacuumPairing_psiStarTilde_mul_psiTilde_vacuum (K : Type*) [CommRing K]
    (aKP : ℕ → ℕ → K) (N : ℕ) (c l : ℤ) :
    -vacuumPairing K ((psiStarTilde K aKP N l * psiTilde K aKP N c) (fermVacuum K)) =
      if 0 ≤ c then
        if 0 ≤ l then 0
        else if c < (N : ℤ) ∧ -(N : ℤ) ≤ l then aKP c.toNat (-l - 1).toNat else 0
      else if l < 0 then (if c = l then -1 else 0) else 0 := by
  rw [psiTilde_eq_sub, psiStarTilde_eq_add, add_mul, mul_sub, mul_sub]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, Finset.sum_mul,
    Finset.mul_sum, LinearMap.sum_apply, map_sum, smul_mul_assoc, mul_smul_comm,
    LinearMap.smul_apply, map_smul, vacuumPairing_fermAnnih_mul_fermCreate_vacuum]
  have hzeroN : ∀ (n : ℕ) (x : ℤ),
      (if x = (n : ℤ) ∧ x < 0 then (1 : K) else 0) = 0 := fun _ _ ↦ ite_eq_right (by omega)
  simp only [hzeroN, smul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  have hsum : ∑ m ∈ Finset.range N,
      (if 0 ≤ c ∧ c < (N : ℤ) then aKP c.toNat m else 0) •
        (if -(m : ℤ) - 1 = l ∧ -(m : ℤ) - 1 < 0 then (1 : K) else 0) =
      if 0 ≤ c ∧ c < (N : ℤ) ∧ -(N : ℤ) ≤ l ∧ l < 0 then aKP c.toNat (-l - 1).toNat else 0 := by
    by_cases hl : -(N : ℤ) ≤ l ∧ l < 0
    · rw [Finset.sum_eq_single (-l - 1).toNat]
      · rw [ite_eq_left
          (by omega : -((-l - 1).toNat : ℤ) - 1 = l ∧ -((-l - 1).toNat : ℤ) - 1 < 0),
          smul_eq_mul, mul_one]; by_cases hc : 0 ≤ c ∧ c < (N : ℤ) <;> simp [hc, hl]
      · exact fun m _ hne ↦ by
          rw [ite_eq_right (by omega : ¬ (-(m : ℤ) - 1 = l ∧ -(m : ℤ) - 1 < 0)), smul_zero]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
    · rw [ite_eq_right (by tauto)]; exact Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_range] at hm
        rw [ite_eq_right (by omega : ¬ (-(m : ℤ) - 1 = l ∧ -(m : ℤ) - 1 < 0)), smul_zero]
  rw [hsum, neg_sub]; split_ifs <;> first | (ring; done) | (exfalso; omega)

end Conjugation

/-! ### `fermJ` Cutoff Expansion, Positive-Mode Products, and Nonpositive Contractions -/

section FermJExpansion

private lemma fermJ_apply_eq_sum_Ico {R : Type*} [CommRing R] (j : ℤ) (x : FermionFock R)
    {a b : ℤ} (ha : ∀ S ∈ x.support, a ≤ -(mayaBound S : ℤ))
    (hb : ∀ S ∈ x.support, (mayaBound S : ℤ) ≤ b ∧ (mayaBound S : ℤ) ≤ b + j) :
    fermJ R j x = ∑ n ∈ Finset.Ico a b, fermNormalPair R (n + j) n x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum, Finset.sum_congr rfl fun S hS ↦
    fermJ_single_eq_sum_Ico R j S (x S) (ha S hS) (hb S hS).1 (hb S hS).2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [← map_sum, ← Finsupp.sum, Finsupp.sum_single]

private def finConsEquivKP (α : Type*) (k : ℕ) : α × (Fin k → α) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun b := (b 0, b ∘ Fin.succ)
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
  right_inv b := by ext i; cases i using Fin.cases <;> simp

private def finRangeSuffixBound (K : Type*) [Field K] (aKP : ℕ → ℕ → K) {n : ℕ}
    (m : Fin n → ℤ) (N M : ℕ) : ∀ k : ℕ, (Fin k → Fin n) → ℕ
  | 0, _ => (expTrunc K (akpTrunc K aKP N) M (fermVacuum K)).support.sup mayaBound
  | k + 1, f => max (((((List.finRange (k + 1)).map fun i ↦ fermJ K (m (f i))).prod *
      expTrunc K (akpTrunc K aKP N) M) (fermVacuum K)).support.sup mayaBound)
      (finRangeSuffixBound K aKP m N M k (f ∘ Fin.succ))

private lemma support_le_finRangeSuffixBound {K : Type*} [Field K] (aKP : ℕ → ℕ → K) {n : ℕ}
    (m : Fin n → ℤ) (N M : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n),
      ((((List.finRange k).map fun i ↦ fermJ K (m (f i))).prod *
        expTrunc K (akpTrunc K aKP N) M) (fermVacuum K)).support.sup mayaBound ≤
        finRangeSuffixBound K aKP m N M k f
  | 0, _ => by simp [finRangeSuffixBound]
  | _ + 1, _ => le_max_left _ _

private lemma finRange_fermJ_eq_sum_fermNormalPair {K : Type*} [Field K] (aKP : ℕ → ℕ → K)
    {n : ℕ} (m : Fin n → ℤ) (N M L : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n),
      finRangeSuffixBound K aKP m N M k f + ∑ r : Fin n, (m r).natAbs ≤ L →
      ((((List.finRange k).map fun i ↦ fermJ K (m (f i))).prod *
          expTrunc K (akpTrunc K aKP N) M) (fermVacuum K)) =
        ∑ b : Fin k → Finset.Ico (-(L : ℤ)) (L : ℤ),
          ((((List.finRange k).map fun i ↦
              fermNormalPair K ((b i : ℤ) + m (f i)) (b i : ℤ)).prod *
            expTrunc K (akpTrunc K aKP N) M) (fermVacuum K))
  | 0, _, _ => by
    have : Unique (Fin 0 → Finset.Ico (-(L : ℤ)) (L : ℤ)) :=
      ⟨⟨Fin.elim0⟩, fun g ↦ funext fun x ↦ x.elim0⟩
    rw [Fintype.sum_unique]; simp
  | k + 1, f, hL => by
    let I := Finset.Ico (-(L : ℤ)) (L : ℤ)
    let v := ((((List.finRange k).map fun i ↦ fermJ K (m (f i.succ))).prod *
        expTrunc K (akpTrunc K aKP N) M) (fermVacuum K))
    have hv_le : v.support.sup mayaBound ≤ finRangeSuffixBound K aKP m N M (k + 1) f :=
      (support_le_finRangeSuffixBound aKP m N M k (f ∘ Fin.succ)).trans (le_max_right _ _)
    have hm0 : (m (f 0)).natAbs ≤ ∑ r : Fin n, (m r).natAbs :=
      Finset.single_le_sum (f := fun r : Fin n ↦ (m r).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (f 0))
    have hsucc_le : finRangeSuffixBound K aKP m N M k (f ∘ Fin.succ) ≤
        finRangeSuffixBound K aKP m N M (k + 1) f := le_max_right _ _
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, mul_assoc,
      mul_apply_eq_comp]
    change fermJ K (m (f 0)) v = _
    rw [fermJ_apply_eq_sum_Ico (m (f 0)) v (a := -(L : ℤ)) (b := (L : ℤ))
      (fun S hS ↦ by have := (Finset.le_sup (f := mayaBound) hS).trans hv_le; omega)
      (fun S hS ↦ by
        have := (Finset.le_sup (f := mayaBound) hS).trans hv_le; constructor <;> omega)]
    have hih := finRange_fermJ_eq_sum_fermNormalPair aKP m N M L k (f ∘ Fin.succ) (by omega)
    dsimp only [v]; simp only [Function.comp_def] at hih
    rw [← I.sum_coe_sort, Finset.sum_congr rfl fun b₀ _ ↦ by rw [hih, map_sum],
      ← Fintype.sum_prod_type', ← (finConsEquivKP I k).sum_comp]
    exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ by
      simp [finConsEquivKP, List.map_map, Function.comp_def, mul_assoc]

/-- Uniform cutoff expansion of a sorted product of `fermJ` operators into `fermNormalPair`s. -/
lemma exists_cutoff_fermJ_sort_eq_sum_fermNormalPair (K : Type*) [Field K]
    (aKP : ℕ → ℕ → K) {n : ℕ} (m : Fin n → ℤ) (N M : ℕ) :
    ∃ L₀ : ℕ, N ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ S : Finset (Fin n),
      ((((S.sort (· ≤ ·)).map fun r ↦ fermJ K (m r)).prod *
          expTrunc K (akpTrunc K aKP N) M) (fermVacuum K)) =
        ∑ b : Fin S.card → Finset.Ico (-(L : ℤ)) (L : ℤ),
          ((((List.finRange S.card).map fun i ↦
              fermNormalPair K ((b i : ℤ) + m (S.orderEmbOfFin rfl i)) (b i : ℤ)).prod *
            expTrunc K (akpTrunc K aKP N) M) (fermVacuum K)) := by
  let supB := (Finset.univ : Finset (Finset (Fin n))).sup fun S ↦
    finRangeSuffixBound K aKP m N M S.card (S.orderEmbOfFin rfl)
  refine ⟨max N (supB + ∑ r : Fin n, (m r).natAbs), le_max_left _ _, fun L hL S ↦ ?_⟩
  have h1 : finRangeSuffixBound K aKP m N M S.card (S.orderEmbOfFin rfl) ≤ supB :=
    Finset.le_sup (f := fun T : Finset (Fin n) ↦
      finRangeSuffixBound K aKP m N M T.card (T.orderEmbOfFin rfl)) (Finset.mem_univ S)
  have h2 : supB + ∑ r : Fin n, (m r).natAbs ≤ max N (supB + ∑ r : Fin n, (m r).natAbs) :=
    le_max_right _ _
  rw [show S.sort (· ≤ ·) = (List.finRange S.card).map (S.orderEmbOfFin rfl) from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.map_map]; simp only [Function.comp_def]
  exact finRange_fermJ_eq_sum_fermNormalPair aKP m N M L S.card (S.orderEmbOfFin rfl) (by omega)

private lemma eq_of_pairwise_lt_iff_mem {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦
      List.not_mem_nil ((hm x).mpr hx)).symm
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact (List.not_mem_nil ((hm a).mp List.mem_cons_self)).elim
    | cons b t₂ =>
      obtain ⟨ha₁, hp₁⟩ := List.pairwise_cons.mp h₁; obtain ⟨hb₂, hp₂⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hm a).mp List.mem_cons_self) with hEq | hat₂
        · exact hEq
        · exact (List.mem_cons.mp ((hm b).mpr List.mem_cons_self)).elim Eq.symm
            fun hbt₁ ↦ absurd (lt_trans (hb₂ a hat₂) (ha₁ b hbt₁)) (lt_irrefl b)
      subst hab; congr 1; refine ih hp₁ hp₂ fun x ↦ ?_
      by_cases hxa : x = a
      · subst hxa
        exact ⟨fun h ↦ absurd (ha₁ x h) (lt_irrefl x), fun h ↦ absurd (hb₂ x h) (lt_irrefl x)⟩
      · exact ⟨fun h ↦ (List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a h))).resolve_left hxa,
          fun h ↦ (List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a h))).resolve_left hxa⟩

private lemma perm_map_prod_eq {α R : Type*} [Monoid R] {l₁ l₂ : List α} (f : α → R)
    (hp : l₁.Perm l₂) (hc : ∀ x ∈ l₁, ∀ y ∈ l₁, Commute (f x) (f y)) :
    (l₁.map f).prod = (l₂.map f).prod := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.prod_cons]; congr 1
    exact ih fun a ha b hb ↦ hc a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
  | swap x y _ =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]; rw [(hc y (by simp) x (by simp)).eq]
  | trans hp₁ _ ih₁ ih₂ =>
    exact (ih₁ hc).trans (ih₂ fun a ha b hb ↦ hc a (hp₁.mem_iff.mpr ha) b (hp₁.mem_iff.mpr hb))

private lemma commute_fermJ_of_pos (R : Type*) [CommRing R] {j k : ℤ} (hj : 0 < j) (hk : 0 < k) :
    Commute (fermJ R j) (fermJ R k) := by
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, lie_fermJ, ite_eq_right (by omega)]

/-- Rescaled `bosonMonomialOp` at a sum of unit `Finsupp.single` vectors equals the sorted product
of positive `fermJ` operators. -/
lemma bosonMonomialOp_sum_single_eq (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (m' : Fin n → ℕ+) (S : Finset (Fin n)) :
    (∏ k ∈ (∑ r ∈ S, Finsupp.single (m' r) 1).support,
        (((∑ r ∈ S, Finsupp.single (m' r) 1) k).factorial : K)) •
      bosonMonomialOp K (∑ r ∈ S, Finsupp.single (m' r) 1) =
      ((S.sort (· ≤ ·)).map fun r ↦ fermJ K ((m' r : ℕ) : ℤ)).prod := by
  let α : Finset (Fin n) → (ℕ+ →₀ ℕ) := fun T ↦ ∑ r ∈ T, Finsupp.single (m' r) 1
  let U : Finset ℕ+ := Finset.univ.image m'
  have hsupp_sub : (α S).support ⊆ U := fun k hk ↦ by
    by_contra hnot; refine Finsupp.mem_support_iff.mp hk ?_
    have hsum_app : ∀ T : Finset (Fin n), α T k = ∑ r ∈ T, (Finsupp.single (m' r) (1 : ℕ)) k :=
      fun T ↦ by induction T using Finset.induction_on with
        | empty => simp [α]
        | insert a T' ha ih => simp only [α, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hsum_app S]; exact Finset.sum_eq_zero fun r _ ↦ by
      rw [Finsupp.single_apply, ite_eq_right
        (fun hEq : m' r = k ↦ hnot (hEq ▸ Finset.mem_image_of_mem m' (Finset.mem_univ r)))]
  have hul_step : ∀ (l : List ℕ+) (γ : ℕ+ →₀ ℕ) (j : ℕ+), l.Nodup → j ∈ l →
      ((l.map fun k : ℕ+ ↦ fermJ K ((k : ℕ) : ℤ) ^ ((γ + Finsupp.single j 1 : ℕ+ →₀ ℕ) k)).prod) =
        fermJ K ((j : ℕ) : ℤ) * ((l.map fun k : ℕ+ ↦ fermJ K ((k : ℕ) : ℤ) ^ (γ k)).prod) := by
    intro l γ j hnod hj; induction l with
    | nil => cases hj
    | cons x l ih =>
      obtain ⟨hxnot, hnod'⟩ := List.nodup_cons.mp hnod
      rcases List.mem_cons.mp hj with hEq | hjl
      · subst x
        have htail :
            l.map (fun k : ℕ+ ↦ fermJ K ((k : ℕ) : ℤ) ^ ((γ + Finsupp.single j 1 : ℕ+ →₀ ℕ) k)) =
              l.map (fun k : ℕ+ ↦ fermJ K ((k : ℕ) : ℤ) ^ (γ k)) :=
          List.map_congr_left fun k hk ↦ by
            rw [Finsupp.add_apply, Finsupp.single_apply,
              ite_eq_right (fun hEq : j = k ↦ hxnot (hEq ▸ hk)), add_zero]
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, htail,
          Finsupp.add_apply, Finsupp.single_eq_same, pow_succ', mul_assoc]
      · have hcomm_xj : fermJ K ((x : ℕ) : ℤ) ^ γ x * fermJ K ((j : ℕ) : ℤ) =
            fermJ K ((j : ℕ) : ℤ) * fermJ K ((x : ℕ) : ℤ) ^ γ x :=
          ((commute_fermJ_of_pos K (Int.natCast_pos.mpr x.2) (Int.natCast_pos.mpr j.2)).pow_left
            (γ x)).eq
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Finsupp.add_apply,
          Finsupp.single_apply, ite_eq_right (fun hEq : j = x ↦ hxnot (hEq ▸ hjl)), add_zero,
          ih hnod' hjl, ← mul_assoc, hcomm_xj, mul_assoc]
  have hop_eq : ∀ T : Finset (Fin n),
      (((U.sort (· ≤ ·)).map fun k : ℕ+ ↦ fermJ K ((k : ℕ) : ℤ) ^ (α T k)).prod) =
        ((T.sort (· ≤ ·)).map fun r ↦ fermJ K ((m' r : ℕ) : ℤ)).prod := by
    intro T; induction T using Finset.induction_on with
    | empty => simp [α]
    | insert a T' ha ih =>
      have hperm : ((insert a T').sort (· ≤ ·)).Perm (a :: T'.sort (· ≤ ·)) :=
        Multiset.coe_eq_coe.mp (by
          rw [(insert a T').sort_eq (· ≤ ·), Finset.insert_val_of_notMem ha,
            ← T'.sort_eq (· ≤ ·), Multiset.cons_coe])
      have hrhs : (((insert a T').sort (· ≤ ·)).map fun r ↦ fermJ K ((m' r : ℕ) : ℤ)).prod =
          fermJ K ((m' a : ℕ) : ℤ) *
            ((T'.sort (· ≤ ·)).map fun r ↦ fermJ K ((m' r : ℕ) : ℤ)).prod :=
        (perm_map_prod_eq (fun r ↦ fermJ K ((m' r : ℕ) : ℤ)) hperm fun x _ y _ ↦
          commute_fermJ_of_pos K (Int.natCast_pos.mpr (m' x).2)
            (Int.natCast_pos.mpr (m' y).2)).trans rfl
      rw [show α (insert a T') = α T' + Finsupp.single (m' a) 1 by
          simp [α, Finset.sum_insert ha, add_comm],
        hul_step (U.sort (· ≤ ·)) (α T') (m' a) (U.sort_nodup (· ≤ ·))
          ((U.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem m' (Finset.mem_univ a))), ih, hrhs]
  have hseq : (α S).support.sort (· ≤ ·) = (U.sort (· ≤ ·)).filter (· ∈ (α S).support) :=
    eq_of_pairwise_lt_iff_mem ((α S).support.sortedLT_sort.pairwise)
      (U.sortedLT_sort.pairwise.filter _) fun k ↦ by
        simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun hk ↦ ⟨hsupp_sub hk, hk⟩, fun h ↦ h.2⟩
  have hfl : ∀ l : List ℕ+,
      ((l.filter (· ∈ (α S).support)).map fun k : ℕ+ ↦ fermJ K ((k : ℕ) : ℤ) ^ (α S k)).prod =
        (l.map fun k : ℕ+ ↦ fermJ K ((k : ℕ) : ℤ) ^ (α S k)).prod := by
    intro l; induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.filter_cons]; by_cases hk : k ∈ (α S).support
      · rw [ite_eq_left (decide_eq_true hk), List.map_cons, List.prod_cons, List.map_cons,
          List.prod_cons, ih]
      · rw [ite_eq_right (by simp [hk]), List.map_cons, List.prod_cons,
          Finsupp.notMem_support_iff.mp hk, pow_zero, one_mul, ih]
  have hfac_ne : (∏ k ∈ (α S).support, (((α S) k).factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change (∏ k ∈ (α S).support, (((α S) k).factorial : K)) • bosonMonomialOp K (α S) = _
  rw [bosonMonomialOp_def, smul_smul, mul_inv_cancel₀ hfac_ne, one_smul, hseq, hfl, hop_eq S]

/-- Commuting the earliest nonpositive mode `r₀ ∈ S` to the left in a sorted `fermJ` correlator
leaves only central Heisenberg contractions against earlier positive modes `x < r₀`. -/
lemma vacuumPairing_fermJ_sort_of_nonpos (K : Type*) [Field K] (aKP : ℕ → ℕ → K)
    {n : ℕ} (m : Fin n → ℤ) (N M : ℕ) {S : Finset (Fin n)} {r₀ : Fin n}
    (hr₀S : r₀ ∈ S) (hmr₀ : m r₀ ≤ 0) (hlt_pos : ∀ x ∈ S, x < r₀ → 0 < m x) :
    vacuumPairing K
      ((((S.sort (· ≤ ·)).map fun r ↦ fermJ K (m r)).prod *
          expTrunc K (akpTrunc K aKP N) M) (fermVacuum K)) =
      ∑ x ∈ S.filter (· < r₀), (if m x + m r₀ = 0 then (m x : K) else 0) *
        vacuumPairing K
          ((((((S.erase r₀).erase x).sort (· ≤ ·)).map fun r ↦ fermJ K (m r)).prod *
              expTrunc K (akpTrunc K aKP N) M) (fermVacuum K)) := by
  let S₁ := S.filter (· < r₀); let S₂ := S.filter (r₀ < ·)
  have hsplit_sort : S.sort (· ≤ ·) = S₁.sort (· ≤ ·) ++ r₀ :: S₂.sort (· ≤ ·) := by
    refine eq_of_pairwise_lt_iff_mem S.sortedLT_sort.pairwise ?_ fun x ↦ ?_
    · rw [List.pairwise_append]
      refine ⟨S₁.sortedLT_sort.pairwise, List.pairwise_cons.mpr ⟨fun y hy ↦
        (Finset.mem_filter.mp ((S₂.mem_sort (· ≤ ·)).mp hy)).2, S₂.sortedLT_sort.pairwise⟩,
        fun u hu v hv ↦ ?_⟩
      have hu' : u < r₀ := (Finset.mem_filter.mp ((S₁.mem_sort (· ≤ ·)).mp hu)).2
      exact (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hu')
        fun hv' ↦ hu'.trans (Finset.mem_filter.mp ((S₂.mem_sort (· ≤ ·)).mp hv')).2
    · simp only [S₁, S₂, Finset.mem_sort, List.mem_append, List.mem_cons, Finset.mem_filter]
      exact ⟨fun hx ↦ (lt_trichotomy x r₀).elim (fun h ↦ Or.inl ⟨hx, h⟩)
        (fun h ↦ Or.inr (h.elim Or.inl fun hgt ↦ Or.inr ⟨hx, hgt⟩)),
        fun h ↦ h.elim (·.1) fun h' ↦ h'.elim (fun hEq ↦ hEq ▸ hr₀S) (·.1)⟩
  have hcomm_S₁ : ∀ U : Finset (Fin n), U ⊆ S₁ →
      ((U.sort (· ≤ ·)).map fun x ↦ fermJ K (m x)).prod * fermJ K (m r₀) =
        fermJ K (m r₀) * ((U.sort (· ≤ ·)).map fun x ↦ fermJ K (m x)).prod +
          ∑ x ∈ U, (if m x + m r₀ = 0 then (m x : K) else 0) •
            (((U.erase x).sort (· ≤ ·)).map fun y ↦ fermJ K (m y)).prod := by
    intro U; induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert a U' ha ihU =>
      intro hUsub
      have hpos_ins : ∀ y ∈ insert a U', 0 < m y := fun y hy ↦
        hlt_pos y (Finset.mem_filter.mp (hUsub hy)).1 (Finset.mem_filter.mp (hUsub hy)).2
      have hperm_ins : ∀ V : Finset (Fin n), a ∉ V → (∀ y ∈ insert a V, 0 < m y) →
          (((insert a V).sort (· ≤ ·)).map fun y ↦ fermJ K (m y)).prod =
            fermJ K (m a) * ((V.sort (· ≤ ·)).map fun y ↦ fermJ K (m y)).prod := fun V haV hpV ↦
        have hp : ((insert a V).sort (· ≤ ·)).Perm (a :: V.sort (· ≤ ·)) :=
          Multiset.coe_eq_coe.mp (by rw [(insert a V).sort_eq (· ≤ ·),
            Finset.insert_val_of_notMem haV, ← V.sort_eq (· ≤ ·), Multiset.cons_coe])
        (perm_map_prod_eq (fun y ↦ fermJ K (m y)) hp fun u hu v hv ↦
          commute_fermJ_of_pos K (hpV u ((Finset.mem_sort (· ≤ ·)).mp hu))
            (hpV v ((Finset.mem_sort (· ≤ ·)).mp hv))).trans rfl
      have hlie_a : fermJ K (m a) * fermJ K (m r₀) =
          fermJ K (m r₀) * fermJ K (m a) + (if m a + m r₀ = 0 then (m a : K) else 0) • 1 := by
        have hl := lie_fermJ K (m a) (m r₀); rw [Ring.lie_def] at hl
        rw [sub_eq_iff_eq_add.mp hl, add_comm]; split_ifs <;> simp
      rw [hperm_ins U' ha hpos_ins, mul_assoc, ihU (fun y hy ↦ hUsub (Finset.mem_insert_of_mem hy)),
        mul_add, ← mul_assoc, hlie_a, add_mul, smul_mul_assoc, one_mul, mul_assoc, Finset.mul_sum,
        Finset.sum_insert ha, Finset.erase_insert ha]
      have hrest_eq : ∑ x ∈ U', fermJ K (m a) * ((if m x + m r₀ = 0 then (m x : K) else 0) •
            (((U'.erase x).sort (· ≤ ·)).map fun y ↦ fermJ K (m y)).prod) =
          ∑ x ∈ U', (if m x + m r₀ = 0 then (m x : K) else 0) •
            ((((insert a U').erase x).sort (· ≤ ·)).map fun y ↦ fermJ K (m y)).prod :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hax : a ≠ x := fun hEq ↦ ha (hEq ▸ hx)
          have her : (insert a U').erase x = insert a (U'.erase x) := by
            ext z; by_cases hza : z = a <;> simp [hza, hax]
          rw [mul_smul_comm, her, hperm_ins (U'.erase x) (fun h ↦ ha (Finset.mem_of_mem_erase h))
            (fun y hy ↦ hpos_ins y ((Finset.mem_insert.mp hy).elim
              (fun hya ↦ hya ▸ Finset.mem_insert_self a U')
              fun hy' ↦ Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hy')))]
      rw [hrest_eq]; abel
  let tailOp := (((S₂.sort (· ≤ ·)).map fun y ↦ fermJ K (m y)).prod *
    expTrunc K (akpTrunc K aKP N) M)
  have hexp_op : (((S.sort (· ≤ ·)).map fun r ↦ fermJ K (m r)).prod *
      expTrunc K (akpTrunc K aKP N) M) =
      ((((S₁.sort (· ≤ ·)).map fun y ↦ fermJ K (m y)).prod * fermJ K (m r₀)) * tailOp) := by
    rw [hsplit_sort, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    simp only [tailOp, mul_assoc]
  rw [hexp_op, hcomm_S₁ S₁ le_rfl, add_mul, Finset.sum_mul, LinearMap.add_apply, map_add,
    mul_assoc (fermJ K (m r₀)), mul_apply_eq_comp (fermJ K (m r₀)),
    vacuumPairing_fermJ_of_nonpos K hmr₀, zero_add, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxlt : x < r₀ := (Finset.mem_filter.mp hx).2
  have her_sort : ((S.erase r₀).erase x).sort (· ≤ ·) =
      (S₁.erase x).sort (· ≤ ·) ++ S₂.sort (· ≤ ·) := by
    refine eq_of_pairwise_lt_iff_mem (((S.erase r₀).erase x).sortedLT_sort.pairwise) ?_ fun y ↦ ?_
    · rw [List.pairwise_append]
      exact ⟨(S₁.erase x).sortedLT_sort.pairwise, S₂.sortedLT_sort.pairwise,
        fun u hu v hv ↦ ((Finset.mem_filter.mp (Finset.mem_of_mem_erase
          (((S₁.erase x).mem_sort (· ≤ ·)).mp hu))).2).trans
          (Finset.mem_filter.mp ((S₂.mem_sort (· ≤ ·)).mp hv)).2⟩
    · simp only [S₁, S₂, Finset.mem_sort, List.mem_append, Finset.mem_erase, Finset.mem_filter]
      refine ⟨fun ⟨hyx, hyr, hyS⟩ ↦ ?_, fun h ↦ ?_⟩
      · exact (lt_trichotomy y r₀).elim (fun hlt ↦ Or.inl ⟨hyx, hyS, hlt⟩)
          fun h ↦ h.elim (fun hEq ↦ absurd hEq hyr) fun hgt ↦ Or.inr ⟨hyS, hgt⟩
      · exact h.elim (fun ⟨hyx, hyS, hlt⟩ ↦ ⟨hyx, hlt.ne, hyS⟩)
          fun ⟨hyS, hgt⟩ ↦ ⟨fun hEq ↦ not_lt_of_gt (hEq ▸ hgt) hxlt, hgt.ne', hyS⟩
  rw [smul_mul_assoc, LinearMap.smul_apply, map_smul, smul_eq_mul, her_sort,
    List.map_append, List.prod_append, mul_assoc]

end FermJExpansion

/-! ### `Finpartition` Cumulant Expansion and `tauKP` Iterated Derivatives -/

section TauDerivatives

/-- Strong-induction inversion for sums of block products over `Finpartition S`. -/
lemma eq_of_sum_finpartition_prod_eq {K : Type*} [CommRing K] {n : ℕ}
    {f g : Finset (Fin n) → K}
    (h : ∀ S : Finset (Fin n),
      ∑ P : Finpartition S, ∏ B ∈ P.parts, f B = ∑ P : Finpartition S, ∏ B ∈ P.parts, g B) :
    ∀ S : Finset (Fin n), S.Nonempty → f S = g S := by
  suffices hcard : ∀ c : ℕ, ∀ S : Finset (Fin n), S.card = c → S.Nonempty → f S = g S from
    fun S hS ↦ hcard S.card S rfl hS
  intro c; refine Nat.strong_induction_on c fun c ih S hSc hSne ↦ ?_
  let P₀ : Finpartition S := Finpartition.indiscrete (Finset.nonempty_iff_ne_empty.mp hSne)
  have hS := h S
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P₀), ← Finset.add_sum_erase _
    (fun P : Finpartition S ↦ ∏ B ∈ P.parts, g B) (Finset.mem_univ P₀)] at hS
  have hP₀f : ∏ B ∈ P₀.parts, f B = f S := by simp [P₀]
  have hP₀g : ∏ B ∈ P₀.parts, g B = g S := by simp [P₀]
  have hrest : ∑ P ∈ Finset.univ.erase P₀, ∏ B ∈ P.parts, f B =
      ∑ P ∈ Finset.univ.erase P₀, ∏ B ∈ P.parts, g B := by
    refine Finset.sum_congr rfl fun P hP ↦ Finset.prod_congr rfl fun B hB ↦ ?_
    have hBneS : B ≠ S := by
      rintro rfl; apply Finset.ne_of_mem_erase hP; ext T
      simp only [P₀, Finpartition.indiscrete_parts, Finset.mem_singleton]
      refine ⟨fun hT ↦ ?_, fun hEq ↦ hEq ▸ hB⟩
      by_contra hTB
      exact P.ne_empty hT (disjoint_self.mp ((P.disjoint hT hB hTB).mono_right (P.le hT)))
    exact ih B.card (hSc ▸ Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨P.le hB, hBneS⟩))
      B rfl (P.nonempty_of_mem_parts hB)
  rw [hP₀f, hP₀g, hrest] at hS; exact add_right_cancel hS

private lemma parts_avoid_part {n : ℕ} {S : Finset (Fin n)} (P : Finpartition S)
    {a : Fin n} (ha : a ∈ S) :
    (P.avoid (P.part a)).parts = P.parts.erase (P.part a) := by
  have hA : P.part a ∈ P.parts := P.part_mem.mpr ha
  ext B; rw [Finpartition.mem_avoid, Finset.mem_erase]; constructor
  · rintro ⟨D, hD, hnot, rfl⟩
    have hDA : D ≠ P.part a := fun hEq ↦ hnot (hEq ▸ le_rfl)
    have hdisj : Disjoint D (P.part a) := P.disjoint hD hA hDA
    rw [hdisj.sdiff_eq_left]; exact ⟨hDA, hD⟩
  · rintro ⟨hBA, hB⟩; have hdisj : Disjoint B (P.part a) := P.disjoint hB hA hBA
    exact ⟨B, hB, fun hsub ↦ P.ne_empty hB (disjoint_self.mp (hdisj.mono_right hsub)),
      hdisj.sdiff_eq_left⟩

private lemma sigma_finpartition_ext {n : ℕ} {S' : Finset (Fin n)}
    {T₁ T₂ : S'.powerset} {Q₁ : Finpartition (S' \ T₁.1)} {Q₂ : Finpartition (S' \ T₂.1)}
    (hT : T₁ = T₂) (hparts : Q₁.parts = Q₂.parts) :
    (⟨T₁, Q₁⟩ : Σ T : S'.powerset, Finpartition (S' \ T.1)) = ⟨T₂, Q₂⟩ := by
  subst hT; congr 1; exact Finpartition.ext hparts

/-- Extension of `Q : Finpartition (S' \ T)` by the block `insert a T` (`a ∉ S'`). -/
def finpartitionInsertExtend {n : ℕ} {a : Fin n} {S' : Finset (Fin n)} (ha : a ∉ S')
    (T : S'.powerset) (Q : Finpartition (S' \ T.1)) : Finpartition (insert a S') :=
  Q.extend (Finset.insert_ne_empty a T.1)
    (Finset.disjoint_left.mpr fun x hx hmem ↦ by
      rcases Finset.mem_sdiff.mp hx with ⟨hxS', hxT⟩
      exact (Finset.mem_insert.mp hmem).elim (fun h ↦ ha (h ▸ hxS')) (fun hT ↦ hxT hT))
    (by
      ext x; have hT : T.1 ⊆ S' := Finset.mem_powerset.mp T.2
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxT : x ∈ T.1 <;>
        [exact ⟨fun _ ↦ Or.inr (hT hxT), fun _ ↦ Or.inr (Or.inr hxT)⟩; tauto])

@[simp]
lemma parts_finpartitionInsertExtend {n : ℕ} {a : Fin n} {S' : Finset (Fin n)} (ha : a ∉ S')
    (T : S'.powerset) (Q : Finpartition (S' \ T.1)) :
    (finpartitionInsertExtend ha T Q).parts = insert (insert a T.1) Q.parts := by rfl

/-- Equivalence decomposing `Finpartition (insert a S')` by the block containing `a`. -/
def finpartitionInsertPowersetEquiv {n : ℕ} {a : Fin n} {S' : Finset (Fin n)} (ha : a ∉ S') :
    (Σ T : S'.powerset, Finpartition (S' \ T.1)) ≃ Finpartition (insert a S') where
  toFun p := finpartitionInsertExtend ha p.1 p.2
  invFun P :=
    ⟨⟨(P.part a).erase a, Finset.mem_powerset.mpr fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hxa, hxA⟩
        exact (Finset.mem_insert.mp (P.part_subset a hxA)).elim (fun h ↦ absurd h hxa) id⟩,
      (P.avoid (P.part a)).copy (by
        have haA : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a S')
        ext x; by_cases hxa : x = a <;> simp [hxa, ha, haA])⟩
  left_inv := fun ⟨T, Q⟩ ↦ by
    have haT : a ∉ T.1 := fun h ↦ ha (Finset.mem_powerset.mp T.2 h)
    let P := finpartitionInsertExtend ha T Q
    have hpart : P.part a = insert a T.1 :=
      P.part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self a T.1)
    have hnotMem : insert a T.1 ∉ Q.parts := fun hmem ↦
      ha (Finset.mem_sdiff.mp (Q.le hmem (Finset.mem_insert_self a T.1))).1
    refine sigma_finpartition_ext
      (Subtype.ext (by change (P.part a).erase a = T.1; rw [hpart, Finset.erase_insert haT])) ?_
    change (P.avoid (P.part a)).parts = Q.parts
    rw [parts_avoid_part P (Finset.mem_insert_self a S'), hpart, parts_finpartitionInsertExtend,
      Finset.erase_insert hnotMem]
  right_inv P := by
    ext B; have haS : a ∈ insert a S' := Finset.mem_insert_self a S'
    change B ∈ insert (insert a ((P.part a).erase a)) (P.avoid (P.part a)).parts ↔ B ∈ P.parts
    rw [Finset.insert_erase (P.mem_part haS), parts_avoid_part P haS,
      Finset.insert_erase (P.part_mem.mpr haS)]

@[simp]
lemma finpartitionInsertPowersetEquiv_apply {n : ℕ} {a : Fin n} {S' : Finset (Fin n)}
    (ha : a ∉ S') (p : Σ T : S'.powerset, Finpartition (S' \ T.1)) :
    finpartitionInsertPowersetEquiv ha p = finpartitionInsertExtend ha p.1 p.2 := by rfl

instance instDecidablePredIsFullCycle (n : ℕ) : DecidablePred (@IsFullCycle n) :=
  fun τ ↦ decidable_of_iff (∀ x y : Fin n, τ.SameCycle x y) (by rw [isFullCycle_def])

private lemma pderiv_comm_mv {K : Type*} [CommRing K] (i j : ℕ+) (F : MvPowerSeries ℕ+ K) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j F) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i F) := by
  ext β; simp only [MvPowerSeries.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hij,
      ite_eq_right (Ne.symm hij), add_zero]
    rw [show β + Finsupp.single j 1 + Finsupp.single i 1 =
      β + Finsupp.single i 1 + Finsupp.single j 1 by abel]; ring

/-- Iterated partial derivative $\prod_{k \in S} \partial_{t_{m'(k)}} F$ on `S`. -/
def iterPderiv {K : Type*} [CommRing K] {n : ℕ} (m' : Fin n → ℕ+)
    (S : Finset (Fin n)) (F : MvPowerSeries ℕ+ K) : MvPowerSeries ℕ+ K :=
  (S.sort (· ≤ ·)).foldr (fun k s ↦ MvPowerSeries.pderiv (m' k) s) F

lemma iterPderiv_def {K : Type*} [CommRing K] {n : ℕ} (m' : Fin n → ℕ+)
    (S : Finset (Fin n)) (F : MvPowerSeries ℕ+ K) :
    iterPderiv m' S F = (S.sort (· ≤ ·)).foldr (fun k s ↦ MvPowerSeries.pderiv (m' k) s) F := by rfl

private lemma iterPderiv_insert {K : Type*} [CommRing K] {n : ℕ} (m' : Fin n → ℕ+)
    {a : Fin n} {S' : Finset (Fin n)} (ha : a ∉ S') (F : MvPowerSeries ℕ+ K) :
    iterPderiv m' (insert a S') F = MvPowerSeries.pderiv (m' a) (iterPderiv m' S' F) := by
  have hperm : ((insert a S').sort (· ≤ ·)).Perm (a :: S'.sort (· ≤ ·)) :=
    Multiset.coe_eq_coe.mp (by rw [(insert a S').sort_eq (· ≤ ·), Finset.insert_val_of_notMem ha,
      ← S'.sort_eq (· ≤ ·), Multiset.cons_coe])
  exact @List.Perm.foldr_eq _ _ (fun k s ↦ MvPowerSeries.pderiv (m' k) s) _ _
    ⟨fun k₁ k₂ s ↦ pderiv_comm_mv (m' k₁) (m' k₂) s⟩ hperm F

private lemma iterPderiv_pderiv_comm {K : Type*} [CommRing K] {n : ℕ} (m' : Fin n → ℕ+)
    (S : Finset (Fin n)) (j : ℕ+) (F : MvPowerSeries ℕ+ K) :
    iterPderiv m' S (MvPowerSeries.pderiv j F) = MvPowerSeries.pderiv j (iterPderiv m' S F) := by
  induction S using Finset.induction_on with
  | empty => simp [iterPderiv]
  | insert a S' ha ih => rw [iterPderiv_insert m' ha, ih, pderiv_comm_mv, iterPderiv_insert m' ha]

private lemma iterPderiv_mul {K : Type*} [CommRing K] {n : ℕ} (m' : Fin n → ℕ+)
    (S : Finset (Fin n)) (F G : MvPowerSeries ℕ+ K) :
    iterPderiv m' S (F * G) = ∑ T ∈ S.powerset, iterPderiv m' T F * iterPderiv m' (S \ T) G := by
  induction S using Finset.induction_on with
  | empty => simp [iterPderiv]
  | insert a S' ha ih =>
    rw [iterPderiv_insert m' ha, ih, map_sum, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun T hT1 hT2 ↦ by
        rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))),
      Finset.sum_image fun U₁ hU₁ U₂ hU₂ hEq ↦ by
        simpa [Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hU₁ h)),
          Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hU₂ h))] using
          congrArg (·.erase a) hEq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
    have haST : a ∉ S' \ T := fun h ↦ ha (Finset.mem_sdiff.mp h).1
    rw [show insert a S' \ T = insert a (S' \ T) by ext x; by_cases hxa : x = a <;> simp [hxa, haT],
      show insert a S' \ insert a T = S' \ T by ext x; by_cases hxa : x = a <;> simp [hxa, ha],
      iterPderiv_insert m' haST, iterPderiv_insert m' haT, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, mul_comm (iterPderiv m' (S' \ T) G)]

/-- Faà di Bruno / cumulant expansion of `iterPderiv m' S (formalExp f)` over `Finpartition S`. -/
lemma iterPderiv_formalExp {K : Type*} [Field K] [CharZero K] {n : ℕ} (m' : Fin n → ℕ+)
    {f : MvPowerSeries ℕ+ K} (hf : constantCoeff f = 0) (S : Finset (Fin n)) :
    iterPderiv m' S (formalExp f) =
      formalExp f * ∑ P : Finpartition S, ∏ B ∈ P.parts, iterPderiv m' B f := by
  suffices hc : ∀ c : ℕ, ∀ S : Finset (Fin n), S.card = c →
      iterPderiv m' S (formalExp f) =
        formalExp f * ∑ P : Finpartition S, ∏ B ∈ P.parts, iterPderiv m' B f from hc S.card S rfl
  intro c; refine Nat.strong_induction_on c fun c ih S hSc ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [show (Finset.univ : Finset (Finpartition (∅ : Finset (Fin n)))) = {Finpartition.empty _} by
      ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext B
      simp only [Finpartition.empty_parts, Finset.notMem_empty, iff_false]
      exact fun h ↦ P.ne_empty h (Finset.subset_empty.mp (P.le h)), Finset.sum_singleton]
    simp [iterPderiv]
  · let a := S.min' hSne; let S' := S.erase a
    have haS : a ∈ S := S.min'_mem hSne; have ha : a ∉ S' := Finset.notMem_erase a S
    have hcard_lt : ∀ T : S'.powerset, (S' \ T.1).card < c := fun T ↦
      (Finset.card_le_card Finset.sdiff_subset).trans_lt (hSc ▸ Finset.card_erase_lt_of_mem haS)
    rw [← Finset.insert_erase haS, iterPderiv_insert m' ha, ← iterPderiv_pderiv_comm,
      pderiv_formalExp hf, mul_comm (formalExp f), iterPderiv_mul,
      ← (finpartitionInsertPowersetEquiv ha).sum_comp, Fintype.sum_sigma, Finset.mul_sum,
      ← S'.powerset.sum_coe_sort]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have haT : a ∉ T.1 := fun h ↦ ha (Finset.mem_powerset.mp T.2 h)
    rw [iterPderiv_pderiv_comm, ← iterPderiv_insert m' haT, ih _ (hcard_lt T) _ rfl,
      ← mul_assoc, mul_comm _ (formalExp f), mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [finpartitionInsertPowersetEquiv_apply, parts_finpartitionInsertExtend, Finset.prod_insert
      (fun hmem ↦ ha (Finset.mem_sdiff.mp (Q.le hmem (Finset.mem_insert_self a T.1))).1)]

/-- Constant term of `iterPderiv m' S (tauKP K aKP)` as a vacuum expectation of sorted `fermJ`
operators. -/
lemma constantCoeff_iterPderiv_tauKP {K : Type*} [Field K] [CharZero K]
    (aKP : ℕ → ℕ → K) {n : ℕ} (m' : Fin n → ℕ+) {N M : ℕ}
    (hN : ∑ r : Fin n, (m' r : ℕ) ≤ N) (hM : ∑ r : Fin n, (m' r : ℕ) ≤ M) (S : Finset (Fin n)) :
    constantCoeff (iterPderiv m' S (tauKP K aKP)) =
      vacuumPairing K ((((S.sort (· ≤ ·)).map fun r ↦ fermJ K ((m' r : ℕ) : ℤ)).prod *
        expTrunc K (akpTrunc K aKP N) M) (fermVacuum K)) := by
  let α : Finset (Fin n) → (ℕ+ →₀ ℕ) := fun T ↦ ∑ r ∈ T, Finsupp.single (m' r) 1
  let U : Finset ℕ+ := Finset.univ.image m'
  have hcoeff : ∀ (T : Finset (Fin n)) (β : ℕ+ →₀ ℕ), β.support ⊆ U →
      (∏ k ∈ U, ((β k).factorial : K)) * coeff β (iterPderiv m' T (tauKP K aKP)) =
        (∏ k ∈ U, (((β + α T) k).factorial : K)) * coeff (β + α T) (tauKP K aKP) := by
    intro T; induction T using Finset.induction_on with
    | empty => intro β _; simp [iterPderiv, α]
    | insert a T' ha ih =>
      intro β hβU; let β' : ℕ+ →₀ ℕ := β + Finsupp.single (m' a) 1
      have hmU : m' a ∈ U := Finset.mem_image_of_mem m' (Finset.mem_univ a)
      have hβ' : β'.support ⊆ U := fun k hk ↦
        (Finset.mem_union.mp (Finsupp.support_add hk)).elim (fun h ↦ hβU h)
          (fun h ↦ Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸ hmU)
      have hfac : (∏ k ∈ U, ((β k).factorial : K)) * ((β (m' a) : K) + 1) =
          ∏ k ∈ U, ((β' k).factorial : K) := by
        have hprod_eq : (∏ k ∈ U.erase (m' a), ((β k).factorial : K)) =
            ∏ k ∈ U.erase (m' a), ((β' k).factorial : K) :=
          Finset.prod_congr rfl fun k hk ↦ by simp [β', Finset.ne_of_mem_erase hk]
        rw [← Finset.mul_prod_erase U (fun k ↦ ((β k).factorial : K)) hmU,
          ← Finset.mul_prod_erase U (fun k ↦ ((β' k).factorial : K)) hmU, hprod_eq,
          show β' (m' a) = β (m' a) + 1 by simp [β'], Nat.factorial_succ]; push_cast; ring
      rw [iterPderiv_insert m' ha, MvPowerSeries.coeff_pderiv, ← mul_assoc,
        mul_right_comm _ _ ((β (m' a) : K) + 1), hfac, ih β' hβ']
      simp [β', α, Finset.sum_insert ha, add_assoc]
  have h0 := hcoeff S 0 (by simp)
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one,
    Finset.prod_const_one, one_mul, zero_add] at h0
  have hsupp_sub : ∀ T : Finset (Fin n), (α T).support ⊆ U := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp [α]
    | insert a T' ha ih =>
      intro k hk; simp only [α, Finset.sum_insert ha] at hk
      exact (Finset.mem_union.mp (Finsupp.support_add hk)).elim
        (fun h ↦ Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸
          Finset.mem_image_of_mem m' (Finset.mem_univ a)) (fun h ↦ ih h)
  have hprod_U : (∏ k ∈ U, (((α S) k).factorial : K)) =
      ∏ k ∈ (α S).support, (((α S) k).factorial : K) :=
    (Finset.prod_subset (hsupp_sub S) fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk]; simp).symm
  have hw_le : bosonWeight (α S) ≤ ∑ r : Fin n, (m' r : ℕ) := by
    have hw_eq : ∀ T : Finset (Fin n), bosonWeight (α T) = ∑ r ∈ T, (m' r : ℕ) := fun T ↦ by
      induction T using Finset.induction_on with
      | empty => simp [α]
      | insert a T' ha ih => simp [α, Finset.sum_insert ha, ih]
    rw [hw_eq S]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ Nat.zero_le _
  change coeff 0 (iterPderiv m' S (tauKP K aKP)) = _
  rw [h0, hprod_U, ← tauKP_cutoff_eq K aKP (α S) (hw_le.trans hM) (hw_le.trans hN),
    ← smul_eq_mul, ← map_smul, ← LinearMap.smul_apply, bosonMonomialOp_sum_single_eq K m' S,
    mul_apply_eq_comp]

end TauDerivatives

/-! ### Determinant Cycle-Partition Expansion (Zhou Proposition 5.2) -/

section CyclePartition

open Equiv

private abbrev BlockCycle {n : ℕ} (B : Finset (Fin n)) : Type :=
  {τ : Perm B // ∀ x y : B, τ.SameCycle x y}

private lemma sign_sigmaCongrRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (f : ∀ i, Perm (α i)) :
    Perm.sign (Equiv.sigmaCongrRight f) = ∏ i : ι, Perm.sign (f i) := by
  let p (i : ι) : (Σ j, α j) → Prop := fun q ↦ q.1 = i
  let eSub (i : ι) : α i ≃ Subtype (p i) :=
    { toFun := fun x ↦ ⟨⟨i, x⟩, rfl⟩, invFun := fun q ↦ Eq.mp (congrArg α q.2) q.1.2
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ by dsimp only [p] at h; subst h; rfl }
  let extPerm (i : ι) (π : Perm (α i)) : Perm (Σ j, α j) := π.extendDomain (eSub i)
  have hlist : ∀ (l : List ι), l.Nodup → ∀ (j : ι) (x : α j),
      ((l.map fun i ↦ extPerm i (f i)).prod) ⟨j, x⟩ = if j ∈ l then ⟨j, f j x⟩ else ⟨j, x⟩ := by
    intro l hl; induction l with
    | nil => simp
    | cons i l ih =>
      intro j x; obtain ⟨hin, hnodup⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, List.prod_cons, Perm.mul_apply, ih hnodup]
      by_cases hji : j = i
      · subst hji; rw [ite_eq_right hin, ite_eq_left List.mem_cons_self]
        simpa [extPerm, eSub] using Perm.extendDomain_apply_image (f j) (eSub j) x
      · by_cases hjl : j ∈ l
        · rw [ite_eq_left hjl, ite_eq_left (List.mem_cons_of_mem i hjl)]
          exact Perm.extendDomain_apply_not_subtype (f i) (eSub i) (show ¬ p i ⟨j, _⟩ from hji)
        · rw [ite_eq_right hjl, ite_eq_right (fun hm ↦ (List.mem_cons.mp hm).elim hji hjl)]
          exact Perm.extendDomain_apply_not_subtype (f i) (eSub i) (show ¬ p i ⟨j, _⟩ from hji)
  have hprod : ((Finset.univ : Finset ι).toList.map fun i ↦ extPerm i (f i)).prod =
      Equiv.sigmaCongrRight f := Equiv.ext fun ⟨j, x⟩ ↦ by
    rw [hlist _ (Finset.nodup_toList _), ite_eq_left (Finset.mem_toList.mpr (Finset.mem_univ j))]
    rfl
  rw [← hprod, map_list_prod Perm.sign, List.map_map,
    show (Perm.sign ∘ fun i ↦ extPerm i (f i)) = fun i ↦ Perm.sign (f i) from
      funext fun i ↦ Perm.sign_extendDomain (f i) (eSub i),
    ← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

private lemma sign_blockCycle {K : Type*} [CommRing K] {n : ℕ} {B : Finset (Fin n)}
    (hB : B.Nonempty) {τ : Perm B} (hτ : ∀ x y : B, τ.SameCycle x y) :
    ((Perm.sign τ : ℤ) : K) = (-1 : K) ^ (B.card - 1) := by
  let e : B ≃ Fin B.card := (B.orderIsoOfFin rfl).toEquiv.symm
  have hfull : IsFullCycle (e.permCongr τ) := by
    rw [isFullCycle_def]; intro x y; obtain ⟨k, hk⟩ := hτ (e.symm x) (e.symm y)
    have hp : e.permCongr τ ^ k = e.permCongr (τ ^ k) :=
      (map_zpow (MonoidHom.mk' e.permCongr fun a b ↦ by ext; simp [Perm.mul_apply]) τ k).symm
    exact ⟨k, by rw [hp, Equiv.permCongr_apply, hk, e.apply_symm_apply]⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hB)) with h1 | h2
  · have hτ1 : e.permCongr τ = 1 := Equiv.ext fun x ↦ Fin.ext (by have := x.2; omega)
    rw [← Perm.sign_permCongr e τ, hτ1, ← h1]; simp
  · obtain ⟨hc, hsupp⟩ := (isFullCycle_iff_isCycle_support h2 (e.permCongr τ)).mp hfull
    rw [← Perm.sign_permCongr e τ, hc.sign, hsupp, Finset.card_univ, Fintype.card_fin]
    push_cast; conv_lhs => rw [show B.card = (B.card - 1) + 1 by omega, pow_succ]; ring

private lemma ofSubtype_sameCycle_iff {n : ℕ} {S : Finset (Fin n)} (σ : Perm S) (x y : S) :
    (Perm.ofSubtype σ).SameCycle x.1 y.1 ↔ σ.SameCycle x y := by
  have hpow : ∀ k : ℤ, (Perm.ofSubtype σ ^ k) x.1 = ((σ ^ k) x).1 := fun k ↦ by
    rw [← map_zpow Perm.ofSubtype σ k, Perm.ofSubtype_apply_of_mem _ x.2]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext ((hpow k).symm.trans hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, (hpow k).trans (congrArg Subtype.val hk)⟩⟩

private lemma sigma_cycleFamily_ext {n : ℕ} {S : Finset (Fin n)} {P₁ P₂ : Finpartition S}
    {τ₁ : ∀ B : P₁.parts, BlockCycle B.1} {τ₂ : ∀ B : P₂.parts, BlockCycle B.1} (hP : P₁ = P₂)
    (hval : ∀ (B₁ : P₁.parts) (B₂ : P₂.parts) (hB : B₁.1 = B₂.1) (x : B₁.1),
      ((τ₁ B₁).1 x).1 = ((τ₂ B₂).1 ⟨x.1, hB ▸ x.2⟩).1) :
    (⟨P₁, τ₁⟩ : Σ P : Finpartition S, ∀ B : P.parts, BlockCycle B.1) = ⟨P₂, τ₂⟩ := by
  subst hP; congr 1; funext B; exact Subtype.ext (Equiv.ext fun x ↦ Subtype.ext (hval B B rfl x))

private lemma sigma_part_val_eq {n : ℕ} {S : Finset (Fin n)} {P : Finpartition S}
    {B₁ B₂ : P.parts} (h : B₁ = B₂) (v : Fin n) (hv₁ : v ∈ B₁.1) (hv₂ : v ∈ B₂.1) :
    (⟨B₁, ⟨v, hv₁⟩⟩ : Σ C : P.parts, C.1) = ⟨B₂, ⟨v, hv₂⟩⟩ := by subst h; rfl

private def glueCyclePerm {n : ℕ} {S : Finset (Fin n)} (P : Finpartition S)
    (τ : ∀ B : P.parts, BlockCycle B.1) : Perm S :=
  P.equivSigmaParts.symm.permCongr (Equiv.sigmaCongrRight fun B ↦ (τ B).1)

private def permCyclePartEquiv {n : ℕ} (S : Finset (Fin n)) :
    Perm S ≃ Σ P : Finpartition S, ∀ B : P.parts, BlockCycle B.1 :=
  let orb (σ : Perm S) : Finpartition S :=
    @Finpartition.ofSetSetoid (Fin n) _ (Perm.SameCycle.setoid (Perm.ofSubtype σ)) S
      (Classical.decRel _)
  have hmem_zpow : ∀ (σ : Perm S) (m : ℤ) (B : (orb σ).parts) (x : B.1),
      ((σ ^ m) ⟨x.1, (orb σ).subset B.2 x.2⟩).1 ∈ B.1 := fun σ m B x ↦ by
    have hxS : x.1 ∈ S := (orb σ).subset B.2 x.2
    have hsc := (ofSubtype_sameCycle_iff σ ⟨x.1, hxS⟩ ((σ ^ m) ⟨x.1, hxS⟩)).mpr ⟨m, rfl⟩
    have hm : ((σ ^ m) ⟨x.1, hxS⟩).1 ∈ (orb σ).part x.1 :=
      (@Finpartition.mem_part_ofSetSetoid_iff_rel (Fin n) _ x.1
        (Perm.SameCycle.setoid (Perm.ofSubtype σ)) S (Classical.decRel _) _).mpr
        ⟨hxS, ((σ ^ m) ⟨x.1, hxS⟩).2, hsc⟩
    rwa [(orb σ).part_eq_of_mem B.2 x.2] at hm
  let restrictPerm (σ : Perm S) (B : (orb σ).parts) : Perm B.1 :=
    { toFun := fun x ↦ ⟨(σ ⟨x.1, (orb σ).subset B.2 x.2⟩).1, by simpa using hmem_zpow σ 1 B x⟩
      invFun := fun x ↦ ⟨(σ⁻¹ ⟨x.1, (orb σ).subset B.2 x.2⟩).1, by simpa using hmem_zpow σ (-1) B x⟩
      left_inv := fun x ↦ by ext; simp, right_inv := fun x ↦ by ext; simp }
  have hres_same : ∀ (σ : Perm S) (B : (orb σ).parts) (x y : B.1),
      (restrictPerm σ B).SameCycle x y := fun σ B x y ↦ by
    have hy : y.1 ∈ (orb σ).part x.1 := ((orb σ).part_eq_of_mem B.2 x.2).symm ▸ y.2
    obtain ⟨hxS, hyS, hsc'⟩ := (@Finpartition.mem_part_ofSetSetoid_iff_rel (Fin n) _ x.1
      (Perm.SameCycle.setoid (Perm.ofSubtype σ)) S (Classical.decRel _) y.1).mp hy
    obtain ⟨k, hk⟩ := (ofSubtype_sameCycle_iff σ ⟨x.1, hxS⟩ ⟨y.1, hyS⟩).mp hsc'
    have hnat : ∀ (τB : Perm B.1) (τS : Perm S),
        (∀ z : B.1, (τB z).1 = (τS ⟨z.1, (orb σ).subset B.2 z.2⟩).1) →
        ∀ (d : ℕ) (z : B.1), ((τB ^ d) z).1 = ((τS ^ d) ⟨z.1, (orb σ).subset B.2 z.2⟩).1 := by
      intro τB τS hstep d; induction d with
      | zero => simp
      | succ d ih =>
        intro z; rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, hstep]
        exact congrArg (fun w : S ↦ (τS w).1) (Subtype.ext (ih z))
    refine ⟨k, Subtype.ext (?_ : ((restrictPerm σ B ^ k) x).1 = y.1)⟩
    rw [← show ((σ ^ k) ⟨x.1, hxS⟩).1 = y.1 from congrArg Subtype.val hk]
    cases k with
    | ofNat d => exact hnat (restrictPerm σ B) σ (fun _ ↦ rfl) d x
    | negSucc d =>
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      exact hnat (restrictPerm σ B)⁻¹ σ⁻¹ (fun _ ↦ rfl) (d + 1) x
  { toFun := fun σ ↦ ⟨orb σ, fun B ↦ ⟨restrictPerm σ B, hres_same σ B⟩⟩
    invFun := fun ⟨P, τ⟩ ↦ glueCyclePerm P τ
    left_inv := fun σ ↦ by ext x; simp [glueCyclePerm, Finpartition.equivSigmaParts, restrictPerm]
    right_inv := fun ⟨P, τ⟩ ↦ by
      let σ : Perm S := glueCyclePerm P τ
      have hpow_σ : ∀ m : ℤ, σ ^ m = P.equivSigmaParts.symm.permCongr
          (Equiv.sigmaCongrRight fun B ↦ (τ B).1 ^ m) := fun m ↦
        (map_zpow (MonoidHom.mk'
          (fun f ↦ P.equivSigmaParts.symm.permCongr (Equiv.sigmaCongrRight f))
          (fun a b ↦ by ext x; simp [Perm.mul_apply])) (fun B ↦ (τ B).1) m).symm
      have horb_eq : orb σ = P := by
        have hsc_iff : ∀ x y : S, σ.SameCycle x y ↔ P.part x.1 = P.part y.1 := fun x y ↦ by
          constructor
          · rintro ⟨m, hm⟩
            have h1 := congrArg (fun z ↦ (P.equivSigmaParts z).1.1) hm
            rwa [hpow_σ m, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at h1
          · intro hp; let B : P.parts := ⟨P.part x.1, P.part_mem.mpr x.2⟩
            have hxB : x.1 ∈ B.1 := P.mem_part x.2
            have hyB : y.1 ∈ B.1 := by dsimp only [B]; rw [hp]; exact P.mem_part y.2
            obtain ⟨m, hm⟩ := (τ B).2 ⟨x.1, hxB⟩ ⟨y.1, hyB⟩
            refine ⟨m, P.equivSigmaParts.injective ?_⟩
            rw [hpow_σ m, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
              show P.equivSigmaParts x = ⟨B, ⟨x.1, hxB⟩⟩ from rfl, Equiv.sigmaCongrRight_apply, hm]
            exact (sigma_part_val_eq (Subtype.ext hp.symm) y.1 (P.mem_part y.2) hyB).symm
        have hpart_eq : ∀ a ∈ S, (orb σ).part a = P.part a := fun a ha ↦ by
          ext b; rw [@Finpartition.mem_part_ofSetSetoid_iff_rel (Fin n) _ a
            (Perm.SameCycle.setoid (Perm.ofSubtype σ)) S (Classical.decRel _) b]
          by_cases hb : b ∈ S
          · rw [and_iff_right ha, and_iff_right hb]
            change (Perm.ofSubtype σ).SameCycle (⟨a, ha⟩ : S).1 (⟨b, hb⟩ : S).1 ↔ b ∈ P.part a
            rw [ofSubtype_sameCycle_iff σ ⟨a, ha⟩ ⟨b, hb⟩, hsc_iff, eq_comm,
              ← P.mem_part_iff_part_eq_part hb ha]
          · exact ⟨fun h ↦ absurd h.2.1 hb, fun h ↦ absurd (P.part_subset a h) hb⟩
        ext B; constructor <;> intro hB
        · obtain ⟨a, haB⟩ := (orb σ).nonempty_of_mem_parts hB
          have haS : a ∈ S := (orb σ).subset hB haB
          rw [← (orb σ).part_eq_of_mem hB haB, hpart_eq a haS]; exact P.part_mem.mpr haS
        · obtain ⟨a, haB⟩ := P.nonempty_of_mem_parts hB
          have haS : a ∈ S := P.subset hB haB
          rw [← P.part_eq_of_mem hB haB, ← hpart_eq a haS]; exact (orb σ).part_mem.mpr haS
      refine sigma_cycleFamily_ext horb_eq fun B₁ B₂ hB ⟨x, hxB⟩ ↦ ?_
      have hxS : x ∈ S := (orb σ).subset B₁.2 hxB
      have hcast : ∀ (C₁ C₂ : P.parts) (h : C₁ = C₂) (z : C₁.1),
          ((τ C₁).1 z).1 = ((τ C₂).1 ⟨z.1, h ▸ z.2⟩).1 := by rintro C₁ _ rfl _; rfl
      change (σ ⟨x, hxS⟩).1 = ((τ B₂).1 ⟨x, hB ▸ hxB⟩).1
      dsimp only [σ, glueCyclePerm, Equiv.permCongr_apply, Finpartition.equivSigmaParts,
        Equiv.sigmaCongrRight]
      simp only [Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      exact hcast ⟨P.part x, P.part_mem.mpr hxS⟩ B₂
        (Subtype.ext (P.part_eq_of_mem B₂.2 (hB ▸ hxB))) ⟨x, P.mem_part hxS⟩ }

private lemma permCyclePartEquiv_symm_apply {n : ℕ} {S : Finset (Fin n)} (P : Finpartition S)
    (τ : ∀ B : P.parts, BlockCycle B.1) : (permCyclePartEquiv S).symm ⟨P, τ⟩ = glueCyclePerm P τ :=
  rfl

/-- Determinant cycle-partition expansion (Zhou 2015a, Proposition 5.2): the determinant of a
principal submatrix on `S` decomposes over `P : Finpartition S` into signed products of full-cycle
sums on the blocks of `P`. -/
lemma det_submatrix_eq_sum_finpartition (K : Type*) [CommRing K] {n : ℕ}
    (M : Fin n → Fin n → K) (S : Finset (Fin n)) :
    (Matrix.of fun i j : S ↦ M i.1 j.1).det =
      ∑ P : Finpartition S,
        ∏ B ∈ P.parts.attach,
          (-1 : K) ^ (B.1.card - 1) *
            ∑ τ : {τ : Perm B.1 // ∀ x y : B.1, τ.SameCycle x y},
              ∏ i : B.1, M i.1 (τ.1 i).1 := by
  rw [Matrix.det_apply]; simp only [Matrix.of_apply]
  have hinv : (∑ σ : Perm S, Perm.sign σ • ∏ i : S, M (σ i).1 i.1) =
      ∑ σ : Perm S, ((Perm.sign σ : ℤ) : K) * ∏ i : S, M i.1 (σ i).1 := by
    rw [← Equiv.sum_comp (Equiv.inv (Perm S))]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.inv_apply, Perm.sign_inv, Units.smul_def, zsmul_eq_mul]; congr 1
    exact (Equiv.prod_comp σ fun i : S ↦ M (σ⁻¹ i).1 i.1).symm.trans
      (Finset.prod_congr rfl fun i _ ↦ by simp)
  rw [hinv, ← (permCyclePartEquiv S).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hprod_expand : ∏ B ∈ P.parts.attach, (-1 : K) ^ (B.1.card - 1) *
        ∑ τ : BlockCycle B.1, ∏ i : B.1, M i.1 (τ.1 i).1 =
      ∑ τ : ∀ B : P.parts, BlockCycle B.1,
        ∏ B : P.parts, ((-1 : K) ^ (B.1.card - 1) * ∏ i : B.1, M i.1 ((τ B).1 i).1) := by
    change (∏ B : P.parts, _) = _; simp_rw [Finset.mul_sum]
    exact Fintype.prod_sum fun (B : P.parts) (τB : BlockCycle B.1) ↦
      (-1 : K) ^ (B.1.card - 1) * ∏ i : B.1, M i.1 (τB.1 i).1
  rw [hprod_expand]; refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [permCyclePartEquiv_symm_apply]
  have hsign : ((Perm.sign (glueCyclePerm P τ) : ℤ) : K) =
      ∏ B : P.parts, (-1 : K) ^ (B.1.card - 1) := by
    rw [glueCyclePerm, Perm.sign_permCongr, sign_sigmaCongrRight, Units.coe_prod, Int.cast_prod]
    exact Finset.prod_congr rfl fun B _ ↦ sign_blockCycle (P.nonempty_of_mem_parts B.2) (τ B).2
  have hmat : (∏ i : S, M i.1 (glueCyclePerm P τ i).1) =
      ∏ B : P.parts, ∏ i : B.1, M i.1 ((τ B).1 i).1 := by
    rw [← P.equivSigmaParts.symm.prod_comp, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun B _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [glueCyclePerm, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl
  rw [hsign, hmat, Finset.prod_mul_distrib]

end CyclePartition

end Papers.arxiv_2506_00451

end
