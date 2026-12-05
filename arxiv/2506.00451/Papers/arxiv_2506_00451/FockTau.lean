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

public import Papers.arxiv_2506_00451.Defs

import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Neutral Fermion CAR, DJKM82 Doubling Identity, and Glauber Reduction

This module establishes the fermionic Fock-space foundations of `Zhang_Type_B.tex` (Sections
2.1--2.2 and Section 3 lines 457--496, Theorem `\ref{CNPFBKP}` (1)):

1. `mayaDeg` grading on `MayaState` and cutoff stability of `tauKP`, `tauBKP`, and
   `tauKPDoubled`.
2. Canonical anticommutation relations (CAR) and vacuum expectations of neutral free fermions
   `phi` and `phiHat`.
3. Quadratic scalar extension `QuadraticAlgebra`, the charge-intertwining operator,
   even-subalgebra vacuum factorization, and the DJKM82 identity
   `oddRestrict K (tauKPDoubled K aBKP) = tauBKP K aBKP ^ 2`.
4. The finite polynomial Glauber identity and Theorem `\ref{CNPFBKP}` (1):
   `tauKP K (affKPOfBKP K aBKP) = tauKPDoubled K aBKP`.

## Main declarations

* `Papers.«arxiv-2506.00451».mayaDeg_insertSite`, `Papers.«arxiv-2506.00451».mayaDeg_eraseSite`
* `Papers.«arxiv-2506.00451».tauKP_cutoff_eq`, `Papers.«arxiv-2506.00451».tauBKP_cutoff_eq`,
  `Papers.«arxiv-2506.00451».tauKPDoubled_cutoff_eq`
* `Papers.«arxiv-2506.00451».phi_mul_phi_add`, `Papers.«arxiv-2506.00451».phiHat_mul_phiHat_add`,
  `Papers.«arxiv-2506.00451».phi_mul_phiHat_add`
* `Papers.«arxiv-2506.00451».oddRestrict_tauKPDoubled`,
  `Papers.«arxiv-2506.00451».oddRestrict_logTauKPDoubled`
* `Papers.«arxiv-2506.00451».tauKP_affKPOfBKP`, `Papers.«arxiv-2506.00451».logTauKP_affKPOfBKP`

## Source correspondence

* `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Sections 2.1--2.2
  and Section 3 (lines 457--496, `Theorem \ref{CNPFBKP}` (1)).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_00451

open LaurentSeries

/-! ### Section 1: `mayaDeg` Grading and Cutoff Stability -/

section Grading

private lemma mem_support_finset_sum {ι R : Type*} [CommRing R] {s : Finset ι}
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

private lemma mem_support_add_or {R : Type*} [CommRing R] {u v : FermionFock R} {S' : MayaState}
    (hS' : S' ∈ (u + v).support) : S' ∈ u.support ∨ S' ∈ v.support :=
  Finset.mem_union.mp (Finsupp.support_add hS')

private def fermMode (R : Type*) [CommRing R] (σ : R) (m : ℤ) :
    Module.End R (FermionFock R) :=
  fermCreate R (-m - 1) + (σ * (m.negOnePow : R)) • fermAnnih R (m - 1)

private lemma phi_eq_fermMode (R : Type*) [CommRing R] (sInv : R) (m : ℤ) :
    phi R sInv m = sInv • fermMode R 1 m := by
  rw [phi_def, fermMode, one_mul]

private lemma phiHat_eq_fermMode (R : Type*) [CommRing R] (i sInv : R) (m : ℤ) :
    phiHat R i sInv m = (i * sInv) • fermMode R (-1) m := by
  rw [phiHat_def, fermMode, neg_mul, one_mul, neg_smul, sub_eq_add_neg]

private def fermModePair (R : Type*) [CommRing R] (σ c : R) (m n : ℤ) :
    Module.End R (FermionFock R) :=
  c • (fermMode R σ m * fermMode R σ n)

private lemma phiPair_eq_fermModePair (K : Type*) [Field K] (m n : ℤ) :
    phiPair K m n = fermModePair K 1 (2⁻¹) m n := by
  simp only [phiPair_def, fermModePair, fermMode, one_mul]

private lemma phiHatPair_eq_fermModePair (K : Type*) [Field K] (m n : ℤ) :
    phiHatPair K m n = fermModePair K (-1) (-(2⁻¹)) m n := by
  simp only [phiHatPair_def, fermModePair, fermMode, neg_mul, one_mul, neg_smul, sub_eq_add_neg]

/-- Inserting an unoccupied site `k` changes `mayaDeg` by `-k - 1`. -/
theorem mayaDeg_insertSite {S : MayaState} {k : ℤ} (hk : S.occ k = false) :
    (mayaDeg (S.insertSite k) : ℤ) = mayaDeg S - k - 1 := by
  have hneg : (S.insertSite k).neg = if k < 0 then insert k S.neg else S.neg :=
    congrArg MayaState.neg (S.insertSite_def k)
  have hhol : (S.insertSite k).holes = if k < 0 then S.holes else S.holes.erase k :=
    congrArg MayaState.holes (S.insertSite_def k)
  rcases (S.occ_eq_false_iff k).mp hk with ⟨hk0, hnot⟩ | ⟨hk0, hmem⟩
  · have := Finset.sum_insert (f := fun x : ℤ ↦ (-x - 1).toNat) hnot
    rw [mayaDeg_def, mayaDeg_def, hneg, hhol, ite_eq_left hk0, ite_eq_left hk0, this]; omega
  · have hk' : ¬ k < 0 := not_lt.mpr hk0
    have := Finset.add_sum_erase S.holes (fun x ↦ (x + 1).toNat) hmem
    rw [mayaDeg_def, mayaDeg_def, hneg, hhol, ite_eq_right hk', ite_eq_right hk']; omega

/-- Erasing an occupied site `k` changes `mayaDeg` by `+k + 1`. -/
theorem mayaDeg_eraseSite {S : MayaState} {k : ℤ} (hk : S.occ k = true) :
    (mayaDeg (S.eraseSite k) : ℤ) = mayaDeg S + k + 1 := by
  have hneg : (S.eraseSite k).neg = if k < 0 then S.neg.erase k else S.neg :=
    congrArg MayaState.neg (S.eraseSite_def k)
  have hhol : (S.eraseSite k).holes = if k < 0 then S.holes else insert k S.holes :=
    congrArg MayaState.holes (S.eraseSite_def k)
  rcases (S.occ_iff k).mp hk with ⟨hk0, hmem⟩ | ⟨hk0, hnot⟩
  · have := Finset.add_sum_erase S.neg (fun x ↦ (-x - 1).toNat) hmem
    rw [mayaDeg_def, mayaDeg_def, hneg, hhol, ite_eq_left hk0, ite_eq_left hk0]; omega
  · have hk' : ¬ k < 0 := not_lt.mpr hk0
    have := Finset.sum_insert (f := fun x ↦ (x + 1).toNat) hnot
    rw [mayaDeg_def, mayaDeg_def, hneg, hhol, ite_eq_right hk', ite_eq_right hk', this]; omega

lemma mem_support_end_apply {R : Type*} [CommRing R] (T : Module.End R (FermionFock R))
    (v : FermionFock R) {S' : MayaState} (hS' : S' ∈ (T v).support) :
    ∃ S ∈ v.support, S' ∈ (T (Finsupp.single S 1)).support := by
  classical
  have hv : T v = ∑ S ∈ v.support, (v S) • T (Finsupp.single S 1) := by
    conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hv] at hS'
  obtain ⟨S, hSv, hST⟩ := mem_support_finset_sum hS'
  exact ⟨S, hSv, Finsupp.support_smul hST⟩

lemma mem_support_fermCreate {R : Type*} [CommRing R] {k : ℤ} {v : FermionFock R}
    {S' : MayaState} (hS' : S' ∈ (fermCreate R k v).support) :
    ∃ S ∈ v.support, S.occ k = false ∧ S' = S.insertSite k := by
  obtain ⟨S, hSv, hS1⟩ := mem_support_end_apply (fermCreate R k) v hS'
  rw [fermCreate_single] at hS1
  by_cases hocc : S.occ k = false
  · rw [ite_eq_left hocc] at hS1
    exact ⟨S, hSv, hocc, Finset.mem_singleton.mp
      (Finsupp.support_single_subset (Finsupp.support_smul hS1))⟩
  · rw [ite_eq_right hocc, Finsupp.support_zero] at hS1; exact absurd hS1 (Finset.notMem_empty _)

lemma mem_support_fermAnnih {R : Type*} [CommRing R] {k : ℤ} {v : FermionFock R}
    {S' : MayaState} (hS' : S' ∈ (fermAnnih R k v).support) :
    ∃ S ∈ v.support, S.occ k = true ∧ S' = S.eraseSite k := by
  obtain ⟨S, hSv, hS1⟩ := mem_support_end_apply (fermAnnih R k) v hS'
  rw [fermAnnih_single] at hS1
  by_cases hocc : S.occ k = true
  · rw [ite_eq_left hocc] at hS1
    exact ⟨S, hSv, hocc, Finset.mem_singleton.mp
      (Finsupp.support_single_subset (Finsupp.support_smul hS1))⟩
  · rw [ite_eq_right hocc, Finsupp.support_zero] at hS1; exact absurd hS1 (Finset.notMem_empty _)

lemma fermCreate_mayaDeg_charge {R : Type*} [CommRing R] {k : ℤ} {v : FermionFock R}
    {S' : MayaState} (hS' : S' ∈ (fermCreate R k v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S - k - 1 ∧ S'.charge = S.charge + 1 := by
  obtain ⟨S, hSv, hocc, rfl⟩ := mem_support_fermCreate hS'
  exact ⟨S, hSv, mayaDeg_insertSite hocc, by
    rw [MayaState.charge_insertSite, ite_eq_right (by simp [hocc])]⟩

lemma fermAnnih_mayaDeg_charge {R : Type*} [CommRing R] {k : ℤ} {v : FermionFock R}
    {S' : MayaState} (hS' : S' ∈ (fermAnnih R k v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + k + 1 ∧ S'.charge = S.charge - 1 := by
  obtain ⟨S, hSv, hocc, rfl⟩ := mem_support_fermAnnih hS'
  exact ⟨S, hSv, mayaDeg_eraseSite hocc, by rw [MayaState.charge_eraseSite, ite_eq_left hocc]⟩

private lemma fermMode_mayaDeg {R : Type*} [CommRing R] {σ : R} {m : ℤ} {v : FermionFock R}
    {S' : MayaState} (hS' : S' ∈ (fermMode R σ m v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + m := by
  rw [fermMode, LinearMap.add_apply, LinearMap.smul_apply] at hS'
  rcases mem_support_add_or hS' with h1 | h2
  · obtain ⟨S, hSv, hdeg, _⟩ := fermCreate_mayaDeg_charge h1; exact ⟨S, hSv, by omega⟩
  · obtain ⟨S, hSv, hdeg, _⟩ := fermAnnih_mayaDeg_charge (Finsupp.support_smul h2)
    exact ⟨S, hSv, by omega⟩

lemma phi_mayaDeg {R : Type*} [CommRing R] {sInv : R} {m : ℤ} {v : FermionFock R}
    {S' : MayaState} (hS' : S' ∈ (phi R sInv m v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + m := by
  rw [phi_eq_fermMode, LinearMap.smul_apply] at hS'
  exact fermMode_mayaDeg (Finsupp.support_smul hS')

lemma phiHat_mayaDeg {R : Type*} [CommRing R] {i sInv : R} {m : ℤ} {v : FermionFock R}
    {S' : MayaState} (hS' : S' ∈ (phiHat R i sInv m v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + m := by
  rw [phiHat_eq_fermMode, LinearMap.smul_apply] at hS'
  exact fermMode_mayaDeg (Finsupp.support_smul hS')

private lemma fermModePair_mayaDeg {R : Type*} [CommRing R] {σ c : R} {m n : ℤ}
    {v : FermionFock R} {S' : MayaState} (hS' : S' ∈ (fermModePair R σ c m n v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + m + n := by
  rw [fermModePair, LinearMap.smul_apply, mul_apply_eq_comp] at hS'
  obtain ⟨S₁, hS₁, h1⟩ := fermMode_mayaDeg (Finsupp.support_smul hS')
  obtain ⟨S₀, hS₀, h0⟩ := fermMode_mayaDeg hS₁
  exact ⟨S₀, hS₀, by omega⟩

lemma phiPair_mayaDeg {K : Type*} [Field K] {m n : ℤ} {v : FermionFock K}
    {S' : MayaState} (hS' : S' ∈ (phiPair K m n v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + m + n := by
  rw [phiPair_eq_fermModePair] at hS'; exact fermModePair_mayaDeg hS'

lemma phiHatPair_mayaDeg {K : Type*} [Field K] {m n : ℤ} {v : FermionFock K}
    {S' : MayaState} (hS' : S' ∈ (phiHatPair K m n v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + m + n := by
  rw [phiHatPair_eq_fermModePair] at hS'; exact fermModePair_mayaDeg hS'

private def hamMode (R : Type*) [CommRing R] (σ c h : R) (n : ℤ) :
    Module.End R (FermionFock R) :=
  Finsupp.linearCombination R fun S : MayaState ↦
    h • ∑ j ∈ Finset.Ico (-((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
        ((mayaBound S + n.natAbs + 2 : ℕ) : ℤ),
      ((j - 1).negOnePow : R) • fermModePair R σ c j (-j - n) (Finsupp.single S 1)

private lemma hamiltonianB_eq_hamMode (K : Type*) [Field K] (n : ℤ) :
    hamiltonianB K n = hamMode K 1 (2⁻¹) (2⁻¹) n := by
  simp only [hamiltonianB_def, hamMode, phiPair_eq_fermModePair]

private lemma hamiltonianBHat_eq_hamMode (K : Type*) [Field K] (n : ℤ) :
    hamiltonianBHat K n = hamMode K (-1) (-(2⁻¹)) (2⁻¹) n := by
  simp only [hamiltonianBHat_def, hamMode, phiHatPair_eq_fermModePair]

private lemma hamMode_mayaDeg {R : Type*} [CommRing R] {σ c h : R} {k : ℤ} {v : FermionFock R}
    {S' : MayaState} (hS' : S' ∈ (hamMode R σ c h k v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S - k := by
  obtain ⟨S, hSv, hS1⟩ := mem_support_end_apply (hamMode R σ c h k) v hS'
  rw [hamMode, Finsupp.linearCombination_single, one_smul] at hS1
  obtain ⟨j, _, hj⟩ := mem_support_finset_sum (Finsupp.support_smul hS1)
  obtain ⟨S₀, hS₀, hdeg⟩ := fermModePair_mayaDeg (Finsupp.support_smul hj)
  rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hS₀) with rfl
  exact ⟨S₀, hSv, by omega⟩

lemma hamiltonianB_mayaDeg {K : Type*} [Field K] {k : ℤ} {v : FermionFock K}
    {S' : MayaState} (hS' : S' ∈ (hamiltonianB K k v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S - k := by
  rw [hamiltonianB_eq_hamMode] at hS'; exact hamMode_mayaDeg hS'

lemma hamiltonianBHat_mayaDeg {K : Type*} [Field K] {k : ℤ} {v : FermionFock K}
    {S' : MayaState} (hS' : S' ∈ (hamiltonianBHat K k v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S - k := by
  rw [hamiltonianBHat_eq_hamMode] at hS'; exact hamMode_mayaDeg hS'

lemma fermNormalPair_mayaDeg_charge {R : Type*} [CommRing R] {m n : ℤ} {v : FermionFock R}
    {S' : MayaState} (hS' : S' ∈ (fermNormalPair R m n v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + n - m ∧ S'.charge = S.charge := by
  rw [fermNormalPair_def] at hS'
  split_ifs at hS'
  · rw [LinearMap.neg_apply, Finsupp.support_neg, mul_apply_eq_comp] at hS'
    obtain ⟨S₁, hS₁, _, _⟩ := fermAnnih_mayaDeg_charge hS'
    obtain ⟨S, hSv, _, _⟩ := fermCreate_mayaDeg_charge hS₁
    exact ⟨S, hSv, by omega, by omega⟩
  · rw [mul_apply_eq_comp] at hS'
    obtain ⟨S₁, hS₁, _, _⟩ := fermCreate_mayaDeg_charge hS'
    obtain ⟨S, hSv, _, _⟩ := fermAnnih_mayaDeg_charge hS₁
    exact ⟨S, hSv, by omega, by omega⟩

lemma fermJ_mayaDeg_charge {R : Type*} [CommRing R] {k : ℤ} {v : FermionFock R}
    {S' : MayaState} (hS' : S' ∈ (fermJ R k v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S - k ∧ S'.charge = S.charge := by
  obtain ⟨S, hSv, hS1⟩ := mem_support_end_apply (fermJ R k) v hS'
  rw [fermJ_def, Finsupp.linearCombination_single, one_smul] at hS1
  obtain ⟨n, _, hn⟩ := mem_support_finset_sum hS1
  obtain ⟨S₀, hS₀, hdeg, hch⟩ := fermNormalPair_mayaDeg_charge hn
  rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hS₀) with rfl
  exact ⟨S₀, hSv, by omega, hch⟩

private lemma list_prod_shift_deg {R : Type*} [CommRing R]
    (f : ℕ+ → Module.End R (FermionFock R))
    (hf : ∀ k : ℕ+, ∀ w : FermionFock R, ∀ {S' : MayaState}, S' ∈ (f k w).support →
      ∃ S ∈ w.support, (mayaDeg S' : ℤ) = mayaDeg S - (k : ℕ))
    (α : ℕ+ →₀ ℕ) : ∀ (l : List ℕ+) (v : FermionFock R) {S' : MayaState},
    S' ∈ ((l.map fun k ↦ f k ^ α k).prod v).support →
    ∃ S ∈ v.support,
      (mayaDeg S' : ℤ) = mayaDeg S - ((l.map fun k ↦ α k * (k : ℕ)).sum : ℕ) := by
  have hpow : ∀ (k : ℕ+) (r : ℕ) (w : FermionFock R) {S' : MayaState},
      S' ∈ ((f k ^ r) w).support →
      ∃ S ∈ w.support, (mayaDeg S' : ℤ) = mayaDeg S - ((r * (k : ℕ) : ℕ) : ℤ) := by
    intro k r; induction r with
    | zero => intro w S' hS'; rw [pow_zero, one_apply_eq_self] at hS'; exact ⟨S', hS', by simp⟩
    | succ r ih =>
      intro w S' hS'; rw [pow_succ', mul_apply_eq_comp] at hS'
      obtain ⟨S₁, hS₁, _⟩ := hf k _ hS'; obtain ⟨S, hSw, _⟩ := ih w hS₁
      exact ⟨S, hSw, by rw [Nat.succ_mul]; omega⟩
  intro l; induction l with
  | nil =>
    intro v S' hS'
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self, List.sum_nil,
      Nat.cast_zero, sub_zero] at hS' ⊢
    exact ⟨S', hS', rfl⟩
  | cons k l ih =>
    intro v S' hS'
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.sum_cons, Nat.cast_add]
      at hS' ⊢
    obtain ⟨S₁, hS₁, _⟩ := hpow k (α k) _ hS'; obtain ⟨S, hSv, _⟩ := ih v hS₁
    exact ⟨S, hSv, by omega⟩

private lemma bosonWeight_eq_sort_sum (α : ℕ+ →₀ ℕ) :
    ((α.support.sort (· ≤ ·)).map fun k : ℕ+ ↦ α k * (k : ℕ)).sum = bosonWeight α := by
  rw [← List.sum_toFinset _ (α.support.sort_nodup (· ≤ ·)),
    show (α.support.sort (· ≤ ·)).toFinset = α.support from Finset.ext fun x ↦ by simp,
    bosonWeight_def, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun k _ ↦ smul_eq_mul _ _

lemma bosonMonomialOp_mayaDeg {K : Type*} [Field K] {α : ℕ+ →₀ ℕ} {v : FermionFock K}
    {S' : MayaState} (hS' : S' ∈ (bosonMonomialOp K α v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S - bosonWeight α := by
  rw [bosonMonomialOp_def, LinearMap.smul_apply] at hS'
  have h := list_prod_shift_deg (fun k : ℕ+ ↦ fermJ K ((k : ℕ) : ℤ))
    (fun k w _ hS₁ ↦ (fermJ_mayaDeg_charge hS₁).imp fun S ⟨hSw, hdeg, _⟩ ↦ ⟨hSw, hdeg⟩)
    α (α.support.sort (· ≤ ·)) v (Finsupp.support_smul hS')
  rwa [bosonWeight_eq_sort_sum] at h

lemma bosonMonomialOpB_mayaDeg {K : Type*} [Field K] {α : ℕ+ →₀ ℕ} {v : FermionFock K}
    {S' : MayaState} (hS' : S' ∈ (bosonMonomialOpB K α v).support) :
    ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S - bosonWeight α := by
  rw [bosonMonomialOpB_def, LinearMap.smul_apply] at hS'
  have h := list_prod_shift_deg (fun k : ℕ+ ↦ hamiltonianB K ((k : ℕ) : ℤ))
    (fun k w _ hS₁ ↦ hamiltonianB_mayaDeg hS₁)
    α (α.support.sort (· ≤ ·)) v (Finsupp.support_smul hS')
  rwa [bosonWeight_eq_sort_sum] at h

private lemma vacuumPairing_eq_zero_of_shift_sub {K : Type*} [Field K]
    {B : Module.End K (FermionFock K)} {W : ℕ}
    (hB : ∀ v S', S' ∈ (B v).support → ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S - W)
    {v : FermionFock K} (hv : ∀ S ∈ v.support, W < mayaDeg S) :
    vacuumPairing K (B v) = 0 := by
  by_contra hne
  have hmem : MayaState.vacuum ∈ (B v).support := by
    rwa [Finsupp.mem_support_iff, ← vacuumPairing_def]
  obtain ⟨S, hSv, hdeg⟩ := hB v _ hmem
  rw [mayaDeg_vacuum, Nat.cast_zero] at hdeg
  have := hv S hSv; omega

lemma vacuumPairing_bosonMonomialOp_eq_zero_of_mayaDeg_gt {K : Type*} [Field K]
    (α : ℕ+ →₀ ℕ) {v : FermionFock K} (hv : ∀ S ∈ v.support, bosonWeight α < mayaDeg S) :
    vacuumPairing K (bosonMonomialOp K α v) = 0 :=
  vacuumPairing_eq_zero_of_shift_sub (fun _ _ h ↦ bosonMonomialOp_mayaDeg h) hv

lemma vacuumPairing_bosonMonomialOpB_eq_zero_of_mayaDeg_gt {K : Type*} [Field K]
    (α : ℕ+ →₀ ℕ) {v : FermionFock K} (hv : ∀ S ∈ v.support, bosonWeight α < mayaDeg S) :
    vacuumPairing K (bosonMonomialOpB K α v) = 0 :=
  vacuumPairing_eq_zero_of_shift_sub (fun _ _ h ↦ bosonMonomialOpB_mayaDeg h) hv

private lemma mem_support_pow_shift_ge {R : Type*} [CommRing R]
    {A : Module.End R (FermionFock R)} {d : ℕ}
    (hA : ∀ v : FermionFock R, ∀ {S' : MayaState}, S' ∈ (A v).support →
      ∃ S ∈ v.support, mayaDeg S + d ≤ mayaDeg S')
    (r : ℕ) (v : FermionFock R) {S' : MayaState} (hS' : S' ∈ ((A ^ r) v).support) :
    ∃ S ∈ v.support, mayaDeg S + r * d ≤ mayaDeg S' := by
  induction r generalizing v S' with
  | zero => rw [pow_zero, one_apply_eq_self] at hS'; exact ⟨S', hS', by simp⟩
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp] at hS'
    obtain ⟨S₁, hS₁, _⟩ := hA _ hS'; obtain ⟨S, hSv, _⟩ := ih v hS₁
    exact ⟨S, hSv, by rw [Nat.succ_mul]; omega⟩

private lemma mem_support_pow_sub_pow_ge {R : Type*} [CommRing R]
    {A B : Module.End R (FermionFock R)} {d : ℕ}
    (hA : ∀ v : FermionFock R, ∀ {S' : MayaState}, S' ∈ (A v).support →
      ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S')
    (hB : ∀ v : FermionFock R, ∀ {S' : MayaState}, S' ∈ (B v).support →
      ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S')
    (hBA : ∀ v : FermionFock R, ∀ {S' : MayaState}, S' ∈ ((B - A) v).support →
      ∃ S ∈ v.support, mayaDeg S + d ≤ mayaDeg S')
    (r : ℕ) (v : FermionFock R) {S' : MayaState} (hS' : S' ∈ ((B ^ r - A ^ r) v).support) :
    ∃ S ∈ v.support, mayaDeg S + d ≤ mayaDeg S' := by
  induction r generalizing v S' with
  | zero => simp at hS'
  | succ r ih =>
    have hid : B ^ (r + 1) - A ^ (r + 1) = B ^ r * (B - A) + (B ^ r - A ^ r) * A := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [hid, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp] at hS'
    rcases mem_support_add_or hS' with h1 | h2
    · obtain ⟨S₁, hS₁, _⟩ := mem_support_pow_shift_ge hB r ((B - A) v) h1
      obtain ⟨S, hSv, _⟩ := hBA v hS₁; exact ⟨S, hSv, by omega⟩
    · obtain ⟨S₁, hS₁, _⟩ := ih (A v) h2
      obtain ⟨S, hSv, _⟩ := hA v hS₁; exact ⟨S, hSv, by omega⟩

private lemma mem_support_expTrunc_cutoff_diff {K : Type*} [Field K]
    {A B : Module.End K (FermionFock K)} {d M₀ M : ℕ}
    (hA : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (A v).support →
      ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S')
    (hB : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (B v).support →
      ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S')
    (hBA : ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ ((B - A) v).support →
      ∃ S ∈ v.support, mayaDeg S + d ≤ mayaDeg S')
    (hM : M₀ ≤ M) {S' : MayaState}
    (hS' : S' ∈ ((expTrunc K B M - expTrunc K A M₀) (fermVacuum K)).support) :
    min (M₀ + 1) d ≤ mayaDeg S' := by
  have hsplit : Finset.range (M + 1) = Finset.range (M₀ + 1) ∪ Finset.Ico (M₀ + 1) (M + 1) := by
    ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (M₀ + 1)) (Finset.Ico (M₀ + 1) (M + 1)) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hdiff : expTrunc K B M - expTrunc K A M₀ =
      (∑ r ∈ Finset.Ico (M₀ + 1) (M + 1), ((r.factorial : K)⁻¹) • B ^ r) +
        (∑ r ∈ Finset.range (M₀ + 1), ((r.factorial : K)⁻¹) • (B ^ r - A ^ r)) := by
    rw [expTrunc_def, expTrunc_def, hsplit, Finset.sum_union hdisj, add_sub_right_comm,
      ← Finset.sum_sub_distrib, add_comm]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ (smul_sub _ _ _).symm
  rw [hdiff, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply] at hS'
  rcases mem_support_add_or hS' with hhi | hlo
  · obtain ⟨r, hr, hrS⟩ := mem_support_finset_sum hhi
    rw [LinearMap.smul_apply] at hrS
    obtain ⟨S, hSvac, hdeg⟩ := mem_support_pow_shift_ge hB r (fermVacuum K)
      (Finsupp.support_smul hrS)
    rw [fermVacuum_def] at hSvac
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hSvac)
    rw [Finset.mem_Ico] at hr; rw [mayaDeg_vacuum, zero_add] at hdeg
    exact le_trans (min_le_left _ _) (le_trans hr.1 (by nlinarith))
  · obtain ⟨r, _, hrS⟩ := mem_support_finset_sum hlo
    rw [LinearMap.smul_apply] at hrS
    obtain ⟨S, hSvac, hdeg⟩ := mem_support_pow_sub_pow_ge hA hB hBA r (fermVacuum K)
      (Finsupp.support_smul hrS)
    rw [fermVacuum_def] at hSvac
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hSvac)
    rw [mayaDeg_vacuum, zero_add] at hdeg
    exact le_trans (min_le_right _ _) hdeg

lemma akpTrunc_mayaDeg_charge {R : Type*} [CommRing R] (aKP : ℕ → ℕ → R) (N : ℕ)
    (v : FermionFock R) {S' : MayaState} (hS' : S' ∈ (akpTrunc R aKP N v).support) :
    ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S' ∧ S'.charge = S.charge := by
  rw [akpTrunc_def, LinearMap.sum_apply] at hS'
  obtain ⟨m, _, hm⟩ := mem_support_finset_sum hS'
  rw [LinearMap.sum_apply] at hm
  obtain ⟨n, _, hn⟩ := mem_support_finset_sum hm
  rw [LinearMap.smul_apply, mul_apply_eq_comp] at hn
  obtain ⟨S₁, hS₁, _, _⟩ := fermCreate_mayaDeg_charge (Finsupp.support_smul hn)
  obtain ⟨S, hSv, _, _⟩ := fermAnnih_mayaDeg_charge hS₁
  exact ⟨S, hSv, by omega, by omega⟩

private lemma akpTrunc_sub_mayaDeg {K : Type*} [Field K] (aKP : ℕ → ℕ → K) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (v : FermionFock K) {S' : MayaState}
    (hS' : S' ∈ ((akpTrunc K aKP N₂ - akpTrunc K aKP N₁) v).support) :
    ∃ S ∈ v.support, mayaDeg S + (N₁ + 1) ≤ mayaDeg S' := by
  have hsub : akpTrunc K aKP N₂ - akpTrunc K aKP N₁ =
      ∑ p ∈ (Finset.range N₂ ×ˢ Finset.range N₂) \ (Finset.range N₁ ×ˢ Finset.range N₁),
        aKP p.2 p.1 • (fermCreate K (-(p.1 : ℤ) - 1) * fermAnnih K (p.2 : ℤ)) := by
    rw [akpTrunc_def, akpTrunc_def, ← Finset.sum_product', ← Finset.sum_product']
    exact (Finset.sum_sdiff_eq_sub
      (Finset.product_subset_product (Finset.range_mono hN) (Finset.range_mono hN))).symm
  rw [hsub, LinearMap.sum_apply] at hS'
  obtain ⟨p, hp, hpS⟩ := mem_support_finset_sum hS'
  simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_range] at hp
  rw [LinearMap.smul_apply, mul_apply_eq_comp] at hpS
  obtain ⟨S₁, hS₁, _, _⟩ := fermCreate_mayaDeg_charge (Finsupp.support_smul hpS)
  obtain ⟨S, hSv, _, _⟩ := fermAnnih_mayaDeg_charge hS₁
  exact ⟨S, hSv, by omega⟩

private lemma pairTrunc_mayaDeg {K : Type*} [Field K] (aBKP : ℕ → ℕ → K) (h00 : aBKP 0 0 = 0)
    (N : ℕ) (op : ℤ → ℤ → Module.End K (FermionFock K))
    (hop : ∀ m n : ℤ, ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (op m n v).support →
      ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + m + n)
    (v : FermionFock K) {S' : MayaState}
    (hS' : S' ∈ ((∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      aBKP n m • op (m : ℤ) (n : ℤ)) v).support) :
    ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S' := by
  rw [LinearMap.sum_apply] at hS'
  obtain ⟨m, _, hm⟩ := mem_support_finset_sum hS'
  rw [LinearMap.sum_apply] at hm
  obtain ⟨n, _, hn⟩ := mem_support_finset_sum hm
  by_cases hmn : m = 0 ∧ n = 0
  · rw [hmn.1, hmn.2, h00, zero_smul, LinearMap.zero_apply, Finsupp.support_zero] at hn
    exact absurd hn (Finset.notMem_empty _)
  · rw [LinearMap.smul_apply] at hn
    obtain ⟨S, hSv, _⟩ := hop m n v (Finsupp.support_smul hn); exact ⟨S, hSv, by omega⟩

private lemma pairTrunc_sub_mayaDeg {K : Type*} [Field K] (aBKP : ℕ → ℕ → K) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (op : ℤ → ℤ → Module.End K (FermionFock K))
    (hop : ∀ m n : ℤ, ∀ v : FermionFock K, ∀ {S' : MayaState}, S' ∈ (op m n v).support →
      ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + m + n)
    (v : FermionFock K) {S' : MayaState}
    (hS' : S' ∈ (((∑ m ∈ Finset.range N₂, ∑ n ∈ Finset.range N₂, aBKP n m • op (m : ℤ) (n : ℤ)) -
      (∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range N₁, aBKP n m • op (m : ℤ) (n : ℤ))) v).support) :
    ∃ S ∈ v.support, mayaDeg S + N₁ ≤ mayaDeg S' := by
  have hsub :
      (∑ m ∈ Finset.range N₂, ∑ n ∈ Finset.range N₂, aBKP n m • op (m : ℤ) (n : ℤ)) -
      (∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range N₁, aBKP n m • op (m : ℤ) (n : ℤ)) =
      ∑ p ∈ (Finset.range N₂ ×ˢ Finset.range N₂) \ (Finset.range N₁ ×ˢ Finset.range N₁),
        aBKP p.2 p.1 • op (p.1 : ℤ) (p.2 : ℤ) := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    exact (Finset.sum_sdiff_eq_sub
      (Finset.product_subset_product (Finset.range_mono hN) (Finset.range_mono hN))).symm
  rw [hsub, LinearMap.sum_apply] at hS'
  obtain ⟨p, hp, hpS⟩ := mem_support_finset_sum hS'
  simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_range] at hp
  rw [LinearMap.smul_apply] at hpS
  obtain ⟨S, hSv, _⟩ := hop p.1 p.2 v (Finsupp.support_smul hpS); exact ⟨S, hSv, by omega⟩

lemma abkpTrunc_mayaDeg {K : Type*} [Field K] (aBKP : ℕ → ℕ → K) (h00 : aBKP 0 0 = 0) (N : ℕ)
    (v : FermionFock K) {S' : MayaState} (hS' : S' ∈ (abkpTrunc K aBKP N v).support) :
    ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S' := by
  rw [abkpTrunc_def] at hS'
  exact pairTrunc_mayaDeg aBKP h00 N (phiPair K) (fun _ _ _ _ h ↦ phiPair_mayaDeg h) v hS'

lemma akpBkpDoubledTrunc_mayaDeg {K : Type*} [Field K] (aBKP : ℕ → ℕ → K) (h00 : aBKP 0 0 = 0)
    (N : ℕ) (v : FermionFock K) {S' : MayaState}
    (hS' : S' ∈ (akpBkpDoubledTrunc K aBKP N v).support) :
    ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S' := by
  rw [akpBkpDoubledTrunc_def] at hS'
  exact pairTrunc_mayaDeg aBKP h00 N (fun m n ↦ phiPair K m n + phiHatPair K m n)
    (fun m n w _ h ↦ by
      rw [LinearMap.add_apply] at h
      exact (mem_support_add_or h).elim phiPair_mayaDeg phiHatPair_mayaDeg) v hS'

private lemma cutoff_eq_of_mayaDeg {K : Type*} [Field K] (B : Module.End K (FermionFock K))
    (W : ℕ) (hB : ∀ v S', S' ∈ (B v).support → ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S - W)
    (T : ℕ → Module.End K (FermionFock K)) (d : ℕ)
    (hT : ∀ N v S', S' ∈ (T N v).support → ∃ S ∈ v.support, mayaDeg S + 1 ≤ mayaDeg S')
    (hTsub : ∀ {N₁ N₂}, N₁ ≤ N₂ → ∀ v S', S' ∈ ((T N₂ - T N₁) v).support →
      ∃ S ∈ v.support, mayaDeg S + (N₁ + d) ≤ mayaDeg S')
    {M₀ M N₀ N : ℕ} (hM₀ : W ≤ M₀) (hM : M₀ ≤ M) (hN₀ : W + 1 ≤ N₀ + d) (hN : N₀ ≤ N) :
    vacuumPairing K (B (expTrunc K (T N) M (fermVacuum K))) =
      vacuumPairing K (B (expTrunc K (T N₀) M₀ (fermVacuum K))) := by
  refine eq_of_sub_eq_zero ?_
  rw [← map_sub, ← map_sub]
  refine vacuumPairing_eq_zero_of_shift_sub hB fun S' hS' ↦ ?_
  have hlt := mem_support_expTrunc_cutoff_diff (hT N₀) (hT N) (fun v _ h ↦ hTsub hN v _ h) hM hS'
  omega

/-- Cutoff stability for `tauKP`. -/
theorem tauKP_cutoff_eq (K : Type*) [Field K] (aKP : ℕ → ℕ → K) (α : ℕ+ →₀ ℕ)
    {M N : ℕ} (hM : bosonWeight α ≤ M) (hN : bosonWeight α ≤ N) :
    vacuumPairing K (bosonMonomialOp K α
      (expTrunc K (akpTrunc K aKP N) M (fermVacuum K))) =
      MvPowerSeries.coeff α (tauKP K aKP) := by
  have h := fun {M' N'} hM' hN' ↦ cutoff_eq_of_mayaDeg (bosonMonomialOp K α) (bosonWeight α)
    (fun _ _ x ↦ bosonMonomialOp_mayaDeg x) (akpTrunc K aKP) 1
    (fun N v _ x ↦ (akpTrunc_mayaDeg_charge aKP N v x).imp fun S ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
    (fun h v _ x ↦ akpTrunc_sub_mayaDeg aKP h v x) (M₀ := bosonWeight α) (M := M')
    (N₀ := bosonWeight α) (N := N') le_rfl hM' le_rfl hN'
  rw [h hM hN, coeff_tauKP, h le_rfl (Nat.le_succ _)]

/-- Cutoff stability for `tauBKP`. -/
theorem tauBKP_cutoff_eq (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (h00 : aBKP 0 0 = 0)
    (α : ℕ+ →₀ ℕ) {M N : ℕ} (hM : bosonWeight α ≤ M) (hN : bosonWeight α + 1 ≤ N) :
    vacuumPairing K (bosonMonomialOpB K α
      (expTrunc K (abkpTrunc K aBKP N) M (fermVacuum K))) =
      vacuumPairing K (bosonMonomialOpB K α
        (expTrunc K (abkpTrunc K aBKP (bosonWeight α + 2)) (bosonWeight α) (fermVacuum K))) := by
  have h := fun {M' N'} hM' hN' ↦ cutoff_eq_of_mayaDeg (bosonMonomialOpB K α) (bosonWeight α)
    (fun _ _ x ↦ bosonMonomialOpB_mayaDeg x) (abkpTrunc K aBKP) 0 (abkpTrunc_mayaDeg aBKP h00)
    (fun h v _ x ↦ by
      rw [abkpTrunc_def, abkpTrunc_def] at x
      exact pairTrunc_sub_mayaDeg aBKP h (phiPair K) (fun _ _ _ _ y ↦ phiPair_mayaDeg y) v x)
    (M₀ := bosonWeight α) (M := M') (N₀ := bosonWeight α + 1) (N := N') le_rfl hM' le_rfl hN'
  have h2 := h (M' := bosonWeight α) (N' := bosonWeight α + 2) le_rfl (by omega)
  rw [h hM hN, ← h2]

/-- Cutoff stability for `tauKPDoubled`. -/
theorem tauKPDoubled_cutoff_eq (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (h00 : aBKP 0 0 = 0)
    (α : ℕ+ →₀ ℕ) {M N : ℕ} (hM : bosonWeight α ≤ M) (hN : bosonWeight α + 1 ≤ N) :
    vacuumPairing K (bosonMonomialOp K α
      (expTrunc K (akpBkpDoubledTrunc K aBKP N) M (fermVacuum K))) =
      MvPowerSeries.coeff α (tauKPDoubled K aBKP) := by
  have h := fun {M' N'} hM' hN' ↦ cutoff_eq_of_mayaDeg (bosonMonomialOp K α) (bosonWeight α)
    (fun _ _ x ↦ bosonMonomialOp_mayaDeg x) (akpBkpDoubledTrunc K aBKP) 0
    (akpBkpDoubledTrunc_mayaDeg aBKP h00)
    (fun h v _ x ↦ by
      rw [akpBkpDoubledTrunc_def, akpBkpDoubledTrunc_def] at x
      exact pairTrunc_sub_mayaDeg aBKP h (fun m n ↦ phiPair K m n + phiHatPair K m n)
        (fun m n w _ y ↦ by
          rw [LinearMap.add_apply] at y
          exact (mem_support_add_or y).elim phiPair_mayaDeg phiHatPair_mayaDeg) v x)
    (M₀ := bosonWeight α) (M := M') (N₀ := bosonWeight α + 1) (N := N') le_rfl hM' le_rfl hN'
  have h2 := h (M' := bosonWeight α) (N' := bosonWeight α + 2) le_rfl (by omega)
  rw [h hM hN, coeff_tauKPDoubled, ← h2]

end Grading

/-! ### Section 2: Neutral Free Fermion CAR and Vacuum Expectations -/

section NeutralCAR

private lemma fermMode_anticomm (R : Type*) [CommRing R] (σ₁ σ₂ : R) (m n : ℤ) :
    fermMode R σ₁ m * fermMode R σ₂ n + fermMode R σ₂ n * fermMode R σ₁ m =
      if m + n = 0 then ((σ₁ + σ₂) * (m.negOnePow : R)) • 1 else 0 := by
  have hcc := fermCreate_mul_fermCreate_add R (-m - 1) (-n - 1)
  have haa := fermAnnih_mul_fermAnnih_add R (m - 1) (n - 1)
  have hca1 := fermCreate_mul_fermAnnih_add R (-m - 1) (n - 1)
  have hca2 := fermCreate_mul_fermAnnih_add R (-n - 1) (m - 1)
  have h1 : (-m - 1 = n - 1) ↔ m + n = 0 := by omega
  have h2 : (-n - 1 = m - 1) ↔ m + n = 0 := by omega
  simp only [h1] at hca1; simp only [h2] at hca2
  have halg : ∀ (A B C D : Module.End R (FermionFock R)) (r s : R),
      (A + r • B) * (C + s • D) + (C + s • D) * (A + r • B) =
      (A * C + C * A) + (r * s) • (B * D + D * B) + s • (A * D + D * A) +
        r • (B * C + C * B) := fun A B C D r s ↦ by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, mul_comm s r]
    abel
  rw [fermMode, fermMode, halg, hcc, haa, smul_zero, add_zero, zero_add, hca1,
    add_comm (fermAnnih R _ * _), hca2]
  by_cases hmn : m + n = 0
  · have hn : n = -m := eq_neg_of_add_eq_zero_right hmn
    rw [ite_eq_left hmn, ite_eq_left hmn, hn, Int.negOnePow_neg, ← add_smul]; congr 1; ring
  · rw [ite_eq_right hmn, ite_eq_right hmn, smul_zero, smul_zero, add_zero]

private lemma fermMode_sq (R : Type*) [CommRing R] (σ : R) (m : ℤ) :
    fermMode R σ m ^ 2 = if m = 0 then σ • 1 else 0 := by
  have hcc : fermCreate R (-m - 1) * fermCreate R (-m - 1) = 0 := by
    rw [← sq]; exact fermCreate_sq R (-m - 1)
  have haa : fermAnnih R (m - 1) * fermAnnih R (m - 1) = 0 := by
    rw [← sq]; exact fermAnnih_sq R (m - 1)
  have hca := fermCreate_mul_fermAnnih_add R (-m - 1) (m - 1)
  simp only [show (-m - 1 = m - 1) ↔ m = 0 by omega] at hca
  have halg : ∀ (A B : Module.End R (FermionFock R)) (r : R),
      (A + r • B) ^ 2 = A * A + (r * r) • (B * B) + r • (A * B + B * A) := fun A B r ↦ by
    rw [sq]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]; abel
  rw [fermMode, halg, hcc, haa, smul_zero, add_zero, zero_add, hca]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm, ite_eq_right hm, smul_zero]

/-- Canonical anticommutation relation for `phi`. -/
theorem phi_mul_phi_add (R : Type*) [CommRing R] (sInv : R) (m n : ℤ) :
    phi R sInv m * phi R sInv n + phi R sInv n * phi R sInv m =
      if m + n = 0 then (2 * sInv ^ 2 * (m.negOnePow : R)) • 1 else 0 := by
  simp only [phi_eq_fermMode, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ← smul_add,
    fermMode_anticomm]
  split_ifs
  · rw [smul_smul]; congr 1; ring
  · exact smul_zero _

/-- Normalized neutral fermion CAR when `2 * sInv ^ 2 = 1`. -/
theorem phi_mul_phi_add_of_sq {R : Type*} [CommRing R] {sInv : R} (hs : 2 * sInv ^ 2 = 1)
    (m n : ℤ) :
    phi R sInv m * phi R sInv n + phi R sInv n * phi R sInv m =
      if m + n = 0 then (m.negOnePow : R) • 1 else 0 := by
  rw [phi_mul_phi_add, hs, one_mul]

/-- Canonical anticommutation relation for `phiHat`. -/
theorem phiHat_mul_phiHat_add (R : Type*) [CommRing R] {i : R} (sInv : R) (hi : i ^ 2 = -1)
    (m n : ℤ) :
    phiHat R i sInv m * phiHat R i sInv n + phiHat R i sInv n * phiHat R i sInv m =
      if m + n = 0 then (2 * sInv ^ 2 * (m.negOnePow : R)) • 1 else 0 := by
  simp only [phiHat_eq_fermMode, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ← smul_add,
    fermMode_anticomm]
  split_ifs
  · rw [smul_smul]; congr 1; linear_combination (sInv ^ 2 * (m.negOnePow : R) * (-2)) * hi
  · exact smul_zero _

/-- Neutral fermions `phi` and `phiHat` strictly anticommute. -/
theorem phi_mul_phiHat_add (R : Type*) [CommRing R] (i sInv : R) (m n : ℤ) :
    phi R sInv m * phiHat R i sInv n + phiHat R i sInv n * phi R sInv m = 0 := by
  simp only [phi_eq_fermMode, phiHat_eq_fermMode, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_comm (i * sInv) sInv, ← smul_add, fermMode_anticomm, add_neg_cancel, zero_mul, zero_smul,
    ite_self, smul_zero]

/-- Square of `phi`. -/
@[simp, grind =]
theorem phi_sq (R : Type*) [CommRing R] (sInv : R) (m : ℤ) :
    phi R sInv m ^ 2 = if m = 0 then (sInv ^ 2) • 1 else 0 := by
  rw [phi_eq_fermMode, sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ← sq, fermMode_sq]
  split_ifs
  · rw [one_smul]
  · exact smul_zero _

/-- Square of `phiHat`. -/
@[simp, grind =]
theorem phiHat_sq (R : Type*) [CommRing R] {i : R} (sInv : R) (hi : i ^ 2 = -1) (m : ℤ) :
    phiHat R i sInv m ^ 2 = if m = 0 then (sInv ^ 2) • 1 else 0 := by
  rw [phiHat_eq_fermMode, sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ← sq, fermMode_sq]
  split_ifs
  · rw [smul_smul]; congr 1; linear_combination (sInv ^ 2 * (-1)) * hi
  · exact smul_zero _

private lemma apply_vacuum_eq_zero_of_neg_shift {R : Type*} [CommRing R]
    {T : Module.End R (FermionFock R)} {d : ℤ} (hd : d < 0)
    (hT : ∀ {S' : MayaState}, S' ∈ (T (fermVacuum R)).support →
      ∃ S ∈ (fermVacuum R).support, (mayaDeg S' : ℤ) = mayaDeg S + d) :
    T (fermVacuum R) = 0 := by
  by_contra hne
  obtain ⟨S', hS'⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨S, hSvac, hdeg⟩ := hT hS'
  rw [fermVacuum_def] at hSvac
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hSvac)
  rw [mayaDeg_vacuum] at hdeg; omega

private lemma vacuumPairing_eq_zero_of_pos_shift {R : Type*} [CommRing R]
    {T : Module.End R (FermionFock R)} {v : FermionFock R} {d : ℤ} (hd : 0 < d)
    (hT : ∀ {S' : MayaState}, S' ∈ (T v).support →
      ∃ S ∈ v.support, (mayaDeg S' : ℤ) = mayaDeg S + d) :
    vacuumPairing R (T v) = 0 := by
  by_contra hne
  have hmem : MayaState.vacuum ∈ (T v).support := by
    rwa [Finsupp.mem_support_iff, ← vacuumPairing_def]
  obtain ⟨S, _, hdeg⟩ := hT hmem; rw [mayaDeg_vacuum] at hdeg; omega

/-- Negative modes of `phi` annihilate `fermVacuum`. -/
theorem phi_vacuum_of_neg (R : Type*) [CommRing R] (sInv : R) {m : ℤ} (hm : m < 0) :
    phi R sInv m (fermVacuum R) = 0 :=
  apply_vacuum_eq_zero_of_neg_shift hm fun h ↦ phi_mayaDeg h

/-- Negative modes of `phiHat` annihilate `fermVacuum`. -/
theorem phiHat_vacuum_of_neg (R : Type*) [CommRing R] (i sInv : R) {m : ℤ} (hm : m < 0) :
    phiHat R i sInv m (fermVacuum R) = 0 :=
  apply_vacuum_eq_zero_of_neg_shift hm fun h ↦ phiHat_mayaDeg h

/-- Positive modes of `phi` have vanishing `vacuumPairing`. -/
theorem vacuumPairing_phi_of_pos (R : Type*) [CommRing R] (sInv : R) {m : ℤ} (hm : 0 < m)
    (v : FermionFock R) : vacuumPairing R (phi R sInv m v) = 0 :=
  vacuumPairing_eq_zero_of_pos_shift hm fun h ↦ phi_mayaDeg h

/-- Positive modes of `phiHat` have vanishing `vacuumPairing`. -/
theorem vacuumPairing_phiHat_of_pos (R : Type*) [CommRing R] (i sInv : R) {m : ℤ} (hm : 0 < m)
    (v : FermionFock R) : vacuumPairing R (phiHat R i sInv m v) = 0 :=
  vacuumPairing_eq_zero_of_pos_shift hm fun h ↦ phiHat_mayaDeg h

lemma phi_mul_phi_eq_phiPair {K : Type*} [Field K] {sInv : K} (hs : 2 * sInv ^ 2 = 1)
    (m n : ℤ) : phi K sInv m * phi K sInv n = phiPair K m n := by
  have hs2 : sInv ^ 2 = (2⁻¹ : K) := eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at hs)
  rw [phi_eq_fermMode, phi_eq_fermMode, phiPair_eq_fermModePair, fermModePair, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← sq, hs2]

lemma phiHat_mul_phiHat_eq_phiHatPair {K : Type*} [Field K] {i sInv : K}
    (hi : i ^ 2 = -1) (hs : 2 * sInv ^ 2 = 1) (m n : ℤ) :
    phiHat K i sInv m * phiHat K i sInv n = phiHatPair K m n := by
  have hs2 : sInv ^ 2 = (2⁻¹ : K) := eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at hs)
  have his : (i * sInv) * (i * sInv) = -(2⁻¹ : K) := by
    calc (i * sInv) * (i * sInv) = i ^ 2 * sInv ^ 2 := by ring
      _ = -(2⁻¹ : K) := by rw [hi, hs2, neg_one_mul]
  rw [phiHat_eq_fermMode, phiHat_eq_fermMode, phiHatPair_eq_fermModePair, fermModePair,
    smul_mul_assoc, mul_smul_comm, smul_smul, his]

private lemma fermModePair_add_symm {R : Type*} [CommRing R] (σ c : R) (m n : ℤ) :
    fermModePair R σ c m n + fermModePair R σ c n m =
      if m + n = 0 then (c * (σ + σ) * (m.negOnePow : R)) • 1 else 0 := by
  rw [fermModePair, fermModePair, ← smul_add, fermMode_anticomm]
  split_ifs
  · rw [smul_smul]; congr 1; ring
  · exact smul_zero _

lemma phiPair_add_symm (K : Type*) [Field K] (m n : ℤ) :
    phiPair K m n + phiPair K n m =
      if m + n = 0 then ((2⁻¹ : K) * 2 * (m.negOnePow : K)) • 1 else 0 := by
  rw [phiPair_eq_fermModePair, phiPair_eq_fermModePair, fermModePair_add_symm]
  split_ifs
  · congr 2; ring
  · rfl

lemma phiHatPair_add_symm (K : Type*) [Field K] (m n : ℤ) :
    phiHatPair K m n + phiHatPair K n m =
      if m + n = 0 then ((2⁻¹ : K) * 2 * (m.negOnePow : K)) • 1 else 0 := by
  rw [phiHatPair_eq_fermModePair, phiHatPair_eq_fermModePair, fermModePair_add_symm]
  split_ifs
  · congr 2; ring
  · rfl

lemma phiPair_self_eq_zero (K : Type*) [Field K] {m : ℤ} (hm : m ≠ 0) : phiPair K m m = 0 := by
  rw [phiPair_eq_fermModePair, fermModePair, ← sq, fermMode_sq, ite_eq_right hm, smul_zero]

lemma phiHatPair_self_eq_zero (K : Type*) [Field K] {m : ℤ} (hm : m ≠ 0) :
    phiHatPair K m m = 0 := by
  rw [phiHatPair_eq_fermModePair, fermModePair, ← sq, fermMode_sq, ite_eq_right hm, smul_zero]

private lemma fermMode_single_eq_zero {R : Type*} [CommRing R] (σ : R) (S : MayaState) (c : R)
    {q : ℤ} (hq1 : (mayaBound S : ℤ) ≤ -q - 1) (hq2 : q - 1 < -(mayaBound S : ℤ)) :
    fermMode R σ q (Finsupp.single S c) = 0 := by
  rw [fermMode, LinearMap.add_apply, LinearMap.smul_apply, fermCreate_single, fermAnnih_single,
    ite_eq_right (by rw [occ_eq_true_of_mayaBound_le S hq1]; decide),
    ite_eq_right (by rw [occ_eq_false_of_lt_neg_mayaBound S hq2]; decide), smul_zero, add_zero]

private lemma fermModePair_single_eq_zero_of_outside {R : Type*} [CommRing R] (σ c₀ : R)
    {n : ℤ} (hn : n ≠ 0) (S : MayaState) (c : R) {j : ℤ}
    (hj : (mayaBound S + n.natAbs + 2 : ℕ) ≤ j ∨
      j < -((mayaBound S + n.natAbs + 2 : ℕ) : ℤ)) :
    fermModePair R σ c₀ j (-j - n) (Finsupp.single S c) = 0 := by
  rcases hj with hjhi | hjlo
  · rw [fermModePair, LinearMap.smul_apply, mul_apply_eq_comp,
      fermMode_single_eq_zero σ S c (by omega) (by omega), map_zero, smul_zero]
  · have hsum : fermModePair R σ c₀ j (-j - n) + fermModePair R σ c₀ (-j - n) j = 0 := by
      rw [fermModePair_add_symm, ite_eq_right (by omega)]
    rw [eq_neg_of_add_eq_zero_left hsum, LinearMap.neg_apply, fermModePair,
      LinearMap.smul_apply, mul_apply_eq_comp,
      fermMode_single_eq_zero σ S c (by omega) (by omega), map_zero, smul_zero, neg_zero]

private lemma hamMode_single_eq_sum_Ico {R : Type*} [CommRing R] (σ c₀ h : R) {n : ℤ} (hn : n ≠ 0)
    (S : MayaState) (c : R) {a b : ℤ}
    (ha : a ≤ -((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
    (hb : (mayaBound S + n.natAbs + 2 : ℕ) ≤ b) :
    hamMode R σ c₀ h n (Finsupp.single S c) =
      h • ∑ j ∈ Finset.Ico a b,
        ((j - 1).negOnePow : R) • fermModePair R σ c₀ j (-j - n) (Finsupp.single S c) := by
  rw [hamMode, Finsupp.linearCombination_single]
  let B := mayaBound S + n.natAbs + 2
  have hpull : c • h • ∑ j ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
      ((j - 1).negOnePow : R) • fermModePair R σ c₀ j (-j - n) (Finsupp.single S 1) =
      h • ∑ j ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
        ((j - 1).negOnePow : R) • fermModePair R σ c₀ j (-j - n) (Finsupp.single S c) := by
    rw [smul_comm, Finset.smul_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_comm, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hpull]; congr 1
  refine Finset.sum_subset (Finset.Ico_subset_Ico ha hb) fun j _ hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [fermModePair_single_eq_zero_of_outside σ c₀ hn S c (by omega), smul_zero]

private lemma hamMode_apply_eq_sum_Ico {R : Type*} [CommRing R] (σ c₀ h : R) {n : ℤ} (hn : n ≠ 0)
    (v : FermionFock R) {a b : ℤ}
    (ha : ∀ S ∈ v.support, a ≤ -((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
    (hb : ∀ S ∈ v.support, (mayaBound S + n.natAbs + 2 : ℕ) ≤ b) :
    hamMode R σ c₀ h n v =
      h • ∑ j ∈ Finset.Ico a b, ((j - 1).negOnePow : R) • fermModePair R σ c₀ j (-j - n) v := by
  conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  rw [Finset.sum_congr rfl fun S hS ↦ hamMode_single_eq_sum_Ico σ c₀ h hn S (v S) (ha S hS)
    (hb S hS), ← Finset.smul_sum, Finset.sum_comm]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.smul_sum, ← map_sum, ← Finsupp.sum, Finsupp.sum_single]

lemma hamiltonianB_single_eq_sum_Ico (K : Type*) [Field K] {n : ℤ} (hn : n ≠ 0)
    (S : MayaState) (c : K) {a b : ℤ}
    (ha : a ≤ -((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
    (hb : (mayaBound S + n.natAbs + 2 : ℕ) ≤ b) :
    hamiltonianB K n (Finsupp.single S c) =
      (2⁻¹ : K) • ∑ j ∈ Finset.Ico a b,
        ((j - 1).negOnePow : K) • phiPair K j (-j - n) (Finsupp.single S c) := by
  simp_rw [hamiltonianB_eq_hamMode, phiPair_eq_fermModePair]
  exact hamMode_single_eq_sum_Ico 1 (2⁻¹) (2⁻¹) hn S c ha hb

lemma hamiltonianBHat_single_eq_sum_Ico (K : Type*) [Field K] {n : ℤ} (hn : n ≠ 0)
    (S : MayaState) (c : K) {a b : ℤ}
    (ha : a ≤ -((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
    (hb : (mayaBound S + n.natAbs + 2 : ℕ) ≤ b) :
    hamiltonianBHat K n (Finsupp.single S c) =
      (2⁻¹ : K) • ∑ j ∈ Finset.Ico a b,
        ((j - 1).negOnePow : K) • phiHatPair K j (-j - n) (Finsupp.single S c) := by
  simp_rw [hamiltonianBHat_eq_hamMode, phiHatPair_eq_fermModePair]
  exact hamMode_single_eq_sum_Ico (-1) (-(2⁻¹)) (2⁻¹) hn S c ha hb

private lemma commute_fermModePair (R : Type*) [CommRing R] (c₁ c₂ : R) (m n p q : ℤ) :
    Commute (fermModePair R 1 c₁ m n) (fermModePair R (-1) c₂ p q) := by
  have hanti : ∀ a b : ℤ,
      fermMode R 1 a * fermMode R (-1) b = -(fermMode R (-1) b * fermMode R 1 a) := fun a b ↦ by
    have h := fermMode_anticomm R 1 (-1) a b
    rw [add_neg_cancel, zero_mul, zero_smul, ite_self] at h; exact eq_neg_of_add_eq_zero_left h
  have hcomm : (fermMode R 1 m * fermMode R 1 n) * (fermMode R (-1) p * fermMode R (-1) q) =
      (fermMode R (-1) p * fermMode R (-1) q) * (fermMode R 1 m * fermMode R 1 n) := by
    calc (fermMode R 1 m * fermMode R 1 n) * (fermMode R (-1) p * fermMode R (-1) q)
        = fermMode R 1 m * (fermMode R 1 n * fermMode R (-1) p) * fermMode R (-1) q := by
          simp only [mul_assoc]
      _ = -(fermMode R 1 m * (fermMode R (-1) p * fermMode R 1 n) * fermMode R (-1) q) := by
          rw [hanti n p]; simp only [mul_neg, neg_mul]
      _ = -((fermMode R 1 m * fermMode R (-1) p) * (fermMode R 1 n * fermMode R (-1) q)) := by
          simp only [mul_assoc]
      _ = -((-(fermMode R (-1) p * fermMode R 1 m)) * (-(fermMode R (-1) q * fermMode R 1 n))) := by
          rw [hanti m p, hanti n q]
      _ = -(fermMode R (-1) p * (fermMode R 1 m * fermMode R (-1) q) * fermMode R 1 n) := by
          simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = fermMode R (-1) p * (fermMode R (-1) q * fermMode R 1 m) * fermMode R 1 n := by
          rw [hanti m q]; simp only [mul_neg, neg_mul, neg_neg]
      _ = (fermMode R (-1) p * fermMode R (-1) q) * (fermMode R 1 m * fermMode R 1 n) := by
          simp only [mul_assoc]
  rw [commute_iff_eq, fermModePair, fermModePair, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_comm c₁ c₂, hcomm]

lemma commute_phiPair_phiHatPair (K : Type*) [Field K] (m n p q : ℤ) :
    Commute (phiPair K m n) (phiHatPair K p q) := by
  rw [phiPair_eq_fermModePair, phiHatPair_eq_fermModePair]
  exact commute_fermModePair K (2⁻¹) (-(2⁻¹)) m n p q

lemma hamiltonianB_apply_eq_sum_Ico {K : Type*} [Field K] {n : ℤ} (hn : n ≠ 0)
    (v : FermionFock K) {a b : ℤ}
    (ha : ∀ S ∈ v.support, a ≤ -((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
    (hb : ∀ S ∈ v.support, (mayaBound S + n.natAbs + 2 : ℕ) ≤ b) :
    hamiltonianB K n v =
      (2⁻¹ : K) • ∑ j ∈ Finset.Ico a b, ((j - 1).negOnePow : K) • phiPair K j (-j - n) v := by
  simp_rw [hamiltonianB_eq_hamMode, phiPair_eq_fermModePair]
  exact hamMode_apply_eq_sum_Ico 1 (2⁻¹) (2⁻¹) hn v ha hb

lemma hamiltonianBHat_apply_eq_sum_Ico {K : Type*} [Field K] {n : ℤ} (hn : n ≠ 0)
    (v : FermionFock K) {a b : ℤ}
    (ha : ∀ S ∈ v.support, a ≤ -((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
    (hb : ∀ S ∈ v.support, (mayaBound S + n.natAbs + 2 : ℕ) ≤ b) :
    hamiltonianBHat K n v =
      (2⁻¹ : K) • ∑ j ∈ Finset.Ico a b, ((j - 1).negOnePow : K) • phiHatPair K j (-j - n) v := by
  simp_rw [hamiltonianBHat_eq_hamMode, phiHatPair_eq_fermModePair]
  exact hamMode_apply_eq_sum_Ico (-1) (-(2⁻¹)) (2⁻¹) hn v ha hb

private lemma commute_hamMode_fermModePair {R : Type*} [CommRing R] (c₁ c₂ h : R) {k : ℤ}
    (hk : k ≠ 0) (p q : ℤ) :
    Commute (hamMode R 1 c₁ h k) (fermModePair R (-1) c₂ p q) := by
  rw [commute_iff_eq]; refine Finsupp.lhom_ext fun S c ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  let w := fermModePair R (-1) c₂ p q (Finsupp.single S c)
  let B : ℕ := max (mayaBound S) (w.support.sup mayaBound) + k.natAbs + 2
  have h1 : -((B : ℕ) : ℤ) ≤ -((mayaBound S + k.natAbs + 2 : ℕ) : ℤ) := by
    dsimp only [B]; omega
  have h2 : ((mayaBound S + k.natAbs + 2 : ℕ) : ℤ) ≤ (B : ℤ) := by dsimp only [B]; omega
  have hw1 : ∀ S' ∈ w.support, -((B : ℕ) : ℤ) ≤ -((mayaBound S' + k.natAbs + 2 : ℕ) : ℤ) :=
    fun S' hS' ↦ by dsimp only [B]; have := Finset.le_sup (f := mayaBound) hS'; omega
  have hw2 : ∀ S' ∈ w.support, ((mayaBound S' + k.natAbs + 2 : ℕ) : ℤ) ≤ (B : ℤ) :=
    fun S' hS' ↦ by dsimp only [B]; have := Finset.le_sup (f := mayaBound) hS'; omega
  rw [hamMode_apply_eq_sum_Ico 1 c₁ h hk w hw1 hw2,
    hamMode_single_eq_sum_Ico 1 c₁ h hk S c h1 h2, map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    (commute_fermModePair R c₁ c₂ j (-j - k) p q).eq]

private lemma commute_hamMode {R : Type*} [CommRing R] (c₁ c₂ h₁ h₂ : R) {j k : ℤ}
    (hj : j ≠ 0) (hk : k ≠ 0) :
    Commute (hamMode R 1 c₁ h₁ j) (hamMode R (-1) c₂ h₂ k) := by
  rw [commute_iff_eq]; refine Finsupp.lhom_ext fun S c ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  let w := hamMode R 1 c₁ h₁ j (Finsupp.single S c)
  let B : ℕ := max (mayaBound S) (w.support.sup mayaBound) + k.natAbs + 2
  have h1 : -((B : ℕ) : ℤ) ≤ -((mayaBound S + k.natAbs + 2 : ℕ) : ℤ) := by
    dsimp only [B]; omega
  have h2 : ((mayaBound S + k.natAbs + 2 : ℕ) : ℤ) ≤ (B : ℤ) := by dsimp only [B]; omega
  have hw1 : ∀ S' ∈ w.support, -((B : ℕ) : ℤ) ≤ -((mayaBound S' + k.natAbs + 2 : ℕ) : ℤ) :=
    fun S' hS' ↦ by dsimp only [B]; have := Finset.le_sup (f := mayaBound) hS'; omega
  have hw2 : ∀ S' ∈ w.support, ((mayaBound S' + k.natAbs + 2 : ℕ) : ℤ) ≤ (B : ℤ) :=
    fun S' hS' ↦ by dsimp only [B]; have := Finset.le_sup (f := mayaBound) hS'; omega
  rw [hamMode_apply_eq_sum_Ico (-1) c₂ h₂ hk w hw1 hw2,
    hamMode_single_eq_sum_Ico (-1) c₂ h₂ hk S c h1 h2, map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    (commute_hamMode_fermModePair c₁ c₂ h₁ hj r (-r - k)).eq]

lemma commute_hamiltonianB_phiHatPair (K : Type*) [Field K] {k : ℤ} (hk : k ≠ 0) (p q : ℤ) :
    Commute (hamiltonianB K k) (phiHatPair K p q) := by
  rw [hamiltonianB_eq_hamMode, phiHatPair_eq_fermModePair]
  exact commute_hamMode_fermModePair (2⁻¹) (-(2⁻¹)) (2⁻¹) hk p q

lemma commute_hamiltonianB_hamiltonianBHat (K : Type*) [Field K] {j k : ℤ}
    (hj : j ≠ 0) (hk : k ≠ 0) :
    Commute (hamiltonianB K j) (hamiltonianBHat K k) := by
  rw [hamiltonianB_eq_hamMode, hamiltonianBHat_eq_hamMode]
  exact commute_hamMode (2⁻¹) (-(2⁻¹)) (2⁻¹) (2⁻¹) hj hk

private lemma commute_fermJ_of_pos (R : Type*) [CommRing R] {j k : ℤ} (hj : 0 < j) (hk : 0 < k) :
    Commute (fermJ R j) (fermJ R k) := by
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, lie_fermJ, ite_eq_right (by omega)]

/-- Companion truncated Bogoliubov operator $\kappa(A^{BKP})$. -/
def abkpHatTrunc (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    Module.End K (FermionFock K) :=
  ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, aBKP n m • phiHatPair K (m : ℤ) (n : ℤ)

/-- Definitional unfolding of `abkpHatTrunc`. -/
lemma abkpHatTrunc_def (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    abkpHatTrunc K aBKP N =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, aBKP n m • phiHatPair K (m : ℤ) (n : ℤ) := by
  rfl

lemma akpBkpDoubledTrunc_eq_add (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    akpBkpDoubledTrunc K aBKP N = abkpTrunc K aBKP N + abkpHatTrunc K aBKP N := by
  rw [akpBkpDoubledTrunc_def, abkpTrunc_def, abkpHatTrunc_def]
  simp_rw [smul_add, Finset.sum_add_distrib]

lemma commute_abkpTrunc_abkpHatTrunc (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    Commute (abkpTrunc K aBKP N) (abkpHatTrunc K aBKP N) := by
  rw [abkpTrunc_def, abkpHatTrunc_def]
  refine Commute.sum_left _ _ _ fun m _ ↦ Commute.sum_left _ _ _ fun n _ ↦
    Commute.sum_right _ _ _ fun p _ ↦ Commute.sum_right _ _ _ fun q _ ↦ ?_
  exact ((commute_phiPair_phiHatPair K m n p q).smul_left _).smul_right _

end NeutralCAR

end Papers.arxiv_2506_00451

end
