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

public import Papers.arxiv_2506_00451.KPnPoint
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Connected Bosonic $n$-Point Functions for the KP Hierarchy

This module proves Zhou's connected bosonic $n$-point generating series formula for the KP
hierarchy (`Zhang_Type_B.tex` Theorem 2.1, `\eqref{nPFKP2}`, citing Zhou 2015a Theorem 5.3):

1. **Bogoliubov Propagators and Fermionic Wick Theorems**: defines `kpProp`, `kpRevProp`,
   `kpTimeProp`, and `kpNormEntry`, and proves the interleaved fermionic Wick theorem for
   `psiTilde` / `psiStarTilde` and Bogoliubov-conjugated `fermNormalPair`.
2. **Disconnected-to-Connected Bosonic Cumulants**: combines `det_submatrix_eq_sum_finpartition`
   with `formalExp_formalLog` to identify connected bosonic correlators of `logTauKP` with
   single-cycle mode sums and proves nonpositive-mode vanishing (plus the `n = 2` Gaussian term).
3. **Multivariate Laurent Series Generating Formula**: computes the `HahnSeries` expansions of
   `invSubExpansion`, `kpTwoPtCorrection`, and `hatAKP`, proves the cycle support bound, and proves
   `thm_nPFKP2_all` and `thm_nPFKP2`.

## Main declarations

* `Papers.«arxiv-2506.00451».kpProp`, `Papers.«arxiv-2506.00451».kpTimeProp`: two-point Bogoliubov
  fermion propagators.
* `Papers.«arxiv-2506.00451».vacuumPairing_prod_psiTilde_mul_psiStarTilde`: interleaved fermionic
  Wick theorem.
* `Papers.«arxiv-2506.00451».thm_nPFKP2_all`, `Papers.«arxiv-2506.00451».thm_nPFKP2`: Zhou's
  connected bosonic $n$-point generating series formula for `logTauKP`.

## Source correspondence

* `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Section 2.3
  (lines 365--390, `\eqref{nPFKP2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_00451

open LaurentSeries MvPowerSeries HahnSeries Equiv
open scoped Pointwise

/-! ### Section 1: Bogoliubov Propagators and Fermionic Wick Theorems -/

section Wick

/-- Forward two-point Bogoliubov propagator $\langle 0 \mid \tilde{\psi}_c \tilde{\psi}^*_l
\mid 0 \rangle$. -/
def kpProp (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (c l : ℤ) : K :=
  if 0 ≤ c then
    if 0 ≤ l then (if c = l then 1 else 0)
    else if c < (N : ℤ) ∧ -(N : ℤ) ≤ l then aKP c.toNat (-l - 1).toNat else 0
  else 0

/-- Definitional unfolding of `kpProp`. -/
lemma kpProp_def (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (c l : ℤ) :
    kpProp K aKP N c l =
      if 0 ≤ c then
        if 0 ≤ l then (if c = l then 1 else 0)
        else if c < (N : ℤ) ∧ -(N : ℤ) ≤ l then aKP c.toNat (-l - 1).toNat else 0
      else 0 := by rfl

/-- Reverse two-point Bogoliubov propagator $-\langle 0 \mid \tilde{\psi}^*_l \tilde{\psi}_c
\mid 0 \rangle$. -/
def kpRevProp (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (c l : ℤ) : K :=
  if 0 ≤ c then
    if 0 ≤ l then 0
    else if c < (N : ℤ) ∧ -(N : ℤ) ≤ l then aKP c.toNat (-l - 1).toNat else 0
  else if l < 0 then (if c = l then -1 else 0) else 0

/-- Time-ordered two-point Bogoliubov propagator (`kpRevProp` when `hgt = true`, `kpProp` when
`hgt = false`). -/
def kpTimeProp (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (hgt : Bool) (c l : ℤ) : K :=
  if hgt then kpRevProp K aKP N c l else kpProp K aKP N c l

/-- Definitional unfolding of `kpTimeProp`. -/
lemma kpTimeProp_def (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (hgt : Bool) (c l : ℤ) :
    kpTimeProp K aKP N hgt c l = if hgt then kpRevProp K aKP N c l else kpProp K aKP N c l := by
  rfl

private lemma kpProp_sub_kpRevProp {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (c l : ℤ) :
    kpProp K aKP N c l - kpRevProp K aKP N c l = if c = l then 1 else 0 := by
  dsimp only [kpProp, kpRevProp]; split_ifs <;> first | (ring; done) | (exfalso; omega)

private lemma vacuumPairing_psiTilde_apply {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ)
    (c : ℤ) (v : FermionFock K) :
    vacuumPairing K (psiTilde K aKP N c v) =
      if 0 ≤ c then vacuumPairing K (fermCreate K c v) else 0 := by
  rw [psiTilde_def]
  by_cases hc : 0 ≤ c
  · rw [ite_eq_left hc]
    by_cases hN : c < (N : ℤ)
    · rw [ite_eq_left ⟨hc, hN⟩, LinearMap.sub_apply, map_sub, LinearMap.sum_apply, map_sum,
        Finset.sum_eq_zero fun m _ ↦ by
          rw [LinearMap.smul_apply, map_smul,
            vacuumPairing_fermCreate_eq_zero_of_lt_zero K (by omega), smul_zero], sub_zero]
    · rw [ite_eq_right (fun h ↦ hN h.2)]
  · rw [ite_eq_right (fun h ↦ hc h.1), ite_eq_right hc]
    exact vacuumPairing_fermCreate_eq_zero_of_lt_zero K (not_le.mp hc) v

private lemma fermCreate_mul_psiTilde {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ)
    (k c : ℤ) :
    fermCreate K k * psiTilde K aKP N c = -(psiTilde K aKP N c * fermCreate K k) := by
  have hcc : ∀ x : ℤ, fermCreate K k * fermCreate K x = -(fermCreate K x * fermCreate K k) :=
    fun x ↦ eq_neg_of_add_eq_zero_left (fermCreate_mul_fermCreate_add K k x)
  rw [psiTilde_def]; split_ifs
  · rw [mul_sub, sub_mul, hcc c, Finset.mul_sum, Finset.sum_mul, neg_sub]
    simp_rw [mul_smul_comm, smul_mul_assoc, hcc, smul_neg, Finset.sum_neg_distrib]; abel
  · exact hcc c

private lemma fermCreate_mul_psiStarTilde_of_nonneg {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K)
    (N : ℕ) {k : ℤ} (hk : 0 ≤ k) (l : ℤ) :
    fermCreate K k * psiStarTilde K aKP N l =
      kpProp K aKP N k l • 1 - psiStarTilde K aKP N l * fermCreate K k := by
  have hca : ∀ x : ℤ, fermCreate K k * fermAnnih K x =
      (if k = x then (1 : K) else 0) • 1 - fermAnnih K x * fermCreate K k := fun x ↦ by
    have h := eq_sub_of_add_eq (fermCreate_mul_fermAnnih_add K k x)
    split_ifs at h ⊢ <;> simpa using h
  rw [psiStarTilde_def, kpProp_def, ite_eq_left hk]
  by_cases hl : -(N : ℤ) ≤ l ∧ l < 0
  · rw [ite_eq_left hl, ite_eq_right (by omega : ¬ 0 ≤ l), mul_add, add_mul, hca l,
      ite_eq_right (by omega : ¬ k = l), zero_smul, zero_sub, Finset.mul_sum, Finset.sum_mul]
    simp_rw [mul_smul_comm, smul_mul_assoc, hca, smul_sub, Finset.sum_sub_distrib, smul_smul,
      ← Finset.sum_smul]
    have hsum : (∑ n ∈ Finset.range N, aKP n (-l - 1).toNat * if k = (n : ℤ) then 1 else 0) =
        if k < (N : ℤ) then aKP k.toNat (-l - 1).toNat else 0 := by
      by_cases hkN : k < (N : ℤ)
      · rw [ite_eq_left hkN, Finset.sum_eq_single k.toNat]
        · rw [ite_eq_left (by omega), mul_one]
        · exact fun n _ hne ↦ by rw [ite_eq_right (by omega), mul_zero]
        · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hkN]
        exact Finset.sum_eq_zero fun n hn ↦ by
          rw [Finset.mem_range] at hn; rw [ite_eq_right (by omega), mul_zero]
    rw [hsum]; simp only [hl.1, and_true]; abel
  · rw [ite_eq_right hl, hca l]
    by_cases hl0 : 0 ≤ l
    · rw [ite_eq_left hl0]
    · rw [ite_eq_right hl0, ite_eq_right (by omega : ¬ k = l),
        ite_eq_right (fun h ↦ hl ⟨h.2, not_le.mp hl0⟩)]

private def tildePairOp (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (rev : Bool)
    (c l : ℤ) : Module.End K (FermionFock K) :=
  if rev then -(psiStarTilde K aKP N l * psiTilde K aKP N c)
  else psiTilde K aKP N c * psiStarTilde K aKP N l

private lemma tildePairOp_eq_sub {K : Type*} [Field K] [CharZero K] (aKP : ℕ → ℕ → K) (N : ℕ)
    (rev : Bool) (c l : ℤ) :
    tildePairOp K aKP N rev c l =
      psiTilde K aKP N c * psiStarTilde K aKP N l - (if rev ∧ c = l then (1 : K) else 0) • 1 := by
  cases rev
  · simp [tildePairOp]
  · have h := eq_sub_of_add_eq' (psiTilde_mul_psiStarTilde_add K aKP N c l)
    change -(psiStarTilde K aKP N l * psiTilde K aKP N c) = _
    rw [h, neg_sub]; by_cases hcl : c = l <;> simp [hcl]

private lemma commute_smul_one {K : Type*} [CommRing K] (a : K)
    (x : Module.End K (FermionFock K)) :
    Commute (a • (1 : Module.End K (FermionFock K))) x := by
  rw [commute_iff_eq, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

private lemma det_sub_diag_entry {K : Type*} [CommRing K] {m : ℕ}
    (M₁ M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (r : Fin (m + 1)) (δ : K)
    (hrr : M₁ r r = M₂ r r - δ) (hoff : ∀ i j, i ≠ r ∨ j ≠ r → M₁ i j = M₂ i j) :
    M₁.det = M₂.det - δ * (M₂.submatrix r.succAbove r.succAbove).det := by
  have hsub : ∀ j : Fin (m + 1),
      M₁.submatrix r.succAbove j.succAbove = M₂.submatrix r.succAbove j.succAbove :=
    fun j ↦ Matrix.ext fun a _ ↦ hoff _ _ (Or.inl (Fin.succAbove_ne r a))
  rw [Matrix.det_succ_row M₁ r, Matrix.det_succ_row M₂ r,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase _ (fun j : Fin (m + 1) ↦ _) (Finset.mem_univ r),
    Finset.sum_congr rfl fun j hj ↦ by
      rw [hoff r j (Or.inr (Finset.ne_of_mem_erase hj)), hsub j],
    hsub r, show (-1 : K) ^ ((r : ℕ) + (r : ℕ)) = 1 by rw [← two_mul, pow_mul]; norm_num,
    one_mul, one_mul, hrr]; ring

private lemma list_prod_sub_at {R : Type*} [Ring R] {m : ℕ} (f g : Fin (m + 1) → R)
    (r : Fin (m + 1)) (δ : R) (hZ : ∀ x, Commute δ x)
    (hr : f r = g r - δ) (hne : ∀ i, i ≠ r → f i = g i) :
    ((List.finRange (m + 1)).map f).prod =
      ((List.finRange (m + 1)).map g).prod -
        δ * ((List.finRange m).map (g ∘ r.succAbove)).prod := by
  induction m with
  | zero =>
    obtain rfl : r = 0 := Fin.eq_zero r
    change [f 0].prod = [g 0].prod - δ * [].prod; simp [hr]
  | succ m ih =>
    cases r using Fin.cases with
    | zero =>
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hr,
        sub_mul]
      congr 2 <;> simp only [List.map_map, Function.comp_def, Fin.succAbove_zero] <;>
        exact congrArg List.prod (List.map_congr_left fun i _ ↦ hne i.succ (Fin.succ_ne_zero i))
    | succ r' =>
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        hne 0 (Fin.succ_ne_zero r').symm, List.map_map, List.map_map,
        ih (f ∘ Fin.succ) (g ∘ Fin.succ) r' hr (fun i hi ↦ hne i.succ (Fin.succ_inj.ne.mpr hi)),
        mul_sub, ← mul_assoc (g 0) δ, ← (hZ (g 0)).eq, mul_assoc δ (g 0),
        List.finRange_succ, List.map_cons, List.prod_cons]
      simp [Function.comp_def]

private lemma fermCreate_interleaved_vacuum {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ)
    {k : ℤ} (hk : 0 ≤ k) :
    ∀ (m : ℕ) (c : Fin m → ℤ) (l : Fin (m + 1) → ℤ),
      (fermCreate K k * (psiStarTilde K aKP N (l 0) *
          ((List.finRange m).map fun r ↦
            psiTilde K aKP N (c r) * psiStarTilde K aKP N (l r.succ)).prod))
        (fermVacuum K) =
        ∑ j : Fin (m + 1), ((-1 : K) ^ (j : ℕ) * kpProp K aKP N k (l j)) •
          (((List.finRange m).map fun r : Fin m ↦
            tildePairOp K aKP N (decide (r.1 < j.1)) (c r) (l (j.succAbove r))).prod
            (fermVacuum K))
  | 0, _, l => by
    simp [fermCreate_mul_psiStarTilde_of_nonneg aKP N hk, fermCreate_vacuum_of_nonneg K hk]
  | m + 1, c, l => by
    let P := ((List.finRange m).map
      ((fun r : Fin (m + 1) ↦ psiTilde K aKP N (c r) * psiStarTilde K aKP N (l r.succ)) ∘
        Fin.succ)).prod
    have hhead : fermCreate K k *
        (psiStarTilde K aKP N (l 0) * (psiTilde K aKP N (c 0) * psiStarTilde K aKP N (l 1) * P)) =
        kpProp K aKP N k (l 0) • (psiTilde K aKP N (c 0) * psiStarTilde K aKP N (l 1) * P) +
          ((-1 : K) • tildePairOp K aKP N true (c 0) (l 0)) *
            (fermCreate K k * (psiStarTilde K aKP N (l 1) * P)) := by
      calc _ = (fermCreate K k * psiStarTilde K aKP N (l 0)) *
              (psiTilde K aKP N (c 0) * (psiStarTilde K aKP N (l 1) * P)) := by
              simp only [mul_assoc]
        _ = kpProp K aKP N k (l 0) •
              (psiTilde K aKP N (c 0) * (psiStarTilde K aKP N (l 1) * P)) -
            psiStarTilde K aKP N (l 0) * ((fermCreate K k * psiTilde K aKP N (c 0)) *
              (psiStarTilde K aKP N (l 1) * P)) := by
            rw [fermCreate_mul_psiStarTilde_of_nonneg aKP N hk (l 0), sub_mul, smul_mul_assoc,
              one_mul]; simp only [mul_assoc]
        _ = _ := by
            rw [fermCreate_mul_psiTilde aKP N k (c 0), neg_mul, mul_neg, sub_neg_eq_add]
            dsimp only [tildePairOp]; simp [mul_assoc]
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    change (fermCreate K k *
      (psiStarTilde K aKP N (l 0) * (psiTilde K aKP N (c 0) * psiStarTilde K aKP N (l 1) * P)))
      (fermVacuum K) = _
    rw [hhead, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp ((-1 : K) • _)]
    have hih := fermCreate_interleaved_vacuum aKP N hk m (c ∘ Fin.succ) (l ∘ Fin.succ)
    dsimp only [P]; simp only [Function.comp_def] at hih ⊢
    rw [show l (Fin.succ 0) = l 1 from rfl] at *
    rw [hih, map_sum]; conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul, List.map_cons, List.prod_cons, List.map_map,
        Function.comp_def, tildePairOp, Nat.not_lt_zero, decide_false,
        Bool.false_eq_true, ↓reduceIte, Fin.succAbove_zero, show l (Fin.succ 0) = l 1 from rfl]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp, smul_smul, Fin.val_succ, pow_succ]
      congr 1
      · ring
      · rw [List.map_cons, List.prod_cons, List.map_map]
        simp only [Function.comp_def, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, decide_true,
          Nat.succ_lt_succ_iff, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

private lemma vacuumPairing_prod_psiTilde_sub_smul {K : Type*} [Field K] [CharZero K]
    (aKP : ℕ → ℕ → K) (N : ℕ) :
    ∀ (m : ℕ) (δ : Fin m → K) (c l : Fin m → ℤ),
      vacuumPairing K
        (((List.finRange m).map fun r ↦
          psiTilde K aKP N (c r) * psiStarTilde K aKP N (l r) - δ r • 1).prod (fermVacuum K)) =
        (Matrix.of fun i j : Fin m ↦
          kpTimeProp K aKP N (decide (j < i)) (c i) (l j) - if i = j then δ i else 0).det
  | 0, _, _, _ => by simp
  | m + 1, δ, c, l => by
    classical
    suffices hcnt : ∀ (cnt : ℕ) (δ : Fin (m + 1) → K),
        (Finset.univ.filter fun r ↦ δ r ≠ 0).card = cnt →
        ∀ c l : Fin (m + 1) → ℤ,
          vacuumPairing K
            (((List.finRange (m + 1)).map fun r ↦
              psiTilde K aKP N (c r) * psiStarTilde K aKP N (l r) - δ r • 1).prod (fermVacuum K)) =
            (Matrix.of fun i j : Fin (m + 1) ↦
              kpTimeProp K aKP N (decide (j < i)) (c i) (l j) - if i = j then δ i else 0).det from
      hcnt _ δ rfl c l
    intro cnt; induction cnt with
    | zero =>
      intro δ hcard c l
      have hzero : ∀ r, δ r = 0 := fun r ↦ by
        by_contra hne
        have hmem : r ∈ Finset.univ.filter (fun x ↦ δ x ≠ 0) := by simp [hne]
        rw [Finset.card_eq_zero.mp hcard] at hmem; exact Finset.notMem_empty r hmem
      simp_rw [hzero, zero_smul, sub_zero, ite_self, sub_zero]
      let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
        Matrix.of fun i j ↦ kpTimeProp K aKP N (decide (j < i)) (c i) (l j)
      change _ = A.det; rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      simp only [Function.comp_def]
      rw [mul_assoc, mul_apply_eq_comp (psiTilde K aKP N (c 0)), vacuumPairing_psiTilde_apply]
      by_cases hc0 : 0 ≤ c 0
      · rw [ite_eq_left hc0, ← mul_apply_eq_comp (fermCreate K (c 0)),
          fermCreate_interleaved_vacuum aKP N hc0 m (fun r ↦ c r.succ) l, map_sum,
          Matrix.det_succ_row_zero A]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [tildePairOp_eq_sub]
        rw [map_smul, smul_eq_mul, vacuumPairing_prod_psiTilde_sub_smul aKP N m
          (fun r ↦ if decide (r.1 < j.1) = true ∧ c r.succ = l (j.succAbove r) then 1 else 0)
          (fun r ↦ c r.succ) (fun r ↦ l (j.succAbove r))]
        have hminor : (Matrix.of fun a b : Fin m ↦
              kpTimeProp K aKP N (decide (b < a)) (c a.succ) (l (j.succAbove b)) -
                if a = b then
                  if decide (a.1 < j.1) = true ∧ c a.succ = l (j.succAbove a) then 1 else 0
                else 0) = A.submatrix Fin.succ j.succAbove := by
          ext a b
          simp only [A, Matrix.submatrix_apply, Matrix.of_apply, decide_eq_true_eq]
          rcases lt_trichotomy b a with hlt | hab | hgt
          · have h1 : j.succAbove b < a.succ := by
              simp only [Fin.lt_def, Fin.val_succ, Fin.succAbove] at hlt ⊢
              split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
            simp [hlt, hlt.ne', h1]
          · subst hab
            simp only [lt_self_iff_false, decide_false, ↓reduceIte, kpTimeProp_def,
              Bool.false_eq_true]
            have h1 : (j.succAbove b < b.succ) ↔ b.1 < j.1 := by
              simp only [Fin.lt_def, Fin.val_succ, Fin.succAbove]
              split_ifs with hbj <;> rw [Fin.val_castSucc] at hbj <;>
                simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
            by_cases hbj : b.1 < j.1
            · have hd : decide (j.succAbove b < b.succ) = true := decide_eq_true (h1.mpr hbj)
              rw [hd]; simp only [↓reduceIte]
              have hsub := kpProp_sub_kpRevProp aKP N (c b.succ) (l (j.succAbove b))
              by_cases hcl : c b.succ = l (j.succAbove b) <;>
                simp only [hbj, hcl, and_self, and_false, ↓reduceIte] at hsub ⊢ <;>
                linear_combination hsub
            · rw [decide_eq_false (mt h1.mp hbj)]; simp [hbj]
          · have h1 : ¬ j.succAbove b < a.succ := by
              simp only [Fin.lt_def, Fin.val_succ, Fin.succAbove] at hgt ⊢
              split_ifs with hbj
              · rw [Fin.val_castSucc] at hbj; simp only [Fin.val_castSucc]; omega
              · simp only [Fin.val_succ]; omega
            simp [h1, asymm hgt, hgt.ne]
        rw [hminor]; simp [A, kpTimeProp_def]
      · rw [ite_eq_right hc0, Matrix.det_succ_row_zero A]
        exact (Finset.sum_eq_zero fun j _ ↦ by simp [A, kpTimeProp_def, kpProp_def, hc0]).symm
    | succ cnt ih_cnt =>
      intro δ hcard c l
      obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter fun x ↦ δ x ≠ 0).card)
      have hr : δ r ≠ 0 := (Finset.mem_filter.mp hr_mem).2
      let δ' : Fin (m + 1) → K := Function.update δ r 0
      have hcard' : (Finset.univ.filter fun x ↦ δ' x ≠ 0).card = cnt := by
        have hfeq : (Finset.univ.filter fun x ↦ δ' x ≠ 0) =
            (Finset.univ.filter fun x ↦ δ x ≠ 0).erase r := by
          ext x; by_cases hxr : x = r <;> simp [δ', hxr, hr]
        rw [hfeq, Finset.card_erase_of_mem hr_mem, hcard, Nat.add_sub_cancel]
      have hop := list_prod_sub_at
        (fun i ↦ psiTilde K aKP N (c i) * psiStarTilde K aKP N (l i) - δ i • 1)
        (fun i ↦ psiTilde K aKP N (c i) * psiStarTilde K aKP N (l i) - δ' i • 1)
        r (δ r • 1) (fun x ↦ commute_smul_one _ x) (by simp [δ']) (fun i hi ↦ by simp [δ', hi])
      rw [hop, LinearMap.sub_apply, map_sub, smul_mul_assoc, one_mul, LinearMap.smul_apply,
        map_smul, smul_eq_mul, ih_cnt δ' hcard' c l]
      simp only [Function.comp_def]
      rw [vacuumPairing_prod_psiTilde_sub_smul aKP N m (fun i ↦ δ' (r.succAbove i))
        (fun i ↦ c (r.succAbove i)) (fun i ↦ l (r.succAbove i))]
      have hdet := det_sub_diag_entry
        (Matrix.of fun i j : Fin (m + 1) ↦
          kpTimeProp K aKP N (decide (j < i)) (c i) (l j) - if i = j then δ i else 0)
        (Matrix.of fun i j : Fin (m + 1) ↦
          kpTimeProp K aKP N (decide (j < i)) (c i) (l j) - if i = j then δ' i else 0)
        r (δ r) (by simp [δ'])
        (fun i j hij ↦ by
          simp only [Matrix.of_apply]
          by_cases heq : i = j
          · subst heq; simp [δ', hij.elim id id]
          · simp [heq])
      rw [hdet]; congr 2; congr 1; ext a b
      simp [Matrix.submatrix_apply, Fin.succAbove_lt_succAbove_iff, r.succAbove_right_inj]

/-- Interleaved fermionic Wick theorem for `psiTilde` and `psiStarTilde`:
$\langle 0 \mid \prod_{r=0}^{m-1} (\tilde{\psi}_{c_r}\tilde{\psi}^*_{l_r}) \mid 0 \rangle =
\det(\mathrm{kpTimeProp}(\mathbf{1}_{j < i}, c_i, l_j))$. -/
theorem vacuumPairing_prod_psiTilde_mul_psiStarTilde (K : Type*) [Field K] [CharZero K]
    (aKP : ℕ → ℕ → K) (N : ℕ) {m : ℕ} (c l : Fin m → ℤ) :
    vacuumPairing K
      (((List.finRange m).map fun r ↦
        psiTilde K aKP N (c r) * psiStarTilde K aKP N (l r)).prod (fermVacuum K)) =
      (Matrix.of fun i j : Fin m ↦ kpTimeProp K aKP N (decide (j < i)) (c i) (l j)).det := by
  simpa using vacuumPairing_prod_psiTilde_sub_smul aKP N m (fun _ ↦ 0) c l

/-- Matrix entry for Wick contractions of normal-ordered pairs `:ψ_c ψ*_l:` conjugated by
`expTrunc`. -/
def kpNormEntry (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) (hgt hdiag : Bool)
    (c l : ℤ) : K :=
  kpTimeProp K aKP N hgt c l - if hdiag ∧ c = l ∧ 0 ≤ l then 1 else 0

private lemma vacuumPairing_prod_fermNormalPair_expTrunc {K : Type*} [Field K] [CharZero K]
    (aKP : ℕ → ℕ → K) {N M : ℕ} (hNM : N ≤ M) {m : ℕ} (c l : Fin m → ℤ) :
    vacuumPairing K
      ((((List.finRange m).map fun r ↦ fermNormalPair K (c r) (l r)).prod *
          expTrunc K (akpTrunc K aKP N) M) (fermVacuum K)) =
      (Matrix.of fun i j : Fin m ↦
        kpNormEntry K aKP N (decide (j < i)) (decide (i = j)) (c i) (l j)).det := by
  have hconj : ∀ lOps : List (Module.End K (FermionFock K)),
      expTrunc K (-akpTrunc K aKP N) M * lOps.prod * expTrunc K (akpTrunc K aKP N) M =
        (lOps.map fun X ↦
          expTrunc K (-akpTrunc K aKP N) M * X * expTrunc K (akpTrunc K aKP N) M).prod := by
    intro lOps; induction lOps with
    | nil => simp [expTrunc_neg_mul_expTrunc K aKP hNM]
    | cons X tail ih =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, ← ih]
      calc expTrunc K (-akpTrunc K aKP N) M * (X * tail.prod) * expTrunc K (akpTrunc K aKP N) M
          = expTrunc K (-akpTrunc K aKP N) M * X *
              (expTrunc K (akpTrunc K aKP N) M * expTrunc K (-akpTrunc K aKP N) M) *
              tail.prod * expTrunc K (akpTrunc K aKP N) M := by
            rw [expTrunc_mul_expTrunc_neg K aKP hNM, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
  rw [← vacuumPairing_expTrunc_neg_akpTrunc K aKP N M, ← mul_apply_eq_comp, ← mul_assoc, hconj,
    List.map_map]
  simp only [Function.comp_def, expTrunc_neg_mul_fermNormalPair_mul_expTrunc K aKP hNM]
  rw [vacuumPairing_prod_psiTilde_sub_smul]; congr 1; ext i j
  by_cases hij : i = j <;> simp [kpNormEntry, hij]

end Wick

/-! ### Section 2: Disconnected-to-Connected Bosonic Cumulants -/

section Cumulants

private lemma sigma_part_val_eq {n : ℕ} {S : Finset (Fin n)} {P : Finpartition S}
    {B₁ B₂ : P.parts} (h : B₁ = B₂) (v : Fin n) (hv₁ : v ∈ B₁.1) (hv₂ : v ∈ B₂.1) :
    (⟨B₁, ⟨v, hv₁⟩⟩ : Σ C : P.parts, C.1) = ⟨B₂, ⟨v, hv₂⟩⟩ := by subst h; rfl

private def kpDiscCorr (K : Type*) [Field K] (aKP : ℕ → ℕ → K) {n : ℕ} (m : Fin n → ℤ)
    (N M : ℕ) (S : Finset (Fin n)) : K :=
  vacuumPairing K
    ((((S.sort (· ≤ ·)).map fun r ↦ fermJ K (m r)).prod *
        expTrunc K (akpTrunc K aKP N) M) (fermVacuum K))

private def kpCycleBlock (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) {n : ℕ} (m : Fin n → ℤ)
    (N L : ℕ) (B : Finset (Fin n)) : K :=
  (-1 : K) ^ (B.card - 1) *
    ∑ τ : {τ : Perm B // ∀ x y : B, τ.SameCycle x y},
      ∑ b : B → Finset.Ico (-(L : ℤ)) (L : ℤ),
        ∏ i : B,
          kpNormEntry K aKP N (decide ((τ.1 i).1 < i.1)) (decide (i = τ.1 i))
            ((b i : ℤ) + m i.1) (b (τ.1 i) : ℤ)

private lemma exists_cutoff_kpDiscCorr_eq_sum_finpartition {K : Type*} [Field K] [CharZero K]
    (aKP : ℕ → ℕ → K) {n : ℕ} (m : Fin n → ℤ) {N M : ℕ} (hNM : N ≤ M) :
    ∃ L₀ : ℕ, N ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ S : Finset (Fin n),
      kpDiscCorr K aKP m N M S =
        ∑ P : Finpartition S, ∏ B ∈ P.parts, kpCycleBlock K aKP m N L B := by
  obtain ⟨L₀, hNL₀, hL₀⟩ := exists_cutoff_fermJ_sort_eq_sum_fermNormalPair K aKP m N M
  refine ⟨L₀, hNL₀, fun L hL S ↦ ?_⟩
  let I := Finset.Ico (-(L : ℤ)) (L : ℤ)
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  rw [kpDiscCorr, hL₀ L hL S, map_sum]
  simp_rw [vacuumPairing_prod_fermNormalPair_expTrunc aKP hNM]
  let eArr : (S → I) ≃ (Fin S.card → I) := e.toEquiv.symm.arrowCongr (Equiv.refl I)
  rw [← eArr.sum_comp]
  have hreindex : ∀ b : S → I,
      (Matrix.of fun i j : Fin S.card ↦
        kpNormEntry K aKP N (decide (j < i)) (decide (i = j))
          ((eArr b i : ℤ) + m (S.orderEmbOfFin rfl i)) (eArr b j : ℤ)).det =
      (Matrix.of fun x y : S ↦
        kpNormEntry K aKP N (decide (y.1 < x.1)) (decide (x = y))
          ((b x : ℤ) + m x.1) (b y : ℤ)).det := fun b ↦ by
    let A : Matrix S S K := Matrix.of fun x y : S ↦
      kpNormEntry K aKP N (decide (y.1 < x.1)) (decide (x = y)) ((b x : ℤ) + m x.1) (b y : ℤ)
    have hsub : (Matrix.of fun i j : Fin S.card ↦
        kpNormEntry K aKP N (decide (j < i)) (decide (i = j))
          ((eArr b i : ℤ) + m (S.orderEmbOfFin rfl i)) (eArr b j : ℤ)) =
        A.submatrix e.toEquiv.symm.symm e.toEquiv.symm.symm := by
      ext i j
      simp only [A, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm, RelIso.coe_fn_toEquiv]
      rw [show eArr b i = b (e i) from rfl, show eArr b j = b (e j) from rfl,
        decide_eq_decide.mpr e.lt_iff_lt.symm, decide_eq_decide.mpr e.injective.eq_iff.symm]; rfl
    rw [hsub]; exact Matrix.det_reindex_self e.toEquiv.symm A
  simp_rw [hreindex]
  have hdet_S : ∀ b : S → I,
      (Matrix.of fun x y : S ↦
        kpNormEntry K aKP N (decide (y.1 < x.1)) (decide (x = y))
          ((b x : ℤ) + m x.1) (b y : ℤ)).det =
      ∑ P : Finpartition S,
        ∏ B ∈ P.parts.attach,
          (-1 : K) ^ (B.1.card - 1) *
            ∑ τ : {τ : Perm B.1 // ∀ x y : B.1, τ.SameCycle x y},
              ∏ i : B.1,
                kpNormEntry K aKP N (decide ((τ.1 i).1 < i.1)) (decide (i = τ.1 i))
                  ((b ⟨i.1, P.le B.2 i.2⟩ : ℤ) + m i.1) (b ⟨(τ.1 i).1, P.le B.2 (τ.1 i).2⟩ : ℤ) :=
    fun b ↦ by
      let bExt : Fin n → ℤ := fun u ↦ if hu : u ∈ S then (b ⟨u, hu⟩ : ℤ) else 0
      let Mf : Fin n → Fin n → K := fun u v ↦
        kpNormEntry K aKP N (decide (v < u)) (decide (u = v)) (bExt u + m u) (bExt v)
      have hmat : (Matrix.of fun x y : S ↦
          kpNormEntry K aKP N (decide (y.1 < x.1)) (decide (x = y))
            ((b x : ℤ) + m x.1) (b y : ℤ)) = Matrix.of fun x y : S ↦ Mf x.1 y.1 := by
        ext x y; simp only [Mf, bExt, Matrix.of_apply, x.2, y.2, ↓reduceDIte]
        rw [decide_eq_decide.mpr Subtype.ext_iff]
      rw [hmat, det_submatrix_eq_sum_finpartition K Mf S]
      refine Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun B _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Mf, bExt, P.le B.2 i.2, P.le B.2 (τ.1 i).2, ↓reduceDIte]
      rw [decide_eq_decide.mpr Subtype.ext_iff]
  simp_rw [hdet_S]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  let eB : (S → I) ≃ ∀ B : P.parts, B.1 → I :=
    (Equiv.arrowCongr P.equivSigmaParts (Equiv.refl I)).trans
      (Equiv.piCurry fun B : P.parts ↦ fun _ : B.1 ↦ I)
  rw [← eB.symm.sum_comp, ← P.parts.prod_attach (fun B ↦ kpCycleBlock K aKP m N L B)]
  have hprod_sum := (Fintype.prod_sum fun (B : P.parts) (bB : B.1 → I) ↦
    (-1 : K) ^ (B.1.card - 1) *
      ∑ τ : {τ : Perm B.1 // ∀ x y : B.1, τ.SameCycle x y},
        ∏ i : B.1,
          kpNormEntry K aKP N (decide ((τ.1 i).1 < i.1)) (decide (i = τ.1 i))
            ((bB i : ℤ) + m i.1) (bB (τ.1 i) : ℤ)).symm
  refine Eq.trans ?_ (hprod_sum.trans (Finset.prod_congr rfl fun B _ ↦ ?_))
  · refine Finset.sum_congr rfl fun bFam _ ↦ ?_
    change (∏ B : P.parts, _) = _
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have hbi : ∀ z : B.1, eB.symm bFam ⟨z.1, P.le B.2 z.2⟩ = bFam B z := fun z ↦ by
      have hsig : P.equivSigmaParts ⟨z.1, P.le B.2 z.2⟩ = ⟨B, z⟩ :=
        sigma_part_val_eq (Subtype.ext (P.part_eq_of_mem B.2 z.2)) z.1
          (P.mem_part (P.le B.2 z.2)) z.2
      change Sigma.uncurry bFam (P.equivSigmaParts ⟨z.1, P.le B.2 z.2⟩) = bFam B z
      rw [hsig]; rfl
    rw [hbi i, hbi (τ.1 i)]
  · rw [← Finset.mul_sum, Finset.sum_comm]; rfl

private lemma constantCoeff_foldr_pderiv_logTauKP {K : Type*} [Field K] [CharZero K]
    (aKP : ℕ → ℕ → K) {n : ℕ} [NeZero n] (m' : Fin n → ℕ+) {N : ℕ}
    (hN : ∑ r : Fin n, (m' r : ℕ) ≤ N) :
    ∃ L₀ : ℕ, N ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      constantCoeff ((List.finRange n).foldr (fun k s ↦ MvPowerSeries.pderiv (m' k) s)
        (logTauKP K aKP)) =
        kpCycleBlock K aKP (fun k ↦ ((m' k : ℕ) : ℤ)) N L Finset.univ := by
  obtain ⟨L₀, hNL₀, hL₀⟩ := exists_cutoff_kpDiscCorr_eq_sum_finpartition aKP
    (fun k ↦ ((m' k : ℕ) : ℤ)) (le_rfl : N ≤ N)
  refine ⟨L₀, hNL₀, fun L hL ↦ ?_⟩
  have hexp : formalExp (logTauKP K aKP) = tauKP K aKP := by
    rw [logTauKP_def]; exact formalExp_formalLog (constantCoeff_tauKP K aKP)
  have hc0 : constantCoeff (logTauKP K aKP) = 0 := by
    rw [logTauKP_def]; exact constantCoeff_formalLog (constantCoeff_tauKP K aKP)
  have hsum : ∀ S : Finset (Fin n),
      ∑ P : Finpartition S, ∏ B ∈ P.parts, constantCoeff (iterPderiv m' B (logTauKP K aKP)) =
        ∑ P : Finpartition S, ∏ B ∈ P.parts,
          kpCycleBlock K aKP (fun k ↦ ((m' k : ℕ) : ℤ)) N L B := fun S ↦ by
    have h1 := congrArg constantCoeff (iterPderiv_formalExp m' hc0 S)
    rw [map_mul, hexp, constantCoeff_tauKP K aKP, one_mul,
      constantCoeff_iterPderiv_tauKP aKP m' hN hN S, ← kpDiscCorr, hL₀ L hL S, map_sum] at h1
    simpa only [map_prod] using h1.symm
  have huniv := eq_of_sum_finpartition_prod_eq hsum Finset.univ
    ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
  simpa [iterPderiv_def, Fin.sort_univ] using huniv

private def kpNonposTarget (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) {n : ℕ}
    (m : Fin n → ℤ) (N L : ℕ) (B : Finset (Fin n)) : K :=
  if ∀ x ∈ B, 0 < m x then kpCycleBlock K aKP m N L B
  else if h2 : B.card = 2 then
    let a := B.min' (Finset.card_pos.mp (by omega))
    let b := B.max' (Finset.card_pos.mp (by omega))
    if m b < 0 ∧ m a + m b = 0 then (m a : K) else 0
  else 0

private lemma min'_max'_insert_singleton {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    (insert a ({b} : Finset α)).min' ⟨a, Finset.mem_insert_self a {b}⟩ = a ∧
      (insert a ({b} : Finset α)).max' ⟨a, Finset.mem_insert_self a {b}⟩ = b := by
  refine ⟨le_antisymm (Finset.min'_le _ a (Finset.mem_insert_self a {b}))
      (Finset.le_min' _ _ _ fun y hy ↦ ?_),
    le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
      (Finset.le_max' _ b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))⟩
  · rcases Finset.mem_insert.mp hy with rfl | hyb
    · exact le_rfl
    · exact (Finset.mem_singleton.mp hyb ▸ hab).le
  · rcases Finset.mem_insert.mp hy with rfl | hyb
    · exact hab.le
    · exact (Finset.mem_singleton.mp hyb).le

private lemma kpCycleBlock_univ_of_exists_nonpos {K : Type*} [Field K] [CharZero K]
    (aKP : ℕ → ℕ → K) {n : ℕ} (hn : 2 ≤ n) (m : Fin n → ℤ) (hex : ∃ r : Fin n, m r ≤ 0)
    (N : ℕ) :
    ∃ L₀ : ℕ, N ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      kpCycleBlock K aKP m N L Finset.univ =
        if n = 2 ∧ m ⟨1, by omega⟩ < 0 ∧ m ⟨0, by omega⟩ + m ⟨1, by omega⟩ = 0 then
          (m ⟨0, by omega⟩ : K)
        else 0 := by
  obtain ⟨L₀, hNL₀, hL₀⟩ := exists_cutoff_kpDiscCorr_eq_sum_finpartition aKP m (le_rfl : N ≤ N)
  refine ⟨L₀, hNL₀, fun L hL ↦ ?_⟩
  have hsum : ∀ S : Finset (Fin n),
      kpDiscCorr K aKP m N N S =
        ∑ P : Finpartition S, ∏ B ∈ P.parts, kpNonposTarget K aKP m N L B := by
    suffices hc : ∀ c : ℕ, ∀ S : Finset (Fin n), S.card = c →
        kpDiscCorr K aKP m N N S =
          ∑ P : Finpartition S, ∏ B ∈ P.parts, kpNonposTarget K aKP m N L B from
      fun S ↦ hc S.card S rfl
    intro c
    refine Nat.strong_induction_on c fun c ih S hSc ↦ ?_
    by_cases hpos : ∀ x ∈ S, 0 < m x
    · rw [hL₀ L hL S]
      refine Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun B hB ↦ ?_
      rw [kpNonposTarget, ite_eq_left fun x hx ↦ hpos x (P.le hB hx)]
    · let F := S.filter fun x ↦ m x ≤ 0
      have hfilt : F.Nonempty := by
        obtain ⟨x, hx⟩ := Classical.not_forall.mp hpos
        rw [not_imp, not_lt] at hx; exact ⟨x, Finset.mem_filter.mpr hx⟩
      let r₀ := F.min' hfilt
      have hr₀_mem : r₀ ∈ F := Finset.min'_mem F hfilt
      have hr₀S : r₀ ∈ S := (Finset.mem_filter.mp hr₀_mem).1
      have hmr₀ : m r₀ ≤ 0 := (Finset.mem_filter.mp hr₀_mem).2
      have hlt_pos : ∀ x ∈ S, x < r₀ → 0 < m x := fun x hxS hxr ↦ by
        by_contra hle
        exact not_lt_of_ge (Finset.min'_le F x (Finset.mem_filter.mpr ⟨hxS, not_lt.mp hle⟩)) hxr
      let S₁ := S.filter (· < r₀)
      let S' := S.erase r₀
      have hr₀_not : r₀ ∉ S' := Finset.notMem_erase r₀ S
      rw [show kpDiscCorr K aKP m N N S = _ from
        vacuumPairing_fermJ_sort_of_nonpos K aKP m N N hr₀S hmr₀ hlt_pos]
      conv_rhs =>
        rw [← Finset.insert_erase hr₀S, ← (finpartitionInsertPowersetEquiv hr₀_not).sum_comp,
          Fintype.sum_sigma]
      have hpow_sum : (∑ T : S'.powerset,
            ∑ Q : Finpartition (S' \ T.1),
              ∏ B ∈ (finpartitionInsertPowersetEquiv hr₀_not ⟨T, Q⟩).parts,
                kpNonposTarget K aKP m N L B) =
          ∑ x ∈ S₁, (if m x + m r₀ = 0 then (m x : K) else 0) *
            ∑ Q : Finpartition ((S.erase r₀).erase x),
              ∏ B ∈ Q.parts, kpNonposTarget K aKP m N L B := by
        have hterm : ∀ T : S'.powerset,
            (∑ Q : Finpartition (S' \ T.1),
              ∏ B ∈ (finpartitionInsertPowersetEquiv hr₀_not ⟨T, Q⟩).parts,
                kpNonposTarget K aKP m N L B) =
            kpNonposTarget K aKP m N L (insert r₀ T.1) *
              ∑ Q : Finpartition (S' \ T.1),
                ∏ B ∈ Q.parts, kpNonposTarget K aKP m N L B := fun T ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          have hnot : insert r₀ T.1 ∉ Q.parts := fun hmem ↦
            hr₀_not (Finset.mem_sdiff.mp (Q.le hmem (Finset.mem_insert_self r₀ T.1))).1
          rw [finpartitionInsertPowersetEquiv_apply, parts_finpartitionInsertExtend]
          exact Finset.prod_insert hnot
        simp_rw [hterm]
        rw [S'.powerset.sum_coe_sort fun T ↦ kpNonposTarget K aKP m N L (insert r₀ T) *
          ∑ Q : Finpartition (S' \ T), ∏ B ∈ Q.parts, kpNonposTarget K aKP m N L B]
        have htarget_zero : ∀ T ∈ S'.powerset, (∀ x ∈ S₁, T ≠ {x}) →
            kpNonposTarget K aKP m N L (insert r₀ T) = 0 := fun T hT hne1 ↦ by
          have hr₀T : r₀ ∉ T := fun h ↦ hr₀_not (Finset.mem_powerset.mp hT h)
          have hnot_pos : ¬ ∀ y ∈ insert r₀ T, 0 < m y :=
            fun hp ↦ not_lt_of_ge hmr₀ (hp r₀ (Finset.mem_insert_self r₀ T))
          rw [kpNonposTarget, ite_eq_right hnot_pos]
          by_cases hcard2 : (insert r₀ T).card = 2
          · rw [dite_eq_left hcard2]
            have hT1 : T.card = 1 := by
              have hci := Finset.card_insert_of_notMem hr₀T; omega
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hT1
            obtain ⟨hxr, hxS⟩ := Finset.mem_erase.mp
              (Finset.mem_powerset.mp hT (Finset.mem_singleton_self x))
            have hr₀lt : r₀ < x := (lt_trichotomy x r₀).elim
              (fun hlt ↦ absurd rfl (hne1 x (Finset.mem_filter.mpr ⟨hxS, hlt⟩)))
              (fun h ↦ h.elim (fun hEq ↦ absurd hEq hxr) id)
            obtain ⟨hmin, hmax⟩ := min'_max'_insert_singleton hr₀lt
            rw [hmin, hmax]; exact ite_eq_right (by omega)
          · rw [dite_eq_right hcard2]
        have himg_sub : S₁.image (fun x ↦ ({x} : Finset (Fin n))) ⊆ S'.powerset := fun T hT ↦ by
          rcases Finset.mem_image.mp hT with ⟨x, hx, rfl⟩
          have hx1 := Finset.mem_filter.mp hx
          exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
            (Finset.mem_erase.mpr ⟨hx1.2.ne, hx1.1⟩))
        rw [← Finset.sum_subset himg_sub fun T hT hnot ↦ by
            rw [htarget_zero T hT fun x hx hEq ↦ hnot (hEq ▸ Finset.mem_image_of_mem _ hx),
              zero_mul],
          Finset.sum_image fun _ _ _ _ hEq ↦ Finset.singleton_injective hEq]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 := Finset.mem_filter.mp hx
        have hxpos : 0 < m x := hlt_pos x hx1.1 hx1.2
        have hnot_pos : ¬ ∀ y ∈ insert r₀ ({x} : Finset (Fin n)), 0 < m y :=
          fun hp ↦ not_lt_of_ge hmr₀ (hp r₀ (Finset.mem_insert_self r₀ {x}))
        have hcard2 : (insert r₀ ({x} : Finset (Fin n))).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hx1.2.ne']), Finset.card_singleton]
        have hins_comm : insert r₀ ({x} : Finset (Fin n)) = insert x {r₀} := by ext; simp [or_comm]
        obtain ⟨hmin, hmax⟩ := min'_max'_insert_singleton hx1.2
        have htar : kpNonposTarget K aKP m N L (insert r₀ {x}) =
            if m x + m r₀ = 0 then (m x : K) else 0 := by
          rw [kpNonposTarget, ite_eq_right hnot_pos, dite_eq_left hcard2]
          simp only [hins_comm]; rw [hmin, hmax]
          by_cases hm0 : m x + m r₀ = 0
          · rw [ite_eq_left ⟨by omega, hm0⟩, ite_eq_left hm0]
          · rw [ite_eq_right (fun h ↦ hm0 h.2), ite_eq_right hm0]
        rw [htar]; congr 1
        exact match S' \ {x}, Finset.sdiff_singleton_eq_erase x S' with | _, rfl => rfl
      refine Eq.trans ?_ hpow_sum.symm; refine Finset.sum_congr rfl fun x hx ↦ ?_; congr 1
      have hxS' : x ∈ S.erase r₀ := Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hx).2.ne, (Finset.mem_filter.mp hx).1⟩
      have hcard_lt : ((S.erase r₀).erase x).card < c := by
        have := Finset.card_erase_lt_of_mem hxS'
        have := Finset.card_erase_lt_of_mem hr₀S; omega
      exact ih _ hcard_lt _ rfl
  rw [eq_of_sum_finpartition_prod_eq (fun S ↦ (hL₀ L hL S).symm.trans (hsum S))
    Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩]
  have hnot_pos : ¬ ∀ x ∈ (Finset.univ : Finset (Fin n)), 0 < m x := by
    obtain ⟨r, hr⟩ := hex; exact fun hp ↦ not_lt_of_ge hr (hp r (Finset.mem_univ r))
  rw [kpNonposTarget, ite_eq_right hnot_pos]
  by_cases hn2 : n = 2
  · subst hn2
    rw [dite_eq_left (by simp : (Finset.univ : Finset (Fin 2)).card = 2),
      show (Finset.univ : Finset (Fin 2)).min' _ = ⟨0, by omega⟩ from
        le_antisymm (Finset.min'_le _ 0 (Finset.mem_univ 0))
          (Finset.le_min' _ _ _ fun y _ ↦ Fin.zero_le y),
      show (Finset.univ : Finset (Fin 2)).max' _ = ⟨1, by omega⟩ from
        le_antisymm (Finset.max'_le _ _ _ fun y _ ↦ Fin.le_last y)
          (Finset.le_max' _ 1 (Finset.mem_univ 1))]; simp
  · rw [dite_eq_right (by simp [hn2]), ite_eq_right (fun h ↦ hn2 h.1)]

end Cumulants

/-! ### Section 3: Multivariate Laurent Series Generating Formula -/

section GeneratingSeries

private lemma isPWO_twoVar_pole {n : ℕ} {u v : Fin n} (h : u < v) (sh : ℕ)
    (S : Set (Lex (Fin n →₀ ℤ)))
    (hS : ∀ g ∈ S, (∀ w, w ≠ u → w ≠ v → ofLex g w = 0) ∧ (sh : ℤ) ≤ ofLex g u ∧
      ofLex g u + ofLex g v = (sh : ℤ)) : S.IsPWO := by
  let emb : ℕ → Lex (Fin n →₀ ℤ) :=
    fun p ↦ toLex (Finsupp.single u ((p : ℤ) + (sh : ℤ)) + Finsupp.single v (-(p : ℤ)))
  have hmono : Monotone emb := fun a b hab ↦
    hab.eq_or_lt.elim (fun hEq ↦ hEq ▸ le_rfl) fun hlt ↦
      le_of_lt ⟨u, fun r hr ↦ by simp [emb, hr.ne, (hr.trans h).ne], by simp [emb, h.ne, hlt]⟩
  refine ((Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone hmono).mono
    fun g hg ↦ ?_
  obtain ⟨hgw, hgu, hsum⟩ := hS g hg
  refine ⟨(ofLex g u - (sh : ℤ)).toNat, Set.mem_univ _, ofLex.injective (Finsupp.ext fun w ↦ ?_)⟩
  by_cases hwu : w = u
  · subst hwu; simp [emb, h.ne]; omega
  · by_cases hwv : w = v
    · subst hwv; simp [emb, h.ne']; omega
    · simp [emb, hwu, hwv, hgw w hwu hwv]

private def geomZSeries (K : Type*) [Field K] {n : ℕ} (u v : Fin n) : LSeries K n :=
  if h : u < v then
    { coeff := fun g ↦
        if (∀ w, w ≠ u → w ≠ v → ofLex g w = 0) ∧ 1 ≤ ofLex g u ∧ ofLex g u + ofLex g v = 1 then 1
        else 0
      isPWO_support' := isPWO_twoVar_pole h 1 _ fun g hg ↦ by
        rw [Function.mem_support] at hg
        split_ifs at hg with hcond <;> [simpa using hcond; exact absurd rfl hg] }
  else 0

private lemma zVar_sub_mul_geomZSeries {K : Type*} [Field K] {n : ℕ} {u v : Fin n} (h : u < v) :
    (zVar K n u - zVar K n v) * geomZSeries K u v = 1 := by
  ext g; rw [sub_mul]; simp only [HahnSeries.coeff_sub', Pi.sub_apply]
  rw [zVar_def, zVar_def, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul,
    one_mul, HahnSeries.coeff_one, geomZSeries, dite_eq_left h]
  have hu_ne : u ≠ v := h.ne
  set g₁ := g - toLex (Finsupp.single u (-1 : ℤ))
  set g₂ := g - toLex (Finsupp.single v (-1 : ℤ))
  change (if (∀ w, w ≠ u → w ≠ v → ofLex g₁ w = 0) ∧ 1 ≤ ofLex g₁ u ∧
      ofLex g₁ u + ofLex g₁ v = 1 then (1 : K) else 0) -
    (if (∀ w, w ≠ u → w ≠ v → ofLex g₂ w = 0) ∧ 1 ≤ ofLex g₂ u ∧
      ofLex g₂ u + ofLex g₂ v = 1 then (1 : K) else 0) = _
  have hg₁w : (∀ w, w ≠ u → w ≠ v → ofLex g₁ w = 0) ↔ ∀ w, w ≠ u → w ≠ v → ofLex g w = 0 :=
    forall_congr' fun w ↦ imp_congr_right fun hwu ↦ imp_congr_right fun _ ↦ by simp [g₁, hwu]
  have hg₂w : (∀ w, w ≠ u → w ≠ v → ofLex g₂ w = 0) ↔ ∀ w, w ≠ u → w ≠ v → ofLex g w = 0 :=
    forall_congr' fun w ↦ imp_congr_right fun _ ↦ imp_congr_right fun hwv ↦ by simp [g₂, hwv]
  have hg₁u : ofLex g₁ u = ofLex g u + 1 := by simp [g₁]
  have hg₁v : ofLex g₁ v = ofLex g v := by simp [g₁, hu_ne.symm]
  have hg₂u : ofLex g₂ u = ofLex g u := by simp [g₂, hu_ne]
  have hg₂v : ofLex g₂ v = ofLex g v + 1 := by simp [g₂]
  clear_value g₁ g₂; simp only [hg₁w, hg₂w, hg₁u, hg₁v, hg₂u, hg₂v]
  by_cases hg0 : g = 0
  · subst hg0; simp
  · rw [ite_eq_right hg0]
    by_cases hgw : ∀ w, w ≠ u → w ≠ v → ofLex g w = 0
    · simp only [iff_true_intro hgw, true_and]
      by_cases hsum : ofLex g u + ofLex g v = 0
      · have hgu_ne : ofLex g u ≠ 0 := fun h0 ↦ hg0 <| ofLex.injective <| Finsupp.ext fun w ↦ by
          by_cases hwu : w = u
          · subst hwu; exact h0
          · by_cases hwv : w = v <;> [(subst hwv; simp; omega); exact hgw w hwu hwv]
        split_ifs <;> first | (norm_num; done) | (exfalso; omega)
      · split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    · simp [hgw]

private lemma invSubExpansion_one_one_of_lt {K : Type*} [Field K] {n : ℕ} {u v : Fin n}
    (h : u < v) : invSubExpansion K u v 1 1 = geomZSeries K u v := by
  rw [invSubExpansion_def, ite_eq_right h.ne, Units.val_one, one_smul, one_smul]
  exact inv_eq_of_mul_eq_one_right (zVar_sub_mul_geomZSeries h)

private lemma invSubExpansion_one_one_of_gt {K : Type*} [Field K] {n : ℕ} {u v : Fin n}
    (h : v < u) : invSubExpansion K u v 1 1 = -geomZSeries K v u := by
  rw [invSubExpansion_def, ite_eq_right h.ne', Units.val_one, one_smul, one_smul,
    show zVar K n u - zVar K n v = -(zVar K n v - zVar K n u) by abel, inv_neg]
  exact congrArg Neg.neg (inv_eq_of_mul_eq_one_right (zVar_sub_mul_geomZSeries h))

private def sqPoleSeries (K : Type*) [Field K] : LSeries K 2 where
  coeff g := if 2 ≤ ofLex g 0 ∧ ofLex g 0 + ofLex g 1 = 2 then ((ofLex g 0 - 1 : ℤ) : K) else 0
  isPWO_support' := isPWO_twoVar_pole (by decide : (0 : Fin 2) < 1) 2 _ fun g hg ↦ by
    rw [Function.mem_support] at hg
    split_ifs at hg with hcond
    · refine ⟨fun w hw0 hw1 ↦ match w with
        | ⟨0, _⟩ => absurd rfl hw0 | ⟨1, _⟩ => absurd rfl hw1, hcond.1, hcond.2⟩
    · exact absurd rfl hg

private lemma coeff_kpTwoPtCorrection {K : Type*} [Field K] (g : Lex (Fin 2 →₀ ℤ)) :
    (kpTwoPtCorrection K).coeff g =
      if 2 ≤ ofLex g 0 ∧ ofLex g 0 + ofLex g 1 = 2 then ((ofLex g 0 - 1 : ℤ) : K) else 0 := by
  suffices hEq : kpTwoPtCorrection K = sqPoleSeries K by rw [hEq]; rfl
  have hmul1 : (zVar K 2 0 - zVar K 2 1) * sqPoleSeries K = geomZSeries K 0 1 := by
    ext h; rw [sub_mul]; simp only [HahnSeries.coeff_sub', Pi.sub_apply]
    rw [zVar_def, zVar_def, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul,
      one_mul, geomZSeries, dite_eq_left (by decide : (0 : Fin 2) < 1)]
    have h0w : ∀ w : Fin 2, w ≠ 0 → w ≠ 1 → ofLex h w = 0 := fun w hw0 hw1 ↦
      match w with | ⟨0, _⟩ => absurd rfl hw0 | ⟨1, _⟩ => absurd rfl hw1
    let h₁ := h - toLex (Finsupp.single (0 : Fin 2) (-1 : ℤ))
    let h₂ := h - toLex (Finsupp.single (1 : Fin 2) (-1 : ℤ))
    change (if 2 ≤ ofLex h₁ 0 ∧ ofLex h₁ 0 + ofLex h₁ 1 = 2 then
        ((ofLex h₁ 0 - 1 : ℤ) : K) else 0) -
      (if 2 ≤ ofLex h₂ 0 ∧ ofLex h₂ 0 + ofLex h₂ 1 = 2 then
        ((ofLex h₂ 0 - 1 : ℤ) : K) else 0) =
      if (∀ w : Fin 2, w ≠ 0 → w ≠ 1 → ofLex h w = 0) ∧ 1 ≤ ofLex h 0 ∧
        ofLex h 0 + ofLex h 1 = 1 then (1 : K) else 0
    rw [show ofLex h₁ 0 = ofLex h 0 + 1 by simp [h₁], show ofLex h₁ 1 = ofLex h 1 by simp [h₁],
      show ofLex h₂ 0 = ofLex h 0 by simp [h₂], show ofLex h₂ 1 = ofLex h 1 + 1 by simp [h₂]]
    by_cases hs : ofLex h 0 + ofLex h 1 = 1
    · by_cases hge2 : 2 ≤ ofLex h 0
      · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨hge2, by omega⟩,
          ite_eq_left ⟨h0w, by omega, hs⟩]; push_cast; ring
      · by_cases hge1 : 1 ≤ ofLex h 0
        · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (fun hc ↦ hge2 hc.1),
            ite_eq_left ⟨h0w, hge1, hs⟩, show ofLex h 0 = 1 by omega]; norm_num
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (fun hc ↦ hge1 hc.2.1), sub_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (fun hc ↦ hs hc.2.2), sub_zero]
  rw [kpTwoPtCorrection_def]; refine inv_eq_of_mul_eq_one_right ?_
  rw [sq, mul_assoc, hmul1]; exact zVar_sub_mul_geomZSeries (by decide : (0 : Fin 2) < 1)

private def kpTimePropInf {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K) (hgt : Bool) (c l : ℤ) : K :=
  if 0 ≤ c then
    if 0 ≤ l then (if ¬ hgt ∧ c = l then 1 else 0) else aKP c.toNat (-l - 1).toNat
  else if hgt ∧ c = l then -1 else 0

private lemma kpTimeProp_eq_ite_kpTimePropInf {K : Type*} [CommRing K] (aKP : ℕ → ℕ → K)
    (N : ℕ) (hgt : Bool) (c l : ℤ) :
    kpTimeProp K aKP N hgt c l =
      if (0 ≤ c ∧ l < 0) → (c < (N : ℤ) ∧ -(N : ℤ) ≤ l) then kpTimePropInf aKP hgt c l else 0 := by
  dsimp only [kpTimeProp, kpProp, kpRevProp, kpTimePropInf]
  cases hgt <;> simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, true_and,
    false_and, ↓reduceIte] <;> (split_ifs <;> first | rfl | (exfalso; omega))

private lemma coeff_hatAKP_one_one_of_ne {K : Type*} [Field K] {n : ℕ} (aKP : ℕ → ℕ → K)
    {u v : Fin n} (huv : u ≠ v) (h : Lex (Fin n →₀ ℤ)) :
    (hatAKP K aKP u v 1 1).coeff h =
      if ∀ w, w ≠ u → w ≠ v → ofLex h w = 0 then
        kpTimePropInf aKP (decide (v < u)) (ofLex h u - 1) (-ofLex h v)
      else 0 := by
  have hgen : (genSeriesKP K aKP u v 1 1).coeff h =
      if (∀ w, w ≠ u → w ≠ v → ofLex h w = 0) ∧ 1 ≤ ofLex h u ∧ 1 ≤ ofLex h v then
        aKP (ofLex h u - 1).toNat (ofLex h v - 1).toNat
      else 0 := by
    rw [genSeriesKP_def, inv_one, Units.val_one, one_smul, one_smul, zInv_def, zInv_def,
      HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul,
      coeff_bivNonnegSeries]
    let h' := h - toLex (Finsupp.single u (1 : ℤ)) - toLex (Finsupp.single v (1 : ℤ))
    change (if ∀ k, 0 ≤ ofLex h' k then
        ∑ c ∈ Finset.range ((ofLex h' u).toNat + 1), ∑ p ∈ Finset.range ((ofLex h' v).toNat + 1),
          if toLex (Finsupp.single u (c : ℤ) + Finsupp.single v (p : ℤ)) = h' then
            aKP c p * 1 ^ c * 1 ^ p else 0
      else 0) = _
    have hh'u : ofLex h' u = ofLex h u - 1 := by simp [h', huv.symm]
    have hh'v : ofLex h' v = ofLex h v - 1 := by simp [h', huv]
    have hh'w : ∀ w, w ≠ u → w ≠ v → ofLex h' w = ofLex h w := fun w hwu hwv ↦ by
      simp [h', hwu, hwv]
    by_cases hcond : (∀ w, w ≠ u → w ≠ v → ofLex h w = 0) ∧ 1 ≤ ofLex h u ∧ 1 ≤ ofLex h v
    · obtain ⟨hgw, hgu, hgv⟩ := hcond
      have hnonneg : ∀ k, 0 ≤ ofLex h' k := fun k ↦ by
        by_cases hku : k = u
        · subst hku; omega
        · by_cases hkv : k = v
          · subst hkv; omega
          · rw [hh'w k hku hkv, hgw k hku hkv]
      rw [ite_eq_left hnonneg, ite_eq_left ⟨hgw, hgu, hgv⟩, hh'u, hh'v,
        Finset.sum_eq_single (ofLex h u - 1).toNat, Finset.sum_eq_single (ofLex h v - 1).toNat]
      · rw [ite_eq_left (ofLex.injective <| Finsupp.ext fun k ↦ by
          by_cases hku : k = u
          · subst hku; simp [huv, hh'u]; omega
          · by_cases hkv : k = v
            · subst hkv; simp [huv.symm, hh'v]; omega
            · simp [hku, hkv, hh'w k hku hkv, hgw k hku hkv])]; ring
      · intro p _ hpne; refine ite_eq_right fun hEq ↦ hpne ?_
        have hk := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x v) hEq
        simp only [ofLex_toLex, Finsupp.add_apply, Finsupp.single_eq_of_ne huv.symm, zero_add,
          Finsupp.single_eq_same, hh'v] at hk; omega
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro c _ hcne; refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun hEq ↦ hcne ?_
        have hk := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x u) hEq
        simp only [ofLex_toLex, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne huv, add_zero, hh'u] at hk; omega
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hcond]
      by_cases hnonneg : ∀ k, 0 ≤ ofLex h' k
      · rw [ite_eq_left hnonneg]
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun hEq ↦
          hcond ⟨fun w hwu hwv ↦ ?_, by have := hnonneg u; omega, by have := hnonneg v; omega⟩
        simpa [hwu, hwv, hh'w w hwu hwv] using
          (congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x w) hEq).symm
      · rw [ite_eq_right hnonneg]
  rw [hatAKP_def]; simp only [HahnSeries.coeff_add', Pi.add_apply]; rw [hgen]
  have hswap : (∀ w, w ≠ v → w ≠ u → ofLex h w = 0) ↔ ∀ w, w ≠ u → w ≠ v → ofLex h w = 0 :=
    ⟨fun H w h1 h2 ↦ H w h2 h1, fun H w h1 h2 ↦ H w h2 h1⟩
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [invSubExpansion_one_one_of_lt hlt, geomZSeries, dite_eq_left hlt,
      decide_eq_false (asymm hlt)]
    change (if (∀ w, w ≠ u → w ≠ v → ofLex h w = 0) ∧ 1 ≤ ofLex h u ∧
        ofLex h u + ofLex h v = 1 then (1 : K) else 0) + _ = _
    dsimp only [kpTimePropInf]
    by_cases hgw : ∀ w, w ≠ u → w ≠ v → ofLex h w = 0
    · simp only [iff_true_intro hgw, true_and, ↓reduceIte, Bool.false_eq_true, false_and,
        not_false_eq_true]
      split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    · simp [hgw]
  · exact absurd rfl huv
  · rw [invSubExpansion_one_one_of_gt hgt]; simp only [HahnSeries.coeff_neg', Pi.neg_apply]
    rw [geomZSeries, dite_eq_left hgt, decide_eq_true hgt]
    change -(if (∀ w, w ≠ v → w ≠ u → ofLex h w = 0) ∧ 1 ≤ ofLex h v ∧
        ofLex h v + ofLex h u = 1 then (1 : K) else 0) + _ = _
    dsimp only [kpTimePropInf]; simp only [hswap]
    by_cases hgw : ∀ w, w ≠ u → w ≠ v → ofLex h w = 0
    · simp only [iff_true_intro hgw, true_and, ↓reduceIte, not_true_eq_false, false_and]
      split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    · simp [hgw]

private def suppSum {K : Type*} [Zero K] {n : ℕ} (f : Fin n → LSeries K n)
    (S : Finset (Fin n)) : Set (Lex (Fin n →₀ ℤ)) :=
  {x | ∃ h : Fin n → Lex (Fin n →₀ ℤ), (∀ u ∈ S, h u ∈ (f u).support) ∧ ∑ u ∈ S, h u = x}

private lemma isPWO_suppSum {K : Type*} [CommRing K] {n : ℕ} (f : Fin n → LSeries K n)
    (S : Finset (Fin n)) : (suppSum f S).IsPWO := by
  induction S using Finset.induction_on with
  | empty =>
    exact (Set.finite_singleton (0 : Lex (Fin n →₀ ℤ))).isPWO.mono fun _ ⟨_, _, hx⟩ ↦ by simp [← hx]
  | insert a S' ha ih =>
    refine ((f a).isPWO_support.add ih).mono fun _ ⟨h, hh, hx⟩ ↦ ⟨h a,
      hh a (Finset.mem_insert_self a S'), ∑ u ∈ S', h u,
      ⟨h, fun u hu ↦ hh u (Finset.mem_insert_of_mem hu), rfl⟩, (Finset.sum_insert ha).symm.trans hx⟩

private lemma support_prod_subset_suppSum {K : Type*} [CommRing K] {n : ℕ}
    (f : Fin n → LSeries K n) (S : Finset (Fin n)) : (∏ u ∈ S, f u).support ⊆ suppSum f S := by
  induction S using Finset.induction_on with
  | empty =>
    intro x hx; rw [Finset.prod_empty, HahnSeries.mem_support, HahnSeries.coeff_one] at hx
    by_cases hx0 : x = 0 <;> [exact hx0 ▸ ⟨0, by simp, by simp⟩; exact absurd (ite_eq_right hx0) hx]
  | insert a S' ha ih =>
    intro x hx; rw [Finset.prod_insert ha] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := HahnSeries.support_mul_subset hx
    obtain ⟨h', hh', rfl⟩ := ih hz
    refine ⟨Function.update h' a y, fun u hu ↦ (Finset.mem_insert.mp hu).elim
      (fun hEq ↦ by subst hEq; simpa using hy)
      (fun hu' ↦ by simpa [show u ≠ a from fun hEq : u = a ↦ ha (hEq ▸ hu')] using hh' u hu'), ?_⟩
    rw [Finset.sum_insert ha, Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun u hu ↦
      Function.update_of_ne (fun hEq : u = a ↦ ha (hEq ▸ hu)) _ _

private lemma exists_finset_coeff_prod {K : Type*} [CommRing K] {n : ℕ}
    (S : Finset (Fin n)) (f : Fin n → LSeries K n) (g : Lex (Fin n →₀ ℤ)) :
    ∃ A : Finset (Fin n → Lex (Fin n →₀ ℤ)),
      (∀ h : Fin n → Lex (Fin n →₀ ℤ),
        (∀ u ∉ S, h u = 0) → ∑ u ∈ S, h u = g → (∀ u ∈ S, (f u).coeff (h u) ≠ 0) → h ∈ A) ∧
      (∀ h ∈ A, (∀ u ∉ S, h u = 0) ∧ ∑ u ∈ S, h u = g) ∧
      (∏ u ∈ S, f u).coeff g = ∑ h ∈ A, ∏ u ∈ S, (f u).coeff (h u) := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty =>
    by_cases hg0 : g = 0
    · subst hg0; refine ⟨{0}, fun h hh _ _ ↦ ?_, by simp, by simp⟩
      exact Finset.mem_singleton.mpr (funext fun u ↦ hh u (by simp))
    · exact ⟨∅, fun _ _ hsum _ ↦ absurd (by simpa using hsum.symm) hg0, by simp,
        by simp [HahnSeries.coeff_one, hg0]⟩
  | insert a S' ha ih =>
    let D := Finset.antidiagonal (f a).isPWO_support (isPWO_suppSum f S') g
    choose A' hA'_mem hA'_prop hA'_eq using fun q : Lex (Fin n →₀ ℤ) ↦ ih q
    let upd (pq : Lex (Fin n →₀ ℤ) × Lex (Fin n →₀ ℤ))
        (h' : Fin n → Lex (Fin n →₀ ℤ)) : Fin n → Lex (Fin n →₀ ℤ) := Function.update h' a pq.1
    refine ⟨D.biUnion fun pq ↦ (A' pq.2).image (upd pq), ?_, ?_, ?_⟩
    · intro h hout hsum hnz
      have hsum_ins : h a + ∑ u ∈ S', h u = g := by rwa [← Finset.sum_insert ha]
      let h' : Fin n → Lex (Fin n →₀ ℤ) := Function.update h a 0
      have hh'sum : ∑ u ∈ S', h' u = ∑ u ∈ S', h u :=
        Finset.sum_congr rfl fun u hu ↦ Function.update_of_ne (fun hEq : u = a ↦ ha (hEq ▸ hu)) _ _
      have hpqD : (h a, ∑ u ∈ S', h u) ∈ D := Finset.mem_antidiagonal.mpr
        ⟨by rw [HahnSeries.mem_support]; exact hnz a (Finset.mem_insert_self a S'),
          ⟨h', fun u hu ↦ by
            dsimp only [h']
            rw [HahnSeries.mem_support, Function.update_of_ne (fun hEq : u = a ↦ ha (hEq ▸ hu))]
            exact hnz u (Finset.mem_insert_of_mem hu), hh'sum⟩, hsum_ins⟩
      refine Finset.mem_biUnion.mpr ⟨(h a, ∑ u ∈ S', h u), hpqD, Finset.mem_image.mpr ⟨h', ?_, ?_⟩⟩
      · refine hA'_mem _ h' (fun u hu ↦ ?_) hh'sum fun u hu ↦ ?_
        · by_cases hua : u = a
          · subst hua; simp [h']
          · simpa [h', hua] using hout u (fun hm ↦ (Finset.mem_insert.mp hm).elim hua hu)
        · dsimp only [h']; rw [Function.update_of_ne (fun hEq : u = a ↦ ha (hEq ▸ hu))]
          exact hnz u (Finset.mem_insert_of_mem hu)
      · ext u; by_cases hua : u = a <;> simp [upd, h', hua]
    · intro h hh; rcases Finset.mem_biUnion.mp hh with ⟨pq, hpq, hh'⟩
      rcases Finset.mem_image.mp hh' with ⟨h', hh'A, rfl⟩
      obtain ⟨hh'out, hh'sum⟩ := hA'_prop pq.2 h' hh'A
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · have hua : u ≠ a := fun hEq ↦ hu (hEq ▸ Finset.mem_insert_self a S')
        simpa [upd, hua] using hh'out u (fun hm ↦ hu (Finset.mem_insert_of_mem hm))
      · dsimp only [upd]
        rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl fun u hu ↦
          Function.update_of_ne (fun hEq : u = a ↦ ha (hEq ▸ hu)) _ _,
          hh'sum, (Finset.mem_antidiagonal.mp hpq).2.2]
    · rw [Finset.prod_insert ha,
        HahnSeries.coeff_mul_right' (isPWO_suppSum f S') (support_prod_subset_suppSum f S'),
        Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun pq _ ↦ ?_
        rw [hA'_eq pq.2, Finset.mul_sum, Finset.sum_image]
        · refine Finset.sum_congr rfl fun h' _ ↦ ?_
          dsimp only [upd]; rw [Finset.prod_insert ha, Function.update_self]; congr 1
          exact Finset.prod_congr rfl fun u hu ↦ by
            rw [Function.update_of_ne (fun hEq : u = a ↦ ha (hEq ▸ hu))]
        · intro h₁ hh₁ h₂ hh₂ hEq; ext u; by_cases hua : u = a
          · subst hua; rw [(hA'_prop pq.2 h₁ hh₁).1 u ha, (hA'_prop pq.2 h₂ hh₂).1 u ha]
          · simpa [upd, hua] using congrFun hEq u
      · intro pq₁ hpq₁ pq₂ hpq₂ hne
        refine Finset.disjoint_left.mpr fun h hh₁ hh₂ ↦ hne ?_
        rcases Finset.mem_image.mp hh₁ with ⟨h₁, _, rfl⟩
        rcases Finset.mem_image.mp hh₂ with ⟨h₂, _, hEq⟩
        have ha_eq : pq₁.1 = pq₂.1 := by simpa [upd] using (congrFun hEq a).symm
        have h12 := (Finset.mem_antidiagonal.mp hpq₁).2.2
        have h22 := (Finset.mem_antidiagonal.mp hpq₂).2.2
        rw [ha_eq] at h12; exact Prod.ext ha_eq (add_left_cancel (h12.trans h22.symm))

private lemma exists_lt_pow_eq {n : ℕ} [NeZero n] {σ : Perm (Fin n)} (hσ : IsFullCycle σ)
    (x y : Fin n) : ∃ k < n, (σ ^ k) x = y := by
  have hord : σ ^ n = 1 := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with rfl | hn2
    · exact Subsingleton.elim _ _
    · obtain ⟨hc, hsupp⟩ := (isFullCycle_iff_isCycle_support hn2 σ).mp hσ
      have hcard : orderOf σ = n := by rw [hc.orderOf, hsupp, Finset.card_univ, Fintype.card_fin]
      have h1 := pow_orderOf_eq_one σ; rwa [hcard] at h1
  have hsc := hσ; rw [isFullCycle_def] at hsc; obtain ⟨z, hz⟩ := hsc x y
  have hn0 : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  have hnn : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z hn0.ne'
  refine ⟨(z % (n : ℤ)).toNat, by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg hnn]; exact Int.emod_lt_of_pos z hn0, ?_⟩
  calc (σ ^ (z % (n : ℤ)).toNat) x
      = (σ ^ (z % (n : ℤ))) x := by rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    _ = (σ ^ (z + (n : ℤ) * (-(z / n)))) x := by
        rw [Int.emod_def, show z - (n : ℤ) * (z / n) = z + (n : ℤ) * (-(z / n)) by ring]
    _ = y := by rw [zpow_add, zpow_mul, zpow_natCast, hord, one_zpow, mul_one, hz]

private lemma perm_walk_bound {n : ℕ} (σ : Perm (Fin n)) (m b : Fin n → ℤ) (W : ℕ)
    (hm : ∀ u, -(W : ℤ) ≤ m u ∧ m u ≤ (W : ℤ)) (v : Fin n) :
    ∀ k : ℕ, (∀ j < k, b (σ ((σ ^ j) v)) = b ((σ ^ j) v) + m ((σ ^ j) v)) →
      -(k : ℤ) * (W : ℤ) ≤ b ((σ ^ k) v) - b v ∧ b ((σ ^ k) v) - b v ≤ (k : ℤ) * (W : ℤ)
  | 0, _ => by simp
  | k + 1, hstep => by
    obtain ⟨ih1, ih2⟩ := perm_walk_bound σ m b W hm v k fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    have heq := hstep k (Nat.lt_succ_self k); obtain ⟨hm1, hm2⟩ := hm ((σ ^ k) v)
    rw [pow_succ', Perm.mul_apply, heq, Nat.cast_add, Nat.cast_one]; constructor <;> nlinarith

private lemma cycleBound_of_prod_kpTimePropInf_ne_zero {K : Type*} [Field K]
    (aKP : ℕ → ℕ → K) {n : ℕ} (hn : 2 ≤ n) (τ : {τ : Perm (Fin n) // IsFullCycle τ})
    (m b : Fin n → ℤ)
    (hprod : (∏ u : Fin n, kpTimePropInf aKP (decide (τ.1 u < u)) (b u + m u) (b (τ.1 u))) ≠ 0) :
    ∀ v : Fin n, -((n * ∑ k : Fin n, (m k).natAbs : ℕ) + 1 : ℤ) ≤ b v ∧
      b v ≤ ((n * ∑ k : Fin n, (m k).natAbs : ℕ) : ℤ) := by
  have : NeZero n := ⟨by omega⟩
  let W : ℕ := ∑ k : Fin n, (m k).natAbs
  have hmW : ∀ u : Fin n, -(W : ℤ) ≤ m u ∧ m u ≤ (W : ℤ) := fun u ↦ by
    have := Finset.single_le_sum (f := fun k : Fin n ↦ (m k).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u); omega
  obtain ⟨_, hsupp⟩ := (isFullCycle_iff_isCycle_support hn τ.1).mp τ.2
  have hne_self : ∀ u : Fin n, τ.1 u ≠ u := fun u ↦
    Perm.mem_support.mp (hsupp ▸ Finset.mem_univ u)
  have hedge : ∀ u : Fin n, (0 ≤ b u + m u ∧ b (τ.1 u) < 0) ∨
      (b (τ.1 u) = b u + m u ∧ (u < τ.1 u → 0 ≤ b u + m u) ∧ (τ.1 u < u → b u + m u < 0)) := by
    intro u; have hnz := (Finset.prod_ne_zero_iff.mp hprod) u (Finset.mem_univ u)
    dsimp only [kpTimePropInf] at hnz
    by_cases hc : 0 ≤ b u + m u
    · rw [ite_eq_left hc] at hnz; by_cases hl : 0 ≤ b (τ.1 u)
      · rw [ite_eq_left hl] at hnz
        by_cases hcond : ¬ decide (τ.1 u < u) = true ∧ b u + m u = b (τ.1 u)
        · exact Or.inr ⟨hcond.2.symm, fun _ ↦ hc, fun hlt ↦ absurd (decide_eq_true hlt) hcond.1⟩
        · exact absurd (ite_eq_right hcond) hnz
      · exact Or.inl ⟨hc, not_le.mp hl⟩
    · rw [ite_eq_right hc] at hnz
      by_cases hcond : decide (τ.1 u < u) = true ∧ b u + m u = b (τ.1 u)
      · have hgt : τ.1 u < u := of_decide_eq_true hcond.1
        exact Or.inr ⟨hcond.2.symm, fun hlt ↦ absurd hlt (asymm hgt), fun _ ↦ not_le.mp hc⟩
      · exact absurd (ite_eq_right hcond) hnz
  change ∀ v : Fin n, -((n * W : ℕ) + 1 : ℤ) ≤ b v ∧ b v ≤ ((n * W : ℕ) : ℤ); rw [Nat.cast_mul]
  by_cases haff : ∃ u₀ : Fin n, 0 ≤ b u₀ + m u₀ ∧ b (τ.1 u₀) < 0
  · obtain ⟨u₀, hu₀⟩ := haff; intro v; constructor
    · classical
      obtain ⟨kf, hkf_lt, hkf_eq⟩ := exists_lt_pow_eq τ.2 v u₀
      have hex_f : ∃ k, k < n ∧ (0 ≤ b ((τ.1 ^ k) v) + m ((τ.1 ^ k) v) ∧
          b (τ.1 ((τ.1 ^ k) v)) < 0) := ⟨kf, hkf_lt, hkf_eq.symm ▸ hu₀⟩
      let k₀ := Nat.find hex_f
      have hk₀_lt : k₀ < n := (Nat.find_spec hex_f).1
      have hk₀_aff : 0 ≤ b ((τ.1 ^ k₀) v) + m ((τ.1 ^ k₀) v) := (Nat.find_spec hex_f).2.1
      have hwalk := (perm_walk_bound τ.1 m b W hmW v k₀ fun j hj ↦
        ((hedge ((τ.1 ^ j) v)).resolve_left fun hc ↦
          Nat.find_min hex_f hj ⟨lt_trans hj hk₀_lt, hc⟩).1).2
      have hm_k₀ := (hmW ((τ.1 ^ k₀) v)).2
      have h1 : (k₀ + 1 : ℤ) * (W : ℤ) ≤ (n : ℤ) * (W : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg W)
      linarith [add_mul (k₀ : ℤ) 1 (W : ℤ), one_mul (W : ℤ)]
    · classical
      have hinv_full : IsFullCycle τ.1⁻¹ := by
        rw [isFullCycle_def]; intro x y
        have hsc := τ.2; rw [isFullCycle_def] at hsc; exact Perm.sameCycle_inv.mpr (hsc x y)
      obtain ⟨kb, hkb_lt, hkb_eq⟩ := exists_lt_pow_eq hinv_full v (τ.1 u₀)
      have hex_b : ∃ k, k < n ∧ (0 ≤ b (τ.1⁻¹ ((τ.1⁻¹ ^ k) v)) + m (τ.1⁻¹ ((τ.1⁻¹ ^ k) v)) ∧
          b ((τ.1⁻¹ ^ k) v) < 0) := ⟨kb, hkb_lt, by
        rw [hkb_eq, show τ.1⁻¹ (τ.1 u₀) = u₀ from τ.1.symm_apply_apply u₀]; exact hu₀⟩
      let k₁ := Nat.find hex_b
      obtain ⟨hk₁_lt, hk₁_aff⟩ := Nat.find_spec hex_b
      have hwalk := (perm_walk_bound τ.1⁻¹ (fun x ↦ -m (τ.1⁻¹ x)) b W
        (fun x ↦ ⟨by linarith [(hmW (τ.1⁻¹ x)).2], by linarith [(hmW (τ.1⁻¹ x)).1]⟩) v k₁
        fun j hj ↦ by
          let y := (τ.1⁻¹ ^ j) v
          have hnot : ¬ (0 ≤ b (τ.1⁻¹ y) + m (τ.1⁻¹ y) ∧ b (τ.1 (τ.1⁻¹ y)) < 0) := fun hc ↦
            Nat.find_min hex_b hj ⟨lt_trans hj hk₁_lt, by
              rwa [show τ.1 (τ.1⁻¹ y) = y from τ.1.apply_symm_apply y] at hc⟩
          have heq := ((hedge (τ.1⁻¹ y)).resolve_left hnot).1
          rw [show τ.1 (τ.1⁻¹ y) = y from τ.1.apply_symm_apply y] at heq
          dsimp only [y] at heq; linarith).1
      have hmul_le : (k₁ : ℤ) * (W : ℤ) ≤ (n : ℤ) * (W : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg W)
      linarith [hk₁_aff.2]
  · have hall : ∀ u : Fin n, b (τ.1 u) = b u + m u ∧
        (u < τ.1 u → 0 ≤ b u + m u) ∧ (τ.1 u < u → b u + m u < 0) :=
      fun u ↦ (hedge u).resolve_left fun hc ↦ haff ⟨u, hc⟩
    let z0 : Fin n := 0
    have hbz0_lo : -(W : ℤ) ≤ b z0 := by
      linarith [(hall z0).2.1 (Fin.pos_iff_ne_zero.mpr (hne_self z0)), (hmW z0).2]
    let u1 := τ.1⁻¹ z0
    have hbz0_hi : b z0 < 0 := by
      have h1 := (hall u1).2.2 (by
        rw [show τ.1 u1 = z0 from τ.1.apply_symm_apply z0]
        exact Fin.pos_iff_ne_zero.mpr fun h0 ↦
          hne_self z0 (by simpa [u1] using (congrArg τ.1 h0).symm))
      rwa [← (hall u1).1, show τ.1 u1 = z0 from τ.1.apply_symm_apply z0] at h1
    intro v; obtain ⟨k, hk_lt, rfl⟩ := exists_lt_pow_eq τ.2 z0 v
    obtain ⟨hw1, hw2⟩ := perm_walk_bound τ.1 m b W hmW z0 k fun j _ ↦ (hall ((τ.1 ^ j) z0)).1
    have hmul_le : (k + 1 : ℤ) * (W : ℤ) ≤ (n : ℤ) * (W : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg W)
    have hmul_le' : (k : ℤ) * (W : ℤ) ≤ (n : ℤ) * (W : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg W)
    constructor <;> linarith

private lemma ofLex_finset_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → Lex (α →₀ M)) (v : α) : ofLex (∑ u ∈ s, f u) v = ∑ u ∈ s, ofLex (f u) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_prod_hatAKP_of_two_le {K : Type*} [Field K] (aKP : ℕ → ℕ → K)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (τ : {τ : Perm (Fin n) // IsFullCycle τ})
    (g : Lex (Fin n →₀ ℤ)) {N L : ℕ}
    (hN : (n + 1) * (∑ k : Fin n, (ofLex g k - 1).natAbs) + 1 ≤ N) (hNL : N ≤ L) :
    (∏ i : Fin n, hatAKP K aKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0) 1 1).coeff g =
      ∑ b : Fin n → Finset.Ico (-(L : ℤ)) (L : ℤ), ∏ u : Fin n,
        kpNormEntry K aKP N (decide (τ.1 u < u)) (decide (u = τ.1 u))
          ((b u : ℤ) + (ofLex g u - 1)) (b (τ.1 u) : ℤ) := by
  let m : Fin n → ℤ := fun k ↦ ofLex g k - 1
  let W : ℕ := ∑ k : Fin n, (m k).natAbs
  obtain ⟨_, hsupp⟩ := (isFullCycle_iff_isCycle_support hn τ.1).mp τ.2
  have hne_self : ∀ u : Fin n, u ≠ τ.1 u := fun u hEq ↦
    Perm.mem_support.mp (hsupp ▸ Finset.mem_univ u) hEq.symm
  let π : Perm (Fin n) := ((cycleOfSnPrimeEquiv n).symm τ).1
  rw [show (∏ i : Fin n, hatAKP K aKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0) 1 1) =
      ∏ u : Fin n, hatAKP K aKP u (τ.1 u) 1 1 by
    rw [← Equiv.prod_comp π (fun u ↦ hatAKP K aKP u (τ.1 u) 1 1)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show π i = (τ.1 ^ i.1) 0 from cycleOfSnPrimeEquiv_symm_apply τ i,
      pow_succ', Perm.mul_apply]]
  obtain ⟨A, hA_mem, hA_prop, hA_eq⟩ :=
    exists_finset_coeff_prod Finset.univ (fun u ↦ hatAKP K aKP u (τ.1 u) 1 1) g
  rw [hA_eq]; let I := Finset.Ico (-(L : ℤ)) (L : ℤ)
  let H : (Fin n → I) → (Fin n → Lex (Fin n →₀ ℤ)) := fun b u ↦
    toLex (Finsupp.single u ((b u : ℤ) + m u + 1) + Finsupp.single (τ.1 u) (-(b (τ.1 u) : ℤ)))
  have hH_sum : ∀ b : Fin n → I, ∑ u : Fin n, H b u = g := fun b ↦
    ofLex.injective <| Finsupp.ext fun v ↦ by
      rw [ofLex_finset_sum_apply]
      simp only [H, ofLex_toLex, Finsupp.add_apply, Finset.sum_add_distrib]
      have hs1 : (∑ u : Fin n, (Finsupp.single u ((b u : ℤ) + m u + 1)) v) =
          (b v : ℤ) + m v + 1 := by
        rw [Finset.sum_eq_single v (fun u _ huv ↦ Finsupp.single_eq_of_ne huv.symm)
          (fun hv ↦ absurd (Finset.mem_univ v) hv), Finsupp.single_eq_same]
      have hs2 : (∑ u : Fin n, (Finsupp.single (τ.1 u) (-(b (τ.1 u) : ℤ))) v) = -(b v : ℤ) :=
        (Equiv.sum_comp τ.1 fun w ↦ (Finsupp.single w (-(b w : ℤ))) v).trans <| by
          rw [Finset.sum_eq_single v (fun w _ hwv ↦ Finsupp.single_eq_of_ne hwv.symm)
            (fun hv ↦ absurd (Finset.mem_univ v) hv), Finsupp.single_eq_same]
      rw [hs1, hs2]; dsimp only [m]; omega
  have hH_coeff : ∀ (b : Fin n → I) (u : Fin n), (hatAKP K aKP u (τ.1 u) 1 1).coeff (H b u) =
      kpTimePropInf aKP (decide (τ.1 u < u)) ((b u : ℤ) + m u) (b (τ.1 u) : ℤ) := fun b u ↦ by
    rw [coeff_hatAKP_one_one_of_ne aKP (hne_self u),
      ite_eq_left fun w hwu hwv ↦ by simp [H, hwu, hwv],
      show ofLex (H b u) u - 1 = (b u : ℤ) + m u by simp [H, hne_self u],
      show -ofLex (H b u) (τ.1 u) = (b (τ.1 u) : ℤ) by simp [H, (hne_self u).symm]]
  have hH_inj : Function.Injective H := fun b₁ b₂ hEq ↦ by
    ext v; have hv := congrArg
      (fun x : Fin n → Lex (Fin n →₀ ℤ) ↦ (ofLex (x (τ.1⁻¹ v)) : Fin n →₀ ℤ) v) hEq
    have hne' : τ.1⁻¹ v ≠ v := fun h0 ↦ hne_self v (by simpa using congrArg τ.1 h0)
    simpa only [H, ofLex_toLex, Finsupp.add_apply, show τ.1 (τ.1⁻¹ v) = v from
      τ.1.apply_symm_apply v, Finsupp.single_eq_of_ne hne'.symm, zero_add,
      Finsupp.single_eq_same, neg_inj] using hv
  have hnorm_eq : ∀ b : Fin n → I,
      (∏ u : Fin n, kpNormEntry K aKP N (decide (τ.1 u < u)) (decide (u = τ.1 u))
          ((b u : ℤ) + (ofLex g u - 1)) (b (τ.1 u) : ℤ)) =
        ∏ u : Fin n, kpTimePropInf aKP (decide (τ.1 u < u))
          ((b u : ℤ) + (ofLex g u - 1)) (b (τ.1 u) : ℤ) := fun b ↦ by
    by_cases hnz : (∏ u : Fin n,
        kpTimePropInf aKP (decide (τ.1 u < u)) ((b u : ℤ) + m u) (b (τ.1 u) : ℤ)) = 0
    · dsimp only [m] at hnz; rw [hnz]
      obtain ⟨u₀, _, hu₀⟩ := Finset.prod_eq_zero_iff.mp hnz
      refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
      rw [kpNormEntry, decide_eq_false (hne_self u₀), ite_eq_right (by simp), sub_zero,
        kpTimeProp_eq_ite_kpTimePropInf, hu₀, ite_self]
    · have hbnd := cycleBound_of_prod_kpTimePropInf_ne_zero aKP hn τ m (fun v ↦ (b v : ℤ)) hnz
      have hNW : (n : ℤ) * (W : ℤ) + (W : ℤ) + 1 ≤ (N : ℤ) := by
        exact_mod_cast (show n * W + W + 1 ≤ N by dsimp only [W, m]; linarith)
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hu_bnd := hbnd u; have hv_bnd := hbnd (τ.1 u)
      have hmu_le : m u ≤ (W : ℤ) := by
        have := Finset.single_le_sum (f := fun k : Fin n ↦ (m k).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u); omega
      dsimp only [W, m] at hu_bnd hv_bnd hmu_le hNW
      rw [kpNormEntry, decide_eq_false (hne_self u), ite_eq_right (by simp), sub_zero,
        kpTimeProp_eq_ite_kpTimePropInf, ite_eq_left fun _ ↦ ⟨by omega, by omega⟩]
  dsimp only [m] at hH_coeff; simp_rw [hnorm_eq, ← hH_coeff]; classical
  let A₀ := A.filter fun h ↦ (∏ u : Fin n, (hatAKP K aKP u (τ.1 u) 1 1).coeff (h u)) ≠ 0
  rw [show (∑ h ∈ A, ∏ u : Fin n, (hatAKP K aKP u (τ.1 u) 1 1).coeff (h u)) =
      ∑ h ∈ A₀, ∏ u : Fin n, (hatAKP K aKP u (τ.1 u) 1 1).coeff (h u) from
    (Finset.sum_subset (Finset.filter_subset _ A) fun h hh hnot ↦ by
      by_contra hnz; exact hnot (Finset.mem_filter.mpr ⟨hh, hnz⟩)).symm]
  have hsub_img : A₀ ⊆ Finset.univ.image H := fun h hh₀ ↦ by
    obtain ⟨hhA, hnz⟩ := Finset.mem_filter.mp hh₀
    have hsum_g := (hA_prop h hhA).2
    have hsupp_h : ∀ u : Fin n, ∀ w, w ≠ u → w ≠ τ.1 u → ofLex (h u) w = 0 := fun u ↦ by
      have hu_nz := (Finset.prod_ne_zero_iff.mp hnz) u (Finset.mem_univ u)
      rw [coeff_hatAKP_one_one_of_ne aKP (hne_self u)] at hu_nz
      by_contra hnot; exact hu_nz (ite_eq_right hnot)
    let bRaw : Fin n → ℤ := fun v ↦ -ofLex (h (τ.1⁻¹ v)) v
    have hh_eq : ∀ u : Fin n, h u = toLex (Finsupp.single u (bRaw u + m u + 1) +
        Finsupp.single (τ.1 u) (-bRaw (τ.1 u))) := fun u ↦
      ofLex.injective <| Finsupp.ext fun w ↦ by
        by_cases hwu : w = u
        · subst hwu; have hsum_u := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x w) hsum_g
          rw [ofLex_finset_sum_apply] at hsum_u
          have hpair : (∑ x : Fin n, ofLex (h x) w) = ofLex (h w) w + ofLex (h (τ.1⁻¹ w)) w := by
            have hne_inv : τ.1⁻¹ w ≠ w := fun hEq ↦ hne_self w (by simpa using congrArg τ.1 hEq)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_inv, Finset.mem_univ _⟩),
              Finset.sum_eq_zero fun x hx ↦ hsupp_h x w
                (Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1)
                fun htw ↦ (Finset.mem_erase.mp hx).1 (by simp [htw]), add_zero]
          rw [hpair] at hsum_u
          simp only [ofLex_toLex, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (hne_self w), add_zero]; dsimp only [bRaw, m]; omega
        · by_cases hwv : w = τ.1 u
          · subst hwv; simp [(hne_self u).symm, bRaw]
          · simp [hwu, hwv, hsupp_h u w hwu hwv]
    have hprod_inf_nz :
        (∏ u : Fin n, kpTimePropInf aKP (decide (τ.1 u < u)) (bRaw u + m u) (bRaw (τ.1 u))) ≠ 0 :=
      mt (fun h0 ↦ by
        rw [← h0]; refine Finset.prod_congr rfl fun u _ ↦ ?_
        rw [hh_eq u, coeff_hatAKP_one_one_of_ne aKP (hne_self u),
          ite_eq_left fun w hwu hwv ↦ by simp [hwu, hwv]]
        simp [hne_self u, (hne_self u).symm]) hnz
    have hbnd := cycleBound_of_prod_kpTimePropInf_ne_zero aKP hn τ m bRaw hprod_inf_nz
    have hNWL : n * W + 1 ≤ L := by dsimp only [W, m]; nlinarith
    let b : Fin n → I := fun v ↦ ⟨bRaw v, Finset.mem_Ico.mpr
      ⟨by have h1 := (hbnd v).1; dsimp only [W, m] at hNWL h1; omega,
       by have h2 := (hbnd v).2; dsimp only [W, m] at hNWL h2; omega⟩⟩
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, (funext hh_eq).symm⟩
  symm
  rw [← Finset.sum_image (f := fun h ↦ ∏ u : Fin n, (hatAKP K aKP u (τ.1 u) 1 1).coeff (h u))
    fun _ _ _ _ hEq ↦ hH_inj hEq]
  refine (Finset.sum_subset hsub_img fun h hh hnot ↦ ?_).symm
  by_contra hnz; rcases Finset.mem_image.mp hh with ⟨b, _, rfl⟩
  exact hnot (Finset.mem_filter.mpr
    ⟨hA_mem (H b) (fun _ hu ↦ absurd (Finset.mem_univ _) hu) (hH_sum b)
      (fun u _ ↦ (Finset.prod_ne_zero_iff.mp hnz) u (Finset.mem_univ u)), hnz⟩)

/-- Zhou's connected bosonic $n$-point generating series formula for `logTauKP` for `n ≥ 2`
(`Zhang_Type_B.tex` Theorem 2.1, `\eqref{nPFKP2}`, citing Zhou 2015a Theorem 5.3). -/
theorem thm_nPFKP2 (K : Type*) [Field K] [CharZero K] (aKP : ℕ → ℕ → K)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    nPointSeries K (logTauKP K aKP) n =
      ((-1 : K) ^ (n - 1)) •
        ∑ τ : {τ : Perm (Fin n) // IsFullCycle τ},
          ∏ i : Fin n,
            hatAKP K aKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0) 1 1 -
      if h : n = 2 then h ▸ kpTwoPtCorrection K else 0 := by
  ext g
  let m : Fin n → ℤ := fun k ↦ ofLex g k - 1
  let W : ℕ := ∑ k : Fin n, (m k).natAbs
  let N : ℕ := (n + 1) * W + 1
  have hcycle_eq : ∀ L : ℕ, N ≤ L → kpCycleBlock K aKP m N L Finset.univ =
      ((-1 : K) ^ (n - 1)) * ∑ τ : {τ : Perm (Fin n) // IsFullCycle τ},
        (∏ i : Fin n, hatAKP K aKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0) 1 1).coeff g := by
    intro L hNL; dsimp only [kpCycleBlock]; rw [Finset.card_univ, Fintype.card_fin]; congr 1
    let eSub : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n := Equiv.subtypeUnivEquiv Finset.mem_univ
    let eTau : {τ : Perm ↥(Finset.univ : Finset (Fin n)) //
        ∀ x y : ↥(Finset.univ : Finset (Fin n)), τ.SameCycle x y} ≃
        {τ : Perm (Fin n) // IsFullCycle τ} :=
      { toFun := fun τ ↦ ⟨eSub.permCongr τ.1, by
          rw [isFullCycle_def]; intro x y; obtain ⟨z, hz⟩ := τ.2 (eSub.symm x) (eSub.symm y)
          have hp : eSub.permCongr τ.1 ^ z = eSub.permCongr (τ.1 ^ z) :=
            (map_zpow (MonoidHom.mk' eSub.permCongr
              fun a b ↦ by ext; simp [Perm.mul_apply]) τ.1 z).symm
          exact ⟨z, by rw [hp, Equiv.permCongr_apply, hz, eSub.apply_symm_apply]⟩⟩
        invFun := fun τ ↦ ⟨eSub.symm.permCongr τ.1, fun x y ↦ by
          have hsc := τ.2; rw [isFullCycle_def] at hsc; obtain ⟨z, hz⟩ := hsc (eSub x) (eSub y)
          have hp : eSub.symm.permCongr τ.1 ^ z = eSub.symm.permCongr (τ.1 ^ z) :=
            (map_zpow (MonoidHom.mk' eSub.symm.permCongr
              fun a b ↦ by ext; simp [Perm.mul_apply]) τ.1 z).symm
          exact ⟨z, by rw [hp, Equiv.permCongr_apply, Equiv.symm_symm, hz, eSub.symm_apply_apply]⟩⟩
        left_inv := fun _ ↦ Subtype.ext (by ext x; simp)
        right_inv := fun _ ↦ Subtype.ext (by ext x; simp) }
    rw [← eTau.symm.sum_comp]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [coeff_prod_hatAKP_of_two_le aKP hn τ g le_rfl hNL]
    let eB : (↥(Finset.univ : Finset (Fin n)) → Finset.Ico (-(L : ℤ)) (L : ℤ)) ≃
        (Fin n → Finset.Ico (-(L : ℤ)) (L : ℤ)) := eSub.arrowCongr (Equiv.refl _)
    rw [← eB.symm.sum_comp]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← eSub.symm.prod_comp]; refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [show decide (eSub.symm u = (eTau.symm τ).1 (eSub.symm u)) = decide (u = τ.1 u) from
      decide_eq_decide.mpr Subtype.ext_iff]; rfl
  simp only [HahnSeries.coeff_sub', Pi.sub_apply, HahnSeries.coeff_smul, smul_eq_mul,
    HahnSeries.coeff_sum]
  by_cases hg2 : ∀ k : Fin n, 2 ≤ ofLex g k
  · let m' : Fin n → ℕ+ :=
      fun k ↦ ⟨(ofLex g k - 1).toNat, Int.lt_toNat.mpr (by have := hg2 k; omega)⟩
    have hm_eq : (fun k ↦ ((m' k : ℕ) : ℤ)) = m := funext fun k ↦ by
      simp only [m', m, PNat.mk_coe]; have := hg2 k; omega
    have hN_sum : ∑ r : Fin n, (m' r : ℕ) ≤ N := by
      rw [show ∑ r : Fin n, (m' r : ℕ) = W from Finset.sum_congr rfl fun r _ ↦ by
        simp only [m', m, PNat.mk_coe]; have := hg2 r; omega]
      dsimp only [N]; nlinarith
    obtain ⟨L₀, hNL₀, hL₀⟩ := constantCoeff_foldr_pderiv_logTauKP aKP m' hN_sum
    rw [coeff_nPointSeries, dite_eq_left hg2, hL₀ L₀ le_rfl, hm_eq, hcycle_eq L₀ hNL₀]
    have hcorr0 : (if h : n = 2 then h ▸ kpTwoPtCorrection K else 0).coeff g = 0 := by
      by_cases hn_eq : n = 2
      · subst hn_eq; rw [dite_eq_left rfl, coeff_kpTwoPtCorrection,
          ite_eq_right (by have := hg2 0; have := hg2 1; omega)]
      · simp [hn_eq]
    rw [hcorr0, sub_zero]
  · obtain ⟨r, hr⟩ := Classical.not_forall.mp hg2
    obtain ⟨L₀, hNL₀, hL₀⟩ :=
      kpCycleBlock_univ_of_exists_nonpos aKP hn m ⟨r, by dsimp only [m]; omega⟩ N
    rw [coeff_nPointSeries, dite_eq_right hg2, ← hcycle_eq L₀ hNL₀, hL₀ L₀ le_rfl]
    by_cases hn_eq : n = 2
    · subst hn_eq; rw [dite_eq_left rfl, coeff_kpTwoPtCorrection]; dsimp only [m]
      have hiff : (2 = 2 ∧ ofLex g ⟨1, by omega⟩ - 1 < 0 ∧
          ofLex g ⟨0, by omega⟩ - 1 + (ofLex g ⟨1, by omega⟩ - 1) = 0) ↔
          (2 ≤ ofLex g 0 ∧ ofLex g 0 + ofLex g 1 = 2) := by
        change (2 = 2 ∧ ofLex g 1 - 1 < 0 ∧ ofLex g 0 - 1 + (ofLex g 1 - 1) = 0) ↔ _; omega
      by_cases hc : 2 ≤ ofLex g 0 ∧ ofLex g 0 + ofLex g 1 = 2
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; exact (sub_self _).symm
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, sub_zero]
    · simp [hn_eq]

/-- Zhou's connected bosonic $n$-point generating series formula for `logTauKP` for all `n ≥ 1`
(`Zhang_Type_B.tex` Theorem 2.1, `\eqref{nPFKP2}`, extended uniformly to `n = 1`). -/
theorem thm_nPFKP2_all (K : Type*) [Field K] [CharZero K] (aKP : ℕ → ℕ → K)
    (n : ℕ) [NeZero n] :
    nPointSeries K (logTauKP K aKP) n =
      ((-1 : K) ^ (n - 1)) •
        ∑ τ : {τ : Perm (Fin n) // IsFullCycle τ},
          ∏ i : Fin n,
            hatAKP K aKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0) 1 1 -
      if h : n = 2 then h ▸ kpTwoPtCorrection K else 0 := by
  rcases lt_or_ge n 2 with hn1 | hn2
  · obtain rfl : n = 1 := by have := NeZero.pos n; omega
    ext g
    let τ₀ : {τ : Perm (Fin 1) // IsFullCycle τ} :=
      ⟨1, by rw [isFullCycle_def]; intro _ _; exact ⟨0, Subsingleton.elim _ _⟩⟩
    have huniv_τ : (Finset.univ : Finset {τ : Perm (Fin 1) // IsFullCycle τ}) = {τ₀} := by
      ext τ; simp [Subsingleton.elim τ τ₀]
    rw [dite_eq_right (by decide : ¬ 1 = 2), sub_zero, Nat.sub_self, pow_zero, one_smul,
      huniv_τ, Finset.sum_singleton, Fin.prod_univ_one, show τ₀.1 = 1 from rfl]
    simp only [one_pow, Perm.one_apply, hatAKP_def, invSubExpansion_def, ↓reduceIte,
      zero_add, genSeriesKP_def, inv_one, Units.val_one, one_smul, zInv_def,
      HahnSeries.coeff_single_mul, one_mul, mul_one, coeff_bivNonnegSeries]
    rw [coeff_nPointSeries]
    set h' := g - toLex (Finsupp.single (0 : Fin 1) (1 : ℤ)) -
      toLex (Finsupp.single (0 : Fin 1) (1 : ℤ))
    have hh'0 : ofLex h' 0 = ofLex g 0 - 2 := by simp [h']; omega
    by_cases hg2 : ∀ k : Fin 1, 2 ≤ ofLex g k
    · have hg0 : 2 ≤ ofLex g 0 := hg2 0
      let d : ℕ := (ofLex g 0 - 2).toNat
      have hnn : ∀ k : Fin 1, 0 ≤ ofLex h' k := fun k ↦ by
        rw [Subsingleton.elim k 0, hh'0]; omega
      rw [dite_eq_left hg2, ite_eq_left hnn]
      have hrhs : (∑ c ∈ Finset.range ((ofLex h' 0).toNat + 1),
            ∑ p ∈ Finset.range ((ofLex h' 0).toNat + 1),
              if toLex (Finsupp.single (0 : Fin 1) (c : ℤ) + Finsupp.single 0 (p : ℤ)) = h' then
                aKP c p else 0) = ∑ c ∈ Finset.range (d + 1), aKP c (d - c) := by
        rw [show (ofLex h' 0).toNat = d by rw [hh'0]]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hcd : c ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
        rw [Finset.sum_eq_single (d - c)]
        · exact ite_eq_left (ofLex.injective <| Finsupp.ext fun k ↦ by
            rw [Subsingleton.elim k 0, hh'0]; simp; omega)
        · intro p _ hpne; refine ite_eq_right fun hEq ↦ hpne ?_
          have hk := congrArg (fun x : Lex (Fin 1 →₀ ℤ) ↦ ofLex x 0) hEq
          simp only [ofLex_toLex, Finsupp.add_apply, Finsupp.single_eq_same, hh'0] at hk; omega
        · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hrhs]
      let m' : Fin 1 → ℕ+ :=
        fun k ↦ ⟨(ofLex g k - 1).toNat, Int.lt_toNat.mpr (by have := hg2 k; omega)⟩
      obtain ⟨L₀, _, hL₀⟩ := constantCoeff_foldr_pderiv_logTauKP aKP m' (N := d + 2)
        (by simp [m', d, PNat.mk_coe]; omega)
      rw [hL₀ L₀ le_rfl]; dsimp only [kpCycleBlock]
      let τ₁ : {τ : Perm ↥(Finset.univ : Finset (Fin 1)) //
          ∀ x y : ↥(Finset.univ : Finset (Fin 1)), τ.SameCycle x y} :=
        ⟨1, fun _ y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
      have huniv1 : (Finset.univ : Finset {τ : Perm ↥(Finset.univ : Finset (Fin 1)) //
          ∀ x y : ↥(Finset.univ : Finset (Fin 1)), τ.SameCycle x y}) = {τ₁} := by
        ext τ; simp [Subsingleton.elim τ τ₁]
      let p1 : Perm ↥(Finset.univ : Finset (Fin 1)) := 1
      rw [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul, huniv1,
        Finset.sum_singleton, show τ₁.1 = p1 from rfl]
      let u0 : ↥(Finset.univ : Finset (Fin 1)) := ⟨0, Finset.mem_univ 0⟩
      let eU : (↥(Finset.univ : Finset (Fin 1)) → Finset.Ico (-(L₀ : ℤ)) (L₀ : ℤ)) ≃
          Finset.Ico (-(L₀ : ℤ)) (L₀ : ℤ) :=
        { toFun := fun f ↦ f u0, invFun := fun z _ ↦ z
          left_inv := fun f ↦ funext fun i ↦ congrArg f (Subsingleton.elim u0 i)
          right_inv := fun _ ↦ rfl }
      rw [← eU.symm.sum_comp]
      simp_rw [show ∀ z i, ((eU.symm z i) : ℤ) = (z : ℤ) from fun _ _ ↦ rfl]
      rw [(Finset.Ico (-(L₀ : ℤ)) (L₀ : ℤ)).sum_coe_sort fun x : ℤ ↦
        ∏ i : ↥(Finset.univ : Finset (Fin 1)),
          kpNormEntry K aKP (d + 2) (decide ((p1 i).1 < i.1)) (decide (i = p1 i))
            (x + ((m' i.1 : ℕ) : ℤ)) x]
      have hterm1 : ∀ x ∈ Finset.Ico (-(L₀ : ℤ)) (L₀ : ℤ),
          (∏ i : ↥(Finset.univ : Finset (Fin 1)),
            kpNormEntry K aKP (d + 2) (decide ((p1 i).1 < i.1)) (decide (i = p1 i))
              (x + ((m' i.1 : ℕ) : ℤ)) x) =
          if -(d + 1 : ℤ) ≤ x ∧ x < 0 then aKP (x + (d + 1)).toNat (-x - 1).toNat else 0 := by
        intro x _; rw [Fintype.prod_subsingleton _ u0]
        have hm0 : (m' 0 : ℕ) = d + 1 := by simp [m', d, PNat.mk_coe]; omega
        simp only [p1, Perm.one_apply, lt_self_iff_false, decide_false, decide_true, true_and, u0,
          hm0, kpNormEntry, kpTimeProp_def, Bool.false_eq_true, ↓reduceIte, kpProp_def]
        split_ifs <;> first | (norm_num; done) | (rw [sub_zero]; done) | (exfalso; omega)
      rw [Finset.sum_congr rfl fun x hx ↦ hterm1 x hx]
      let embC : ℕ → ℤ := fun c ↦ (c : ℤ) - (d + 1 : ℤ)
      have himg_sub : (Finset.range (d + 1)).image embC ⊆ Finset.Ico (-(L₀ : ℤ)) (L₀ : ℤ) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
        rw [Finset.mem_range] at hc; rw [Finset.mem_Ico]; dsimp only [embC]; omega
      rw [← Finset.sum_subset himg_sub fun x _ hnot ↦ ite_eq_right fun hcond ↦ hnot
          (Finset.mem_image.mpr ⟨(x + (d + 1)).toNat, Finset.mem_range.mpr (by omega),
            by dsimp only [embC]; omega⟩),
        Finset.sum_image fun c₁ _ c₂ _ hEq ↦ by dsimp only [embC] at hEq; omega]
      refine Finset.sum_congr rfl fun c hc ↦ ?_; rw [Finset.mem_range] at hc
      rw [ite_eq_left ⟨by dsimp only [embC]; omega, by dsimp only [embC]; omega⟩]
      congr 1 <;> (dsimp only [embC]; omega)
    · rw [dite_eq_right hg2, ite_eq_right fun hp ↦ hg2 fun k ↦ by
        rw [Subsingleton.elim k 0]; have h0 := hp 0; rw [hh'0] at h0; omega]
  · exact thm_nPFKP2 K aKP hn2

end GeneratingSeries

end Papers.arxiv_2506_00451

end
