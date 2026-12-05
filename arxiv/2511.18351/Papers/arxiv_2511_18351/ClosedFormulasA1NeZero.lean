module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Voalaza Mahavily Romuald Aubert, Benjamin
   Randrianirina, "Explicit Formulas and Combinatorial Interpretation of Triangular Arrays",
   arXiv:2511.18351, https://arxiv.org/abs/2511.18351. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18351.Defs
public import Papers.arxiv_2511_18351.LatticePaths
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Basis.Basic

import PaperLib.Combinatorics.Enumerative.PartitionStats
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Closed Formulas for Affine GKP Triangular Arrays (`a₁ ≠ 0`)

Formalization of Section 4.1 (compiled lines 768--846, excluding generating-series ODEs) together
with the `a₁ ≠ 0` applications from Section 4.2 (Eq. `\eqref{fnkfromgram12}`, line 910) and
Section 4.3 (Eq. `\eqref{tnkn}`, line 971) of Aubert and Randrianirina, *Explicit Formulas and
Combinatorial Interpretation of Triangular Arrays* (`arXiv:2511.18351`), reusing `prodAffPoly`,
`Combinatorics.generalizedStirling`, `degenerateDescFactorial`, and `descPochhammer`.
-/

public section

namespace Papers.arxiv_2511_18351

open Finset Polynomial

/-! ### 1. Falling-Pochhammer Polynomial Basis and Coefficient Functional -/

section DescPochBasis

/-- The falling-Pochhammer basis `(descPochhammer R k)_{k ∈ ℕ}` of `R[X]`. -/
noncomputable def descPochBasis (R : Type*) [CommRing R] : Module.Basis ℕ R R[X] :=
  let stirlingVec : ℕ → ℕ →₀ R := fun i ↦
    ∑ k ∈ Finset.range (i + 1), Finsupp.single k (Nat.stirlingSecond i k : R)
  let toFun : R[X] →ₗ[R] ℕ →₀ R :=
    (Finsupp.linearCombination R stirlingVec).comp (Polynomial.basisMonomials R).repr.toLinearMap
  let invFun : (ℕ →₀ R) →ₗ[R] R[X] := Finsupp.linearCombination R (descPochhammer R)
  have hstirling : ∀ i m : ℕ, stirlingVec i m = (Nat.stirlingSecond i m : R) := fun i m ↦ by
    classical
    simp only [stirlingVec, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with h
    · rfl
    · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : i < m)]
  have hleft : invFun.comp toFun = (LinearMap.id : R[X] →ₗ[R] R[X]) := by
    refine (Polynomial.basisMonomials R).ext fun i ↦ ?_
    simp only [invFun, toFun, LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul, stirlingVec, map_sum]
    rw [Polynomial.coe_basisMonomials]; dsimp only
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul,
      X_pow_eq_sum_stirlingSecond_descPochhammer R i]
  have hright : toFun.comp invFun = (LinearMap.id : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R)) := by
    refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, invFun,
      Finsupp.linearCombination_single, one_smul, LinearMap.id_apply, toFun, LinearEquiv.coe_coe]
    rw [descPochhammer_eq_sum_signedStirlingFirst R n]
    simp_rw [← Int.cast_smul_eq_zsmul R, map_sum, map_smul, Finsupp.linearCombination_apply]
    ext m
    simp only [Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    have hbasis : ∀ j : ℕ,
        (Polynomial.basisMonomials R).repr ((X : R[X]) ^ j) = Finsupp.single j 1 := fun j ↦ by
      rw [show (X : R[X]) ^ j = Polynomial.basisMonomials R j by
        simp [Polynomial.coe_basisMonomials, ← Polynomial.C_mul_X_pow_eq_monomial],
        Module.Basis.repr_self]
    have hsum :
        ∑ x ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n x : R) *
            (((Polynomial.basisMonomials R).repr ((X : R[X]) ^ x)).sum
              fun i a ↦ a • stirlingVec i) m =
          ((∑ x ∈ Finset.range (n + 1),
            Nat.signedStirlingFirst n x * (Nat.stirlingSecond x m : ℤ) : ℤ) : R) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hbasis j, Finsupp.sum_single_index (by simp), one_smul, hstirling]
    rw [hsum, Nat.sum_signedStirlingFirst_mul_stirlingSecond n m]
    split_ifs <;> simp
  Module.Basis.ofRepr
    { toFun := toFun, invFun := invFun, map_add' := toFun.map_add, map_smul' := toFun.map_smul,
      left_inv := fun P ↦ LinearMap.congr_fun hleft P,
      right_inv := fun v ↦ LinearMap.congr_fun hright v }

@[simp, grind =]
theorem descPochBasis_apply (R : Type*) [CommRing R] (k : ℕ) :
    descPochBasis R k = descPochhammer R k := by
  simp [descPochBasis]

variable {R : Type*} [CommRing R]

/-- The `k`-th falling-Pochhammer coordinate `[x^{(\underline{k})}] P(x)` of `P : R[X]`. -/
noncomputable def descPochCoeff (P : R[X]) (k : ℕ) : R :=
  (descPochBasis R).repr P k

theorem descPochCoeff_def (P : R[X]) (k : ℕ) :
    descPochCoeff P k = (descPochBasis R).repr P k := by rfl

@[simp, grind =]
theorem descPochCoeff_descPochhammer (m k : ℕ) :
    descPochCoeff (descPochhammer R m) k = if m = k then 1 else 0 := by
  classical
  rw [descPochCoeff_def, ← descPochBasis_apply R m, Module.Basis.repr_self_apply]

@[simp] theorem descPochCoeff_zero (k : ℕ) : descPochCoeff (0 : R[X]) k = 0 := by
  simp [descPochCoeff_def]

@[simp] theorem descPochCoeff_add (P Q : R[X]) (k : ℕ) :
    descPochCoeff (P + Q) k = descPochCoeff P k + descPochCoeff Q k := by simp [descPochCoeff_def]

@[simp] theorem descPochCoeff_sub (P Q : R[X]) (k : ℕ) :
    descPochCoeff (P - Q) k = descPochCoeff P k - descPochCoeff Q k := by simp [descPochCoeff_def]

@[simp] theorem descPochCoeff_neg (P : R[X]) (k : ℕ) :
    descPochCoeff (-P) k = -descPochCoeff P k := by simp [descPochCoeff_def]

@[simp] theorem descPochCoeff_smul (c : R) (P : R[X]) (k : ℕ) :
    descPochCoeff (c • P) k = c * descPochCoeff P k := by simp [descPochCoeff_def]

@[simp] theorem descPochCoeff_C_mul (c : R) (P : R[X]) (k : ℕ) :
    descPochCoeff (C c * P) k = c * descPochCoeff P k := by
  rw [← smul_eq_C_mul, descPochCoeff_smul]

@[simp] theorem descPochCoeff_one (k : ℕ) :
    descPochCoeff (1 : R[X]) k = if k = 0 then 1 else 0 := by
  rw [← descPochhammer_zero R, descPochCoeff_descPochhammer]; simp [eq_comm]

@[simp] theorem descPochCoeff_C (c : R) (k : ℕ) :
    descPochCoeff (C c) k = if k = 0 then c else 0 := by
  rw [← mul_one (C c), descPochCoeff_C_mul, descPochCoeff_one]; split_ifs <;> simp

@[simp] theorem descPochCoeff_X (k : ℕ) :
    descPochCoeff (X : R[X]) k = if k = 1 then 1 else 0 := by
  rw [← descPochhammer_one R, descPochCoeff_descPochhammer]
  by_cases hk : k = 1 <;> simp [hk, eq_comm]

theorem descPochCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    descPochCoeff (∑ i ∈ s, f i) k = ∑ i ∈ s, descPochCoeff (f i) k := by simp [descPochCoeff_def]

/-- Falling-Pochhammer coordinates vanish strictly above the degree of `P`. -/
theorem descPochCoeff_eq_zero_of_natDegree_lt {P : R[X]} {k : ℕ} (hk : P.natDegree < k) :
    descPochCoeff P k = 0 := by
  have hP : P = ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) *
      ∑ j ∈ Finset.range (i + 1), (Nat.stirlingSecond i j : R) • descPochhammer R j := by
    conv_lhs => rw [P.as_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, X_pow_eq_sum_stirlingSecond_descPochhammer]
  conv_lhs => rw [hP]
  simp only [descPochCoeff_sum, descPochCoeff_C_mul, descPochCoeff_smul,
    descPochCoeff_descPochhammer]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
  rw [Finset.sum_eq_zero fun j hj ↦ by simp [(lt_of_lt_of_le (Finset.mem_range.mp hj) hik).ne],
    mul_zero]

/-- Falling-Pochhammer expansion of `P` up to any bound `N > P.natDegree`. -/
theorem eq_sum_descPochCoeff_of_natDegree_lt {P : R[X]} {N : ℕ} (hN : P.natDegree < N) :
    P = ∑ k ∈ Finset.range N, C (descPochCoeff P k) * descPochhammer R k := by
  have hsupp : (descPochBasis R).repr P ∈ Finsupp.supported R R (Finset.range N : Set ℕ) := by
    rw [Finsupp.mem_supported']
    intro k hk; rw [Finset.mem_coe, Finset.mem_range, not_lt] at hk
    exact descPochCoeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hN hk)
  have hcomb := (descPochBasis R).linearCombination_repr P
  rw [Finsupp.linearCombination_apply_of_mem_supported _ hsupp] at hcomb
  conv_lhs => rw [← hcomb]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [descPochCoeff_def, descPochBasis_apply, smul_eq_C_mul]

/-- Canonical falling-Pochhammer expansion of `P : R[X]`. -/
theorem P_eq_sum_descPochCoeff (P : R[X]) :
    P = ∑ k ∈ Finset.range (P.natDegree + 1), C (descPochCoeff P k) * descPochhammer R k :=
  eq_sum_descPochCoeff_of_natDegree_lt (Nat.lt_succ_self P.natDegree)

private theorem X_mul_descPochhammer (k : ℕ) :
    X * descPochhammer R k = descPochhammer R (k + 1) + (k : R) • descPochhammer R k := by
  rw [descPochhammer_succ_right, ← C_eq_natCast, smul_eq_C_mul]; ring

@[simp] theorem descPochCoeff_X_mul_zero (P : R[X]) : descPochCoeff (X * P) 0 = 0 := by
  rw [P_eq_sum_descPochCoeff P, Finset.mul_sum]
  simp_rw [mul_left_comm X (C _), X_mul_descPochhammer, descPochCoeff_sum, descPochCoeff_C_mul,
    descPochCoeff_add, descPochCoeff_smul, descPochCoeff_descPochhammer]
  exact Finset.sum_eq_zero fun j _ ↦ by cases j <;> simp

@[simp] theorem descPochCoeff_X_mul_succ (P : R[X]) (k : ℕ) :
    descPochCoeff (X * P) (k + 1) =
      ((k + 1 : ℕ) : R) * descPochCoeff P (k + 1) + descPochCoeff P k := by
  let N := max P.natDegree (k + 1) + 1
  conv_lhs => rw [eq_sum_descPochCoeff_of_natDegree_lt (P := P) (N := N) (by omega)]
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm X (C _), X_mul_descPochhammer, descPochCoeff_sum, descPochCoeff_C_mul,
    descPochCoeff_add, descPochCoeff_smul, descPochCoeff_descPochhammer, mul_add,
    Finset.sum_add_distrib]
  rw [Finset.sum_eq_single k (fun _ _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
    Finset.sum_eq_single (k + 1) (fun _ _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  simp [mul_comm, add_comm]

theorem descPochCoeff_X_mul (P : R[X]) (k : ℕ) :
    descPochCoeff (X * P) k =
      (k : R) * descPochCoeff P k + if k = 0 then 0 else descPochCoeff P (k - 1) := by
  cases k <;> simp

end DescPochBasis

/-! ### 2. Closed Formulas for Unit-Step GKP Arrays with `a₁ ≠ 0` -/

section CaseA1NeZero

/-- Degree bound for the affine linear factor product `prodAffPoly a₂ a₁ a₀ n`. -/
theorem prodAffPoly_natDegree_le {R : Type*} [CommRing R] (a₂ a₁ a₀ : R) (n : ℕ) :
    (prodAffPoly a₂ a₁ a₀ n).natDegree ≤ n := by
  rw [prodAffPoly_def]
  calc (∏ l ∈ Finset.Icc 1 n, (C (a₀ + a₂ * (l : R)) + C a₁ * X)).natDegree
      ≤ ∑ l ∈ Finset.Icc 1 n, (C (a₀ + a₂ * (l : R)) + C a₁ * X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _l ∈ Finset.Icc 1 n, 1 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hc : (C (a₀ + a₂ * (l : R))).natDegree ≤ 1 := by rw [natDegree_C]; exact Nat.zero_le 1
        exact (Polynomial.natDegree_add_le (C (a₀ + a₂ * (l : R))) (C a₁ * X)).trans
          (max_le hc ((Polynomial.natDegree_C_mul_le a₁ X).trans natDegree_X_le))
    _ = n := by simp

/-- Ring form of the falling-Pochhammer formula for unit-step GKP arrays. -/
theorem lem11_ring {R : Type*} [CommRing R] {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R}
    (hF : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F) (n k : ℕ) :
    descPochCoeff (prodAffPoly a₂ a₁ a₀ n) k = a₁ ^ k * F n k := by
  let G : ℕ → ℕ → R := fun m j ↦ descPochCoeff (prodAffPoly a₂ a₁ a₀ m) j
  have hG : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ a₁) G := by
    refine ⟨⟨by simp [G], fun m j hmj ↦ descPochCoeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (prodAffPoly_natDegree_le a₂ a₁ a₀ m) hmj)⟩, fun m ↦ ?_, fun m j ↦ ?_⟩
    · dsimp only [G]
      rw [prodAffPoly_succ, mul_comm, add_mul, mul_assoc, descPochCoeff_add, descPochCoeff_C_mul,
        descPochCoeff_C_mul, descPochCoeff_X_mul_zero, mul_zero, add_zero, gkpCoeff_apply]; ring
    · dsimp only [G]
      rw [prodAffPoly_succ, mul_comm, add_mul, mul_assoc, descPochCoeff_add, descPochCoeff_C_mul,
        descPochCoeff_C_mul, descPochCoeff_X_mul_succ, gkpCoeff_apply]; ring
  exact cor1_b1_zero hG hF n k

/-- Field form expressing `F n k` via the `k`-th falling-Pochhammer coefficient of `prodAffPoly`. -/
theorem lem11 {K : Type*} [Field K] {a₂ a₁ a₀ : K} (ha₁ : a₁ ≠ 0) {F : ℕ → ℕ → K}
    (hF : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F) (n k : ℕ) :
    F n k = (a₁ ^ k)⁻¹ * descPochCoeff (prodAffPoly a₂ a₁ a₀ n) k := by
  rw [lem11_ring hF n k, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k ha₁), one_mul]

private theorem descPochhammer_natDegree_le (R : Type*) [CommRing R] (n : ℕ) :
    (descPochhammer R n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (X - (m : R[X])).natDegree ≤ 1 := by
      rw [← C_eq_natCast]
      exact (natDegree_sub_le X (C (m : R))).trans (max_le natDegree_X_le (by simp))
    omega

private theorem neg_one_pow_sub {R : Type*} [CommRing R] {k j : ℕ} (hjk : j ≤ k) :
    (-1 : R) ^ (k - j) = (-1 : R) ^ k * (-1 : R) ^ j := by
  have hk : (-1 : R) ^ k = (-1 : R) ^ (k - j) * (-1 : R) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  calc (-1 : R) ^ (k - j) = (-1 : R) ^ (k - j) * ((-1 : R) ^ j * (-1 : R) ^ j) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : R) ^ k * (-1 : R) ^ j := by rw [hk]; ring

/-- Ring form of the alternating finite-difference formula for `[x^{(\underline{k})}] P(x)`. -/
theorem lem22_ring {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (k.factorial : R) * descPochCoeff P k =
      ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) * P.eval (j : R) := by
  let N := max P.natDegree k + 1
  have heval : ∀ j : ℕ, P.eval (j : R) =
      ∑ i ∈ Finset.range N, descPochCoeff P i * (descPochhammer R i).eval (j : R) := fun j ↦ by
    conv_lhs => rw [eq_sum_descPochCoeff_of_natDegree_lt (P := P) (N := N) (by omega)]
    simp [Polynomial.eval_finsetSum]
  simp_rw [heval, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm :
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ (k - j) * (k.choose j : R) *
            (descPochCoeff P i * (descPochhammer R i).eval (j : R)) =
        ∑ i ∈ Finset.range N, if i = k then (k.factorial : R) * descPochCoeff P k else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy i k with hik | rfl | hki
    · simp only [hik.ne, ↓reduceIte]
      have hvan := Polynomial.sum_neg_one_pow_choose_mul_eval_of_natDegree_lt
        (lt_of_le_of_lt (descPochhammer_natDegree_le R i) hik)
      have hfactor :
          ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) *
              (descPochCoeff P i * (descPochhammer R i).eval (j : R)) =
            descPochCoeff P i * (-1 : R) ^ k * ∑ j ∈ Finset.range (k + 1),
              (-1 : R) ^ j * (k.choose j : R) * (descPochhammer R i).eval (j : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [neg_one_pow_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring
      rw [hfactor, hvan, mul_zero]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i (fun j hj hji ↦ by
            rw [descPochhammer_eval_natCast_of_lt
              (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hji), mul_zero,
              mul_zero])
          (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) h)]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
        descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]; ring
    · simp only [hki.ne', ↓reduceIte]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [descPochhammer_eval_natCast_of_lt
          (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hki), mul_zero, mul_zero]
  simp [hterm, Finset.mem_range.mpr (by omega : k < N)]

/-- Falling-Pochhammer coefficient via alternating finite differences over a characteristic-zero
field. -/
theorem lem22 {K : Type*} [Field K] [CharZero K] (P : K[X]) (k : ℕ) :
    descPochCoeff P k =
      (k.factorial : K)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) * P.eval (j : K) := by
  rw [← lem22_ring P k, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

/-- Ring form of the closed alternating-difference formula for unit-step GKP arrays. -/
theorem ffromgram_ring {R : Type*} [CommRing R] {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R}
    (hF : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F) (n k : ℕ) :
    (a₁ ^ k * (k.factorial : R)) * F n k =
      ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) *
        ∏ l ∈ Finset.Icc 1 n, (a₀ + a₁ * (j : R) + (l : R) * a₂) := by
  rw [show (a₁ ^ k * (k.factorial : R)) * F n k =
      (k.factorial : R) * descPochCoeff (prodAffPoly a₂ a₁ a₀ n) k by rw [lem11_ring hF n k]; ring,
    lem22_ring]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [prodAffPoly_eval]

/-- Explicit closed formula for unit-step GKP arrays with `a₁ ≠ 0` over a characteristic-zero
field. -/
theorem ffromgram {K : Type*} [Field K] [CharZero K] {a₂ a₁ a₀ : K} (ha₁ : a₁ ≠ 0)
    {F : ℕ → ℕ → K} (hF : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F) (n k : ℕ) :
    F n k =
      (a₁ ^ k * (k.factorial : K))⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          ∏ l ∈ Finset.Icc 1 n, (a₀ + a₁ * (j : K) + (l : K) * a₂) := by
  have hne : a₁ ^ k * (k.factorial : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k ha₁) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [← ffromgram_ring hF n k, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-! ### 3. Applications of the `a₁ ≠ 0` Closed Formula -/

private theorem prod_Icc_one_eq_prod_range {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    ∏ l ∈ Finset.Icc 1 n, f l = ∏ l ∈ Finset.range n, f (l + 1) := by
  refine Finset.prod_bij (fun l _ ↦ l - 1)
    (fun l hl ↦ by rcases Finset.mem_Icc.mp hl with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega))
    (fun _ h₁ _ h₂ h ↦ by
      rcases Finset.mem_Icc.mp h₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp h₂ with ⟨_, _⟩; omega)
    (fun l hl ↦ ⟨l + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩,
      by omega⟩)
    (fun l hl ↦ by rcases Finset.mem_Icc.mp hl with ⟨_, _⟩; rw [show l - 1 + 1 = l by omega])

private theorem prod_Icc_one_eq_prod_Icc_shift {R : Type*} [CommRing R] (f : ℕ → R) (j n : ℕ) :
    ∏ l ∈ Finset.Icc 1 n, f (j + l) = ∏ l ∈ Finset.Icc (j + 1) (n + j), f l :=
  Finset.prod_bij (fun l _ ↦ j + l)
    (fun _ hl ↦ by rcases Finset.mem_Icc.mp hl with ⟨_, _⟩; exact Finset.mem_Icc.mpr ⟨by omega,
      by omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun l hl ↦ by
      rcases Finset.mem_Icc.mp hl with ⟨_, _⟩
      exact ⟨l - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)

/-- Explicit alternating-sum formula for `Combinatorics.generalizedStirling` when `β ≠ 0`. -/
theorem generalizedStirling_closed {K : Type*} [Field K] [CharZero K] {β : K} (hβ : β ≠ 0)
    (α r : K) (n k : ℕ) :
    Combinatorics.generalizedStirling α β r n k =
      (β ^ k * (k.factorial : K))⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          ∏ l ∈ Finset.range n, (r + β * (j : K) - (l : K) * α) := by
  rw [generalizedStirling_eq_gkpUnitArray,
    ffromgram hβ (gkpUnitArray_isTriangularRec (-α) β (α + r)) n k]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [prod_Icc_one_eq_prod_range]; exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring

/-- Explicit alternating-sum formula for the `r`-Whitney numbers of the second kind when
`m ≠ 0`. -/
theorem rWhitneySecond_closed {K : Type*} [Field K] [CharZero K] {m : K} (hm : m ≠ 0)
    (r : K) (n k : ℕ) :
    rWhitneySecond m r n k =
      (m ^ k * (k.factorial : K))⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) * (r +
          m * (j : K)) ^ n := by
  rw [rWhitneySecond_eq_generalizedStirling, generalizedStirling_closed hm 0 r n k]; simp

/-- Explicit alternating-sum formula for `lambdaMR` (indexed over `0 ≤ l < n`). -/
theorem lambdaMR_closed {K : Type*} [Field K] [CharZero K] (m r : K) (n k : ℕ) :
    lambdaMR m r n k =
      (k.factorial : K)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          ∏ l ∈ Finset.range n, (r + (j : K) + m * (l : K)) := by
  rw [lambdaMR_def, ffromgram (one_ne_zero : (1 : K) ≠ 0)
    (gkpUnitArray_isTriangularRec m 1 (-m + r)) n k, one_pow, one_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [prod_Icc_one_eq_prod_range]; exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring

/-- Explicit alternating-sum formula for `capLambdaMRS` when `m ≠ 0` (indexed over
`j + 1 ≤ l ≤ n + j`). -/
theorem capLambdaMRS_closed {K : Type*} [Field K] [CharZero K] {m : K} (hm : m ≠ 0)
    (r s : K) (n k : ℕ) :
    capLambdaMRS m r s n k =
      (m ^ k * (k.factorial : K))⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          ∏ l ∈ Finset.Icc (j + 1) (n + j), (r + s + m * (l : K)) := by
  rw [capLambdaMRS_def, ffromgram hm (gkpUnitArray_isTriangularRec m m (r + s)) n k]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [← prod_Icc_one_eq_prod_Icc_shift (fun l ↦ r + s + m * (l : K)) j n]
  exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring

/-- Explicit alternating-sum formula for `rWhitneyLah` when `m ≠ 0` (indexed over
`j + 1 ≤ l ≤ n + j`). -/
theorem rWhitneyLah_closed {K : Type*} [Field K] [CharZero K] {m : K} (hm : m ≠ 0)
    (r : K) (n k : ℕ) :
    rWhitneyLah m r n k =
      (m ^ k * (k.factorial : K))⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          ∏ l ∈ Finset.Icc (j + 1) (n + j), (2 * r + m * (l : K)) := by
  rw [rWhitneyLah_def, capLambdaMRS_closed hm r r n k]; simp_rw [← two_mul]

/-- Explicit alternating-sum formula for `rLah` (indexed over `j + 1 ≤ l ≤ n + j`). -/
theorem rLah_closed {K : Type*} [Field K] [CharZero K] (r : K) (n k : ℕ) :
    rLah r n k =
      (k.factorial : K)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          ∏ l ∈ Finset.Icc (j + 1) (n + j), (2 * r + (l : K)) := by
  rw [rLah_def, ← rWhitneyLah_def (1 : K) r,
    rWhitneyLah_closed (one_ne_zero : (1 : K) ≠ 0) r n k, one_pow, one_mul]
  simp only [one_mul]

/-- Explicit alternating-sum formula for `tauMR` when `m ≠ 0` (valid for all `n, k : ℕ`). -/
theorem tauMR_closed {K : Type*} [Field K] [CharZero K] {m : K} (hm : m ≠ 0)
    (r : K) (n k : ℕ) :
    tauMR m r n k =
      m ^ (n - k) * (k.factorial : K)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          ∏ l ∈ Finset.Icc (j + 1) (j + n), (r + (l : K)) := by
  have hprod : ∀ j : ℕ, ∏ l ∈ Finset.Icc 1 n, (m * r + m * (j : K) + (l : K) * m) =
      m ^ n * ∏ l ∈ Finset.Icc (j + 1) (j + n), (r + (l : K)) := fun j ↦ by
    have hmul : ∏ l ∈ Finset.Icc 1 n, (m * r + m * (j : K) + (l : K) * m) =
        ∏ l ∈ Finset.Icc 1 n, (m * (r + ((j + l : ℕ) : K))) :=
      Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
    rw [add_comm j n, ← prod_Icc_one_eq_prod_Icc_shift (fun l ↦ r + (l : K)) j n, hmul,
      Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rcases le_or_gt k n with hkn | hnk
  · rw [tauMR_def, ffromgram hm (gkpUnitArray_isTriangularRec m m (m * r)) n k]
    simp_rw [hprod]
    rw [show ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          (m ^ n * ∏ l ∈ Finset.Icc (j + 1) (j + n), (r + (l : K))) =
        m ^ n * ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          ∏ l ∈ Finset.Icc (j + 1) (j + n), (r + (l : K)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← mul_assoc]
    congr 1
    have hmn : m ^ n = m ^ k * m ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    calc (m ^ k * (k.factorial : K))⁻¹ * m ^ n
        = ((m ^ k)⁻¹ * m ^ k) * m ^ (n - k) * (k.factorial : K)⁻¹ := by rw [hmn, mul_inv]; ring
      _ = m ^ (n - k) * (k.factorial : K)⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero k hm), one_mul]
  · rw [tauMR_def, gkpUnitArray_apply, triangularArray_eq_zero_of_lt _ _ hnk]
    have hQeval : ∀ j : ℕ, ∏ l ∈ Finset.Icc (j + 1) (j + n), (r + (l : K)) =
        (prodAffPoly (1 : K) 1 r n).eval (j : K) := fun j ↦ by
      rw [prodAffPoly_eval, add_comm j n,
        ← prod_Icc_one_eq_prod_Icc_shift (fun l ↦ r + (l : K)) j n]
      exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
    simp_rw [hQeval]
    rw [← lem22_ring (prodAffPoly (1 : K) 1 r n) k, descPochCoeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (prodAffPoly_natDegree_le (1 : K) 1 r n) hnk), mul_zero, mul_zero]

private theorem factorial_mul_prod_Icc_eq_factorial_add (r j n : ℕ) :
    (r + j).factorial * ∏ l ∈ Finset.Icc (j + 1) (j + n), (r + l) = (r + j + n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.prod_Icc_succ_top (by omega : j + 1 ≤ j + n + 1), ← mul_assoc, ih,
      show r + (j + n + 1) = r + j + n + 1 by omega,
      show r + j + (n + 1) = r + j + n + 1 by omega, Nat.factorial_succ]; ring

/-- Factorial-ratio form of `tauMR_closed` when `r : ℕ`. -/
theorem tauMR_closed_natCast {K : Type*} [Field K] [CharZero K] {m : K} (hm : m ≠ 0)
    (r n k : ℕ) :
    tauMR m (r : K) n k =
      m ^ (n - k) * (k.factorial : K)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          (((r + j + n).factorial : K) / ((r + j).factorial : K)) := by
  rw [tauMR_closed hm (r : K) n k]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm]
  simpa using congrArg (Nat.cast (R := K)) (factorial_mul_prod_Icc_eq_factorial_add r j n)

/-- Closed alternating-sum formula when `a₂ = 0`, `a₁ ≠ 0`, `b = 1`. -/
theorem b_one_a2_zero_closed {K : Type*} [Field K] [CharZero K] {a₁ a₀ : K} (ha₁ : a₁ ≠ 0)
    {F : ℕ → ℕ → K} (hF : IsTriangularRec (gkpCoeff 0 a₁ a₀) (fun _ _ ↦ 1) F) (n k : ℕ) :
    F n k =
      (a₁ ^ k * (k.factorial : K))⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          (a₀ + a₁ * (j : K)) ^ n := by
  rw [ffromgram ha₁ hF n k]; simp

/-- Closed formula for `b_{n,k} = b₁ k + b₀` when `a₁ ≠ 0` over a characteristic-zero field,
expressed via canonical `degenerateDescFactorial`. -/
theorem tnkn_of_a1_ne_zero {K : Type*} [Field K] [CharZero K] {a₂ a₁ a₀ b₁ b₀ : K}
    (ha₁ : a₁ ≠ 0) {T : ℕ → ℕ → K}
    (hT : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (gkpCoeff 0 b₁ b₀) T) (n k : ℕ) :
    T n k =
      degenerateDescFactorial (-b₁) (b₀ + b₁) k * (a₁ ^ k * (k.factorial : K))⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) *
          ∏ r ∈ Finset.Icc 1 n, (a₀ + a₁ * (j : K) + (r : K) * a₂) := by
  have hb : (fun (_ : ℕ) (k : ℕ) ↦ b₀ + b₁ * (k : K)) = gkpCoeff 0 b₁ b₀ := by
    funext _ k; simp [gkpCoeff_apply, add_comm]
  rw [← hb] at hT
  rw [cor1 hT (gkpUnitArray_isTriangularRec a₂ a₁ a₀) n k,
    ffromgram ha₁ (gkpUnitArray_isTriangularRec a₂ a₁ a₀) n k, mul_assoc]

end CaseA1NeZero

/-! ### 4. Non-Vacuity Witnesses and Concrete Evaluation Checks -/

section ConcreteChecks

theorem descPochCoeff_X_sq_add_two_X :
    descPochCoeff ((X : ℤ[X]) ^ 2 + 2 * X) 2 = 1 ∧
      descPochCoeff ((X : ℤ[X]) ^ 2 + 2 * X) 1 = 3 := by
  have hx : (X : ℤ[X]) ^ 2 + 2 * X = descPochhammer ℤ 2 + (3 : ℤ) • descPochhammer ℤ 1 := by
    rw [descPochhammer_succ_right, descPochhammer_one, smul_eq_C_mul]; norm_num; ring
  rw [hx]; simp only [descPochCoeff_add, descPochCoeff_smul, descPochCoeff_descPochhammer]; norm_num

theorem ffromgram_witness_rat :
    IsTriangularRec (gkpCoeff (3 : ℚ) 2 5) (gkpCoeff (0 : ℚ) 4 3) (gkpArray (3 : ℚ) 2 5 0 4 3) ∧
      gkpArray (3 : ℚ) 2 5 0 4 3 3 2 =
        degenerateDescFactorial (-(4 : ℚ)) ((3 : ℚ) +
          4) 2 * ((2 : ℚ) ^ 2 * ((2 : ℕ).factorial : ℚ))⁻¹ *
          ∑ j ∈ Finset.range 3, (-1 : ℚ) ^ (2 - j) * ((2).choose j : ℚ) *
            ∏ r ∈ Finset.Icc (1 : ℕ) 3, (5 + 2 * (j : ℚ) + (r : ℚ) * 3) ∧
      gkpUnitArray (3 : ℚ) 2 5 3 2 = 39 ∧
      gkpUnitArray (3 : ℚ) 2 5 3 2 =
        ((2 : ℚ) ^ 2 * ((2 : ℕ).factorial : ℚ))⁻¹ *
          ∑ j ∈ Finset.range 3, (-1 : ℚ) ^ (2 - j) * ((2).choose j : ℚ) *
            ∏ l ∈ Finset.Icc (1 : ℕ) 3, (5 + 2 * (j : ℚ) + (l : ℚ) * 3) :=
  ⟨gkpArray_isTriangularRec (3 : ℚ) 2 5 0 4 3,
   tnkn_of_a1_ne_zero (a₂ := (3 : ℚ)) (a₁ := 2) (a₀ := 5) (b₁ := 4) (b₀ := 3) (by norm_num)
     (gkpArray_isTriangularRec (3 : ℚ) 2 5 0 4 3) 3 2,
   by simp [gkpUnitArray_apply, gkpCoeff_apply]; norm_num,
   ffromgram (a₂ := (3 : ℚ)) (a₁ := 2) (a₀ := 5) (by norm_num)
     (gkpUnitArray_isTriangularRec 3 2 5) 3 2⟩

theorem tauMR_witness_natCast_rat :
    tauMR (3 : ℚ) (2 : ℚ) 3 2 = 45 ∧ tauMR (3 : ℚ) (2 : ℚ) 4 5 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) from rfl,
      tauMR_closed_natCast (K := ℚ) (m := 3) (by norm_num) 2 3 2]
    norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial]
  · rw [tauMR_closed (K := ℚ) (m := 3) (by norm_num) 2 4 5]
    simp [Finset.sum_range_succ, Nat.choose, Nat.factorial, Finset.prod_Icc_succ_top]; norm_num

theorem sec41_errata_counterexamples_rat :
    (lambdaMR (1 : ℚ) 1 1 0 = 1 ∧
      ((0 : ℕ).factorial : ℚ)⁻¹ * ∑ j ∈ Finset.range 1, (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
        ∏ l ∈ Finset.Icc (1 : ℕ) 1, (1 + (j : ℚ) + 1 * (l : ℚ)) = 2) ∧
    (capLambdaMRS (1 : ℚ) 1 1 0 0 = 1 ∧
      ((1 : ℚ) ^ 0 * ((0 : ℕ).factorial : ℚ))⁻¹ *
        ∑ j ∈ Finset.range 1, (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
          ∏ l ∈ Finset.Icc j (0 + j), (1 + 1 + 1 * (l : ℚ)) = 2) :=
  ⟨⟨by simp [lambdaMR_apply, gkpUnitArray_apply, gkpCoeff_apply],
    by norm_num [Finset.sum_range_succ]⟩,
   ⟨by simp [capLambdaMRS_apply, gkpUnitArray_apply], by norm_num [Finset.sum_range_succ]⟩⟩

end ConcreteChecks

end Papers.arxiv_2511_18351
