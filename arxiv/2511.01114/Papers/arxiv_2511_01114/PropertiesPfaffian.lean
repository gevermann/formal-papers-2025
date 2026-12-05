module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Graf, "Constructing Hall-Littlewood
   Functions via a Deformation of the Bernstein Operator", arXiv:2511.01114 (v1),
   https://arxiv.org/abs/2511.01114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Papers.arxiv_2511_01114.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schur's `Q'`-Functions via Pfaffians and the `t = -1` Specialization

Formalizes the Pfaffian construction of Schur's `Q'`-functions `Q'_λ(X) = Pf M(λ)` from
Section 2.3 (`arXiv:2511.01114v1`, `main.tex` L250–267) and proves the `t = -1` specialization
identities `Q_λ(X; -1) = Q'_λ(X)` and `B_λ(X; -1) = Q'_λ(X)` for arbitrary integer compositions
(Section 3.1, Proposition 3.1, `main.tex` L380–381) over any commutative ring `R`.

## Main declarations
- `Papers.arxiv_2511_01114.qPrimeGen`: generator `q'_n(X) = q_n(X; -1)` with
  `b_n(X; -1) = q'_n`, `ω(q'_n) = q'_n`, and the Euler and squaring relations.
- `Papers.arxiv_2511_01114.schurQPrimeMatrix`, `Papers.arxiv_2511_01114.schurQPrimeEven`,
  `Papers.arxiv_2511_01114.schurQPrimeComp`: alternating `2m × 2m` matrix `M(w)`, Pfaffian
  `Q'_v = Pf M(v)` (padding odd-length compositions by `0`), and `(Q'_v)^2 = det M(v)`.
- `Papers.arxiv_2511_01114.hlQComp_eval_neg_one`,
  `Papers.arxiv_2511_01114.hlBComp_eval_neg_one`: `Q_v(X; -1) = Q'_v(X)` and
  `B_v(X; -1) = Q'_v(X)` for every `v : List ℤ`.

## Source correspondence (`main.tex`)
- Section 2.3 (`arXiv:2511.01114v1`, L250–267): `q'_n`, `M(λ)`, `Q'_λ := Pf M(λ)`, and
  `det M(λ) = (Pf M(λ))^2`.
- Section 3.1 (`arXiv:2511.01114v1`, Proposition 3.1, L380–381, L392): `Q_λ(X; -1) = Q'_λ(X)`
  and `B_λ(X; -1) = Q'_λ(X)` via Schur's rational Pfaffian identity and `ω`-invariance.

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2511_01114

open TauCeti TauCeti.SymmetricFunction Finset Equiv
open scoped Matrix

private lemma ite_eq_left {α : Type*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_eq_right {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma cast_lt_cast {a b : ℕ} (h : a = b) {i j : Fin a} (hij : i < j) :
    Fin.cast h i < Fin.cast h j := by
  rwa [Fin.lt_def, Fin.val_cast, Fin.val_cast]

/-! ### 1. Schur's `q'_n` generators and Euler relations -/

section QPrimeGenerators

variable {R : Type*} [CommRing R]

variable (R) in
/-- Schur's single-row generator `q'_n(X) := q_n(X; -1) ∈ Λ_R`, vanishing for `n < 0`. -/
noncomputable def qPrimeGen (n : ℤ) : SymmetricFunction R := qGen R (-1 : R) n

variable (R) in
/-- Definitional unfolding of `qPrimeGen`. -/
theorem qPrimeGen_def (n : ℤ) : qPrimeGen R n = qGen R (-1 : R) n := (rfl)

@[simp, grind =] theorem qPrimeGen_of_neg {n : ℤ} (hn : n < 0) : qPrimeGen R n = 0 :=
  qGen_of_neg (-1 : R) hn

@[simp, grind =] theorem qPrimeGen_zero : qPrimeGen R 0 = 1 := qGen_zero (-1 : R)

/-- Expansion `q'_n = ∑_{k=0}^n h_{n-k} e_k` for `n : ℕ`. -/
theorem qPrimeGen_natCast (n : ℕ) :
    qPrimeGen R n = ∑ k ∈ range (n + 1),
      (DirectSum.of _ (n - k) (stableHsymm R (n - k)) : SymmetricFunction R) *
        DirectSum.of _ k (stableEsymm R k) := by
  rw [qPrimeGen_def, qGen_natCast]
  exact sum_congr rfl fun k _ ↦ by rw [neg_neg, one_pow, one_smul]

/-- `q'_n` agrees with `SchurQ.thetaEndo R (h_n)` (`\kappa_z = \sigma_z \lambda_z`). -/
theorem qPrimeGen_eq_thetaEndo_of_stableHsymm (n : ℕ) :
    qPrimeGen R n = SchurQ.thetaEndo R (DirectSum.of _ n (stableHsymm R n)) := by
  rw [qPrimeGen_natCast, SchurQ.thetaEndo_of_stableHsymm,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun k _ ↦ mul_comm _ _

/-- `q'_n` is the image of `SchurQ.qGenInt R n` under `SchurQ.toSym R`. -/
theorem qPrimeGen_eq_toSym_qGenInt (n : ℤ) :
    qPrimeGen R n = SchurQ.toSym R (SchurQ.qGenInt R n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [SchurQ.qGenInt_natCast, SchurQ.qGen_def, SchurQ.toSym_thetaHom,
      qPrimeGen_eq_thetaEndo_of_stableHsymm]
  · rw [qPrimeGen_of_neg (not_le.mp hn), SchurQ.qGenInt_of_neg R (not_le.mp hn), map_zero]

/-- At `t = -1`, the dual generator `b_n(X; -1)` coincides with `q'_n(X)`. -/
@[simp, grind =] theorem bGen_eval_neg_one (n : ℤ) : bGen R (-1 : R) n = qPrimeGen R n := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [bGen_natCast, qPrimeGen_natCast, ← Finset.sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [neg_neg, one_pow, one_smul, Nat.add_sub_cancel_right, Nat.sub_sub_self hjk, mul_comm]
  · rw [bGen_of_neg (-1 : R) (not_le.mp hn), qPrimeGen_of_neg (not_le.mp hn)]

/-- Fundamental `ω`-invariance `ω(q'_n) = q'_n`. -/
@[simp, grind =] theorem omega_qPrimeGen (n : ℤ) :
    SymmetricFunction.omega R (qPrimeGen R n) = qPrimeGen R n := by
  conv_lhs => rw [qPrimeGen_def]
  rw [omega_qGen, bGen_eval_neg_one]

@[simp, grind =] theorem symMap_qPrimeGen {S : Type*} [CommRing S] (f : R →+* S) (n : ℤ) :
    SchurQ.symMap f (qPrimeGen R n) = qPrimeGen S n := by
  rw [qPrimeGen_def, symMap_qGen, map_neg, map_one, ← qPrimeGen_def]

/-- **Euler quadratic relation** `∑_{k=0}^r (-1)^k q'_k q'_{r-k} = 0` for `r ≥ 1`. -/
theorem eulerRel_qPrimeGen {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ range (r + 1), (-1 : R) ^ k • (qPrimeGen R k * qPrimeGen R (r - k : ℕ)) = 0 := by
  have h := congrArg (SchurQ.toSym R) (SchurQ.eulerRel_qGen R hr)
  rw [map_zero, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  refine (sum_congr rfl fun k _ ↦ ?_).trans h
  rw [map_smul, map_mul, ← SchurQ.qGenInt_natCast, ← SchurQ.qGenInt_natCast,
    ← qPrimeGen_eq_toSym_qGenInt, ← qPrimeGen_eq_toSym_qGenInt]

/-- **Diagonal squaring relation** `(q'_n)^2 + 2 ∑_{k=1}^n (-1)^k q'_{n+k} q'_{n-k} = 0`
for `n ≥ 1`. -/
theorem qPrimeGen_sq_add_two_sum {n : ℕ} (hn : 1 ≤ n) :
    qPrimeGen R n ^ 2 +
      2 * ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ k • (qPrimeGen R (n + k) * qPrimeGen R ((n : ℤ) - (k : ℤ))) = 0 := by
  have h2n := eulerRel_qPrimeGen (R := R) (r := 2 * n) (by omega)
  have hsplit1 : range (2 * n + 1) = range n ∪ insert n (Finset.Icc (n + 1) (2 * n)) := by
    ext k; simp only [mem_range, mem_union, mem_insert, mem_Icc]; omega
  have hdisj1 : Disjoint (range n) (insert n (Finset.Icc (n + 1) (2 * n))) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [mem_range, mem_insert, mem_Icc] at hk1 hk2; omega
  rw [hsplit1, sum_union hdisj1, sum_insert (by simp)] at h2n
  have hleft : (∑ k ∈ range n, (-1 : R) ^ k • (qPrimeGen R k * qPrimeGen R (2 * n - k : ℕ))) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ (n - k) • (qPrimeGen R ((n : ℤ) - (k : ℤ)) * qPrimeGen R (n + k)) :=
    sum_bij (fun j _ ↦ n - j)
      (fun j hj ↦ by rw [mem_range] at hj; rw [mem_Icc]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_range] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨n - k, by rw [mem_Icc] at hk; rw [mem_range]; omega,
        by rw [mem_Icc] at hk; omega⟩) fun j hj ↦ by
      rw [mem_range] at hj
      rw [show n - (n - j) = j by omega,
        show ((n : ℤ) - ((n - j : ℕ) : ℤ)) = (j : ℤ) by omega,
        show ((n : ℤ) + ((n - j : ℕ) : ℤ)) = ((2 * n - j : ℕ) : ℤ) by omega]
  have hright : (∑ k ∈ Finset.Icc (n + 1) (2 * n),
        (-1 : R) ^ k • (qPrimeGen R k * qPrimeGen R (2 * n - k : ℕ))) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ (n + k) • (qPrimeGen R (n + k) * qPrimeGen R ((n : ℤ) - (k : ℤ))) :=
    sum_bij (fun j _ ↦ j - n)
      (fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨n + k, by rw [mem_Icc] at hk ⊢; omega, by omega⟩) fun j hj ↦ by
      rw [mem_Icc] at hj
      rw [show n + (j - n) = j by omega,
        show ((n : ℤ) + ((j - n : ℕ) : ℤ)) = (j : ℤ) by omega,
        show ((n : ℤ) - ((j - n : ℕ) : ℤ)) = ((2 * n - j : ℕ) : ℤ) by omega]
  have hsign := congrArg ((-1 : R) ^ n • ·) h2n
  rw [smul_zero, hleft, hright, show 2 * n - n = n by omega, ← sq, smul_add, smul_add,
    smul_smul, ← pow_add, show n + n = 2 * n by ring, pow_mul, neg_one_sq, one_pow,
    one_smul, smul_sum, smul_sum] at hsign
  have hcomb : ∀ k ∈ Finset.Icc 1 n,
      (-1 : R) ^ n • ((-1 : R) ^ (n - k) •
          (qPrimeGen R ((n : ℤ) - (k : ℤ)) * qPrimeGen R (n + k))) =
        (-1 : R) ^ k • (qPrimeGen R (n + k) * qPrimeGen R ((n : ℤ) - (k : ℤ))) ∧
      (-1 : R) ^ n • ((-1 : R) ^ (n + k) •
          (qPrimeGen R (n + k) * qPrimeGen R ((n : ℤ) - (k : ℤ)))) =
        (-1 : R) ^ k • (qPrimeGen R (n + k) * qPrimeGen R ((n : ℤ) - (k : ℤ))) := fun k hk ↦ by
    have hk_le : k ≤ n := (mem_Icc.mp hk).2
    refine ⟨?_, ?_⟩
    · rw [smul_smul, ← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, one_mul, mul_comm (qPrimeGen R ((n : ℤ) - (k : ℤ)))]
    · rw [smul_smul, ← pow_add, show n + (n + k) = 2 * n + k by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, one_mul]
  rw [sum_congr rfl fun k hk ↦ (hcomb k hk).1, sum_congr rfl fun k hk ↦ (hcomb k hk).2] at hsign
  rw [two_mul]; abel_nf at hsign ⊢; exact hsign

end QPrimeGenerators

/-! ### 2. Alternating matrix `M(λ)`, Pfaffian `Q'_λ`, and Cayley's identity -/

section SchurQPrimeMatrix

/-- Strictly upper-triangular entry `q'_a q'_b + 2 ∑_{k=1}^b (-1)^k q'_{a+k} q'_{b-k}`
of `M(λ)`. -/
noncomputable def schurQPrimeUpperEntry (R : Type*) [CommRing R] (a b : ℤ) :
    SymmetricFunction R :=
  qPrimeGen R a * qPrimeGen R b +
    2 * ∑ k ∈ Finset.Icc 1 b.toNat, (-1 : R) ^ k • (qPrimeGen R (a + k) * qPrimeGen R (b - k))

/-- Definitional unfolding of `schurQPrimeUpperEntry`. -/
theorem schurQPrimeUpperEntry_def (R : Type*) [CommRing R] (a b : ℤ) :
    schurQPrimeUpperEntry R a b = qPrimeGen R a * qPrimeGen R b +
      2 * ∑ k ∈ Finset.Icc 1 b.toNat,
        (-1 : R) ^ k • (qPrimeGen R (a + k) * qPrimeGen R (b - k)) := (rfl)

/-- Alternating `2m × 2m` matrix `M(w)` defining Schur's `Q'`-function. -/
noncomputable def schurQPrimeMatrix (R : Type*) [CommRing R] (m : ℕ) (w : Fin (2 * m) → ℤ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) (SymmetricFunction R) :=
  Matrix.ofStrictUpper fun p : RaisePair (2 * m) ↦ schurQPrimeUpperEntry R (w p.1.1) (w p.1.2)

/-- Definitional unfolding of `schurQPrimeMatrix`. -/
theorem schurQPrimeMatrix_def (R : Type*) [CommRing R] (m : ℕ) (w : Fin (2 * m) → ℤ) :
    schurQPrimeMatrix R m w = Matrix.ofStrictUpper fun p : RaisePair (2 * m) ↦
      schurQPrimeUpperEntry R (w p.1.1) (w p.1.2) := (rfl)

/-- Strict upper-triangular entry formula (`i < j`) for `schurQPrimeMatrix`. -/
theorem schurQPrimeMatrix_apply_of_lt {R : Type*} [CommRing R] {m : ℕ} (w : Fin (2 * m) → ℤ)
    {i j : Fin (2 * m)} (hij : i < j) :
    schurQPrimeMatrix R m w i j = qPrimeGen R (w i) * qPrimeGen R (w j) +
      2 * ∑ k ∈ Finset.Icc 1 (w j).toNat,
        (-1 : R) ^ k • (qPrimeGen R (w i + k) * qPrimeGen R (w j - k)) :=
  Matrix.ofStrictUpper_apply_of_lt _ ⟨(i, j), hij⟩

/-- Diagonal vanishing (`i = j`) for `schurQPrimeMatrix`. -/
@[simp, grind =] theorem schurQPrimeMatrix_apply_diag {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin (2 * m) → ℤ) (i : Fin (2 * m)) : schurQPrimeMatrix R m w i i = 0 :=
  Matrix.ofStrictUpper_apply_diag _ i

/-- Strict lower-triangular entry formula (`j < i`) for `schurQPrimeMatrix`. -/
theorem schurQPrimeMatrix_apply_of_gt {R : Type*} [CommRing R] {m : ℕ} (w : Fin (2 * m) → ℤ)
    {i j : Fin (2 * m)} (hji : j < i) :
    schurQPrimeMatrix R m w i j = -(qPrimeGen R (w j) * qPrimeGen R (w i) +
      2 * ∑ k ∈ Finset.Icc 1 (w i).toNat,
        (-1 : R) ^ k • (qPrimeGen R (w j + k) * qPrimeGen R (w i - k))) :=
  Matrix.ofStrictUpper_apply_of_gt _ ⟨(j, i), hji⟩

/-- `schurQPrimeMatrix R m w` is alternating (`Mᵀ = -M` and zero diagonal) over any `CommRing`. -/
theorem isAlternating_schurQPrimeMatrix (R : Type*) [CommRing R] (m : ℕ)
    (w : Fin (2 * m) → ℤ) : (schurQPrimeMatrix R m w).IsAlternating :=
  Matrix.isAlternating_ofStrictUpper _

/-- Schur's `Q'`-function `Q'_w := Pf M(w)` on an even-length tuple `w : Fin (2 * m) → ℤ`. -/
noncomputable def schurQPrimeEven (R : Type*) [CommRing R] (m : ℕ) (w : Fin (2 * m) → ℤ) :
    SymmetricFunction R :=
  (isAlternating_schurQPrimeMatrix R m w).pfaffian

/-- Definitional unfolding of `schurQPrimeEven`. -/
theorem schurQPrimeEven_def (R : Type*) [CommRing R] (m : ℕ) (w : Fin (2 * m) → ℤ) :
    schurQPrimeEven R m w = (isAlternating_schurQPrimeMatrix R m w).pfaffian := (rfl)

/-- **Cayley's Pfaffian identity** `(Pf M(w))^2 = det M(w)`. -/
theorem schurQPrimeEven_sq_eq_det (R : Type*) [CommRing R] (m : ℕ) (w : Fin (2 * m) → ℤ) :
    schurQPrimeEven R m w ^ 2 = (schurQPrimeMatrix R m w).det :=
  (isAlternating_schurQPrimeMatrix R m w).pfaffian_sq_eq_det

/-- Canonical even-length padding of `v : List ℤ` (`v` if `Even v.length`, else `v ++ [0]`). -/
def padEven (v : List ℤ) : List ℤ := if Even v.length then v else v ++ [0]

/-- Definitional unfolding of `padEven`. -/
theorem padEven_def (v : List ℤ) : padEven v = if Even v.length then v else v ++ [0] := (rfl)

theorem length_padEven (v : List ℤ) : (padEven v).length = 2 * ((v.length + 1) / 2) := by
  rw [padEven_def]
  by_cases h : Even v.length
  · obtain ⟨m, hm⟩ := h; rw [ite_eq_left ⟨m, hm⟩]; omega
  · rw [ite_eq_right h, List.length_append, List.length_singleton]
    rw [Nat.even_iff] at h; omega

/-- Schur's `Q'`-function `Q'_v := Pf M(v)` for any integer composition `v : List ℤ`, padding
odd-length compositions with a trailing `0`. -/
noncomputable def schurQPrimeComp (R : Type*) [CommRing R] (v : List ℤ) : SymmetricFunction R :=
  schurQPrimeEven R ((v.length + 1) / 2)
    (fun i ↦ (padEven v).get (Fin.cast (length_padEven v).symm i))

/-- Definitional unfolding of `schurQPrimeComp`. -/
theorem schurQPrimeComp_def (R : Type*) [CommRing R] (v : List ℤ) :
    schurQPrimeComp R v = schurQPrimeEven R ((v.length + 1) / 2)
      (fun i ↦ (padEven v).get (Fin.cast (length_padEven v).symm i)) := (rfl)

/-- On a composition of even length `2 * m`, `schurQPrimeComp` evaluates `schurQPrimeEven`
directly without padding. -/
theorem schurQPrimeComp_of_length_eq (R : Type*) [CommRing R] {v : List ℤ} {m : ℕ}
    (hv : v.length = 2 * m) :
    schurQPrimeComp R v = schurQPrimeEven R m (fun i ↦ v.get (Fin.cast hv.symm i)) := by
  have hev : Even v.length := ⟨m, by omega⟩
  rw [schurQPrimeComp_def, schurQPrimeEven_def, schurQPrimeEven_def]
  refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ (by omega) fun i j ↦ ?_
  have hp : padEven v = v := ite_eq_left hev
  have hget (s : Fin (2 * ((v.length + 1) / 2))) :
      (padEven v).get (Fin.cast (length_padEven v).symm s) =
        v.get (Fin.cast hv.symm (Fin.cast (by omega) s)) := by
    simp only [List.get_eq_getElem, hp, Fin.val_cast]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [schurQPrimeMatrix_apply_of_lt _ hij,
      schurQPrimeMatrix_apply_of_lt _ (cast_lt_cast _ hij), hget i, hget j]
  · simp
  · rw [schurQPrimeMatrix_apply_of_gt _ hji,
      schurQPrimeMatrix_apply_of_gt _ (cast_lt_cast _ hji), hget i, hget j]

@[simp, grind =] theorem omega_schurQPrimeEven {R : Type*} [CommRing R] (m : ℕ)
    (w : Fin (2 * m) → ℤ) :
    SymmetricFunction.omega R (schurQPrimeEven R m w) = schurQPrimeEven R m w := by
  let hM := isAlternating_schurQPrimeMatrix R m w
  rw [schurQPrimeEven_def]
  change (SymmetricFunction.omega R).toRingHom hM.pfaffian = _
  rw [← hM.map_pfaffian (SymmetricFunction.omega R).toRingHom]
  refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
  simp only [Fin.cast_eq_self, Matrix.map_apply]
  change SymmetricFunction.omega R (schurQPrimeMatrix R m w i j) = _
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [schurQPrimeMatrix_apply_of_lt _ hij, map_ofNat]
  · simp
  · simp [schurQPrimeMatrix_apply_of_gt _ hji, map_ofNat]

/-- `ω`-invariance `ω(Q'_v) = Q'_v` for every integer composition `v : List ℤ`. -/
@[simp, grind =] theorem omega_schurQPrimeComp {R : Type*} [CommRing R] (v : List ℤ) :
    SymmetricFunction.omega R (schurQPrimeComp R v) = schurQPrimeComp R v := by
  rw [schurQPrimeComp_def, omega_schurQPrimeEven]

@[simp, grind =] theorem symMap_schurQPrimeEven {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (m : ℕ) (w : Fin (2 * m) → ℤ) :
    SchurQ.symMap f (schurQPrimeEven R m w) = schurQPrimeEven S m w := by
  rw [schurQPrimeEven_def,
    ← (isAlternating_schurQPrimeMatrix R m w).map_pfaffian (SchurQ.symMap f)]
  refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
  simp only [Fin.cast_eq_self, Matrix.map_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [schurQPrimeMatrix_apply_of_lt _ hij, map_ofNat]
  · simp
  · simp [schurQPrimeMatrix_apply_of_gt _ hji, map_ofNat]

@[simp, grind =] theorem symMap_schurQPrimeComp {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : List ℤ) :
    SchurQ.symMap f (schurQPrimeComp R v) = schurQPrimeComp S v := by
  rw [schurQPrimeComp_def, symMap_schurQPrimeEven, ← schurQPrimeComp_def]

end SchurQPrimeMatrix

/-! ### 3. Schur's rational Pfaffian identity over characteristic-zero fields -/

section SchurPfaffianIdentity

private abbrev succAboveEvenIdx {m : ℕ} (k : Fin (2 * m + 1)) (j : Fin (2 * m)) :
    Fin (2 * (m + 1)) := Fin.cast (by omega) (k.succAbove j).succ

private lemma strictMono_succAboveEvenIdx {m : ℕ} (k : Fin (2 * m + 1)) :
    StrictMono (succAboveEvenIdx k) := fun _ _ hab ↦
  cast_lt_cast _ (Fin.succ_lt_succ_iff.mpr ((Fin.strictMono_succAbove k) hab))

private def splitRaisePairZero (N : ℕ) : Fin N ⊕ RaisePair N ≃ RaisePair (N + 1) where
  toFun
    | Sum.inl k => ⟨(0, k.succ), Fin.succ_pos k⟩
    | Sum.inr q => ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_lt_succ_iff.mpr q.2⟩
  invFun p :=
    have hj0 : p.1.2 ≠ 0 := ((Fin.zero_le p.1.1).trans_lt p.2).ne'
    if hi0 : p.1.1 = 0 then Sum.inl (p.1.2.pred hj0)
    else Sum.inr ⟨(p.1.1.pred hi0, p.1.2.pred hj0), by
      have h := p.2
      rwa [← Fin.succ_pred p.1.1 hi0, ← Fin.succ_pred p.1.2 hj0, Fin.succ_lt_succ_iff] at h⟩
  left_inv x := by rcases x with k | q <;> simp [Fin.succ_ne_zero]
  right_inv := fun ⟨⟨a, _⟩, _⟩ ↦ by by_cases ha : a = 0 <;> simp [ha, Fin.succ_pred]

private lemma prod_raisePair_succ {N : ℕ} {α : Type*} [CommMonoid α] (g : RaisePair (N + 1) → α) :
    (∏ p : RaisePair (N + 1), g p) = (∏ k : Fin N, g ⟨(0, k.succ), Fin.succ_pos k⟩) *
      ∏ q : RaisePair N, g ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_lt_succ_iff.mpr q.2⟩ := by
  rw [← Equiv.prod_comp (splitRaisePairZero N), Fintype.prod_sum_type]; rfl

private lemma prod_raisePair_succAbove {F : Type*} [Field F] {N : ℕ} (k : Fin (N + 1))
    (y : Fin (N + 1) → F) (hsum : ∀ a b, a ≠ b → y a + y b ≠ 0) :
    (∏ p : RaisePair (N + 1), (y p.1.1 - y p.1.2) / (y p.1.1 + y p.1.2)) *
        (∏ j : Fin N, (-y k - y (k.succAbove j))) =
      (-1 : F) ^ (k : ℕ) * (∏ j : Fin N, (-y k + y (k.succAbove j))) *
        ∏ q : RaisePair N, (y (k.succAbove q.1.1) - y (k.succAbove q.1.2)) /
          (y (k.succAbove q.1.1) + y (k.succAbove q.1.2)) := by
  let emb : Fin N ⊕ RaisePair N → RaisePair (N + 1)
    | Sum.inl j =>
      if h : k.succAbove j < k then ⟨(k.succAbove j, k), h⟩
      else ⟨(k, k.succAbove j), lt_of_le_of_ne (not_lt.mp h) (Fin.succAbove_ne k j).symm⟩
    | Sum.inr q => ⟨(k.succAbove q.1.1, k.succAbove q.1.2), (Fin.strictMono_succAbove k) q.2⟩
  have hemb_inj : Function.Injective emb := by
    rintro (j₁ | q₁) (j₂ | q₂) h <;> dsimp only [emb] at h
    · split_ifs at h
      · exact congrArg Sum.inl (Fin.succAbove_right_injective (congrArg (·.1.1) h))
      · exact absurd (congrArg (·.1.1) h) (Fin.succAbove_ne k j₁)
      · exact absurd (congrArg (·.1.1) h).symm (Fin.succAbove_ne k j₂)
      · exact congrArg Sum.inl (Fin.succAbove_right_injective (congrArg (·.1.2) h))
    · split_ifs at h
      · exact absurd (congrArg (·.1.2) h).symm (Fin.succAbove_ne k q₂.1.2)
      · exact absurd (congrArg (·.1.1) h).symm (Fin.succAbove_ne k q₂.1.1)
    · split_ifs at h
      · exact absurd (congrArg (·.1.2) h) (Fin.succAbove_ne k q₁.1.2)
      · exact absurd (congrArg (·.1.1) h) (Fin.succAbove_ne k q₁.1.1)
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext
        (Fin.succAbove_right_injective (congrArg (·.1.1) h))
        (Fin.succAbove_right_injective (congrArg (·.1.2) h))))
  let e : Fin N ⊕ RaisePair N ≃ RaisePair (N + 1) := Equiv.ofBijective emb
    ((Fintype.bijective_iff_injective_and_card emb).mpr
      ⟨hemb_inj, Fintype.card_congr (splitRaisePairZero N)⟩)
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type,
    mul_right_comm _ _ (∏ j : Fin N, (-y k - y (k.succAbove j))), ← prod_mul_distrib]
  congr 1
  have hfac : (∏ j : Fin N, ((y (e (Sum.inl j)).1.1 - y (e (Sum.inl j)).1.2) /
          (y (e (Sum.inl j)).1.1 + y (e (Sum.inl j)).1.2) * (-y k - y (k.succAbove j)))) =
      ∏ j : Fin N, ((if (j : ℕ) < (k : ℕ) then (-1 : F) else 1) * (-y k + y (k.succAbove j))) :=
    prod_congr rfl fun j _ ↦ by
      change ((y (emb (Sum.inl j)).1.1 - y (emb (Sum.inl j)).1.2) /
          (y (emb (Sum.inl j)).1.1 + y (emb (Sum.inl j)).1.2)) * (-y k - y (k.succAbove j)) = _
      dsimp only [emb]
      by_cases hlt : (j : ℕ) < (k : ℕ)
      · have hck : j.castSucc < k := hlt
        have h1 : k.succAbove j < k := by rw [Fin.succAbove_of_castSucc_lt k j hck]; exact hck
        have hden : y (k.succAbove j) + y k ≠ 0 := hsum _ _ (Fin.succAbove_ne k j)
        simp only [h1, hlt, ↓reduceDIte, ↓reduceIte]; field_simp [hden]; ring
      · have hck : k ≤ j.castSucc := not_lt.mp hlt
        have h1 : ¬ k.succAbove j < k := by
          rw [Fin.succAbove_of_le_castSucc k j hck, Fin.lt_def]; simp; omega
        have hden : y k + y (k.succAbove j) ≠ 0 := hsum _ _ (Fin.succAbove_ne k j).symm
        simp only [h1, hlt, ↓reduceDIte, ↓reduceIte]; field_simp [hden]; ring
  rw [hfac, prod_mul_distrib]; congr 1
  have hcard : (univ.filter fun j : Fin N ↦ (j : ℕ) < (k : ℕ)).card = (k : ℕ) := by
    have hkN : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.2
    conv_rhs => rw [← card_range (k : ℕ)]
    exact Finset.card_bij (fun j _ ↦ (j : ℕ)) (fun _ hj ↦ mem_range.mpr (mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun r hr ↦
        ⟨⟨r, (mem_range.mp hr).trans_le hkN⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp hr⟩, rfl⟩
  rw [prod_ite, prod_const_one, mul_one, prod_const, hcard]

private lemma val_one_even (m : ℕ) : (1 : Fin (2 * (m + 1))).val = 1 := by
  change 1 % (2 * (m + 1)) = 1; exact Nat.mod_eq_of_lt (by omega)

private lemma zero_lt_one_even (m : ℕ) : (0 : Fin (2 * (m + 1))) < 1 := by
  rw [Fin.lt_def, val_one_even]; exact Nat.zero_lt_one

private lemma pfaffian_eq_zero_of_swap_fixed {F : Type*} [Field F] [CharZero F] (m : ℕ)
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F) (hM : M.IsAlternating)
    (hswap : ∀ r s, M (Equiv.swap 0 1 r) (Equiv.swap 0 1 s) = M r s) : hM.pfaffian = 0 := by
  let σ : Perm (Fin (2 * (m + 1))) := Equiv.swap 0 1
  let P : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F := (1 : Matrix _ _ F).submatrix id σ
  have hdet : P.det = -1 := by
    rw [Matrix.det_permute', Matrix.det_one, mul_one, Perm.sign_swap (zero_lt_one_even m).ne]
    simp
  have hcongr : hM.pfaffian = (hM.congr P).pfaffian :=
    Matrix.IsAlternating.pfaffian_eq_of_eq hM (hM.congr P) rfl fun r s ↦ by
      simp [P, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, σ, (hswap r s).symm]
  have hneg : hM.pfaffian = -hM.pfaffian :=
    hcongr.trans ((hM.pfaffian_congr P).trans (by rw [hdet, neg_one_mul]))
  have h2 : (2 : F) * hM.pfaffian = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private noncomputable def schurRatMat {N : ℕ} {F : Type*} [Field F] (z : Fin N → F) :
    Matrix (Fin N) (Fin N) F :=
  Matrix.ofStrictUpper fun p : RaisePair N ↦ (z p.1.1 - z p.1.2) / (z p.1.1 + z p.1.2)

private lemma isAlt_schurRatMat {N : ℕ} {F : Type*} [Field F] (z : Fin N → F) :
    (schurRatMat z).IsAlternating := Matrix.isAlternating_ofStrictUpper _

private lemma schurRatMat_of_lt {N : ℕ} {F : Type*} [Field F] (z : Fin N → F) {i j : Fin N}
    (hij : i < j) : schurRatMat z i j = (z i - z j) / (z i + z j) :=
  Matrix.ofStrictUpper_apply_of_lt _ ⟨(i, j), hij⟩

private lemma schurRatMat_diag {N : ℕ} {F : Type*} [Field F] (z : Fin N → F) (i : Fin N) :
    schurRatMat z i i = 0 := Matrix.ofStrictUpper_apply_diag _ i

private lemma schurRatMat_of_gt {N : ℕ} {F : Type*} [Field F] (z : Fin N → F) {i j : Fin N}
    (hji : j < i) : schurRatMat z i j = -((z j - z i) / (z j + z i)) :=
  Matrix.ofStrictUpper_apply_of_gt _ ⟨(j, i), hji⟩

private def consEven {m : ℕ} {α : Type*} (t : α) (y : Fin (2 * m + 1) → α) :
    Fin (2 * (m + 1)) → α := Fin.cases t y ∘ Fin.cast (by omega)

private lemma consEven_zero {m : ℕ} {α : Type*} (t : α) (y : Fin (2 * m + 1) → α) :
    consEven t y 0 = t := rfl

private lemma consEven_succ {m : ℕ} {α : Type*} (t : α) (y : Fin (2 * m + 1) → α)
    (k : Fin (2 * m + 1)) : consEven t y (Fin.cast (by omega) k.succ) = y k := by simp [consEven]

private lemma consEven_one {m : ℕ} {α : Type*} (t : α) (y : Fin (2 * m + 1) → α) :
    consEven t y 1 = y 0 := by
  rw [show (1 : Fin (2 * (m + 1))) = Fin.cast (by omega) (0 : Fin (2 * m + 1)).succ from
    Fin.ext (val_one_even m), consEven_succ]

private lemma swap_zero_one_gt_of_lt {m : ℕ} {r s : Fin (2 * (m + 1))} (hrs : r < s)
    (hsw : Equiv.swap 0 1 s < Equiv.swap 0 1 r) : r = 0 ∧ s = 1 := by
  have hv1 := val_one_even m
  by_cases hr0 : r = 0
  · subst hr0; refine ⟨rfl, ?_⟩; by_contra hs1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hrs.ne' hs1, Fin.lt_def, hv1] at hsw
    have hs0 := Fin.pos_iff_ne_zero.mpr hrs.ne'
    exact hs1 (Fin.ext (by rw [hv1]; omega))
  · exfalso
    have hipos : 0 < r.val := Fin.pos_iff_ne_zero.mpr hr0
    have hsgt : 1 < s.val := lt_of_le_of_lt hipos (Fin.lt_def.mp hrs)
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hsgt
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, hv1] at hsgt; exact lt_irrefl 1 hsgt
    rw [Equiv.swap_apply_of_ne_of_ne hs0 hs1, Fin.lt_def] at hsw
    by_cases hr1 : r = 1
    · subst hr1; simp at hsw
    · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr1] at hsw
      exact absurd (Fin.lt_def.mp hrs) (not_lt.mpr hsw.le)

private lemma pfaffian_schur_field {F : Type*} [Field F] [CharZero F] :
    ∀ (m : ℕ) (x : Fin (2 * m) → F),
      (∀ i, x i ≠ 0) → Function.Injective x → (∀ i j, i ≠ j → x i + x j ≠ 0) →
      (isAlt_schurRatMat x).pfaffian =
        ∏ p : RaisePair (2 * m), (x p.1.1 - x p.1.2) / (x p.1.1 + x p.1.2)
  | 0, _, _, _, _ => by
    have : IsEmpty (RaisePair (2 * 0)) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | m + 1, x, hx0, hinj, hsum => by
    let y : Fin (2 * m + 1) → F := fun k ↦ x (Fin.cast (by omega) k.succ)
    have hy0 (k : Fin (2 * m + 1)) : y k ≠ 0 := hx0 _
    have hy_inj : Function.Injective y := fun a b h ↦
      Fin.succ_injective _ (Fin.cast_injective _ (hinj h))
    have hy_sum (a b : Fin (2 * m + 1)) (hab : a ≠ b) : y a + y b ≠ 0 :=
      hsum _ _ fun h ↦ hab (Fin.succ_injective _ (Fin.cast_injective _ h))
    let c (k : Fin (2 * m + 1)) : F := (-1 : F) ^ (k : ℕ) * ∏ q : RaisePair (2 * m),
      (y (k.succAbove q.1.1) - y (k.succAbove q.1.2)) /
        (y (k.succAbove q.1.1) + y (k.succAbove q.1.2))
    let P₁ : Polynomial F := ∑ k : Fin (2 * m + 1), Polynomial.C (c k) *
      ((Polynomial.X - Polynomial.C (y k)) *
        ∏ j : Fin (2 * m), (Polynomial.X + Polynomial.C (y (k.succAbove j))))
    let V : F := ∏ q : RaisePair (2 * m + 1), (y q.1.1 - y q.1.2) / (y q.1.1 + y q.1.2)
    let P₂ : Polynomial F := Polynomial.C V *
      ∏ k : Fin (2 * m + 1), (Polynomial.X - Polynomial.C (y k))
    have heval_P₁ (t : F) (ht : ∀ k, t + y k ≠ 0) :
        P₁.eval t = (∏ k : Fin (2 * m + 1), (t + y k)) *
          (isAlt_schurRatMat (consEven t y)).pfaffian := by
      rw [(isAlt_schurRatMat (consEven t y)).pfaffian_succ, mul_sum, Polynomial.eval_finsetSum]
      refine sum_congr rfl fun k _ ↦ ?_
      have hsub : ((isAlt_schurRatMat (consEven t y)).submatrix (succAboveEvenIdx k)).pfaffian =
          ∏ q : RaisePair (2 * m), (y (k.succAbove q.1.1) - y (k.succAbove q.1.2)) /
            (y (k.succAbove q.1.1) + y (k.succAbove q.1.2)) := by
        have hih := pfaffian_schur_field m (y ∘ k.succAbove) (fun _ ↦ hy0 _)
          (hy_inj.comp Fin.succAbove_right_injective)
          (fun _ _ hab ↦ hy_sum _ _ fun h ↦ hab (Fin.succAbove_right_injective h))
        refine (Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_).trans hih
        rcases lt_trichotomy a b with hab | rfl | hba
        · rw [Matrix.submatrix_apply, Fin.cast_eq_self, Fin.cast_eq_self,
            schurRatMat_of_lt _ ((strictMono_succAboveEvenIdx k) hab), schurRatMat_of_lt _ hab]
          simp only [succAboveEvenIdx, consEven_succ, Function.comp_apply]
        · simp [Matrix.submatrix_apply, schurRatMat_diag]
        · rw [Matrix.submatrix_apply, Fin.cast_eq_self, Fin.cast_eq_self,
            schurRatMat_of_gt _ ((strictMono_succAboveEvenIdx k) hba), schurRatMat_of_gt _ hba]
          simp only [succAboveEvenIdx, consEven_succ, Function.comp_apply]
      have h0k : schurRatMat (consEven t y) 0 (Fin.cast (by omega) k.succ) =
          (t - y k) / (t + y k) := by
        rw [schurRatMat_of_lt _ (by rw [Fin.lt_def]; simp), consEven_zero, consEven_succ]
      rw [h0k, hsub, Fin.prod_univ_succAbove (fun r ↦ t + y r) k]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_prod, c]
      have htk := ht k; field_simp [htk]
    have hP_eq : P₁ = P₂ := by
      have hdeg₁ : P₁.natDegree ≤ 2 * m + 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
        have h1 : (Polynomial.X - Polynomial.C (y k)).natDegree ≤ 1 :=
          Polynomial.natDegree_X_sub_C_le _
        have h2 : (∏ j : Fin (2 * m),
            (Polynomial.X + Polynomial.C (y (k.succAbove j)))).natDegree ≤ 2 * m := by
          rw [show (∏ j : Fin (2 * m), (Polynomial.X + Polynomial.C (y (k.succAbove j)))) =
              ∏ j : Fin (2 * m), (Polynomial.X - Polynomial.C (-y (k.succAbove j))) from
            prod_congr rfl fun _ _ ↦ by rw [map_neg, sub_neg_eq_add],
            Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]
        omega
      have hdeg₂ : P₂.natDegree ≤ 2 * m + 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans
          (by rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]; simp)
      let pts : Option (Fin (2 * m + 1)) → F := fun o ↦ o.elim (y 0) fun k ↦ -y k
      have hpts_inj : Function.Injective pts := by
        rintro (_ | a) (_ | b) h
        · rfl
        · exfalso; dsimp [pts] at h
          rcases eq_or_ne b 0 with rfl | hb0
          · have h2 : (2 : F) * y 0 = 0 := by linear_combination h
            exact hy0 0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
          · exact hy_sum 0 b hb0.symm (by linear_combination h)
        · exfalso; dsimp [pts] at h
          rcases eq_or_ne a 0 with rfl | ha0
          · have h2 : (2 : F) * y 0 = 0 := by linear_combination -h
            exact hy0 0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
          · exact hy_sum 0 a ha0.symm (by linear_combination -h)
        · exact congrArg some (hy_inj (neg_inj.mp h))
      refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq P₁ P₂ hpts_inj (fun o ↦ ?_)
        (by simp only [Fintype.card_option, Fintype.card_fin]
            exact Nat.lt_succ_of_le (max_le hdeg₁ hdeg₂))
      cases o with
      | none =>
        dsimp only [pts, Option.elim_none]
        have hrhs : P₂.eval (y 0) = 0 := by
          dsimp only [P₂]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_sub, Polynomial.eval_X]
          rw [prod_eq_zero (mem_univ 0) (sub_self _), mul_zero]
        have hy0_sum (k : Fin (2 * m + 1)) : y 0 + y k ≠ 0 := by
          rcases eq_or_ne k 0 with rfl | hk0
          · rw [← two_mul]; exact mul_ne_zero two_ne_zero (hy0 0)
          · exact hy_sum 0 k hk0.symm
        rw [hrhs, heval_P₁ (y 0) hy0_sum]
        have hpf0 : (isAlt_schurRatMat (consEven (y 0) y)).pfaffian = 0 := by
          apply pfaffian_eq_zero_of_swap_fixed m _ (isAlt_schurRatMat (consEven (y 0) y))
          intro r s
          have hz_sw (i : Fin (2 * (m + 1))) :
              consEven (y 0) y (Equiv.swap 0 1 i) = consEven (y 0) y i := by
            by_cases hi0 : i = 0
            · subst hi0; rw [Equiv.swap_apply_left, consEven_one, consEven_zero]
            · by_cases hi1 : i = 1
              · subst hi1; rw [Equiv.swap_apply_right, consEven_zero, consEven_one]
              · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
          have h01lt := zero_lt_one_even m
          have h01 : schurRatMat (consEven (y 0) y) 0 1 = 0 := by
            rw [schurRatMat_of_lt _ h01lt, consEven_zero, consEven_one, sub_self, zero_div]
          have h10 : schurRatMat (consEven (y 0) y) 1 0 = 0 := by
            rw [schurRatMat_of_gt _ h01lt, consEven_zero, consEven_one, sub_self, zero_div,
              neg_zero]
          rcases lt_trichotomy r s with hrs | rfl | hsr
          · rcases lt_trichotomy (Equiv.swap 0 1 r) (Equiv.swap 0 1 s) with h1 | h1 | h1
            · rw [schurRatMat_of_lt _ h1, schurRatMat_of_lt _ hrs, hz_sw, hz_sw]
            · exact absurd ((Equiv.swap 0 1).injective h1) hrs.ne
            · rcases swap_zero_one_gt_of_lt hrs h1 with ⟨rfl, rfl⟩
              rw [Equiv.swap_apply_left, Equiv.swap_apply_right, h10, h01]
          · rw [schurRatMat_diag, schurRatMat_diag]
          · rcases lt_trichotomy (Equiv.swap 0 1 r) (Equiv.swap 0 1 s) with h1 | h1 | h1
            · rcases swap_zero_one_gt_of_lt hsr h1 with ⟨rfl, rfl⟩
              rw [Equiv.swap_apply_right, Equiv.swap_apply_left, h01, h10]
            · exact absurd ((Equiv.swap 0 1).injective h1) hsr.ne'
            · rw [schurRatMat_of_gt _ h1, schurRatMat_of_gt _ hsr, hz_sw, hz_sw]
        rw [hpf0, mul_zero]
      | some k =>
        dsimp only [pts, Option.elim_some, P₁, P₂]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_prod]
        rw [sum_eq_single k]
        · rw [Fin.prod_univ_succAbove (fun r ↦ -y k - y r) k, mul_left_comm V (-y k - y k),
            prod_raisePair_succAbove k y hy_sum]
          dsimp only [c]; ring
        · intro r _ hrk
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hrk.symm
          rw [prod_eq_zero (mem_univ j) (by rw [hj, neg_add_cancel]), mul_zero, mul_zero]
        · intro h; exact absurd (mem_univ k) h
    have hx0_sum (k : Fin (2 * m + 1)) : x 0 + y k ≠ 0 :=
      hsum 0 _ fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_zero, Fin.val_cast, Fin.val_succ] at hv; omega
    have hprod_ne : (∏ k : Fin (2 * m + 1), (x 0 + y k)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun k _ ↦ hx0_sum k
    refine mul_left_cancel₀ hprod_ne ?_
    have hcons : consEven (x 0) y = x := funext fun i ↦ by
      rcases eq_or_ne i 0 with rfl | hi0
      · rfl
      · have hipos : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi0
        let k : Fin (2 * m + 1) := ⟨i.val - 1, by have := i.2; omega⟩
        rw [show i = Fin.cast (by omega) k.succ from Fin.ext (by simp [k]; omega), consEven_succ]
    have hrhs : (∏ k : Fin (2 * m + 1), (x 0 + y k)) *
        (∏ p : RaisePair (2 * (m + 1)), (x p.1.1 - x p.1.2) / (x p.1.1 + x p.1.2)) =
        P₂.eval (x 0) := by
      let ePair : RaisePair ((2 * m + 1) + 1) ≃ RaisePair (2 * (m + 1)) :=
        { toFun := fun p ↦ ⟨(Fin.cast (by omega) p.1.1, Fin.cast (by omega) p.1.2), p.2⟩
          invFun := fun q ↦ ⟨(Fin.cast (by omega) q.1.1, Fin.cast (by omega) q.1.2), q.2⟩
          left_inv := fun _ ↦ by ext <;> rfl
          right_inv := fun _ ↦ by ext <;> rfl }
      rw [← Equiv.prod_comp ePair, prod_raisePair_succ, ← mul_assoc, ← prod_mul_distrib]
      have h0 : (∏ k : Fin (2 * m + 1), (x 0 + y k) *
            ((x (ePair ⟨(0, k.succ), Fin.succ_pos k⟩).1.1 -
                x (ePair ⟨(0, k.succ), Fin.succ_pos k⟩).1.2) /
              (x (ePair ⟨(0, k.succ), Fin.succ_pos k⟩).1.1 +
                x (ePair ⟨(0, k.succ), Fin.succ_pos k⟩).1.2))) =
          ∏ k : Fin (2 * m + 1), (x 0 - y k) :=
        prod_congr rfl fun k _ ↦ mul_div_cancel₀ _ (hx0_sum k)
      rw [h0]; dsimp only [P₂, V]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      exact mul_comm _ _
    have hlhs := (heval_P₁ (x 0) hx0_sum).symm
    rw [hcons] at hlhs; rw [hlhs, hrhs, hP_eq]

/-! ### 4. Formal power series specialization and `hlQComp` / `hlBComp` at `t = -1` -/

private noncomputable def zExp {N : ℕ} (i : Fin N) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun r : Fin N ↦ if r ≤ i then 1 else 0

private noncomputable def uExp {N : ℕ} (p : RaisePair N) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun r : Fin N ↦ if p.1.1 < r ∧ r ≤ p.1.2 then 1 else 0

private lemma zExp_apply {N : ℕ} (i r : Fin N) : zExp i r = if r ≤ i then 1 else 0 := rfl

private lemma uExp_apply {N : ℕ} (p : RaisePair N) (r : Fin N) :
    uExp p r = if p.1.1 < r ∧ r ≤ p.1.2 then 1 else 0 := rfl

private lemma zExp_add_uExp {N : ℕ} (p : RaisePair N) : zExp p.1.1 + uExp p = zExp p.1.2 := by
  ext r; simp only [Finsupp.add_apply, zExp_apply, uExp_apply]; have := p.2; split_ifs <;> omega

private noncomputable def wSeries {N : ℕ} (p : RaisePair N) : MvPowerSeries (Fin N) ℤ :=
  fun d ↦ if d = d p.1.2 • uExp p then raiseWeight (-1 : ℤ) (d p.1.2) else 0

private lemma coeff_wSeries_nsmul {N : ℕ} (p : RaisePair N) (k : ℕ) :
    MvPowerSeries.coeff (k • uExp p) (wSeries p) = raiseWeight (-1 : ℤ) k := by
  have hk : (k • uExp p) p.1.2 = k := by
    rw [Finsupp.smul_apply, uExp_apply, ite_eq_left ⟨p.2, le_rfl⟩, smul_eq_mul, mul_one]
  change wSeries p (k • uExp p) = _; simp [wSeries, hk]

private lemma coeff_wSeries_zero {N : ℕ} (p : RaisePair N) :
    MvPowerSeries.coeff 0 (wSeries p) = 1 := by
  simpa [raiseWeight_zero] using coeff_wSeries_nsmul p 0

private lemma one_add_u_mul_wSeries {N : ℕ} (p : RaisePair N) :
    (1 + MvPowerSeries.monomial (uExp p) 1) * wSeries p =
      1 - MvPowerSeries.monomial (uExp p) 1 := by
  have hu2 : uExp p p.1.2 = 1 := by rw [uExp_apply, ite_eq_left ⟨p.2, le_rfl⟩]
  have hu_ne : uExp p ≠ 0 := fun h ↦ by simp [h] at hu2
  ext d
  rw [add_mul, one_mul, map_add, map_sub, MvPowerSeries.coeff_monomial_mul, one_mul,
    MvPowerSeries.coeff_one, MvPowerSeries.coeff_monomial]
  by_cases hd0 : d = 0
  · subst hd0
    have hnle : ¬ uExp p ≤ 0 := fun h ↦ by have h1 := h p.1.2; simp [hu2] at h1
    rw [ite_eq_right hnle, add_zero, ite_eq_left rfl, ite_eq_right hu_ne.symm, sub_zero,
      coeff_wSeries_zero]
  · rw [ite_eq_right hd0, zero_sub]
    by_cases h1 : d = uExp p
    · subst h1
      rw [ite_eq_left le_rfl, tsub_self, ite_eq_left rfl, coeff_wSeries_zero,
        show uExp p = (1 : ℕ) • uExp p by simp, coeff_wSeries_nsmul p 1, raiseWeight_succ,
        pow_zero]
      norm_num
    · rw [ite_eq_right h1]
      by_cases hmult : d = d p.1.2 • uExp p
      · rcases k_eq : d p.1.2 with _ | _ | k
        · exfalso; apply hd0; rw [hmult, k_eq, zero_smul]
        · exfalso; apply h1; rw [hmult, k_eq, show 0 + 1 = 1 from rfl, one_smul]
        · have hle : uExp p ≤ d := by
            rw [hmult, k_eq]; intro r; by_cases hr : p.1.1 < r ∧ r ≤ p.1.2 <;> simp [uExp_apply, hr]
          have hsub : d - uExp p = (k + 1) • uExp p := by
            ext r; rw [Finsupp.tsub_apply, hmult, k_eq]
            by_cases hr : p.1.1 < r ∧ r ≤ p.1.2 <;> simp [uExp_apply, hr]
          rw [ite_eq_left hle, hsub, show d = (k + 2) • uExp p by rw [hmult, k_eq],
            coeff_wSeries_nsmul p (k + 2), coeff_wSeries_nsmul p (k + 1), raiseWeight_succ,
            raiseWeight_succ, pow_succ]
          ring
      · have hw1 : MvPowerSeries.coeff d (wSeries p) = 0 := by
          change wSeries p d = 0; simp [wSeries, hmult]
        rw [hw1, zero_add]
        split_ifs with hle
        · change wSeries p (d - uExp p) = 0
          refine ite_eq_right fun h2 ↦ hmult ?_
          have hd_rec : d = (d - uExp p) + uExp p := (tsub_add_cancel_of_le hle).symm
          have hval : d p.1.2 = (d - uExp p) p.1.2 + 1 := by
            have := hle p.1.2; rw [Finsupp.tsub_apply, hu2]; omega
          conv_lhs => rw [hd_rec, h2]
          rw [hval, add_smul, one_smul]
        · rfl

private lemma pfaffian_wSeries_eq_prod (m : ℕ) :
    (Matrix.isAlternating_ofStrictUpper (wSeries (N := 2 * m))).pfaffian =
      ∏ p : RaisePair (2 * m), wSeries p := by
  let Sℤ := MvPowerSeries (Fin (2 * m)) ℤ
  let Sℚ := MvPowerSeries (Fin (2 * m)) ℚ
  let F := FractionRing Sℚ
  let ψ : Sℤ →+* F := (algebraMap Sℚ F).comp (MvPowerSeries.map (Int.castRingHom ℚ))
  have hψ_inj : Function.Injective ψ :=
    (IsFractionRing.injective Sℚ F).comp fun f g h ↦
      funext fun d ↦ Int.cast_injective (congrFun h d)
  have : CharZero F := ⟨fun a b h ↦ by
    have hab : (a : Sℤ) = (b : Sℤ) := hψ_inj (by rw [map_natCast, map_natCast]; exact h)
    simpa using congrArg (MvPowerSeries.coeff 0) hab⟩
  apply hψ_inj
  rw [← (Matrix.isAlternating_ofStrictUpper _).map_pfaffian ψ, map_prod]
  let z (i : Fin (2 * m)) : Sℤ := MvPowerSeries.monomial (zExp i) 1
  let x (i : Fin (2 * m)) : F := ψ (z i)
  have hz_ne_exp {i j : Fin (2 * m)} (hij : i ≠ j) : zExp i ≠ zExp j := fun h ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := DFunLike.congr_fun h j; simp [zExp_apply, not_le.mpr hlt] at h1
    · exact hij rfl
    · have h1 := DFunLike.congr_fun h i; simp [zExp_apply, not_le.mpr hgt] at h1
  have hx0 (i : Fin (2 * m)) : x i ≠ 0 := fun h ↦ by
    have hc := congrArg (MvPowerSeries.coeff (zExp i)) (hψ_inj (h.trans (map_zero ψ).symm))
    simp [z] at hc
  have hxin : Function.Injective x := fun i j h ↦ by
    by_contra hij
    have hc := congrArg (MvPowerSeries.coeff (zExp i)) (hψ_inj h)
    dsimp only [z] at hc
    rw [MvPowerSeries.coeff_monomial_same, MvPowerSeries.coeff_monomial,
      ite_eq_right (hz_ne_exp hij)] at hc
    exact one_ne_zero hc
  have hxsum (i j : Fin (2 * m)) (hij : i ≠ j) : x i + x j ≠ 0 := fun h ↦ by
    have hz0 : z i + z j = 0 := hψ_inj ((map_add ψ _ _).trans (h.trans (map_zero ψ).symm))
    have hc := congrArg (MvPowerSeries.coeff (zExp i)) hz0
    dsimp only [z] at hc
    rw [map_add, map_zero, MvPowerSeries.coeff_monomial_same, MvPowerSeries.coeff_monomial,
      ite_eq_right (hz_ne_exp hij), add_zero] at hc
    exact one_ne_zero hc
  have hrel (p : RaisePair (2 * m)) :
      ψ (wSeries p) = (x p.1.1 - x p.1.2) / (x p.1.1 + x p.1.2) := by
    have hmul : z p.1.1 * MvPowerSeries.monomial (uExp p) 1 = z p.1.2 := by
      dsimp only [z]; rw [MvPowerSeries.monomial_mul_monomial, one_mul, zExp_add_uExp]
    have hS : (z p.1.1 + z p.1.2) * wSeries p = z p.1.1 - z p.1.2 := by
      calc (z p.1.1 + z p.1.2) * wSeries p
          = z p.1.1 * ((1 + MvPowerSeries.monomial (uExp p) 1) * wSeries p) := by
            rw [← hmul]; ring
        _ = z p.1.1 * (1 - MvPowerSeries.monomial (uExp p) 1) := by rw [one_add_u_mul_wSeries]
        _ = z p.1.1 - z p.1.2 := by rw [← hmul]; ring
    have hF := congrArg ψ hS
    simp only [map_mul, map_add, map_sub] at hF
    exact eq_div_of_mul_eq (hxsum _ _ p.2.ne) (by rw [mul_comm]; exact hF)
  refine (Matrix.IsAlternating.pfaffian_eq_of_eq _ (isAlt_schurRatMat x) rfl fun r s ↦ ?_).trans
    ((pfaffian_schur_field m x hx0 hxin hxsum).trans (prod_congr rfl fun p _ ↦ (hrel p).symm))
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · simp [Matrix.ofStrictUpper_apply_of_lt _ ⟨(r, s), hrs⟩, schurRatMat_of_lt _ hrs, hrel]
  · simp [schurRatMat_diag]
  · simp [Matrix.ofStrictUpper_apply_of_gt _ ⟨(s, r), hsr⟩, schurRatMat_of_gt _ hsr, hrel]

private def diffExp {N : ℕ} (d : Fin N →₀ ℕ) (s : Fin N) : ℤ :=
  (d s : ℤ) - if hs : (s : ℕ) + 1 < N then (d ⟨(s : ℕ) + 1, hs⟩ : ℤ) else 0

private lemma diffExp_add {N : ℕ} (d₁ d₂ : Fin N →₀ ℕ) (s : Fin N) :
    diffExp (d₁ + d₂) s = diffExp d₁ s + diffExp d₂ s := by
  simp only [diffExp, Finsupp.add_apply, Nat.cast_add]; split_ifs <;> ring

private lemma diffExp_zero {N : ℕ} (s : Fin N) : diffExp (0 : Fin N →₀ ℕ) s = 0 := by
  simp [diffExp]

private lemma diffExp_sum {ι : Type*} {N : ℕ} (S : Finset ι) (g : ι → Fin N →₀ ℕ) (s : Fin N) :
    diffExp (∑ x ∈ S, g x) s = ∑ x ∈ S, diffExp (g x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [diffExp_zero]
  | @insert a S ha ih => rw [sum_insert ha, sum_insert ha, diffExp_add, ih]

private lemma diffExp_nsmul {N : ℕ} (k : ℕ) (d : Fin N →₀ ℕ) (s : Fin N) :
    diffExp (k • d) s = (k : ℤ) * diffExp d s := by
  induction k with
  | zero => simp [diffExp_zero]
  | succ k ih => rw [add_smul, one_smul, diffExp_add, ih]; push_cast; ring

private lemma diffExp_zExp {N : ℕ} (i s : Fin N) :
    diffExp (zExp i) s = if s = i then 1 else 0 := by
  rw [diffExp, zExp_apply]
  by_cases hlt : (s : ℕ) + 1 < N
  · simp only [hlt, ↓reduceDIte, zExp_apply]
    split_ifs <;> simp only [Fin.le_def, Fin.ext_iff] at * <;> omega
  · simp only [hlt, ↓reduceDIte, sub_zero]
    have := i.2; split_ifs <;> simp only [Fin.le_def, Fin.ext_iff] at * <;> omega

private lemma diffExp_uExp {N : ℕ} (p : RaisePair N) (s : Fin N) :
    diffExp (uExp p) s = (if s = p.1.2 then 1 else 0) - (if s = p.1.1 then 1 else 0) := by
  have hp : p.1.1.val < p.1.2.val := p.2
  rw [diffExp, uExp_apply]
  by_cases hlt : (s : ℕ) + 1 < N
  · simp only [hlt, ↓reduceDIte, uExp_apply]
    split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · simp only [hlt, ↓reduceDIte, sub_zero]
    have := p.1.1.2; have := p.1.2.2
    split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega

private lemma eq_of_diffExp_eq {N : ℕ} {d₁ d₂ : Fin N →₀ ℕ}
    (h : ∀ s : Fin N, diffExp d₁ s = diffExp d₂ s) : d₁ = d₂ := by
  ext r
  suffices ∀ k : ℕ, ∀ s : Fin N, N - (s : ℕ) = k → d₁ s = d₂ s from this (N - (r : ℕ)) r rfl
  intro k; induction k with
  | zero => intro s _; have := s.2; omega
  | succ k ih =>
    intro s hs; have hds := h s; simp only [diffExp] at hds
    by_cases hlt : (s : ℕ) + 1 < N
    · simp only [hlt, ↓reduceDIte] at hds; have := ih ⟨(s : ℕ) + 1, hlt⟩ (by simp; omega); omega
    · simp only [hlt, ↓reduceDIte, sub_zero] at hds; exact Int.ofNat.inj hds

private noncomputable def tailFinsupp {N : ℕ} (u : Fin N → ℕ) (S : Finset (Fin N)) :
    Fin N →₀ ℕ := ∑ s ∈ S, u s • zExp s

private lemma diffExp_tailFinsupp {N : ℕ} (u : Fin N → ℕ) (S : Finset (Fin N)) (s : Fin N) :
    diffExp (tailFinsupp u S) s = if s ∈ S then (u s : ℤ) else 0 := by
  rw [tailFinsupp, diffExp_sum]; simp_rw [diffExp_nsmul, diffExp_zExp]
  by_cases hs : s ∈ S
  · rw [sum_eq_single s (fun t _ hts ↦ by simp [hts.symm]) (fun h ↦ absurd hs h)]; simp [hs]
  · rw [sum_eq_zero fun t ht ↦ by simp [show s ≠ t from fun h ↦ hs (h ▸ ht)]]; simp [hs]

private lemma tailFinsupp_union {N : ℕ} (u : Fin N → ℕ) {S₁ S₂ : Finset (Fin N)}
    (hdisj : Disjoint S₁ S₂) : tailFinsupp u (S₁ ∪ S₂) = tailFinsupp u S₁ + tailFinsupp u S₂ :=
  sum_union hdisj

private lemma monomial_prod {ι σ A : Type*} [CommSemiring A] (S : Finset ι)
    (g : ι → σ →₀ ℕ) (c : ι → A) :
    (∏ x ∈ S, MvPowerSeries.monomial (g x) (c x)) =
      MvPowerSeries.monomial (∑ x ∈ S, g x) (∏ x ∈ S, c x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, ih,
      MvPowerSeries.monomial_mul_monomial _ _ _ _]

private def genUpperEntry {A : Type*} [CommRing A] (q : ℤ → A) (a b : ℤ) : A :=
  q a * q b + 2 * ∑ k ∈ Finset.Icc 1 b.toNat, (-1 : A) ^ k * (q (a + k) * q (b - k))

private lemma genUpperEntry_eq_sum_raiseWeight {A : Type*} [CommRing A] (q : ℤ → A)
    (hq : ∀ {n : ℤ}, n < 0 → q n = 0) (a b : ℤ) {K : ℕ} (hK : b ≤ (K : ℤ)) :
    genUpperEntry q a b = ∑ k : Fin (K + 1),
      raiseWeight (-1 : A) (k : ℕ) * (q (a + (k : ℤ)) * q (b - (k : ℤ))) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ raiseWeight (-1 : A) k * (q (a + k) * q (b - k))) (K + 1)]
  by_cases hb : b < 0
  · rw [genUpperEntry, hq hb, mul_zero, zero_add, Int.toNat_of_nonpos hb.le,
      Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), sum_empty, mul_zero]
    exact (sum_eq_zero fun k _ ↦ by rw [hq (by omega : b - (k : ℤ) < 0), mul_zero, mul_zero]).symm
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hb)
    have hsub : range (r + 1) ⊆ range (K + 1) :=
      range_mono (Nat.succ_le_succ (Int.ofNat_le.mp hK))
    rw [← sum_subset hsub fun k _ hnr ↦ by
      have hgt : r < k := not_le.mp fun hle ↦ hnr (mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [hq (by omega : (r : ℤ) - (k : ℤ) < 0), mul_zero, mul_zero]]
    rw [sum_range_succ', raiseWeight_zero, one_mul, Nat.cast_zero, add_zero, sub_zero,
      genUpperEntry, Int.toNat_natCast, add_comm (q a * q r)]
    congr 1; rw [two_mul, ← sum_add_distrib]
    refine sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [mem_Icc] at hk; rw [mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, by rw [mem_range] at hj; rw [mem_Icc]; omega, by omega⟩) fun k hk ↦ ?_
    rcases k with _ | j
    · simp at hk
    · simp only [Nat.add_sub_cancel, raiseWeight_succ, pow_succ]; ring

private def genMatrix {A : Type*} [CommRing A] (q : ℤ → A) (m : ℕ) (w : Fin (2 * m) → ℤ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) A :=
  Matrix.ofStrictUpper fun p : RaisePair (2 * m) ↦ genUpperEntry q (w p.1.1) (w p.1.2)

private lemma isAlt_genMatrix {A : Type*} [CommRing A] (q : ℤ → A) (m : ℕ)
    (w : Fin (2 * m) → ℤ) : (genMatrix q m w).IsAlternating := Matrix.isAlternating_ofStrictUpper _

private lemma genMatrix_of_lt {A : Type*} [CommRing A] (q : ℤ → A) {m : ℕ} (w : Fin (2 * m) → ℤ)
    {i j : Fin (2 * m)} (hij : i < j) : genMatrix q m w i j = genUpperEntry q (w i) (w j) :=
  Matrix.ofStrictUpper_apply_of_lt _ ⟨(i, j), hij⟩

private lemma genMatrix_diag {A : Type*} [CommRing A] (q : ℤ → A) {m : ℕ} (w : Fin (2 * m) → ℤ)
    (i : Fin (2 * m)) : genMatrix q m w i i = 0 := Matrix.ofStrictUpper_apply_diag _ i

private lemma genMatrix_of_gt {A : Type*} [CommRing A] (q : ℤ → A) {m : ℕ} (w : Fin (2 * m) → ℤ)
    {i j : Fin (2 * m)} (hji : j < i) : genMatrix q m w i j = -genUpperEntry q (w j) (w i) :=
  Matrix.ofStrictUpper_apply_of_gt _ ⟨(j, i), hji⟩

private noncomputable def kappaSeries {A : Type*} [CommRing A] (q : ℤ → A) {N : ℕ}
    (C : ℕ) (i : Fin N) : MvPowerSeries (Fin N) A :=
  fun d ↦ if C ≤ d i ∧ d = d i • zExp i then q (d i - C : ℕ) else 0

private lemma coeff_kappaSeries_eq_sum {A : Type*} [CommRing A] (q : ℤ → A) {N : ℕ}
    (C M : ℕ) (i : Fin N) {d₀ : Fin N →₀ ℕ} (hM : d₀ i ≤ M) {e : Fin N →₀ ℕ} (he : e ≤ d₀) :
    MvPowerSeries.coeff e (kappaSeries q C i) = MvPowerSeries.coeff e
      (∑ n : Fin (M + 1), MvPowerSeries.monomial ((C + (n : ℕ)) • zExp i) (q (n : ℕ))) := by
  rw [map_sum]; change kappaSeries q C i e = _
  by_cases hc : C ≤ e i ∧ e = e i • zExp i
  · rw [kappaSeries, ite_eq_left hc]
    have hlt : e i - C < M + 1 := by have := (he i).trans hM; omega
    rw [sum_eq_single ⟨e i - C, hlt⟩]
    · simp only [MvPowerSeries.coeff_monomial, show C + (e i - C) = e i by omega, ← hc.2,
        ↓reduceIte]
    · intro n _ hne; rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]; intro heq
      have hi := DFunLike.congr_fun heq i
      rw [Finsupp.smul_apply, zExp_apply, ite_eq_left le_rfl, smul_eq_mul, mul_one] at hi
      exact (hne (Fin.ext (by dsimp only; omega))).elim
    · intro h; exact absurd (mem_univ _) h
  · rw [kappaSeries, ite_eq_right hc]; refine (sum_eq_zero fun n _ ↦ ?_).symm
    rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]; intro heq; exfalso; apply hc
    have hi : e i = C + (n : ℕ) := by
      rw [heq, Finsupp.smul_apply, zExp_apply, ite_eq_left le_rfl, smul_eq_mul, mul_one]
    exact ⟨by omega, by rw [hi]; exact heq⟩

private lemma coeff_wSeries_eq_sum {A : Type*} [CommRing A] {N : ℕ} (M : ℕ) (p : RaisePair N)
    {d₀ : Fin N →₀ ℕ} (hM : d₀ p.1.2 ≤ M) {e : Fin N →₀ ℕ} (he : e ≤ d₀) :
    MvPowerSeries.coeff e (MvPowerSeries.map (Int.castRingHom A) (wSeries p)) =
      MvPowerSeries.coeff e (∑ k : Fin (M + 1), MvPowerSeries.monomial ((k : ℕ) • uExp p)
        (raiseWeight (-1 : A) (k : ℕ))) := by
  rw [map_sum]; change Int.castRingHom A (wSeries p e) = _
  by_cases hc : e = e p.1.2 • uExp p
  · rw [wSeries, ite_eq_left hc]
    have hlt : e p.1.2 < M + 1 := Nat.lt_succ_of_le ((he p.1.2).trans hM)
    rw [sum_eq_single ⟨e p.1.2, hlt⟩]
    · rw [MvPowerSeries.coeff_monomial, ← hc, ite_eq_left rfl, map_raiseWeight, map_neg, map_one]
    · intro k _ hne; rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]; intro heq
      have hp2 := DFunLike.congr_fun heq p.1.2
      rw [Finsupp.smul_apply, uExp_apply, ite_eq_left ⟨p.2, le_rfl⟩, smul_eq_mul, mul_one] at hp2
      exact (hne (Fin.ext hp2.symm)).elim
    · intro h; exact absurd (mem_univ _) h
  · rw [wSeries, ite_eq_right hc, map_zero]; refine (sum_eq_zero fun k _ ↦ ?_).symm
    rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]; intro heq; exfalso; apply hc
    have hp2 : e p.1.2 = (k : ℕ) := by
      rw [heq, Finsupp.smul_apply, uExp_apply, ite_eq_left ⟨p.2, le_rfl⟩, smul_eq_mul, mul_one]
    rw [hp2]; exact heq

private lemma coeff_mul_eq_of_forall_le {σ A : Type*} [Semiring A] {d : σ →₀ ℕ}
    {f₁ f₂ g₁ g₂ : MvPowerSeries σ A}
    (hf : ∀ e ≤ d, MvPowerSeries.coeff e f₁ = MvPowerSeries.coeff e f₂)
    (hg : ∀ e ≤ d, MvPowerSeries.coeff e g₁ = MvPowerSeries.coeff e g₂) :
    ∀ e ≤ d, MvPowerSeries.coeff e (f₁ * g₁) = MvPowerSeries.coeff e (f₂ * g₂) := by
  classical
  intro e hed; rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp_eq := mem_antidiagonal.mp hp
  rw [hf p.1 ((le_iff_exists_add.mpr ⟨p.2, hp_eq.symm⟩).trans hed),
    hg p.2 ((le_iff_exists_add.mpr ⟨p.1, by rw [add_comm, hp_eq]⟩).trans hed)]

private lemma coeff_prod_eq_of_forall_le {ι σ A : Type*} [CommSemiring A] (S : Finset ι)
    {d : σ →₀ ℕ} {f g : ι → MvPowerSeries σ A}
    (hfg : ∀ i ∈ S, ∀ e ≤ d, MvPowerSeries.coeff e (f i) = MvPowerSeries.coeff e (g i)) :
    ∀ e ≤ d, MvPowerSeries.coeff e (∏ i ∈ S, f i) = MvPowerSeries.coeff e (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro _ _; rfl
  | @insert a S ha ih =>
    intro e hed; rw [prod_insert ha, prod_insert ha]
    exact coeff_mul_eq_of_forall_le (hfg a (mem_insert_self a S))
      (ih fun i hi ↦ hfg i (mem_insert_of_mem hi)) e hed

private noncomputable def pairMatSeries {A : Type*} [CommRing A] (q : ℤ → A) (N C : ℕ) :
    Matrix (Fin N) (Fin N) (MvPowerSeries (Fin N) A) :=
  (Matrix.diagonal (kappaSeries q C))ᵀ *
    (Matrix.ofStrictUpper wSeries).map (MvPowerSeries.map (Int.castRingHom A)) *
    Matrix.diagonal (kappaSeries q C)

private lemma isAlt_pairMatSeries {A : Type*} [CommRing A] (q : ℤ → A) (N C : ℕ) :
    (pairMatSeries q N C).IsAlternating :=
  ((Matrix.isAlternating_ofStrictUpper wSeries).map _).congr (Matrix.diagonal (kappaSeries q C))

private lemma pairMatSeries_of_lt {A : Type*} [CommRing A] (q : ℤ → A) {N : ℕ} (C : ℕ)
    {i j : Fin N} (hij : i < j) :
    pairMatSeries q N C i j = kappaSeries q C i *
      MvPowerSeries.map (Int.castRingHom A) (wSeries ⟨(i, j), hij⟩) * kappaSeries q C j := by
  simp only [pairMatSeries, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.map_apply, Matrix.ofStrictUpper_apply_of_lt wSeries ⟨(i, j), hij⟩]

private lemma diffExp_eq_zero_of_coeff_pair_ne {A : Type*} [CommRing A] (q : ℤ → A) {N : ℕ}
    (C : ℕ) (p : RaisePair N) {d : Fin N →₀ ℕ}
    (hd : MvPowerSeries.coeff d (kappaSeries q C p.1.1 *
      MvPowerSeries.map (Int.castRingHom A) (wSeries p) * kappaSeries q C p.1.2) ≠ 0) :
    ∀ s : Fin N, s ≠ p.1.1 → s ≠ p.1.2 → diffExp d s = 0 := by
  rw [MvPowerSeries.coeff_mul] at hd
  obtain ⟨⟨d₁₂, d₃⟩, hd_mem, hne₁⟩ := exists_ne_zero_of_sum_ne_zero hd
  have hne₃ := right_ne_zero_of_mul hne₁
  have hne₁₂ := left_ne_zero_of_mul hne₁; rw [MvPowerSeries.coeff_mul] at hne₁₂
  obtain ⟨⟨d₁, d₂⟩, hd₁₂_mem, hne₂⟩ := exists_ne_zero_of_sum_ne_zero hne₁₂
  have hk₁ : d₁ = d₁ p.1.1 • zExp p.1.1 := by
    by_contra h
    exact (left_ne_zero_of_mul hne₂)
      (by change kappaSeries q C p.1.1 d₁ = 0; simp [kappaSeries, h])
  have hw₂ : d₂ = d₂ p.1.2 • uExp p := by
    by_contra h
    exact (right_ne_zero_of_mul hne₂) (by change (wSeries p d₂ : A) = 0; simp [wSeries, h])
  have hk₃ : d₃ = d₃ p.1.2 • zExp p.1.2 := by
    by_contra h; exact hne₃ (by change kappaSeries q C p.1.2 d₃ = 0; simp [kappaSeries, h])
  intro s hs1 hs2
  rw [← mem_antidiagonal.mp hd_mem, ← mem_antidiagonal.mp hd₁₂_mem, diffExp_add, diffExp_add,
    hk₁, hw₂, hk₃, diffExp_nsmul, diffExp_nsmul, diffExp_nsmul, diffExp_zExp, diffExp_uExp,
    diffExp_zExp]
  simp [hs1, hs2]

private lemma coeff_tailFinsupp_pair {A : Type*} [CommRing A] (q : ℤ → A)
    (hq : ∀ {n : ℤ}, n < 0 → q n = 0) {N : ℕ} (C : ℕ) (w : Fin N → ℤ)
    (hw : ∀ s : Fin N, 0 ≤ (C : ℤ) + w s) (p : RaisePair N) :
    let u₀ : Fin N → ℕ := fun s ↦ ((C : ℤ) + w s).toNat
    MvPowerSeries.coeff (tailFinsupp u₀ {p.1.1, p.1.2}) (kappaSeries q C p.1.1 *
      MvPowerSeries.map (Int.castRingHom A) (wSeries p) *
      kappaSeries q C p.1.2) = genUpperEntry q (w p.1.1) (w p.1.2) := by
  intro u₀
  let d₀ := tailFinsupp u₀ {p.1.1, p.1.2}
  let K : ℕ := C + ∑ r : Fin N, d₀ r
  have hK_ge (r : Fin N) : d₀ r ≤ K :=
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ r)).trans (Nat.le_add_left _ C)
  have hd0_p1 : u₀ p.1.1 + u₀ p.1.2 ≤ d₀ p.1.1 := by
    dsimp only [d₀, tailFinsupp]; rw [sum_pair p.2.ne]; simp [zExp_apply, p.2.le]
  have hu1 : (u₀ p.1.1 : ℤ) = (C : ℤ) + w p.1.1 := Int.toNat_of_nonneg (hw p.1.1)
  have hu2 : (u₀ p.1.2 : ℤ) = (C : ℤ) + w p.1.2 := Int.toNat_of_nonneg (hw p.1.2)
  have hw_le_K : w p.1.2 ≤ (K : ℤ) := by
    have hle : u₀ p.1.2 ≤ K := (Nat.le_add_left _ _).trans (hd0_p1.trans (hK_ge p.1.1))
    linarith [Int.ofNat_le.mpr hle, Int.natCast_nonneg C]
  rw [coeff_mul_eq_of_forall_le
    (coeff_mul_eq_of_forall_le (fun _ he ↦ coeff_kappaSeries_eq_sum q C K p.1.1 (hK_ge _) he)
      (fun _ he ↦ coeff_wSeries_eq_sum K p (hK_ge _) he))
    (fun _ he ↦ coeff_kappaSeries_eq_sum q C K p.1.2 (hK_ge _) he) d₀ le_rfl]
  have htriple : MvPowerSeries.coeff d₀
      ((∑ n₁ : Fin (K + 1), MvPowerSeries.monomial ((C + (n₁ : ℕ)) • zExp p.1.1) (q (n₁ : ℕ))) *
        (∑ k : Fin (K + 1), MvPowerSeries.monomial ((k : ℕ) • uExp p) (raiseWeight (-1 : A) k)) *
        (∑ n₂ : Fin (K + 1), MvPowerSeries.monomial ((C + (n₂ : ℕ)) • zExp p.1.2) (q (n₂ : ℕ)))) =
      ∑ k : Fin (K + 1), ∑ n₁ : Fin (K + 1), ∑ n₂ : Fin (K + 1),
        MvPowerSeries.coeff d₀
          (MvPowerSeries.monomial ((C + (n₁ : ℕ)) • zExp p.1.1 + (k : ℕ) • uExp p +
            (C + (n₂ : ℕ)) • zExp p.1.2)
            (q (n₁ : ℕ) * raiseWeight (-1 : A) k * q (n₂ : ℕ))) := by
    have hexp1 : ((∑ n₁ : Fin (K + 1),
          MvPowerSeries.monomial ((C + (n₁ : ℕ)) • zExp p.1.1) (q (n₁ : ℕ))) *
        (∑ k : Fin (K + 1), MvPowerSeries.monomial ((k : ℕ) • uExp p) (raiseWeight (-1 : A) k))) =
        ∑ k : Fin (K + 1), ∑ n₁ : Fin (K + 1),
          MvPowerSeries.monomial ((C + (n₁ : ℕ)) • zExp p.1.1 + (k : ℕ) • uExp p)
            (q (n₁ : ℕ) * raiseWeight (-1 : A) k) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by
        rw [sum_mul]; exact sum_congr rfl fun n₁ _ ↦ MvPowerSeries.monomial_mul_monomial _ _ _ _
    rw [hexp1, sum_mul, map_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_mul, map_sum]; refine sum_congr rfl fun n₁ _ ↦ ?_
    rw [mul_sum, map_sum]
    exact sum_congr rfl fun n₂ _ ↦ by rw [MvPowerSeries.monomial_mul_monomial _ _ _ _]
  rw [htriple, genUpperEntry_eq_sum_raiseWeight q hq (w p.1.1) (w p.1.2) hw_le_K]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases ha : 0 ≤ w p.1.1 + (k : ℤ) ∧ 0 ≤ w p.1.2 - (k : ℤ)
  · have hn1_le : (w p.1.1 + (k : ℤ)).toNat ≤ K := by
      have h1 : u₀ p.1.1 + u₀ p.1.2 ≤ K := hd0_p1.trans (hK_ge p.1.1)
      have h2 : w p.1.1 + (k : ℤ) ≤ (K : ℤ) := by
        linarith [Int.ofNat_le.mpr h1, ha.2, Int.natCast_nonneg C]
      omega
    let n₁ : Fin (K + 1) := ⟨(w p.1.1 + (k : ℤ)).toNat, Nat.lt_succ_of_le hn1_le⟩
    let n₂ : Fin (K + 1) := ⟨(w p.1.2 - (k : ℤ)).toNat, Nat.lt_succ_of_le (by omega)⟩
    rw [sum_eq_single n₁, sum_eq_single n₂]
    · have hexp : (C + (n₁ : ℕ)) • zExp p.1.1 + (k : ℕ) • uExp p +
          (C + (n₂ : ℕ)) • zExp p.1.2 = d₀ := by
        apply eq_of_diffExp_eq; intro s
        rw [diffExp_add, diffExp_add, diffExp_nsmul, diffExp_nsmul, diffExp_nsmul,
          diffExp_zExp, diffExp_uExp, diffExp_zExp, diffExp_tailFinsupp]
        have hn1z : ((n₁ : ℕ) : ℤ) = w p.1.1 + (k : ℤ) := Int.toNat_of_nonneg ha.1
        have hn2z : ((n₂ : ℕ) : ℤ) = w p.1.2 - (k : ℤ) := Int.toNat_of_nonneg ha.2
        by_cases hs1 : s = p.1.1
        · subst hs1; simp [p.2.ne, hn1z, hu1]; ring
        · by_cases hs2 : s = p.1.2
          · subst hs2; simp [p.2.ne', hn2z, hu2]; ring
          · simp [hs1, hs2]
      rw [hexp, MvPowerSeries.coeff_monomial_same]
      have hq1 : q (n₁ : ℕ) = q (w p.1.1 + (k : ℤ)) := by
        dsimp only [n₁]; rw [Int.toNat_of_nonneg ha.1]
      have hq2 : q (n₂ : ℕ) = q (w p.1.2 - (k : ℤ)) := by
        dsimp only [n₂]; rw [Int.toNat_of_nonneg ha.2]
      rw [hq1, hq2]; ring
    · intro m₂ _ hm₂; rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]; intro heq
      have hds := congrArg (fun e ↦ diffExp e p.1.2) heq
      simp only [diffExp_add, diffExp_nsmul, diffExp_zExp, diffExp_uExp, d₀,
        diffExp_tailFinsupp, p.2.ne', ↓reduceIte, mem_insert, mem_singleton, or_true, hu2] at hds
      push_cast at hds; exact (hm₂ (Fin.ext (by dsimp only [n₂]; omega))).elim
    · intro h; exact absurd (mem_univ n₂) h
    · intro m₁ _ hm₁; refine sum_eq_zero fun m₂ _ ↦ ?_
      rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]; intro heq
      have hds := congrArg (fun e ↦ diffExp e p.1.1) heq
      simp only [diffExp_add, diffExp_nsmul, diffExp_zExp, diffExp_uExp, d₀,
        diffExp_tailFinsupp, p.2.ne, ↓reduceIte, mem_insert, true_or, hu1] at hds
      push_cast at hds; exact (hm₁ (Fin.ext (by dsimp only [n₁]; omega))).elim
    · intro h; exact absurd (mem_univ n₁) h
  · have hrhs0 : q (w p.1.1 + (k : ℤ)) * q (w p.1.2 - (k : ℤ)) = 0 := by
      by_cases h1 : 0 ≤ w p.1.1 + (k : ℤ)
      · rw [hq (not_le.mp fun h2 ↦ ha ⟨h1, h2⟩), mul_zero]
      · rw [hq (not_le.mp h1), zero_mul]
    rw [hrhs0, mul_zero]; refine sum_eq_zero fun m₁ _ ↦ sum_eq_zero fun m₂ _ ↦ ?_
    rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]; intro heq; exfalso; apply ha
    have hd1 := congrArg (fun e ↦ diffExp e p.1.1) heq
    have hd2 := congrArg (fun e ↦ diffExp e p.1.2) heq
    simp only [diffExp_add, diffExp_nsmul, diffExp_zExp, diffExp_uExp, d₀, diffExp_tailFinsupp,
      p.2.ne, p.2.ne', ↓reduceIte, mem_insert, mem_singleton, true_or, or_true, hu1, hu2] at hd1 hd2
    push_cast at hd1 hd2
    exact ⟨by linarith [Int.natCast_nonneg (m₁ : ℕ)], by linarith [Int.natCast_nonneg (m₂ : ℕ)]⟩

private lemma pfaffian_submatrix_support_and_eval {A : Type*} [CommRing A] (q : ℤ → A)
    (hq : ∀ {n : ℤ}, n < 0 → q n = 0) {N : ℕ} (C : ℕ) (w : Fin N → ℤ)
    (hw : ∀ s : Fin N, 0 ≤ (C : ℤ) + w s) :
    let u₀ : Fin N → ℕ := fun s ↦ ((C : ℤ) + w s).toNat
    ∀ (l : ℕ) (emb : Fin (2 * l) → Fin N), StrictMono emb →
      (∀ (d : Fin N →₀ ℕ),
        MvPowerSeries.coeff d ((isAlt_pairMatSeries q N C).submatrix emb).pfaffian ≠ 0 →
        ∀ s : Fin N, s ∉ univ.image emb → diffExp d s = 0) ∧
      MvPowerSeries.coeff (tailFinsupp u₀ (univ.image emb))
        ((isAlt_pairMatSeries q N C).submatrix emb).pfaffian =
        (isAlt_genMatrix q l (w ∘ emb)).pfaffian := by
  intro u₀ l; induction l with
  | zero =>
    intro emb _; refine ⟨fun d hd s _ ↦ ?_, ?_⟩
    · rw [((isAlt_pairMatSeries q N C).submatrix emb).pfaffian_zero, MvPowerSeries.coeff_one] at hd
      have hd0 : d = 0 := by by_contra h; exact hd (ite_eq_right h)
      subst hd0; exact diffExp_zero s
    · rw [show (univ : Finset (Fin (2 * 0))).image emb = ∅ by simp, tailFinsupp, sum_empty,
        ((isAlt_pairMatSeries q N C).submatrix emb).pfaffian_zero, MvPowerSeries.coeff_zero_one,
        Matrix.IsAlternating.pfaffian_zero]
  | succ l ih =>
    intro emb hemb
    let hM := isAlt_pairMatSeries q N C
    let f (k : Fin (2 * l + 1)) : Fin (2 * l) → Fin (2 * (l + 1)) := succAboveEvenIdx k
    have hf_mono (k : Fin (2 * l + 1)) : StrictMono (emb ∘ f k) :=
      hemb.comp (strictMono_succAboveEvenIdx k)
    have hsub_pf (k : Fin (2 * l + 1)) :
        ((hM.submatrix emb).submatrix (f k)).pfaffian = (hM.submatrix (emb ∘ f k)).pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun _ _ ↦ rfl
    have himg_part (k : Fin (2 * l + 1)) :
        univ.image emb = {emb 0, emb (Fin.cast (by omega) k.succ)} ∪ univ.image (emb ∘ f k) := by
      ext s; simp only [mem_image, mem_univ, true_and, mem_union, mem_insert, mem_singleton,
        Function.comp_apply, f, succAboveEvenIdx]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, rfl⟩
        rcases eq_or_ne x 0 with rfl | hx0
        · exact Or.inl (Or.inl rfl)
        · have hxpos : 0 < x.val := Fin.pos_iff_ne_zero.mpr hx0
          let y' : Fin (2 * l + 1) := ⟨x.val - 1, by have := x.2; omega⟩
          rw [show x = Fin.cast (by omega) y'.succ from Fin.ext (by simp [y']; omega)]
          by_cases hyk : y' = k
          · exact Or.inl (Or.inr (by subst hyk; rfl))
          · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hyk; exact Or.inr ⟨j, by rw [hj]⟩
      · rintro ((rfl | rfl) | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨Fin.cast (by omega) k.succ, rfl⟩
        · exact ⟨Fin.cast (by omega) (k.succAbove j).succ, rfl⟩
    have hdisj_part (k : Fin (2 * l + 1)) :
        Disjoint ({emb 0, emb (Fin.cast (by omega) k.succ)} : Finset (Fin N))
          (univ.image (emb ∘ f k)) := by
      rw [Finset.disjoint_left]; intro s hs₁ hs₂
      rcases mem_image.mp hs₂ with ⟨j, _, rfl⟩
      rcases mem_insert.mp hs₁ with heq | heq
      · have h0 := congrArg Fin.val (hemb.injective heq)
        simp only [f, succAboveEvenIdx, Fin.val_zero, Fin.val_cast, Fin.val_succ] at h0; omega
      · have hinj := congrArg Fin.val (hemb.injective (mem_singleton.mp heq))
        simp only [f, succAboveEvenIdx, Fin.val_cast, Fin.val_succ] at hinj
        exact Fin.succAbove_ne k j (Fin.ext (by omega))
    have hsign (k : ℕ) (x : MvPowerSeries (Fin N) A) :
        (-1 : MvPowerSeries (Fin N) A) ^ k * x = MvPowerSeries.C ((-1 : A) ^ k) * x := by
      rw [map_pow, map_neg, map_one]
    refine ⟨fun d hd s hs ↦ ?_, ?_⟩
    · rw [(hM.submatrix emb).pfaffian_succ, map_sum] at hd
      obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero hd
      change MvPowerSeries.coeff d (_ * ((hM.submatrix emb).submatrix (f k)).pfaffian) ≠ 0 at hk
      rw [hsub_pf k, mul_assoc, hsign, MvPowerSeries.coeff_C_mul] at hk
      have hk' := right_ne_zero_of_mul hk; rw [MvPowerSeries.coeff_mul] at hk'
      obtain ⟨⟨d₁, d₂⟩, hd_mem, hne⟩ := exists_ne_zero_of_sum_ne_zero hk'
      have h0lt : emb 0 < emb (Fin.cast (by omega) k.succ) := hemb (by rw [Fin.lt_def]; simp)
      rw [Matrix.submatrix_apply, pairMatSeries_of_lt q C h0lt] at hne
      have hs1 : s ≠ emb 0 := fun h ↦ hs (h ▸ mem_image_of_mem emb (mem_univ 0))
      have hs2 : s ≠ emb (Fin.cast (by omega) k.succ) :=
        fun h ↦ hs (h ▸ mem_image_of_mem emb (mem_univ _))
      have hs_sub : s ∉ univ.image (emb ∘ f k) := fun h ↦
        hs ((himg_part k).symm ▸ mem_union_right _ h)
      rw [← mem_antidiagonal.mp hd_mem, diffExp_add,
        diffExp_eq_zero_of_coeff_pair_ne q C ⟨(_, _), h0lt⟩ (left_ne_zero_of_mul hne) s hs1 hs2,
        (ih (emb ∘ f k) (hf_mono k)).1 d₂ (right_ne_zero_of_mul hne) s hs_sub, add_zero]
    · rw [(hM.submatrix emb).pfaffian_succ, map_sum,
        (isAlt_genMatrix q (l + 1) (w ∘ emb)).pfaffian_succ]
      refine sum_congr rfl fun k _ ↦ ?_
      change MvPowerSeries.coeff _ (_ * ((hM.submatrix emb).submatrix (f k)).pfaffian) = _
      rw [hsub_pf k, mul_assoc, hsign, MvPowerSeries.coeff_C_mul]
      have h0lt : emb 0 < emb (Fin.cast (by omega) k.succ) := hemb (by rw [Fin.lt_def]; simp)
      have hmat_sub : ((isAlt_genMatrix q (l + 1) (w ∘ emb)).submatrix (f k)).pfaffian =
          (isAlt_genMatrix q l (w ∘ (emb ∘ f k))).pfaffian := by
        refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
        rcases lt_trichotomy a b with hab | rfl | hba
        · rw [Matrix.submatrix_apply, Fin.cast_eq_self, Fin.cast_eq_self,
            genMatrix_of_lt q _ ((strictMono_succAboveEvenIdx k) hab),
            genMatrix_of_lt q _ hab]; rfl
        · simp [Matrix.submatrix_apply, genMatrix_diag]
        · rw [Matrix.submatrix_apply, Fin.cast_eq_self, Fin.cast_eq_self,
            genMatrix_of_gt q _ ((strictMono_succAboveEvenIdx k) hba),
            genMatrix_of_gt q _ hba]; rfl
      rw [hmat_sub, Matrix.submatrix_apply, pairMatSeries_of_lt q C h0lt,
        genMatrix_of_lt q (w ∘ emb) (by rw [Fin.lt_def]; simp),
        mul_assoc ((-1 : A) ^ (k : ℕ))]
      congr 1
      let d₁₀ := tailFinsupp u₀ {emb 0, emb (Fin.cast (by omega) k.succ)}
      let d₂₀ := tailFinsupp u₀ (univ.image (emb ∘ f k))
      rw [himg_part k, tailFinsupp_union u₀ (hdisj_part k), MvPowerSeries.coeff_mul]
      change ∑ p ∈ antidiagonal (d₁₀ + d₂₀), _ = _
      rw [sum_eq_single (d₁₀, d₂₀)]
      · rw [coeff_tailFinsupp_pair q hq C w hw ⟨(emb 0, emb (Fin.cast (by omega) k.succ)), h0lt⟩,
          (ih (emb ∘ f k) (hf_mono k)).2]; rfl
      · rintro ⟨e₁, e₂⟩ he_mem hne_pair; rw [mem_antidiagonal] at he_mem
        dsimp only at he_mem
        by_contra hmul_ne
        have hsupp₁ :=
          diffExp_eq_zero_of_coeff_pair_ne q C ⟨(_, _), h0lt⟩ (left_ne_zero_of_mul hmul_ne)
        have hsupp₂ := (ih (emb ∘ f k) (hf_mono k)).1 e₂ (right_ne_zero_of_mul hmul_ne)
        have he₁_eq : e₁ = d₁₀ := by
          apply eq_of_diffExp_eq; intro s
          have hsum_s := congrArg (fun x ↦ diffExp x s) he_mem
          rw [diffExp_add, diffExp_add] at hsum_s
          by_cases hs : s ∈ ({emb 0, emb (Fin.cast (by omega) k.succ)} : Finset (Fin N))
          · have hs_not : s ∉ univ.image (emb ∘ f k) := Finset.disjoint_left.mp (hdisj_part k) hs
            rw [hsupp₂ s hs_not, add_zero, diffExp_tailFinsupp u₀ (univ.image (emb ∘ f k)) s,
              ite_eq_right hs_not, add_zero] at hsum_s
            exact hsum_s
          · rw [hsupp₁ s (fun h ↦ hs (by simp [h])) (fun h ↦ hs (by simp [h])),
              diffExp_tailFinsupp, ite_eq_right hs]
        rw [he₁_eq] at he_mem
        exact hne_pair (Prod.ext he₁_eq (add_left_cancel he_mem))
      · intro h; exact (h (mem_antidiagonal.mpr rfl)).elim

private lemma exists_raiseCfg_sum_eq_pfaffian {A : Type*} [CommRing A] (q : ℤ → A)
    (hq : ∀ {n : ℤ}, n < 0 → q n = 0) (m : ℕ) (w : Fin (2 * m) → ℤ) (B : ℕ) :
    ∃ M' ≥ B,
      (∑ f : RaiseCfg (2 * m) M',
        (∏ p : RaisePair (2 * m), raiseWeight (-1 : A) (f p)) *
          ∏ s : Fin (2 * m), q (raiseShift w f s)) =
        (isAlt_genMatrix q m w).pfaffian := by
  let N := 2 * m
  let C : ℕ := ∑ i : Fin N, (w i).natAbs
  have hw (s : Fin N) : 0 ≤ (C : ℤ) + w s := by
    have := single_le_sum (f := fun i : Fin N ↦ (w i).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ s)
    omega
  let u₀ : Fin N → ℕ := fun s ↦ ((C : ℤ) + w s).toNat
  let d₀ := tailFinsupp u₀ univ
  let M' : ℕ := max B (C + ∑ r : Fin N, d₀ r)
  refine ⟨M', le_max_left _ _, ?_⟩
  have hM'_d (r : Fin N) : d₀ r ≤ M' :=
    ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ r)).trans (Nat.le_add_left _ C)).trans
      (le_max_right _ _)
  have hM'_C : C ≤ M' := (Nat.le_add_right C _).trans (le_max_right _ _)
  have hpf_id : (isAlt_pairMatSeries q N C).pfaffian = (∏ i : Fin N, kappaSeries q C i) *
      ∏ p : RaisePair N, MvPowerSeries.map (Int.castRingHom A) (wSeries p) := by
    let hW := (Matrix.isAlternating_ofStrictUpper (wSeries (N := N))).map
      (MvPowerSeries.map (Int.castRingHom A))
    refine (Matrix.IsAlternating.pfaffian_eq_of_eq _
      (hW.congr (Matrix.diagonal (kappaSeries q C))) rfl fun _ _ ↦ rfl).trans ?_
    rw [hW.pfaffian_congr, Matrix.det_diagonal,
      (Matrix.isAlternating_ofStrictUpper wSeries).map_pfaffian, pfaffian_wSeries_eq_prod, map_prod]
  have hlhs_pf : MvPowerSeries.coeff d₀ (isAlt_pairMatSeries q N C).pfaffian =
      (isAlt_genMatrix q m w).pfaffian := by
    have h := (pfaffian_submatrix_support_and_eval q hq C w hw m id strictMono_id).2
    have hsub : ((isAlt_pairMatSeries q N C).submatrix id).pfaffian =
        (isAlt_pairMatSeries q N C).pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun _ _ ↦ rfl
    rw [show (univ : Finset (Fin N)).image id = univ by simp, hsub] at h; exact h
  rw [← hlhs_pf, hpf_id, coeff_mul_eq_of_forall_le
    (coeff_prod_eq_of_forall_le univ fun i _ _ he ↦ coeff_kappaSeries_eq_sum q C M' i (hM'_d i) he)
    (coeff_prod_eq_of_forall_le univ fun p _ _ he ↦ coeff_wSeries_eq_sum M' p (hM'_d _) he)
    d₀ le_rfl]
  have hp1 : (∏ i : Fin N, ∑ n : Fin (M' + 1),
        MvPowerSeries.monomial ((C + (n : ℕ)) • zExp i) (q (n : ℕ))) =
      ∑ n : Fin N → Fin (M' + 1),
        MvPowerSeries.monomial (∑ i : Fin N, (C + (n i : ℕ)) • zExp i)
          (∏ i : Fin N, q (n i : ℕ)) := by
    rw [Fintype.prod_sum]; exact sum_congr rfl fun n _ ↦ monomial_prod univ _ _
  have hp2 : (∏ p : RaisePair N, ∑ k : Fin (M' + 1),
        MvPowerSeries.monomial ((k : ℕ) • uExp p) (raiseWeight (-1 : A) k)) =
      ∑ f : RaiseCfg N M',
        MvPowerSeries.monomial (∑ p : RaisePair N, (f p : ℕ) • uExp p)
          (∏ p : RaisePair N, raiseWeight (-1 : A) (f p)) := by
    rw [Fintype.prod_sum]; exact sum_congr rfl fun f _ ↦ monomial_prod univ _ _
  rw [hp1, hp2, mul_sum, map_sum]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [sum_mul, map_sum]; simp_rw [MvPowerSeries.monomial_mul_monomial _ _ _ _]
  have hdiff_sum (n : Fin N → Fin (M' + 1)) (s : Fin N) :
      diffExp ((∑ i : Fin N, (C + (n i : ℕ)) • zExp i) +
        ∑ p : RaisePair N, (f p : ℕ) • uExp p) s =
        (C : ℤ) + (n s : ℤ) - (∑ p : RaisePair N, if p.1.1 = s then (f p : ℤ) else 0) +
          (∑ p : RaisePair N, if p.1.2 = s then (f p : ℤ) else 0) := by
    rw [diffExp_add, diffExp_sum, diffExp_sum]
    have hz : (∑ i : Fin N, diffExp ((C + (n i : ℕ)) • zExp i) s) = (C : ℤ) + (n s : ℤ) := by
      simp_rw [diffExp_nsmul, diffExp_zExp]
      rw [sum_eq_single s (fun i _ his ↦ by simp [his.symm]) (fun h ↦ absurd (mem_univ s) h)]; simp
    have hu : (∑ p : RaisePair N, diffExp ((f p : ℕ) • uExp p) s) =
        (∑ p : RaisePair N, if p.1.2 = s then (f p : ℤ) else 0) -
          ∑ p : RaisePair N, if p.1.1 = s then (f p : ℤ) else 0 := by
      simp_rw [diffExp_nsmul, diffExp_uExp, mul_sub, sum_sub_distrib]
      congr 1
      · refine sum_congr rfl fun p _ ↦ ?_
        by_cases h : p.1.2 = s
        · subst h; simp
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
      · refine sum_congr rfl fun p _ ↦ ?_
        by_cases h : p.1.1 = s
        · subst h; simp
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    rw [hz, hu]; ring
  have hd0_s (s : Fin N) : diffExp d₀ s = (C : ℤ) + w s := by
    rw [diffExp_tailFinsupp]; simp [u₀, Int.toNat_of_nonneg (hw s)]
  by_cases hnonneg : ∀ s : Fin N, 0 ≤ raiseShift w f s
  · have hsum_sh : ((∑ s : Fin N, (raiseShift w f s).toNat : ℕ) : ℤ) = ∑ s : Fin N, w s := by
      rw [Nat.cast_sum]
      simp_rw [Int.toNat_of_nonneg (hnonneg _), raiseShift_def, sum_sub_distrib, sum_add_distrib]
      have h1 : (∑ s : Fin N, ∑ p : RaisePair N, if p.1.1 = s then (f p : ℤ) else 0) =
          ∑ p : RaisePair N, (f p : ℤ) := by rw [sum_comm]; simp
      have h2 : (∑ s : Fin N, ∑ p : RaisePair N, if p.1.2 = s then (f p : ℤ) else 0) =
          ∑ p : RaisePair N, (f p : ℤ) := by rw [sum_comm]; simp
      rw [h1, h2]; ring
    have hn_le (s : Fin N) : (raiseShift w f s).toNat ≤ M' := by
      have h1 : (raiseShift w f s).toNat ≤ ∑ t : Fin N, (raiseShift w f t).toNat :=
        single_le_sum (f := fun t : Fin N ↦ (raiseShift w f t).toNat)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ s)
      have h2 : ∑ t : Fin N, w t ≤ (C : ℤ) :=
        (sum_le_sum fun t _ ↦ Int.le_natAbs).trans_eq (by dsimp [C]; push_cast; rfl)
      exact h1.trans ((Int.ofNat_le.mp (hsum_sh.trans_le h2)).trans hM'_C)
    let n₀ : Fin N → Fin (M' + 1) := fun s ↦
      ⟨(raiseShift w f s).toNat, Nat.lt_succ_of_le (hn_le s)⟩
    symm; rw [sum_eq_single n₀]
    · have hexp : (∑ i : Fin N, (C + (n₀ i : ℕ)) • zExp i) +
          (∑ p : RaisePair N, (f p : ℕ) • uExp p) = d₀ := by
        apply eq_of_diffExp_eq; intro s; rw [hdiff_sum n₀ s, hd0_s s]
        rw [show ((n₀ s : ℕ) : ℤ) = raiseShift w f s from Int.toNat_of_nonneg (hnonneg s),
          raiseShift_def]; ring
      rw [hexp, MvPowerSeries.coeff_monomial_same, mul_comm]
      congr 1; refine prod_congr rfl fun s _ ↦ ?_
      dsimp only [n₀]; rw [Int.toNat_of_nonneg (hnonneg s)]
    · intro n _ hne; rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]; intro heq
      apply (hne _).elim; ext s
      have hds := congrArg (fun e ↦ diffExp e s) heq; rw [hdiff_sum n s, hd0_s s] at hds
      have hns : ((n s : ℕ) : ℤ) = raiseShift w f s := by rw [raiseShift_def]; linarith
      dsimp only [n₀]; rw [← hns, Int.toNat_natCast]
    · intro h; exact absurd (mem_univ n₀) h
  · push Not at hnonneg; rcases hnonneg with ⟨s₀, hs₀⟩
    rw [prod_eq_zero (mem_univ s₀) (hq hs₀), mul_zero]; symm
    refine sum_eq_zero fun n _ ↦ ?_
    rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]; intro heq; exfalso
    have hds := congrArg (fun e ↦ diffExp e s₀) heq; rw [hdiff_sum n s₀, hd0_s s₀] at hds
    have hns : ((n s₀ : ℕ) : ℤ) = raiseShift w f s₀ := by rw [raiseShift_def]; linarith
    linarith [Int.natCast_nonneg (n s₀ : ℕ)]

private lemma hlQComp_eval_neg_one_even (R : Type*) [CommRing R] {v : List ℤ} {m : ℕ}
    (hv : v.length = 2 * m) : hlQComp R (-1 : R) v = schurQPrimeComp R v := by
  let N := 2 * m
  let w : Fin N → ℤ := fun i ↦ v.get (Fin.cast hv.symm i)
  obtain ⟨M', hM'_rb, hgen⟩ :=
    exists_raiseCfg_sum_eq_pfaffian (qPrimeGen R) (fun hn ↦ qPrimeGen_of_neg hn) m w (raiseBound v)
  have hrhs : (isAlt_genMatrix (qPrimeGen R) m w).pfaffian = schurQPrimeComp R v := by
    rw [schurQPrimeComp_of_length_eq R hv, schurQPrimeEven_def]
    have hmat : genMatrix (qPrimeGen R) m w = schurQPrimeMatrix R m w := by
      rw [genMatrix, schurQPrimeMatrix_def]
      refine congrArg Matrix.ofStrictUpper (funext fun p ↦ ?_)
      rw [genUpperEntry, schurQPrimeUpperEntry_def]; congr 2; refine sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.smul_def, map_pow, map_neg, map_one]
    exact Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ by
      rw [Fin.cast_eq_self, Fin.cast_eq_self, hmat]
  rw [← hrhs, ← hgen, hlQComp_eq_sum_of_le (-1 : R) v hM'_rb]
  let eFin : Fin N ≃ Fin v.length := (Fin.castOrderIso hv.symm).toEquiv
  let ePair : RaisePair N ≃ RaisePair v.length :=
    { toFun := fun p ↦ ⟨(eFin p.1.1, eFin p.1.2), p.2⟩
      invFun := fun q ↦ ⟨(eFin.symm q.1.1, eFin.symm q.1.2), q.2⟩
      left_inv := fun _ ↦ by ext <;> simp [eFin]
      right_inv := fun _ ↦ by ext <;> simp [eFin] }
  let eCfg : RaiseCfg N M' ≃ RaiseCfg v.length M' := Equiv.arrowCongr ePair (Equiv.refl _)
  rw [← Equiv.sum_comp eCfg]; refine sum_congr rfl fun f _ ↦ ?_
  have hwt : algebraMap R (SymmetricFunction R)
        (∏ p : RaisePair v.length, raiseWeight (-1 : R) (eCfg f p)) =
      ∏ p : RaisePair N, raiseWeight (-1 : SymmetricFunction R) (f p) := by
    rw [map_prod, ← Equiv.prod_comp ePair]; refine prod_congr rfl fun p _ ↦ ?_
    simp [Function.comp_apply, eCfg, ePair.symm_apply_apply, map_raiseWeight]
  rw [Algebra.smul_def, hwt]; congr 1
  rw [← Equiv.prod_comp eFin]; refine prod_congr rfl fun s _ ↦ ?_
  rw [← qPrimeGen_def, raiseShift_def, raiseShift_def, ← Equiv.sum_comp ePair,
    ← Equiv.sum_comp ePair]
  congr 1; congr 1
  · exact congrArg (_ + ·) (sum_congr rfl fun p _ ↦ by simp [ePair, eCfg, eFin.injective.eq_iff])
  · exact sum_congr rfl fun p _ ↦ by simp [ePair, eCfg, eFin.injective.eq_iff]

/-- **Composition `t = -1` specialization (`Q_v(X; -1) = Q'_v(X)`)**: over every commutative ring
`R` and for every integer composition `v : List ℤ`, `hlQComp R (-1) v` equals Schur's Pfaffian
`Q'`-function `schurQPrimeComp R v`. -/
theorem hlQComp_eval_neg_one (R : Type*) [CommRing R] (v : List ℤ) :
    hlQComp R (-1 : R) v = schurQPrimeComp R v := by
  by_cases hev : Even v.length
  · obtain ⟨m, hm⟩ := hev; exact hlQComp_eval_neg_one_even R (by omega : v.length = 2 * m)
  · have hlen : (v ++ [0]).length = 2 * ((v.length + 1) / 2) := by
      rw [Nat.even_iff] at hev; simp; omega
    have hpad : schurQPrimeComp R v = schurQPrimeComp R (v ++ [0]) := by
      rw [schurQPrimeComp_def, schurQPrimeComp_of_length_eq R hlen, schurQPrimeEven_def,
        schurQPrimeEven_def]
      have hget (s : Fin (2 * ((v.length + 1) / 2))) :
          (padEven v).get (Fin.cast (length_padEven v).symm s) =
            (v ++ [0]).get (Fin.cast hlen.symm s) := by
        simp only [List.get_eq_getElem, padEven_def, ite_eq_right hev, Fin.val_cast]
      refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
      simp only [Fin.cast_eq_self]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [schurQPrimeMatrix_apply_of_lt _ hij, schurQPrimeMatrix_apply_of_lt _ hij,
          hget i, hget j]
      · simp
      · rw [schurQPrimeMatrix_apply_of_gt _ hji, schurQPrimeMatrix_apply_of_gt _ hji,
          hget i, hget j]
    rw [← hlQComp_append_zero (-1 : R) v, hpad, hlQComp_eval_neg_one_even R hlen]

/-- **Dual composition `t = -1` specialization (`B_v(X; -1) = Q'_v(X)`)**: over every commutative
ring `R` and for every integer composition `v : List ℤ`, `hlBComp R (-1) v` equals
`schurQPrimeComp R v`. -/
theorem hlBComp_eval_neg_one (R : Type*) [CommRing R] (v : List ℤ) :
    hlBComp R (-1 : R) v = schurQPrimeComp R v := by
  rw [← omega_hlQComp (-1 : R) v, hlQComp_eval_neg_one, omega_schurQPrimeComp]

/-- Trailing-zero invariance `Q'_{(v, 0)} = Q'_v` for all compositions `v : List ℤ`. -/
theorem schurQPrimeComp_append_zero (R : Type*) [CommRing R] (v : List ℤ) :
    schurQPrimeComp R (v ++ [0]) = schurQPrimeComp R v := by
  rw [← hlQComp_eval_neg_one, ← hlQComp_eval_neg_one, hlQComp_append_zero]

end SchurPfaffianIdentity

end Papers.arxiv_2511_01114
