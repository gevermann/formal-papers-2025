module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udvas Acharjee, N. Uday Kiran, "Some
   Generalizations of Totient Function with Elementary Symmetric Sums", arXiv:2511.19502,
   https://arxiv.org/abs/2511.19502. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Polynomial.ModularRoots.PolynomialTotient
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Odd-Prime Quadric Solution Counts for Elementary Symmetric Sums

This module formalizes the odd-prime quadratic-form solution counts for $e_2$ and $\{e_1, e_2\}$
from Udvas Acharjee and N. Uday Kiran, *Some Generalizations of Totient Function with Elementary
Symmetric Sums* (`arXiv:2511.19502`).

## Main declarations

- `Papers.arxiv_2511_19502.card_dotProduct_mulVec_eq_zmod_odd`,
  `Papers.arxiv_2511_19502.card_dotProduct_mulVec_eq_zmod_even`,
  `Papers.arxiv_2511_19502.card_dotProduct_mulVec_eq_zmod`:
  solution counts for nondegenerate symmetric quadratic forms $x^T A x = b$ over
  $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$, expressed via `legendreSym p`.
- `Papers.arxiv_2511_19502.det_const_diag_offDiag`:
  determinant of the $k \times k$ matrix with diagonal entries $a$ and off-diagonal entries $b$ over
  any commutative ring.
- `Papers.arxiv_2511_19502.sysZeroCount_esymm_two_one`,
  `Papers.arxiv_2511_19502.sysZeroCount_esymm_two_odd_prime`:
  exact formulas for $N_k(\{2\}, p)$ when $k = 1$ and when $p > 2$ is prime and $k > 1$.
- `Papers.arxiv_2511_19502.sysZeroCount_esymm_one_two_one`,
  `Papers.arxiv_2511_19502.sysZeroCount_esymm_one_two_odd_prime`:
  exact formulas for $N_k(\{1, 2\}, p)$ when $k = 1$ and when $p > 2$ is prime and $k > 1$.

## Source correspondence

Corresponds to `main.tex`:
- `\label{lem: zeros of quadratic forms}`: `card_dotProduct_mulVec_eq_zmod_odd`,
  `card_dotProduct_mulVec_eq_zmod_even`, `card_dotProduct_mulVec_eq_zmod`
- `\label{thm: e2}` (odd-prime root count $N_k(\{2\}, p)$): `sysZeroCount_esymm_two_odd_prime`
- `\label{thm: e1,e2}` (odd-prime root count $N_k(\{1, 2\}, p)$):
  `sysZeroCount_esymm_one_two_odd_prime`

## Formalization Notes

None for the odd-prime quadratic-form counts in this module (note the minor `n` vs `k` typo in
`\label{lem: zeros of quadratic forms}`, which holds for all $k \ge 1$).
-/

public section

open scoped Finset Matrix
open PaperLib

namespace Papers.arxiv_2511_19502

/-! ### Private Arithmetic and Finite-Field Helpers -/

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) (Nat.Prime.two_le Fact.out))

private lemma ringChar_zmod_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

private lemma quadraticChar_zmod_intCast (p : ℕ) [Fact p.Prime] (a : ℤ) :
    quadraticChar (ZMod p) (a : ZMod p) = legendreSym p a :=
  rfl

private lemma legendreSym_eq_of_zmod_eq (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hab : (a : ZMod p) = (b : ZMod p)) :
    legendreSym p a = legendreSym p b := by
  rw [← quadraticChar_zmod_intCast, ← quadraticChar_zmod_intCast, hab]

/-! ### Nondegenerate Quadrics over Prime Fields -/

/-- Odd-rank solution count for a nondegenerate symmetric quadratic form $x^T A x = b$ over
$\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$. -/
theorem card_dotProduct_mulVec_eq_zmod_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (ZMod p)} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) (b : ZMod p) :
    (((Finset.univ : Finset (Fin (2 * m + 1) → ZMod p)).filter fun x ↦
        x ⬝ᵥ A *ᵥ x = b).card : ℤ) =
      (p : ℤ) ^ (2 * m) +
        (p : ℤ) ^ m * legendreSym p ((-1) ^ m * (b.val : ℤ) * (A.det.val : ℤ)) := by
  have h := hA.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_one
    (ringChar_zmod_ne_two hp2) hdet (m := m) (Fintype.card_fin _) b
  rw [ZMod.card p] at h
  rw [h, ← quadraticChar_zmod_intCast]
  have harg : ((((-1 : ℤ) ^ m * (b.val : ℤ) * (A.det.val : ℤ) : ℤ) : ZMod p)) =
      (-1 : ZMod p) ^ m * A.det * b := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  rw [harg]
  ring

/-- Even-rank solution count for a nondegenerate symmetric quadratic form $x^T A x = b$ over
$\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$. -/
theorem card_dotProduct_mulVec_eq_zmod_even {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {A : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) (ZMod p)} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) (b : ZMod p) :
    (((Finset.univ : Finset (Fin (2 * m + 2) → ZMod p)).filter fun x ↦
        x ⬝ᵥ A *ᵥ x = b).card : ℤ) =
      (p : ℤ) ^ (2 * m + 1) +
        (if b = 0 then (p : ℤ) - 1 else -1) * (p : ℤ) ^ m *
          legendreSym p ((-1) ^ (m + 1) * (A.det.val : ℤ)) := by
  have h := hA.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_two
    (ringChar_zmod_ne_two hp2) hdet (m := m) (Fintype.card_fin _) b
  rw [ZMod.card p] at h
  rw [h, ← quadraticChar_zmod_intCast]
  have harg : ((((-1 : ℤ) ^ (m + 1) * (A.det.val : ℤ) : ℤ) : ZMod p)) =
      (-1 : ZMod p) ^ (m + 1) * A.det := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [harg]
  ring

/-- Solution count for a nondegenerate symmetric quadratic form $x^T A x = b$ in $k \ge 1$
variables over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$. -/
theorem card_dotProduct_mulVec_eq_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin k) (Fin k) (ZMod p)} (hA : A.IsSymm) (hdet : A.det ≠ 0) (b : ZMod p) :
    (((Finset.univ : Finset (Fin k → ZMod p)).filter fun x ↦ x ⬝ᵥ A *ᵥ x = b).card : ℤ) =
      if Even k then
        (p : ℤ) ^ (k - 1) +
          (if b = 0 then (p : ℤ) - 1 else -1) * (p : ℤ) ^ ((k - 2) / 2) *
            legendreSym p ((-1) ^ (k / 2) * (A.det.val : ℤ))
      else
        (p : ℤ) ^ (k - 1) +
          (p : ℤ) ^ ((k - 1) / 2) *
            legendreSym p ((-1) ^ ((k - 1) / 2) * (b.val : ℤ) * (A.det.val : ℤ)) := by
  by_cases hke : Even k
  · rw [ite_eq_left hke]
    rcases hke with ⟨r, rfl⟩
    have hm : Fintype.card (Fin (r + r)) = 2 * (r - 1) + 2 := by
      rw [Fintype.card_fin]
      omega
    have h := hA.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_two
      (ringChar_zmod_ne_two hp2) hdet hm b
    rw [ZMod.card p] at h
    rw [h, ← quadraticChar_zmod_intCast]
    have h1 : 2 * (r - 1) + 1 = r + r - 1 := by omega
    have h2 : r - 1 = (r + r - 2) / 2 := by omega
    have h3 : r - 1 + 1 = (r + r) / 2 := by omega
    have harg : ((((-1 : ℤ) ^ ((r + r) / 2) * (A.det.val : ℤ) : ℤ) : ZMod p)) =
        (-1 : ZMod p) ^ (r - 1 + 1) * A.det := by
      rw [← h3]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    rw [h1, ← h2, harg]
    ring
  · rw [ite_eq_right hke]
    rcases Nat.not_even_iff_odd.mp hke with ⟨m, rfl⟩
    have hm : Fintype.card (Fin (2 * m + 1)) = 2 * m + 1 := Fintype.card_fin _
    have h := hA.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_one
      (ringChar_zmod_ne_two hp2) hdet hm b
    rw [ZMod.card p] at h
    rw [h, ← quadraticChar_zmod_intCast]
    have h1 : 2 * m = 2 * m + 1 - 1 := by omega
    have h2 : m = (2 * m + 1 - 1) / 2 := by omega
    have harg : ((((-1 : ℤ) ^ ((2 * m + 1 - 1) / 2) * (b.val : ℤ) * (A.det.val : ℤ) : ℤ) :
        ZMod p)) = (-1 : ZMod p) ^ m * A.det * b := by
      rw [← h2]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    have h1' : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ (2 * m + 1 - 1) := congrArg ((p : ℤ) ^ ·) h1
    have h2' : (p : ℤ) ^ m = (p : ℤ) ^ ((2 * m + 1 - 1) / 2) := congrArg ((p : ℤ) ^ ·) h2
    rw [h1', h2', harg]
    ring

/-! ### Determinant of Constant-Diagonal Constant-Off-Diagonal Matrices -/

-- Symmetry of the `k × k` matrix with diagonal `a` and off-diagonal `b`.
private lemma isSymm_const_diag_offDiag {R : Type*} (k : ℕ) (a b : R) :
    (Matrix.of fun i j : Fin k ↦ if i = j then a else b).IsSymm := by
  ext i j
  simp [eq_comm]

private theorem det_const_diag_offDiag_succ {R : Type*} [CommRing R] (m : ℕ) (a b : R) :
    (Matrix.of fun i j : Fin (m + 1) ↦ if i = j then a else b).det =
      (a - b) ^ m * (a + (m : R) * b) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ if i = j then a else b
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    M.updateRow 0 (∑ i : Fin (m + 1), (1 : R) • M i)
  let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    M.updateRow 0 (fun _ ↦ (1 : R))
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if i = j then a - b else 0
  have h1 : M₁.det = M.det := by
    simpa [M₁] using Matrix.det_updateRow_sum M 0 (fun _ ↦ (1 : R))
  have hrow0 (j : Fin (m + 1)) : M₁ 0 j = a + (m : R) * b := by
    change (M.updateRow 0 (∑ i : Fin (m + 1), (1 : R) • M i) 0 j) = a + (m : R) * b
    rw [Matrix.updateRow_self, Finset.sum_apply]
    simp only [Pi.smul_apply, one_smul, M, Matrix.of_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then a else b) (Finset.mem_univ j)]
    simp only [ite_true]
    have hrest : ∑ i ∈ Finset.univ.erase j, (if i = j then a else b) = (m : R) * b := by
      have hcon : ∑ i ∈ Finset.univ.erase j, (if i = j then a else b) =
          ∑ _i ∈ Finset.univ.erase j, b := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
      rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hrest]
  have hM1_eq : M₁ = M₂.updateRow 0 ((a + (m : R) * b) • fun _ ↦ (1 : R)) := by
    ext i j
    by_cases hi : i = 0
    · subst hi
      simp [hrow0]
    · simp [M₁, M₂, hi]
  have hM2_idem : M₂.updateRow 0 (fun _ ↦ (1 : R)) = M₂ := by
    ext i j
    by_cases hi : i = 0
    · subst hi; simp [M₂]
    · simp [M₂, hi]
  have h2 : M₁.det = (a + (m : R) * b) * M₂.det := by
    rw [hM1_eq, Matrix.det_updateRow_smul, hM2_idem]
  have h3 : U.det = M₂.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i ↦ if i = 0 then 0 else -b)
      0 (ite_eq_left rfl) fun i j ↦ ?_
    by_cases hi : i = 0
    · subst hi
      simp [U, M₂]
    · by_cases hij : i = j
      · subst hij
        simp [U, M₂, M, hi]
        ring
      · simp [U, M₂, M, hi, hij]
  have hU_ut : U.IsUpperTriangular := by
    intro i j hij
    have hi0 : i ≠ 0 := by
      intro h
      subst h
      exact Fin.not_lt_zero j hij
    have hij' : i ≠ j := hij.ne'
    simp [U, hi0, hij']
  have h4 : U.det = (a - b) ^ m := by
    rw [Matrix.det_of_isUpperTriangular hU_ut, Fin.prod_univ_succ]
    simp [U]
  calc
    M.det = M₁.det := h1.symm
    _ = (a + (m : R) * b) * M₂.det := h2
    _ = (a + (m : R) * b) * U.det := by rw [h3]
    _ = (a + (m : R) * b) * (a - b) ^ m := by rw [h4]
    _ = (a - b) ^ m * (a + (m : R) * b) := mul_comm _ _

/-- Determinant of the $k \times k$ matrix with diagonal entries $a$ and off-diagonal entries $b$
over any commutative ring, for $k \ge 1$. -/
theorem det_const_diag_offDiag {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (a b : R) :
    (Matrix.of fun i j : Fin k ↦ if i = j then a else b).det =
      (a - b) ^ (k - 1) * (a + ((k : R) - 1) * b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simpa [Nat.cast_add, Nat.cast_one] using det_const_diag_offDiag_succ m a b

/-! ### Elementary Symmetric Polynomial Identities -/

private lemma two_mul_sum_powersetCard_two {α R : Type*} [CommRing R]
    (s : Finset α) (x : α → R) :
    2 * ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i = (∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, x i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, Finset.sum_empty]
    simp
  | insert a s ha ih =>
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))
    have hinj : Set.InjOn (insert a) (s.powersetCard 1 : Set (Finset α)) := by
      intro u hu v hv huv
      have hau : a ∉ u := fun h ↦ ha ((Finset.mem_powersetCard.mp hu).1 h)
      have hav : a ∉ v := fun h ↦ ha ((Finset.mem_powersetCard.mp hv).1 h)
      have her := congrArg (fun t ↦ Finset.erase t a) huv
      simpa [Finset.erase_insert hau, Finset.erase_insert hav] using her
    have hpair : ∑ t ∈ (s.powersetCard 1).image (insert a), ∏ i ∈ t, x i =
        x a * ∑ i ∈ s, x i := by
      rw [Finset.sum_image hinj, Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
      simp [hai]
    rw [Finset.powersetCard_succ_insert ha 1, Finset.sum_union hdisj, hpair, mul_add, ih,
      Finset.sum_insert ha, Finset.sum_insert ha]
    ring

private lemma two_mul_eval_esymm_two {σ R : Type*} [Fintype σ] [CommRing R] (x : σ → R) :
    2 * (MvPolynomial.esymm σ ℤ 2).eval₂ (Int.castRingHom R) x =
      (∑ i : σ, x i) ^ 2 - ∑ i : σ, x i ^ 2 := by
  classical
  rw [MvPolynomial.esymm, MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X]
  exact two_mul_sum_powersetCard_two Finset.univ x

private lemma eval_esymm_one {σ R : Type*} [Fintype σ] [CommRing R] (x : σ → R) :
    (MvPolynomial.esymm σ ℤ 1).eval₂ (Int.castRingHom R) x = ∑ i : σ, x i := by
  rw [MvPolynomial.esymm_one, MvPolynomial.eval₂_sum]
  simp

private lemma eval_esymm_two_fin_one {R : Type*} [CommRing R] (x : Fin 1 → R) :
    (MvPolynomial.esymm (Fin 1) ℤ 2).eval₂ (Int.castRingHom R) x = 0 := by
  rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by decide), Finset.sum_empty,
    MvPolynomial.eval₂_zero]

private lemma two_mul_eval_esymm_two_shift {k : ℕ} {R : Type*} [CommRing R] (y : Fin k → R)
    (t : R) :
    2 * (MvPolynomial.esymm (Fin k) ℤ 2).eval₂ (Int.castRingHom R) (fun i ↦ y i + t) =
      2 * (MvPolynomial.esymm (Fin k) ℤ 2).eval₂ (Int.castRingHom R) y +
        2 * ((k : R) - 1) * t * ∑ i, y i + (k : R) * ((k : R) - 1) * t ^ 2 := by
  rw [two_mul_eval_esymm_two, two_mul_eval_esymm_two]
  have h1 : (∑ i : Fin k, (y i + t)) = (∑ i : Fin k, y i) + (k : R) * t := by
    simp [Finset.sum_add_distrib]
  have h2 : (∑ i : Fin k, (y i + t) ^ 2) =
      (∑ i : Fin k, y i ^ 2) + 2 * t * (∑ i : Fin k, y i) + (k : R) * t ^ 2 := by
    simp_rw [add_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [h1, h2]
  ring

private lemma two_mul_eval_esymm_two_cons_zero {m : ℕ} {R : Type*} [CommRing R] (y : Fin m → R) :
    2 * (MvPolynomial.esymm (Fin (m + 1)) ℤ 2).eval₂ (Int.castRingHom R) (Fin.cons 0 y) =
      2 * (MvPolynomial.esymm (Fin m) ℤ 2).eval₂ (Int.castRingHom R) y := by
  rw [two_mul_eval_esymm_two, two_mul_eval_esymm_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp

private lemma esymm_two_eq_dotProduct_mulVec {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : Fin k → ZMod p) :
    x ⬝ᵥ (Matrix.of fun i j : Fin k ↦ if i = j then (0 : ZMod p) else (2 : ZMod p)⁻¹) *ᵥ x =
      (MvPolynomial.esymm (Fin k) ℤ 2).eval₂ (Int.castRingHom (ZMod p)) x := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
  apply mul_left_cancel₀ h2
  rw [two_mul_eval_esymm_two]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  have hterm (i j : Fin k) :
      (2 : ZMod p) * (x i * ((if i = j then (0 : ZMod p) else (2 : ZMod p)⁻¹) * x j)) =
        (if i = j then 0 else x i * x j) := by
    split_ifs
    · ring
    · rw [mul_left_comm (2 : ZMod p) (x i), ← mul_assoc (2 : ZMod p), h2inv, one_mul]
  simp_rw [hterm]
  have hrow (i : Fin k) :
      (∑ j : Fin k, if i = j then (0 : ZMod p) else x i * x j) =
        x i * (∑ j : Fin k, x j) - x i ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then (0 : ZMod p) else x i * x j)
      (Finset.mem_univ i), ite_eq_left rfl, zero_add]
    have hcon : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ZMod p) else x i * x j) =
        ∑ j ∈ Finset.univ.erase i, x i * x j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
    rw [hcon, Finset.sum_erase_eq_sub (Finset.mem_univ i), ← Finset.mul_sum, sq]
  simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

private lemma neg_dotProduct_mulVec_eq_esymm_two_cons {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (y : Fin m → ZMod p) :
    -(y ⬝ᵥ (Matrix.of fun i j : Fin m ↦ if i = j then (1 : ZMod p) else (2 : ZMod p)⁻¹) *ᵥ y) =
      (MvPolynomial.esymm (Fin (m + 1)) ℤ 2).eval₂ (Int.castRingHom (ZMod p))
        (Fin.cons (-∑ i, y i) y) := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
  apply mul_left_cancel₀ h2
  rw [two_mul_eval_esymm_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_sub, neg_sq, mul_neg]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  have hterm (i j : Fin m) :
      (2 : ZMod p) * (y i * ((if i = j then (1 : ZMod p) else (2 : ZMod p)⁻¹) * y j)) =
        y i * y j + (if i = j then y i * y j else 0) := by
    split_ifs with hij
    · subst hij
      ring
    · rw [mul_left_comm (2 : ZMod p) (y i), ← mul_assoc (2 : ZMod p), h2inv, one_mul, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, ← Finset.sum_mul, sq]

/-! ### Solution Counts for $e_2$ Modulo Odd Primes -/

/-- For $k = 1$, $e_2(a_1) = 0$ identically, so $N_1(\{2\}, r) = r$ for every nonzero modulus
$r \ne 0$. -/
theorem sysZeroCount_esymm_two_one {r : ℕ} (hr : r ≠ 0) :
    MvPolynomial.sysZeroCount (({2} : Finset ℕ).image (MvPolynomial.esymm (Fin 1) ℤ)) r = r := by
  have : NeZero r := ⟨hr⟩
  rw [Finset.image_singleton, MvPolynomial.sysZeroCount_eq_card_zmod]
  have hsub : ((Finset.univ : Finset (Fin 1 → ZMod r)).filter fun x ↦
      ∀ f ∈ ({MvPolynomial.esymm (Fin 1) ℤ 2} : Finset (MvPolynomial (Fin 1) ℤ)),
        f.eval₂ (Int.castRingHom (ZMod r)) x = 0) = Finset.univ := by
    refine Finset.filter_true_of_mem fun x _ f hf ↦ ?_
    rw [Finset.mem_singleton.mp hf, eval_esymm_two_fin_one]
  rw [hsub, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one]

private theorem sysZeroCount_esymm_two_nondegenerate {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 1 < k) (hdiv : ¬ p ∣ k - 1) :
    (MvPolynomial.sysZeroCount (({2} : Finset ℕ).image (MvPolynomial.esymm (Fin k) ℤ)) p : ℤ) =
      if Even k then
        (p : ℤ) ^ (k - 1) +
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 2) / 2) *
            legendreSym p ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1))
      else
        (p : ℤ) ^ (k - 1) := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  let A : Matrix (Fin k) (Fin k) (ZMod p) :=
    Matrix.of fun i j ↦ if i = j then 0 else (2 : ZMod p)⁻¹
  have hA : A.IsSymm := isSymm_const_diag_offDiag k 0 (2 : ZMod p)⁻¹
  have hdet_eq : A.det = (-1 : ZMod p) ^ (k - 1) * (2 : ZMod p)⁻¹ ^ k * ((k : ZMod p) - 1) := by
    rw [det_const_diag_offDiag (by omega : 1 ≤ k) 0 (2 : ZMod p)⁻¹]
    have hpow : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    calc
      (0 - (2 : ZMod p)⁻¹) ^ (k - 1) * (0 + ((k : ZMod p) - 1) * (2 : ZMod p)⁻¹)
        = ((-1 : ZMod p) * (2 : ZMod p)⁻¹) ^ (k - 1) *
            (((k : ZMod p) - 1) * (2 : ZMod p)⁻¹) := by ring
      _ = (-1 : ZMod p) ^ (k - 1) * ((2 : ZMod p)⁻¹ ^ (k - 1) * (2 : ZMod p)⁻¹) *
            ((k : ZMod p) - 1) := by rw [mul_pow]; ring
      _ = (-1 : ZMod p) ^ (k - 1) * (2 : ZMod p)⁻¹ ^ k * ((k : ZMod p) - 1) := by
          rw [← pow_succ, hpow]
  have hk1_ne : (k : ZMod p) - 1 ≠ 0 := by
    have hcast : ((k - 1 : ℕ) : ZMod p) = (k : ZMod p) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← hcast, Ne, ZMod.natCast_eq_zero_iff]
    exact hdiv
  have hdet : A.det ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (inv_ne_zero h2)))
      hk1_ne
  have hcount :
      MvPolynomial.sysZeroCount (({2} : Finset ℕ).image (MvPolynomial.esymm (Fin k) ℤ)) p =
        ((Finset.univ : Finset (Fin k → ZMod p)).filter fun x ↦ x ⬝ᵥ A *ᵥ x = 0).card := by
    rw [Finset.image_singleton, MvPolynomial.sysZeroCount_eq_card_zmod]
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    simp only [Finset.mem_singleton, forall_eq]
    rw [esymm_two_eq_dotProduct_mulVec hp2 x]
  rw [hcount, card_dotProduct_mulVec_eq_zmod hp2 (by omega : 0 < k) hA hdet 0]
  by_cases hke : Even k
  · rw [ite_eq_left hke, ite_eq_left hke, ite_eq_left (rfl : (0 : ZMod p) = 0)]
    have hleg : legendreSym p ((-1) ^ (k / 2) * ((A.det).val : ℤ)) =
        legendreSym p ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) := by
      rw [← quadraticChar_zmod_intCast, ← quadraticChar_zmod_intCast]
      have hcast1 : (((-1 : ℤ) ^ (k / 2) * ((A.det).val : ℤ) : ℤ) : ZMod p) =
          (-1 : ZMod p) ^ (k / 2) * A.det := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
      have hcast2 : (((-1 : ℤ) ^ (k / 2 + 1) * ((k : ℤ) - 1) : ℤ) : ZMod p) =
          (-1 : ZMod p) ^ (k / 2 + 1) * ((k : ZMod p) - 1) := by
        push_cast
        rfl
      rw [hcast1, hcast2, hdet_eq]
      have hodd : Odd (k - 1) := by
        rcases hke with ⟨r, rfl⟩
        exact ⟨r - 1, by omega⟩
      have hk2 : 2 * (k / 2) = k := by
        rcases hke with ⟨r, rfl⟩
        omega
      have hmul : (-1 : ZMod p) ^ (k / 2) *
          ((-1 : ZMod p) ^ (k - 1) * (2 : ZMod p)⁻¹ ^ k * ((k : ZMod p) - 1)) =
          ((2 : ZMod p)⁻¹ ^ (k / 2)) ^ 2 *
            ((-1 : ZMod p) ^ (k / 2 + 1) * ((k : ZMod p) - 1)) := by
        rw [hodd.neg_one_pow, ← pow_mul, mul_comm (k / 2) 2, hk2, pow_succ]
        ring
      rw [hmul, map_mul, quadraticChar_sq_one' (pow_ne_zero _ (inv_ne_zero h2)), one_mul]
    rw [hleg]
  · rw [ite_eq_right hke, ite_eq_right hke]
    simp

private theorem sysZeroCount_esymm_two_dvd {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 < k)
    (hdvd : p ∣ k - 1) :
    MvPolynomial.sysZeroCount (({2} : Finset ℕ).image (MvPolynomial.esymm (Fin k) ℤ)) p =
      p * MvPolynomial.sysZeroCount
        (({2} : Finset ℕ).image (MvPolynomial.esymm (Fin (k - 1)) ℤ)) p := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr (by simpa using hdvd)
  have heval_shift (x : Fin (m + 1) → ZMod p) :
      (MvPolynomial.esymm (Fin (m + 1)) ℤ 2).eval₂ (Int.castRingHom (ZMod p)) x =
        (MvPolynomial.esymm (Fin m) ℤ 2).eval₂ (Int.castRingHom (ZMod p))
          (fun i ↦ x i.succ - x 0) := by
    let y : Fin m → ZMod p := fun i ↦ x i.succ - x 0
    have hx : x = fun i ↦ (Fin.cons 0 y : Fin (m + 1) → ZMod p) i + x 0 := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp [y]
    apply mul_left_cancel₀ h2
    conv_lhs => rw [hx]
    rw [two_mul_eval_esymm_two_shift, two_mul_eval_esymm_two_cons_zero]
    have hcoeff : ((m + 1 : ℕ) : ZMod p) - 1 = 0 := by
      push_cast
      simpa using hm0
    rw [hcoeff]
    ring
  rw [Finset.image_singleton, Finset.image_singleton, MvPolynomial.sysZeroCount_eq_card_zmod,
    MvPolynomial.sysZeroCount_eq_card_zmod, Nat.add_sub_cancel]
  calc
    ((Finset.univ : Finset (Fin (m + 1) → ZMod p)).filter fun x ↦
        ∀ f ∈ ({MvPolynomial.esymm (Fin (m + 1)) ℤ 2} :
          Finset (MvPolynomial (Fin (m + 1)) ℤ)),
          f.eval₂ (Int.castRingHom (ZMod p)) x = 0).card
      = ((Finset.univ : Finset (ZMod p)) ×ˢ
          ((Finset.univ : Finset (Fin m → ZMod p)).filter fun y ↦
            ∀ f ∈ ({MvPolynomial.esymm (Fin m) ℤ 2} : Finset (MvPolynomial (Fin m) ℤ)),
              f.eval₂ (Int.castRingHom (ZMod p)) y = 0)).card := by
        refine Finset.card_bij
          (fun x _ ↦ (x 0, fun i : Fin m ↦ x i.succ - x 0))
          (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
            forall_eq, true_and] at hx
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, Finset.mem_singleton,
            forall_eq, true_and]
          rwa [← heval_shift]
        · have h0 : x₁ 0 = x₂ 0 := congrArg Prod.fst h
          have hs : (fun i : Fin m ↦ x₁ i.succ - x₁ 0) = (fun i : Fin m ↦ x₂ i.succ - x₂ 0) :=
            congrArg Prod.snd h
          ext i
          refine Fin.cases h0 (fun j ↦ ?_) i
          have hj := congrFun hs j
          rw [h0] at hj
          exact sub_left_inj.mp hj
        · rintro ⟨t, y⟩ hy
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, Finset.mem_singleton,
            forall_eq, true_and] at hy
          refine ⟨fun i ↦ (Fin.cons 0 y : Fin (m + 1) → ZMod p) i + t, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, forall_eq,
              true_and]
            rw [heval_shift]
            have hs : (fun i : Fin m ↦ ((Fin.cons 0 y : Fin (m + 1) → ZMod p) i.succ + t) -
                ((Fin.cons 0 y : Fin (m + 1) → ZMod p) 0 + t)) = y := by
              ext i
              simp
            rw [hs]
            exact hy
          · ext1
            · simp
            · ext i
              simp
    _ = p * ((Finset.univ : Finset (Fin m → ZMod p)).filter fun y ↦
          ∀ f ∈ ({MvPolynomial.esymm (Fin m) ℤ 2} : Finset (MvPolynomial (Fin m) ℤ)),
            f.eval₂ (Int.castRingHom (ZMod p)) y = 0).card := by
        rw [Finset.card_product, Finset.card_univ, ZMod.card]

/-- Exact closed form for the odd-prime quadratic root count $N_k(\{2\}, p)$ when $p > 2$ is
prime and $k > 1$. -/
theorem sysZeroCount_esymm_two_odd_prime {p k : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hk : 1 < k) :
    (MvPolynomial.sysZeroCount (({2} : Finset ℕ).image (MvPolynomial.esymm (Fin k) ℤ)) p : ℤ) =
      if Even k then
        (p : ℤ) ^ (k - 1) +
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 2) / 2) *
            legendreSym p ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1))
      else
        (p : ℤ) ^ (k - 1) +
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 1) / 2) *
            legendreSym p ((-1) ^ ((k - 1) / 2) * (1 - (Nat.gcd (k - 1) p : ℤ))) := by
  have hp2' : p ≠ 2 := hp2.ne'
  by_cases hdiv : p ∣ k - 1
  · have hk1_ge : p ≤ k - 1 := Nat.le_of_dvd (by omega) hdiv
    have hk1 : 1 < k - 1 := by omega
    have hdiv2 : ¬ p ∣ (k - 1) - 1 := by
      intro hd
      have h1 : p ∣ (k - 1) - ((k - 1) - 1) := Nat.dvd_sub hdiv hd
      have hsub : (k - 1) - ((k - 1) - 1) = 1 := by omega
      rw [hsub] at h1
      exact absurd (Nat.le_of_dvd zero_lt_one h1) (by omega)
    rw [sysZeroCount_esymm_two_dvd hp2' hk hdiv, Nat.cast_mul,
      sysZeroCount_esymm_two_nondegenerate hp2' hk1 hdiv2]
    by_cases hke : Even k
    · rcases hke with ⟨a, ha⟩
      have hke1 : ¬ Even (k - 1) := by
        rintro ⟨b, hb⟩
        omega
      rw [ite_eq_right hke1, ite_eq_left ⟨a, ha⟩]
      have hk1_cast : (k : ZMod p) - 1 = 0 := by
        have hcast : ((k - 1 : ℕ) : ZMod p) = (k : ZMod p) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [← hcast, (ZMod.natCast_eq_zero_iff (k - 1) p).mpr hdiv]
      have hleg0 : legendreSym p ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) = 0 := by
        rw [← quadraticChar_zmod_intCast]
        push_cast
        rw [hk1_cast, mul_zero, quadraticChar_zero]
      have hpow : (p : ℤ) * (p : ℤ) ^ (k - 1 - 1) = (p : ℤ) ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hleg0, mul_zero, add_zero, hpow]
    · rcases Nat.not_even_iff_odd.mp hke with ⟨a, ha⟩
      have hke1 : Even (k - 1) := ⟨a, by omega⟩
      rw [ite_eq_left hke1, ite_eq_right hke]
      have hpow1 : (p : ℤ) * (p : ℤ) ^ (k - 1 - 1) = (p : ℤ) ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hpow2 : (p : ℤ) * ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 1 - 2) / 2) =
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 1) / 2) := by
        calc
          (p : ℤ) * ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 1 - 2) / 2)
            = ((p : ℤ) - 1) * ((p : ℤ) * (p : ℤ) ^ ((k - 1 - 2) / 2)) := by ring
          _ = ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 1) / 2) := by
              rw [← pow_succ']
              congr 2
              omega
      have hleg : legendreSym p ((-1) ^ ((k - 1) / 2 + 1) * (((k - 1 : ℕ) : ℤ) - 1)) =
          legendreSym p ((-1) ^ ((k - 1) / 2) * (1 - (Nat.gcd (k - 1) p : ℤ))) := by
        refine legendreSym_eq_of_zmod_eq p ?_
        have hkm : ((k - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (k - 1) p).mpr hdiv
        have hgcd : Nat.gcd (k - 1) p = p := Nat.gcd_eq_right hdiv
        push_cast
        rw [hgcd, hkm, ZMod.natCast_self, sub_zero, zero_sub, pow_succ]
        ring
      rw [mul_add, hpow1, ← mul_assoc, ← mul_assoc, hpow2, hleg]
  · rw [sysZeroCount_esymm_two_nondegenerate hp2' hk hdiv]
    split_ifs with hke
    · rfl
    · have hcop : Nat.Coprime p (k - 1) :=
        (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hdiv
      have hgcd : Nat.gcd (k - 1) p = 1 := hcop.symm.gcd_eq_one
      rw [hgcd]
      simp

/-! ### Solution Counts for $\{e_1, e_2\}$ Modulo Odd Primes -/

/-- For $k = 1$, $e_1(a_1) = a_1$ forces $a_1 = 0$, so $N_1(\{1, 2\}, r) = 1$ for every nonzero
modulus $r \ne 0$. -/
theorem sysZeroCount_esymm_one_two_one {r : ℕ} (hr : r ≠ 0) :
    MvPolynomial.sysZeroCount (({1, 2} : Finset ℕ).image (MvPolynomial.esymm (Fin 1) ℤ)) r = 1 := by
  have : NeZero r := ⟨hr⟩
  rw [Finset.image_insert, Finset.image_singleton, MvPolynomial.sysZeroCount_eq_card_zmod]
  have hsub : ((Finset.univ : Finset (Fin 1 → ZMod r)).filter fun x ↦
      ∀ f ∈ ({MvPolynomial.esymm (Fin 1) ℤ 1, MvPolynomial.esymm (Fin 1) ℤ 2} :
        Finset (MvPolynomial (Fin 1) ℤ)),
        f.eval₂ (Int.castRingHom (ZMod r)) x = 0) = {fun _ ↦ 0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, true_and]
    constructor
    · rintro ⟨h1, _⟩
      rw [eval_esymm_one, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero] at h1
      ext i
      rw [Fin.eq_zero i, h1]
    · intro hx
      subst hx
      refine ⟨?_, eval_esymm_two_fin_one _⟩
      rw [eval_esymm_one, Finset.univ_unique, Finset.sum_singleton]
  rw [hsub, Finset.card_singleton]

private theorem sysZeroCount_esymm_one_two_nondegenerate {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 1 < k) (hdiv : ¬ p ∣ k) :
    (MvPolynomial.sysZeroCount
        (({1, 2} : Finset ℕ).image (MvPolynomial.esymm (Fin k) ℤ)) p : ℤ) =
      if Even k then
        (p : ℤ) ^ (k - 2)
      else
        (p : ℤ) ^ (k - 2) +
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 3) / 2) *
            legendreSym p ((-1) ^ ((k - 1) / 2) * (k : ℤ)) := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let C : Matrix (Fin m) (Fin m) (ZMod p) :=
    Matrix.of fun i j ↦ if i = j then 1 else (2 : ZMod p)⁻¹
  have hC : C.IsSymm := isSymm_const_diag_offDiag m 1 (2 : ZMod p)⁻¹
  have hdet_eq : C.det = (2 : ZMod p)⁻¹ ^ m * ((m + 1 : ℕ) : ZMod p) := by
    rw [det_const_diag_offDiag (by omega : 1 ≤ m) 1 (2 : ZMod p)⁻¹]
    have h1 : (1 : ZMod p) - (2 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ := by
      apply mul_left_cancel₀ h2
      rw [mul_sub, mul_one, mul_inv_cancel₀ h2]
      ring
    have h2' : (1 : ZMod p) + ((m : ZMod p) - 1) * (2 : ZMod p)⁻¹ =
        ((m + 1 : ℕ) : ZMod p) * (2 : ZMod p)⁻¹ := by
      apply mul_left_cancel₀ h2
      rw [mul_add, mul_one, mul_left_comm (2 : ZMod p) ((m : ZMod p) - 1), mul_inv_cancel₀ h2,
        mul_one, mul_left_comm (2 : ZMod p) ((m + 1 : ℕ) : ZMod p), mul_inv_cancel₀ h2, mul_one]
      push_cast
      ring
    rw [h1, h2']
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    calc
      (2 : ZMod p)⁻¹ ^ (m - 1) * (((m + 1 : ℕ) : ZMod p) * (2 : ZMod p)⁻¹)
        = ((2 : ZMod p)⁻¹ ^ (m - 1) * (2 : ZMod p)⁻¹) * ((m + 1 : ℕ) : ZMod p) := by ring
      _ = (2 : ZMod p)⁻¹ ^ m * ((m + 1 : ℕ) : ZMod p) := by rw [← pow_succ, hm1]
  have hk_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hdiv
  have hdet : C.det ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h2)) hk_ne
  have hcount :
      MvPolynomial.sysZeroCount
          (({1, 2} : Finset ℕ).image (MvPolynomial.esymm (Fin (m + 1)) ℤ)) p =
        ((Finset.univ : Finset (Fin m → ZMod p)).filter fun y ↦ y ⬝ᵥ C *ᵥ y = 0).card := by
    rw [Finset.image_insert, Finset.image_singleton, MvPolynomial.sysZeroCount_eq_card_zmod]
    refine Finset.card_bij
      (fun x _ i ↦ x i.succ) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, true_and] at hx ⊢
      have hx0 : x 0 = -∑ i : Fin m, x i.succ := by
        have h1 := hx.1
        rw [eval_esymm_one, Fin.sum_univ_succ] at h1
        exact eq_neg_of_add_eq_zero_left h1
      have hcons : Fin.cons (-∑ i : Fin m, x i.succ) (fun i ↦ x i.succ) = x := by
        ext i
        refine Fin.cases hx0.symm (fun j ↦ rfl) i
      have he2 := hx.2
      rw [← hcons, ← neg_dotProduct_mulVec_eq_esymm_two_cons hp2, neg_eq_zero] at he2
      exact he2
    · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, true_and] at hx₁ hx₂
      have hx1 : x₁ 0 = -∑ i : Fin m, x₁ i.succ := by
        have h1 := hx₁.1
        rw [eval_esymm_one, Fin.sum_univ_succ] at h1
        exact eq_neg_of_add_eq_zero_left h1
      have hx2 : x₂ 0 = -∑ i : Fin m, x₂ i.succ := by
        have h1 := hx₂.1
        rw [eval_esymm_one, Fin.sum_univ_succ] at h1
        exact eq_neg_of_add_eq_zero_left h1
      ext i
      refine Fin.cases ?_ (fun j ↦ congrFun h j) i
      rw [hx1, hx2]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ congrFun h j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨Fin.cons (-∑ i, y i) y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, true_and]
        refine ⟨?_, ?_⟩
        · rw [eval_esymm_one, Fin.sum_univ_succ]
          simp
        · rw [← neg_dotProduct_mulVec_eq_esymm_two_cons hp2, hy, neg_zero]
      · ext i
        simp
  rw [hcount, card_dotProduct_mulVec_eq_zmod hp2 (by omega : 0 < m) hC hdet 0]
  by_cases hke : Even (m + 1)
  · have hm_odd : ¬ Even m := by
      rcases hke with ⟨a, ha⟩
      rintro ⟨b, rfl⟩
      omega
    rw [ite_eq_left hke, ite_eq_right hm_odd]
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, legendreSym.at_zero, add_zero]
    have hpow : m - 1 = m + 1 - 2 := by omega
    rw [hpow]
  · have hm_even : Even m := by
      rcases Nat.not_even_iff_odd.mp hke with ⟨a, ha⟩
      exact ⟨a, by omega⟩
    rw [ite_eq_right hke, ite_eq_left hm_even]
    simp only [ite_true]
    have h1 : m - 1 = m + 1 - 2 := by omega
    have h2' : (m - 2) / 2 = (m + 1 - 3) / 2 := by omega
    have h3 : m / 2 = (m + 1 - 1) / 2 := by omega
    have hleg : legendreSym p ((-1) ^ (m / 2) * ((C.det).val : ℤ)) =
        legendreSym p ((-1) ^ ((m + 1 - 1) / 2) * ((m + 1 : ℕ) : ℤ)) := by
      rw [← quadraticChar_zmod_intCast, ← quadraticChar_zmod_intCast, ← h3]
      have hcast1 : (((-1 : ℤ) ^ (m / 2) * ((C.det).val : ℤ) : ℤ) : ZMod p) =
          (-1 : ZMod p) ^ (m / 2) * C.det := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
      have hcast2 : (((-1 : ℤ) ^ (m / 2) * ((m + 1 : ℕ) : ℤ) : ℤ) : ZMod p) =
          (-1 : ZMod p) ^ (m / 2) * ((m + 1 : ℕ) : ZMod p) := by
        push_cast
        rfl
      rw [hcast1, hcast2, hdet_eq]
      have hm2 : 2 * (m / 2) = m := by
        rcases hm_even with ⟨a, rfl⟩
        omega
      have hmul : (-1 : ZMod p) ^ (m / 2) * ((2 : ZMod p)⁻¹ ^ m * ((m + 1 : ℕ) : ZMod p)) =
          ((2 : ZMod p)⁻¹ ^ (m / 2)) ^ 2 *
            ((-1 : ZMod p) ^ (m / 2) * ((m + 1 : ℕ) : ZMod p)) := by
        rw [← pow_mul, mul_comm (m / 2) 2, hm2]
        ring
      rw [hmul, map_mul, quadraticChar_sq_one' (pow_ne_zero _ (inv_ne_zero h2)), one_mul]
    rw [h1, h2', hleg]

private theorem sysZeroCount_esymm_one_two_dvd {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 < k)
    (hdvd : p ∣ k) :
    MvPolynomial.sysZeroCount (({1, 2} : Finset ℕ).image (MvPolynomial.esymm (Fin k) ℤ)) p =
      p * MvPolynomial.sysZeroCount
        (({1, 2} : Finset ℕ).image (MvPolynomial.esymm (Fin (k - 1)) ℤ)) p := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hk_zero : ((m + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (m + 1) p).mpr hdvd
  have heval_iff (x : Fin (m + 1) → ZMod p) :
      ((MvPolynomial.esymm (Fin (m + 1)) ℤ 1).eval₂ (Int.castRingHom (ZMod p)) x = 0 ∧
        (MvPolynomial.esymm (Fin (m + 1)) ℤ 2).eval₂ (Int.castRingHom (ZMod p)) x = 0) ↔
      ((MvPolynomial.esymm (Fin m) ℤ 1).eval₂ (Int.castRingHom (ZMod p))
          (fun i ↦ x i.succ - x 0) = 0 ∧
        (MvPolynomial.esymm (Fin m) ℤ 2).eval₂ (Int.castRingHom (ZMod p))
          (fun i ↦ x i.succ - x 0) = 0) := by
    let y : Fin m → ZMod p := fun i ↦ x i.succ - x 0
    have hx : x = fun i ↦ (Fin.cons 0 y : Fin (m + 1) → ZMod p) i + x 0 := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp [y]
    have hsum : (∑ i : Fin (m + 1), x i) = ∑ i : Fin m, y i := by
      conv_lhs => rw [hx]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hk_zero, zero_mul, add_zero, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, zero_add]
    have h1 : (MvPolynomial.esymm (Fin (m + 1)) ℤ 1).eval₂ (Int.castRingHom (ZMod p)) x =
        (MvPolynomial.esymm (Fin m) ℤ 1).eval₂ (Int.castRingHom (ZMod p)) y := by
      rw [eval_esymm_one, eval_esymm_one, hsum]
    have h2_of (hy1 : (MvPolynomial.esymm (Fin m) ℤ 1).eval₂ (Int.castRingHom (ZMod p)) y = 0) :
        (MvPolynomial.esymm (Fin (m + 1)) ℤ 2).eval₂ (Int.castRingHom (ZMod p)) x =
          (MvPolynomial.esymm (Fin m) ℤ 2).eval₂ (Int.castRingHom (ZMod p)) y := by
      rw [eval_esymm_one] at hy1
      apply mul_left_cancel₀ h2
      conv_lhs => rw [hx]
      rw [two_mul_eval_esymm_two_shift, two_mul_eval_esymm_two_cons_zero]
      have hcons_sum : (∑ i : Fin (m + 1), Fin.cons (0 : ZMod p) y i) = 0 := by
        rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]
        exact hy1
      rw [hcons_sum, hk_zero]
      ring
    constructor
    · rintro ⟨hx1, hx2⟩
      have hy1 : (MvPolynomial.esymm (Fin m) ℤ 1).eval₂ (Int.castRingHom (ZMod p)) y = 0 := by
        rwa [← h1]
      exact ⟨hy1, (h2_of hy1).symm.trans hx2⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨h1.trans hy1, (h2_of hy1).trans hy2⟩
  rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton,
    MvPolynomial.sysZeroCount_eq_card_zmod, MvPolynomial.sysZeroCount_eq_card_zmod,
    Nat.add_sub_cancel]
  calc
    ((Finset.univ : Finset (Fin (m + 1) → ZMod p)).filter fun x ↦
        ∀ f ∈ ({MvPolynomial.esymm (Fin (m + 1)) ℤ 1,
            MvPolynomial.esymm (Fin (m + 1)) ℤ 2} :
          Finset (MvPolynomial (Fin (m + 1)) ℤ)),
          f.eval₂ (Int.castRingHom (ZMod p)) x = 0).card
      = ((Finset.univ : Finset (ZMod p)) ×ˢ
          ((Finset.univ : Finset (Fin m → ZMod p)).filter fun y ↦
            ∀ f ∈ ({MvPolynomial.esymm (Fin m) ℤ 1, MvPolynomial.esymm (Fin m) ℤ 2} :
              Finset (MvPolynomial (Fin m) ℤ)),
              f.eval₂ (Int.castRingHom (ZMod p)) y = 0)).card := by
        refine Finset.card_bij
          (fun x _ ↦ (x 0, fun i : Fin m ↦ x i.succ - x 0))
          (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, forall_eq_or_imp, forall_eq, true_and] at hx
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, forall_eq_or_imp, forall_eq, true_and]
          exact (heval_iff x).mp hx
        · have h0 : x₁ 0 = x₂ 0 := congrArg Prod.fst h
          have hs : (fun i : Fin m ↦ x₁ i.succ - x₁ 0) = (fun i : Fin m ↦ x₂ i.succ - x₂ 0) :=
            congrArg Prod.snd h
          ext i
          refine Fin.cases h0 (fun j ↦ ?_) i
          have hj := congrFun hs j
          rw [h0] at hj
          exact sub_left_inj.mp hj
        · rintro ⟨t, y⟩ hy
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, forall_eq_or_imp, forall_eq, true_and] at hy
          refine ⟨fun i ↦ (Fin.cons 0 y : Fin (m + 1) → ZMod p) i + t, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, forall_eq_or_imp, forall_eq, true_and]
            rw [heval_iff]
            have hs : (fun i : Fin m ↦ ((Fin.cons 0 y : Fin (m + 1) → ZMod p) i.succ + t) -
                ((Fin.cons 0 y : Fin (m + 1) → ZMod p) 0 + t)) = y := by
              ext i
              simp
            rw [hs]
            exact hy
          · ext1
            · simp
            · ext i
              simp
    _ = p * ((Finset.univ : Finset (Fin m → ZMod p)).filter fun y ↦
          ∀ f ∈ ({MvPolynomial.esymm (Fin m) ℤ 1, MvPolynomial.esymm (Fin m) ℤ 2} :
            Finset (MvPolynomial (Fin m) ℤ)),
            f.eval₂ (Int.castRingHom (ZMod p)) y = 0).card := by
        rw [Finset.card_product, Finset.card_univ, ZMod.card]

/-- Exact closed form for the odd-prime quadratic root count $N_k(\{1, 2\}, p)$ when $p > 2$ is
prime and $k > 1$. -/
theorem sysZeroCount_esymm_one_two_odd_prime {p k : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hk : 1 < k) :
    (MvPolynomial.sysZeroCount
        (({1, 2} : Finset ℕ).image (MvPolynomial.esymm (Fin k) ℤ)) p : ℤ) =
      if Even k then
        (p : ℤ) ^ (k - 2) +
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 2) / 2) *
            legendreSym p ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ)))
      else
        (p : ℤ) ^ (k - 2) +
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 3) / 2) *
            legendreSym p ((-1) ^ ((k - 1) / 2) * (k : ℤ)) := by
  have hp2' : p ≠ 2 := hp2.ne'
  by_cases hdiv : p ∣ k
  · have hk_ge : p ≤ k := Nat.le_of_dvd (by omega) hdiv
    have hk1 : 1 < k - 1 := by omega
    have hdiv2 : ¬ p ∣ k - 1 := by
      intro hd
      have h1 : p ∣ k - (k - 1) := Nat.dvd_sub hdiv hd
      have hsub : k - (k - 1) = 1 := by omega
      rw [hsub] at h1
      exact absurd (Nat.le_of_dvd zero_lt_one h1) (by omega)
    rw [sysZeroCount_esymm_one_two_dvd hp2' hk hdiv, Nat.cast_mul,
      sysZeroCount_esymm_one_two_nondegenerate hp2' hk1 hdiv2]
    by_cases hke : Even k
    · rcases hke with ⟨a, ha⟩
      have hke1 : ¬ Even (k - 1) := by
        rintro ⟨b, hb⟩
        omega
      rw [ite_eq_right hke1, ite_eq_left ⟨a, ha⟩]
      have hpow1 : (p : ℤ) * (p : ℤ) ^ (k - 1 - 2) = (p : ℤ) ^ (k - 2) := by
        rw [← pow_succ']
        congr 1
        omega
      have hpow2 : (p : ℤ) * ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 1 - 3) / 2) =
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 2) / 2) := by
        calc
          (p : ℤ) * ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 1 - 3) / 2)
            = ((p : ℤ) - 1) * ((p : ℤ) * (p : ℤ) ^ ((k - 1 - 3) / 2)) := by ring
          _ = ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 2) / 2) := by
              rw [← pow_succ']
              congr 2
              omega
      have hleg : legendreSym p ((-1) ^ ((k - 1 - 1) / 2) * ((k - 1 : ℕ) : ℤ)) =
          legendreSym p ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ))) := by
        refine legendreSym_eq_of_zmod_eq p ?_
        have hk_cast : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hdiv
        have hgcd : Nat.gcd k p = p := Nat.gcd_eq_right hdiv
        have hkm : ((k - 1 : ℕ) : ZMod p) = -1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), hk_cast, Nat.cast_one, zero_sub]
        have hexp : (k - 1 - 1) / 2 + 1 = k / 2 := by omega
        push_cast
        rw [hgcd, hkm, ZMod.natCast_self, sub_zero, mul_one, ← hexp, pow_succ]
      rw [mul_add, hpow1, ← mul_assoc, ← mul_assoc, hpow2, hleg]
    · rcases Nat.not_even_iff_odd.mp hke with ⟨a, ha⟩
      have hke1 : Even (k - 1) := ⟨a, by omega⟩
      rw [ite_eq_left hke1, ite_eq_right hke]
      have hk_cast : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hdiv
      have hleg0 : legendreSym p ((-1) ^ ((k - 1) / 2) * (k : ℤ)) = 0 := by
        rw [← quadraticChar_zmod_intCast]
        push_cast
        rw [hk_cast, mul_zero, quadraticChar_zero]
      have hpow : (p : ℤ) * (p : ℤ) ^ (k - 1 - 2) = (p : ℤ) ^ (k - 2) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hleg0, mul_zero, add_zero, hpow]
  · rw [sysZeroCount_esymm_one_two_nondegenerate hp2' hk hdiv]
    split_ifs with hke
    · have hcop : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hdiv
      have hgcd : Nat.gcd k p = 1 := hcop.symm.gcd_eq_one
      rw [hgcd]
      simp
    · rfl

end Papers.arxiv_2511_19502
