module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "Cryptoanalysis of a
   tropical triad matrix semiring key exchange protocol", arXiv:2503.04555,
   https://arxiv.org/abs/2503.04555v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Papers.arxiv_2503_04555.TropicalCycleMean

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tropical Cyclically-Shifted Representation (CSR) Decomposition Theorem

This module formalizes the CSR matrix decomposition theorem of Section 4 (`Arkiv.tex`, lines
183–231) of "Cryptoanalysis of a tropical triad matrix semiring key exchange protocol"
(`arXiv:2503.04555v1`), establishing the eventual periodic decomposition
`A ^ t = λ(A) ^ t • (C_Z * S_Z ^ t * R_Z) + B_Z ^ t` for `t ≥ 2 * (n + 1) * Z.length` together
with sharp `(n - 1) * Z.length` row/column reductions on critical vertices and a concrete `3 × 3`
witness over `TropicalExt ℚ`.

## Main declarations

* `Papers.arxiv_2503_04555.csrU`, `Papers.arxiv_2503_04555.csrC`,
  `Papers.arxiv_2503_04555.csrR`, `Papers.arxiv_2503_04555.csrS`,
  `Papers.arxiv_2503_04555.csrB`: the CSR matrices `U_Z`, `C_Z`, `R_Z`, `S_Z`, `B_Z`.
* `Papers.arxiv_2503_04555.arcWeight`: cumulative normalized cycle arc weight along a critical
  cycle `Z`, with `arcWeight_length` and `arcWeight_mod_length`, yielding
  `csrC_mul_csrS_pow_mul_csrR_mod`.
* `Papers.arxiv_2503_04555.csrB_pow_apply_eq_zero_of_mem_left`,
  `Papers.arxiv_2503_04555.csrB_pow_apply_eq_zero_of_mem_right`,
  `Papers.arxiv_2503_04555.csrC_mul_csrS_pow_mul_csrR_apply_of_mem_left`,
  `Papers.arxiv_2503_04555.csrC_mul_csrS_pow_mul_csrR_apply_of_mem_right`: critical-vertex
  cancellation identities.
* `Papers.arxiv_2503_04555.csrTweak`, `Papers.arxiv_2503_04555.walk_mod_reduce`,
  `Papers.arxiv_2503_04555.csr_decomposition_of_le`,
  `Papers.arxiv_2503_04555.csr_decomposition`,
  `Papers.arxiv_2503_04555.csr_decomposition_mod`,
  `Papers.arxiv_2503_04555.pow_apply_eq_csrS_mul_csrR_of_mem_left_of_pred_mul_le`,
  `Papers.arxiv_2503_04555.pow_apply_eq_csrC_mul_csrS_of_mem_right_of_pred_mul_le`: the CSR
  decomposition theorem and sharp critical-row/column reductions.
* `Papers.arxiv_2503_04555.csrWitnessMatrix`, `Papers.arxiv_2503_04555.csrWitnessCycle`,
  `Papers.arxiv_2503_04555.csrWitness_summary`: nontrivial `3 × 3` witness over `TropicalExt ℚ`.

## Source correspondence

* `Arkiv.tex` (`arXiv:2503.04555v1`):
  * Lines 183–231 (Theorem): `csrU`, `csrC`, `csrR`, `csrS`, `csrB`, `csr_decomposition`,
    `csr_decomposition_mod`, `pow_apply_eq_csrS_mul_csrR_of_mem_left_of_pred_mul_le`,
    `pow_apply_eq_csrC_mul_csrS_of_mem_right_of_pred_mul_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_04555

open scoped Papers.arxiv_2503_04555

/-! ### 1. CSR Matrix Definitions and Basic Properties -/

section CSRBDefs

variable {n : ℕ} {R : Type*}

/-- The CSR complement matrix `B_Z` zeroing rows and columns of `Z`. -/
def csrB (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    Matrix (Fin n) (Fin n) (TropicalExt R) :=
  Matrix.of fun i j ↦ if i ∈ Z ∨ j ∈ Z then 0 else A i j

/-- Definitional unfolding of `csrB`. -/
theorem csrB_def (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    csrB A Z = Matrix.of fun i j ↦ if i ∈ Z ∨ j ∈ Z then 0 else A i j := by rfl

/-- Entrywise characterization of `csrB`. -/
@[simp] theorem csrB_apply (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (i j : Fin n) : csrB A Z i j = if i ∈ Z ∨ j ∈ Z then 0 else A i j := by rfl

end CSRBDefs

section CSRDefs

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma matMul_entry_le {S : Type*} [IdemSemiring S] (M N : Matrix (Fin n) (Fin n) S)
    (x y z : Fin n) : M x y * N y z ≤ (M * N) x z := by
  rw [matMul_apply_eq_sup]
  exact Finset.le_sup (f := fun k ↦ M x k * N k z) (Finset.mem_univ y)

private lemma matPow_entry_mul_le {S : Type*} [IdemSemiring S] (M : Matrix (Fin n) (Fin n) S)
    (p q : ℕ) (x y z : Fin n) : (M ^ p) x y * (M ^ q) y z ≤ (M ^ (p + q)) x z := by
  rw [pow_add]
  exact matMul_entry_le (M ^ p) (M ^ q) x y z

private lemma matPow_diag_pow_le {S : Type*} [IdemSemiring S] (M : Matrix (Fin n) (Fin n) S)
    (x : Fin n) (d : ℕ) : ((M x x) ^ d) ≤ (M ^ d) x x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' ih le_rfl).trans (matMul_entry_le (M ^ d) M x x x)

private lemma mul_sup_mul {ι S : Type*} [IdemCommSemiring S] (x y : S) (s : Finset ι)
    (f : ι → S) : x * (s.sup f * y) = s.sup fun k ↦ x * f k * y := by
  rw [← mul_assoc, ← finset_sum_eq_sup, Finset.mul_sum, Finset.sum_mul, finset_sum_eq_sup]

/-- The CSR Kleene-star matrix `U_Z = (((λ(A))⁻¹ • A) ^ Z.length)*`. -/
def csrU (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    Matrix (Fin n) (Fin n) (TropicalExt R) :=
  kleeneStar (((cycleMean A)⁻¹ • A) ^ Z.length)

/-- Definitional unfolding of `csrU`. -/
theorem csrU_def (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    csrU A Z = kleeneStar (((cycleMean A)⁻¹ • A) ^ Z.length) := by rfl

/-- Entrywise characterization of `csrU`. -/
@[simp] theorem csrU_apply (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (i j : Fin n) :
    csrU A Z i j = kleeneStar (((cycleMean A)⁻¹ • A) ^ Z.length) i j := by rfl

/-- The CSR column-restricted matrix `C_Z` keeping columns in `Z`. -/
def csrC (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    Matrix (Fin n) (Fin n) (TropicalExt R) :=
  Matrix.of fun i j ↦ if j ∈ Z then csrU A Z i j else 0

/-- Definitional unfolding of `csrC`. -/
theorem csrC_def (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    csrC A Z = Matrix.of fun i j ↦ if j ∈ Z then csrU A Z i j else 0 := by rfl

/-- Entrywise characterization of `csrC`. -/
@[simp] theorem csrC_apply (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (i j : Fin n) : csrC A Z i j = if j ∈ Z then csrU A Z i j else 0 := by rfl

/-- The CSR row-restricted matrix `R_Z` keeping rows in `Z`. -/
def csrR (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    Matrix (Fin n) (Fin n) (TropicalExt R) :=
  Matrix.of fun i j ↦ if i ∈ Z then csrU A Z i j else 0

/-- Definitional unfolding of `csrR`. -/
theorem csrR_def (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    csrR A Z = Matrix.of fun i j ↦ if i ∈ Z then csrU A Z i j else 0 := by rfl

/-- Entrywise characterization of `csrR`. -/
@[simp] theorem csrR_apply (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (i j : Fin n) : csrR A Z i j = if i ∈ Z then csrU A Z i j else 0 := by rfl

/-- The CSR normalized critical-cycle adjacency matrix `S_Z`. -/
def csrS (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    Matrix (Fin n) (Fin n) (TropicalExt R) :=
  Matrix.of fun i j ↦ if Z.isEdge i j then (cycleMean A)⁻¹ * A i j else 0

/-- Definitional unfolding of `csrS`. -/
theorem csrS_def (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    csrS A Z = Matrix.of fun i j ↦ if Z.isEdge i j then (cycleMean A)⁻¹ * A i j else 0 := by rfl

/-- Entrywise characterization of `csrS`. -/
@[simp] theorem csrS_apply (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (i j : Fin n) :
    csrS A Z i j = if Z.isEdge i j then (cycleMean A)⁻¹ * A i j else 0 := by rfl

/-- If `cycleMean A ≤ 1` and `0 < k`, then `cycleMean (A ^ k) ≤ 1`. -/
theorem cycleMean_pow_le_one {A : Matrix (Fin n) (Fin n) (TropicalExt R)}
    (h : cycleMean A ≤ 1) {k : ℕ} (hk : 0 < k) : cycleMean (A ^ k) ≤ 1 := by
  rw [cycleMean_def]
  refine Finset.sup_le fun m hm ↦ Finset.sup_le fun i _ ↦ ?_
  have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
  rw [tropRoot_le_iff hm_pos, one_pow, ← pow_mul]
  exact (pow_diag_le_cycleMean_pow A (Nat.mul_pos hk hm_pos) i).trans
    ((pow_le_pow_left' h (k * m)).trans_eq (one_pow _))

private theorem cycleMean_norm_pow_le_one {A : Matrix (Fin n) (Fin n) (TropicalExt R)}
    (Z : SimpleCycle n) (h : cycleMean A ≠ 0) :
    cycleMean (((cycleMean A)⁻¹ • A) ^ Z.length) ≤ 1 :=
  cycleMean_pow_le_one (cycleMean_inv_smul A h).le Z.length_pos

/-- Idempotence `csrU A Z * csrU A Z = csrU A Z` whenever `cycleMean A ≠ 0`. -/
theorem csrU_mul_csrU {A : Matrix (Fin n) (Fin n) (TropicalExt R)} (Z : SimpleCycle n)
    (h : cycleMean A ≠ 0) : csrU A Z * csrU A Z = csrU A Z := by
  rw [csrU_def]
  exact kleeneStar_mul_kleeneStar_of_cycleMean_le_one (cycleMean_norm_pow_le_one Z h)

/-- The identity matrix is bounded entrywise by `csrU A Z`. -/
theorem one_matLE_csrU (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    matLE 1 (csrU A Z) := by
  rw [csrU_def]; exact one_matLE_kleeneStar _

/-- Whenever `cycleMean A ≠ 0`, every power `((cycleMean A)⁻¹ • A) ^ (k * Z.length)` is bounded
entrywise by `csrU A Z`. -/
theorem pow_mul_matLE_csrU {A : Matrix (Fin n) (Fin n) (TropicalExt R)} (Z : SimpleCycle n)
    (h : cycleMean A ≠ 0) (k : ℕ) :
    matLE (((cycleMean A)⁻¹ • A) ^ (k * Z.length)) (csrU A Z) := by
  rw [mul_comm, pow_mul, csrU_def]
  exact pow_le_kleeneStar_of_cycleMean_le_one (cycleMean_norm_pow_le_one Z h) k

/-- `csrB A Z` is bounded entrywise by `A`. -/
theorem csrB_matLE (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    matLE (csrB A Z) A := by
  rw [matLE_iff]
  intro i j
  rw [csrB_apply]
  split_ifs
  · exact zero_le
  · exact le_rfl

/-- Every power `(csrB A Z) ^ t` is bounded entrywise by `A ^ t`. -/
theorem csrB_pow_matLE (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (t : ℕ) : matLE (csrB A Z ^ t) (A ^ t) :=
  matPow_mono (csrB_matLE A Z) t

/-- `csrS A Z` is bounded entrywise by `(cycleMean A)⁻¹ • A`. -/
theorem csrS_matLE (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    matLE (csrS A Z) ((cycleMean A)⁻¹ • A) := by
  rw [matLE_iff]
  intro i j
  rw [csrS_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- Every power `(csrS A Z) ^ t` is bounded entrywise by `((cycleMean A)⁻¹ • A) ^ t`. -/
theorem csrS_pow_matLE (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (t : ℕ) : matLE (csrS A Z ^ t) (((cycleMean A)⁻¹ • A) ^ t) :=
  matPow_mono (csrS_matLE A Z) t

end CSRDefs

/-! ### 2. Cycle Powers and Periodicity of `csrS` -/

section CyclePowers

namespace SimpleCycle

/-- Cyclic indexing `Z.at` is injective on `Fin Z.length`. -/
theorem at_injective {n : ℕ} (Z : SimpleCycle n) :
    Function.Injective (fun k : Fin Z.length ↦ Z.at k.1) := by
  intro a b hab
  dsimp only at hab
  rw [at_def, at_def] at hab
  have hidx : (⟨a.1 % Z.length, Nat.mod_lt _ Z.length_pos⟩ : Fin Z.length) =
      ⟨b.1 % Z.length, Nat.mod_lt _ Z.length_pos⟩ :=
    (List.nodup_iff_injective_getElem.mp Z.nodup) hab
  have ha : a.1 % Z.length = a.1 := Nat.mod_eq_of_lt a.2
  have hb : b.1 % Z.length = b.1 := Nat.mod_eq_of_lt b.2
  ext; exact ha.symm.trans ((Fin.mk.inj hidx).trans hb)

/-- Equality of `Z.at` indices reduces to equality modulo `Z.length`. -/
theorem at_eq_iff {n : ℕ} (Z : SimpleCycle n) {a b : ℕ} :
    Z.at a = Z.at b ↔ a % Z.length = b % Z.length := by
  constructor
  · intro hab
    rw [← Z.at_mod_length a, ← Z.at_mod_length b] at hab
    have hfin := Z.at_injective (show (fun k : Fin Z.length ↦ Z.at k.1)
      ⟨a % Z.length, Nat.mod_lt _ Z.length_pos⟩ =
      (fun k : Fin Z.length ↦ Z.at k.1) ⟨b % Z.length, Nat.mod_lt _ Z.length_pos⟩ from hab)
    exact Fin.mk.inj hfin
  · intro hmod
    rw [← Z.at_mod_length a, ← Z.at_mod_length b, hmod]

/-- Every cyclic index vertex `Z.at k` belongs to `Z`. -/
theorem at_mem {n : ℕ} (Z : SimpleCycle n) (k : ℕ) : Z.at k ∈ Z := by
  rw [mem_iff_exists_at]
  exact ⟨⟨k % Z.length, Nat.mod_lt _ Z.length_pos⟩, Z.at_mod_length k⟩

/-- The source vertex of a directed edge in `Z` belongs to `Z`. -/
theorem mem_of_isEdge_left {n : ℕ} {Z : SimpleCycle n} {u v : Fin n} (h : Z.isEdge u v) :
    u ∈ Z := by
  obtain ⟨k, rfl, _⟩ := (isEdge_iff Z u v).mp h
  exact Z.at_mem k.1

/-- The target vertex of a directed edge in `Z` belongs to `Z`. -/
theorem mem_of_isEdge_right {n : ℕ} {Z : SimpleCycle n} {u v : Fin n} (h : Z.isEdge u v) :
    v ∈ Z := by
  obtain ⟨k, _, rfl⟩ := (isEdge_iff Z u v).mp h
  exact Z.at_mem (k.1 + 1)

/-- Directed edges out of `Z.at k` uniquely target `Z.at (k + 1)`. -/
@[simp] theorem isEdge_at_iff {n : ℕ} (Z : SimpleCycle n) (k : ℕ) (v : Fin n) :
    Z.isEdge (Z.at k) v ↔ v = Z.at (k + 1) := by
  rw [isEdge_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hmod : m.1 % Z.length = k % Z.length := (Z.at_eq_iff).mp hm
    symm; apply (Z.at_eq_iff).mpr
    rw [Nat.add_mod m.1 1, hmod, ← Nat.add_mod]
  · rintro rfl
    refine ⟨⟨k % Z.length, Nat.mod_lt _ Z.length_pos⟩, Z.at_mod_length k, ?_⟩
    apply (Z.at_eq_iff).mpr; simp [Nat.add_mod]

end SimpleCycle

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Cumulative normalized arc weight along `Z` for `t` steps starting at cyclic index `k`. -/
def arcWeight (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (k t : ℕ) : TropicalExt R :=
  ∏ s ∈ Finset.range t, (cycleMean A)⁻¹ * A (Z.at (k + s)) (Z.at (k + s + 1))

/-- Definitional unfolding of `arcWeight`. -/
theorem arcWeight_def (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (k t : ℕ) :
    arcWeight A Z k t =
      ∏ s ∈ Finset.range t, (cycleMean A)⁻¹ * A (Z.at (k + s)) (Z.at (k + s + 1)) := by rfl

/-- Zero-length arc weight equals `1`. -/
@[simp] theorem arcWeight_zero (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (k : ℕ) : arcWeight A Z k 0 = 1 := by
  simp [arcWeight_def]

/-- Successor recurrence for `arcWeight`. -/
theorem arcWeight_succ (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (k t : ℕ) :
    arcWeight A Z k (t + 1) =
      arcWeight A Z k t * ((cycleMean A)⁻¹ * A (Z.at (k + t)) (Z.at (k + t + 1))) := by
  simp only [arcWeight_def, Finset.prod_range_succ]

/-- Multiplicativity of `arcWeight` under step addition. -/
theorem arcWeight_add (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (k t₁ t₂ : ℕ) :
    arcWeight A Z k (t₁ + t₂) = arcWeight A Z k t₁ * arcWeight A Z (k + t₁) t₂ := by
  simp only [arcWeight_def, Finset.prod_range_add, add_assoc]

/-- Shifting the starting index `k` by `Z.length` leaves `arcWeight` unchanged. -/
@[simp] theorem arcWeight_add_length_left (A : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z : SimpleCycle n) (k t : ℕ) :
    arcWeight A Z (k + Z.length) t = arcWeight A Z k t := by
  simp only [arcWeight_def]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have h1 : Z.at (k + Z.length + s) = Z.at (k + s) := by
    rw [Nat.add_right_comm, Z.at_add_length]
  have h2 : Z.at (k + Z.length + s + 1) = Z.at (k + s + 1) := by
    have : k + Z.length + s + 1 = (k + s + 1) + Z.length := by omega
    rw [this, Z.at_add_length]
  rw [h1, h2]

/-- Reducing the starting index `k` modulo `Z.length` leaves `arcWeight` unchanged. -/
@[simp] theorem arcWeight_mod_length_left (A : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z : SimpleCycle n) (k t : ℕ) :
    arcWeight A Z (k % Z.length) t = arcWeight A Z k t := by
  simp only [arcWeight_def]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have h1 : Z.at (k % Z.length + s) = Z.at (k + s) :=
    (Z.at_eq_iff).mpr (by simp [Nat.add_mod])
  have h2 : Z.at (k % Z.length + s + 1) = Z.at (k + s + 1) :=
    (Z.at_eq_iff).mpr (by rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      ← Nat.add_assoc])
  rw [h1, h2]

private lemma arcWeight_length_zero {A : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z : SimpleCycle n} (hZ : IsCriticalCycle A Z) : arcWeight A Z 0 Z.length = 1 := by
  rw [arcWeight_def, ← Fin.prod_univ_eq_prod_range]
  simp only [zero_add]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← SimpleCycle.cycleWeight_def, (isCriticalCycle_iff.mp hZ).2, ← mul_pow,
    inv_mul_cancel₀ (isCriticalCycle_iff.mp hZ).1, one_pow]

/-- Along any critical cycle `Z`, a full cycle traversal has normalized arc weight `1`. -/
theorem arcWeight_length {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) (k : ℕ) : arcWeight A Z k Z.length = 1 := by
  rw [← arcWeight_mod_length_left]
  let k' := k % Z.length
  have hk' : k' ≤ Z.length := (Nat.mod_lt k Z.length_pos).le
  calc arcWeight A Z k' Z.length
    _ = arcWeight A Z k' ((Z.length - k') + k') := by rw [Nat.sub_add_cancel hk']
    _ = arcWeight A Z k' (Z.length - k') * arcWeight A Z (k' + (Z.length - k')) k' :=
      arcWeight_add A Z k' (Z.length - k') k'
    _ = arcWeight A Z k' (Z.length - k') * arcWeight A Z Z.length k' := by
      rw [Nat.add_sub_cancel' hk']
    _ = arcWeight A Z 0 k' * arcWeight A Z k' (Z.length - k') := by
      have h0 := arcWeight_add_length_left A Z 0 k'
      rw [zero_add] at h0
      rw [h0, mul_comm]
    _ = arcWeight A Z 0 (k' + (Z.length - k')) := by
      have hadd := arcWeight_add A Z 0 k' (Z.length - k')
      rw [zero_add] at hadd
      exact hadd.symm
    _ = arcWeight A Z 0 Z.length := by rw [Nat.add_sub_cancel' hk']
    _ = 1 := arcWeight_length_zero hZ

/-- Along a critical cycle, `arcWeight` is periodic in `t` with period `Z.length`. -/
theorem arcWeight_add_length {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) (k t : ℕ) :
    arcWeight A Z k (t + Z.length) = arcWeight A Z k t := by
  rw [arcWeight_add, arcWeight_length hZ, mul_one]

/-- Along a critical cycle, `arcWeight A Z k t` depends only on `t % Z.length`. -/
theorem arcWeight_mod_length {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) (k t : ℕ) :
    arcWeight A Z k t = arcWeight A Z k (t % Z.length) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < Z.length
    · rw [Nat.mod_eq_of_lt ht]
    · have hle : Z.length ≤ t := Nat.le_of_not_lt ht
      obtain ⟨s, rfl⟩ : ∃ s, t = s + Z.length := ⟨t - Z.length, (Nat.sub_add_cancel hle).symm⟩
      rw [arcWeight_add_length hZ, Nat.add_mod_right]
      exact ih s (Nat.lt_add_of_pos_right Z.length_pos)

/-- Positive powers of `csrS A Z` vanish on rows outside `Z`. -/
theorem csrS_pow_apply_eq_zero_of_not_mem_left (A : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z : SimpleCycle n) {u v : Fin n} (hu : u ∉ Z) {t : ℕ} (ht : 0 < t) :
    (csrS A Z ^ t) u v = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [matPow_succ'_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hedge : ¬ Z.isEdge u w := fun h ↦ hu (SimpleCycle.mem_of_isEdge_left h)
  simp [csrS_apply, hedge]

/-- Exact evaluation of `(csrS A Z ^ t) (Z.at k) v` along the cycle `Z`. -/
theorem csrS_pow_apply_at (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (k t : ℕ) (v : Fin n) :
    (csrS A Z ^ t) (Z.at k) v = if v = Z.at (k + t) then arcWeight A Z k t else 0 := by
  induction t generalizing k with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero, arcWeight_zero]
    by_cases hv : v = Z.at k <;> simp [hv, eq_comm]
  | succ t ih =>
    rw [matPow_succ'_apply, Finset.sum_eq_single (Z.at (k + 1))]
    · rw [csrS_apply]
      have hedge : Z.isEdge (Z.at k) (Z.at (k + 1)) :=
        (Z.isEdge_at_iff k (Z.at (k + 1))).mpr rfl
      simp only [hedge, ↓reduceIte, ih (k + 1), Nat.add_assoc k 1 t, Nat.add_comm 1 t]
      have h1 : arcWeight A Z k 1 = (cycleMean A)⁻¹ * A (Z.at k) (Z.at (k + 1)) := by
        simp [arcWeight_def]
      split_ifs with hv
      · rw [← h1, ← arcWeight_add, add_comm 1 t]
      · rw [mul_zero]
    · intro w _ hw
      have hnot : ¬ Z.isEdge (Z.at k) w := by rw [Z.isEdge_at_iff]; exact hw
      simp [csrS_apply, hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Exact evaluation of `(csrS A Z ^ t) (Z.at a.1) v` for `a : Fin Z.length`. -/
theorem csrS_pow_apply_at_fin (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (a : Fin Z.length) (t : ℕ) (v : Fin n) :
    (csrS A Z ^ t) (Z.at a.1) v = if v = Z.at (a.1 + t) then arcWeight A Z a.1 t else 0 :=
  csrS_pow_apply_at A Z a.1 t v

/-- Periodicity of `(csrS A Z ^ t) u v` on vertices of a critical cycle `Z`. -/
theorem csrS_pow_apply_mod {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) {u : Fin n} (hu : u ∈ Z) (v : Fin n) (t : ℕ) :
    (csrS A Z ^ t) u v = (csrS A Z ^ (t % Z.length)) u v := by
  obtain ⟨a, rfl⟩ := (Z.mem_iff_exists_at u).mp hu
  rw [csrS_pow_apply_at, csrS_pow_apply_at, arcWeight_mod_length hZ]
  have hat : Z.at (a.1 + t) = Z.at (a.1 + t % Z.length) :=
    (Z.at_eq_iff).mpr (by simp [Nat.add_mod])
  rw [hat]

/-- Periodicity of `csrC A Z * csrS A Z ^ t` modulo `Z.length` when `Z` is critical. -/
theorem csrC_mul_csrS_pow_mod {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) (t : ℕ) :
    csrC A Z * csrS A Z ^ t = csrC A Z * csrS A Z ^ (t % Z.length) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ Z
  · rw [csrS_pow_apply_mod hZ hu j t]
  · simp [csrC_apply, hu]

/-- Periodicity of `csrS A Z ^ t * csrR A Z` modulo `Z.length` when `Z` is critical. -/
theorem csrS_pow_mul_csrR_mod {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) (t : ℕ) :
    csrS A Z ^ t * csrR A Z = csrS A Z ^ (t % Z.length) * csrR A Z := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ Z
  · by_cases hi : i ∈ Z
    · rw [csrS_pow_apply_mod hZ hi v t]
    · by_cases ht : t = 0
      · subst ht; simp
      · rw [csrS_pow_apply_eq_zero_of_not_mem_left A Z hi (Nat.pos_of_ne_zero ht)]
        by_cases hmod : t % Z.length = 0
        · have hne : i ≠ v := fun h ↦ hi (h ▸ hv)
          simp [hmod, pow_zero, hne]
        · rw [csrS_pow_apply_eq_zero_of_not_mem_left A Z hi (Nat.pos_of_ne_zero hmod)]
  · simp [csrR_apply, hv]

/-- Periodicity `csrC * csrS ^ t * csrR = csrC * csrS ^ (t % Z.length) * csrR` for all `t`. -/
theorem csrC_mul_csrS_pow_mul_csrR_mod {A : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z : SimpleCycle n} (hZ : IsCriticalCycle A Z) (t : ℕ) :
    csrC A Z * csrS A Z ^ t * csrR A Z = csrC A Z * csrS A Z ^ (t % Z.length) * csrR A Z := by
  rw [csrC_mul_csrS_pow_mod hZ t]

end CyclePowers

/-! ### 3. Row and Column Cancellation on Critical Vertices -/

section Cancellation

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Positive powers of `csrB A Z` vanish on rows in `Z`. -/
theorem csrB_pow_apply_eq_zero_of_mem_left (A : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z : SimpleCycle n) {i : Fin n} (hi : i ∈ Z) (j : Fin n) {t : ℕ} (ht : 0 < t) :
    (csrB A Z ^ t) i j = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [matPow_succ'_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [csrB_apply, hi]

/-- Positive powers of `csrB A Z` vanish on columns in `Z`. -/
theorem csrB_pow_apply_eq_zero_of_mem_right (A : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z : SimpleCycle n) (i : Fin n) {j : Fin n} (hj : j ∈ Z) {t : ℕ} (ht : 0 < t) :
    (csrB A Z ^ t) i j = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [matPow_succ_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [csrB_apply, hj]

/-- Left cancellation: for `i ∈ Z`, `(csrC * csrS ^ t * csrR) i j = (csrS ^ t * csrR) i j`. -/
theorem csrC_mul_csrS_pow_mul_csrR_apply_of_mem_left {A : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z : SimpleCycle n} (hZ : IsCriticalCycle A Z) {i : Fin n} (hi : i ∈ Z) (j : Fin n)
    (t : ℕ) : (csrC A Z * csrS A Z ^ t * csrR A Z) i j = (csrS A Z ^ t * csrR A Z) i j := by
  rw [csrC_mul_csrS_pow_mul_csrR_mod hZ t, csrS_pow_mul_csrR_mod hZ t]
  set r := t % Z.length
  have hr : r < Z.length := Nat.mod_lt t Z.length_pos
  refine le_antisymm ?_ ?_
  · rw [Matrix.mul_assoc, Matrix.mul_apply, finset_sum_eq_sup, Finset.sup_le_iff]
    intro u _
    rw [Matrix.mul_apply, Finset.mul_sum, finset_sum_eq_sup, Finset.sup_le_iff]
    intro v _
    by_cases hu : u ∈ Z
    · by_cases hv : v ∈ Z
      · obtain ⟨a, ha⟩ := (Z.mem_iff_exists_at i).mp hi
        obtain ⟨b, hb⟩ := (Z.mem_iff_exists_at u).mp hu
        simp only [csrC_apply, hu, ↓reduceIte, csrR_apply, hv]
        have hS_eq : (csrS A Z ^ r) u v =
            if v = Z.at (b.1 + r) then arcWeight A Z b.1 r else 0 := by
          rw [← hb, csrS_pow_apply_at]
        rw [hS_eq]
        split_ifs with hvr
        · let w := Z.at (a.1 + r)
          have hw_mem : w ∈ Z := Z.at_mem (a.1 + r)
          have harc1 : arcWeight A Z a.1 r * arcWeight A Z (a.1 + r) (Z.length - r) = 1 := by
            rw [← arcWeight_add, Nat.add_sub_cancel' hr.le, arcWeight_length hZ]
          have hwalk_le : arcWeight A Z (a.1 + r) (Z.length - r) *
              (csrU A Z i u * arcWeight A Z b.1 r) ≤ csrU A Z w v := by
            rw [csrU_apply, kleeneStar_apply_eq_sup, mul_sup_mul]
            refine Finset.sup_le fun k _ ↦ ?_
            let A' := (cycleMean A)⁻¹ • A
            have h1 : arcWeight A Z (a.1 + r) (Z.length - r) ≤ (A' ^ (Z.length - r)) w i := by
              have hwi : Z.at (a.1 + r + (Z.length - r)) = i := by
                rw [Nat.add_assoc, Nat.add_sub_cancel' hr.le, Z.at_add_length, ha]
              have hS := csrS_pow_apply_at A Z (a.1 + r) (Z.length - r) i
              rw [hwi] at hS
              simp only [↓reduceIte] at hS
              exact hS ▸ (matLE_iff.mp (csrS_pow_matLE A Z (Z.length - r))) w i
            have h2 : (((A' ^ Z.length) ^ k.1)) i u = (A' ^ (Z.length * k.1)) i u := by
              rw [← pow_mul]
            have h3 : arcWeight A Z b.1 r ≤ (A' ^ r) u v := by
              have hS := csrS_pow_apply_at A Z b.1 r v
              rw [hb, ite_eq_left_iff.mpr fun h ↦ absurd hvr h] at hS
              exact hS ▸ (matLE_iff.mp (csrS_pow_matLE A Z r)) u v
            have hstep := mul_le_mul' (mul_le_mul' h1 (le_of_eq h2)) h3
            refine hstep.trans ?_
            refine (mul_le_mul' (matPow_entry_mul_le A' (Z.length - r) (Z.length * k.1)
              w i u) le_rfl).trans ?_
            refine (matPow_entry_mul_le A' (Z.length - r + Z.length * k.1) r
              w u v).trans ?_
            have hlen : Z.length - r + Z.length * k.1 + r = (k.1 + 1) * Z.length := by
              calc Z.length - r + Z.length * k.1 + r
                _ = Z.length * k.1 + (Z.length - r + r) := by
                  rw [Nat.add_assoc, Nat.add_left_comm]
                _ = Z.length * k.1 + Z.length := by rw [Nat.sub_add_cancel hr.le]
                _ = (k.1 + 1) * Z.length := by rw [add_mul, one_mul, mul_comm]
            rw [hlen]
            exact (matLE_iff.mp (pow_mul_matLE_csrU Z (isCriticalCycle_iff.mp hZ).1
              (k.1 + 1))) w v
          have hdrop : csrU A Z i u * arcWeight A Z b.1 r ≤
              arcWeight A Z a.1 r * csrU A Z w v := by
            have hmul := mul_le_mul' (le_refl (arcWeight A Z a.1 r)) hwalk_le
            rw [← mul_assoc, harc1, one_mul] at hmul
            exact hmul
          have hmulU : csrU A Z i u * arcWeight A Z b.1 r * csrU A Z v j ≤
              arcWeight A Z a.1 r * csrU A Z w j := by
            refine (mul_le_mul' hdrop le_rfl).trans ?_
            rw [mul_assoc]
            refine mul_le_mul' le_rfl ?_
            have hle := matMul_entry_le (csrU A Z) (csrU A Z) w v j
            rwa [csrU_mul_csrU Z (isCriticalCycle_iff.mp hZ).1] at hle
          rw [← mul_assoc]
          refine hmulU.trans ?_
          have hSw : (csrS A Z ^ r) i w = arcWeight A Z a.1 r := by
            rw [← ha, csrS_pow_apply_at]
            exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
          have hR : csrR A Z w j = csrU A Z w j := by simp [csrR_apply, hw_mem]
          rw [← hSw, ← hR]
          exact matMul_entry_le (csrS A Z ^ r) (csrR A Z) i w j
        · simp
      · simp [csrR_apply, hv]
    · simp [csrC_apply, hu]
  · calc (csrS A Z ^ r * csrR A Z) i j
      _ = 1 * (csrS A Z ^ r * csrR A Z) i j := (one_mul _).symm
      _ ≤ csrC A Z i i * (csrS A Z ^ r * csrR A Z) i j := by
        refine mul_le_mul' ?_ le_rfl
        simp only [csrC_apply, hi, ↓reduceIte]
        have h1 := (matLE_iff.mp (one_matLE_csrU A Z)) i i
        rwa [Matrix.one_apply_eq] at h1
      _ ≤ (csrC A Z * (csrS A Z ^ r * csrR A Z)) i j :=
        matMul_entry_le (csrC A Z) (csrS A Z ^ r * csrR A Z) i i j
      _ = (csrC A Z * csrS A Z ^ r * csrR A Z) i j := by rw [Matrix.mul_assoc]

/-- Right cancellation: for `j ∈ Z`, `(csrC * csrS ^ t * csrR) i j = (csrC * csrS ^ t) i j`. -/
theorem csrC_mul_csrS_pow_mul_csrR_apply_of_mem_right {A : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z : SimpleCycle n} (hZ : IsCriticalCycle A Z) (i : Fin n) {j : Fin n} (hj : j ∈ Z)
    (t : ℕ) : (csrC A Z * csrS A Z ^ t * csrR A Z) i j = (csrC A Z * csrS A Z ^ t) i j := by
  rw [csrC_mul_csrS_pow_mul_csrR_mod hZ t, csrC_mul_csrS_pow_mod hZ t]
  set r := t % Z.length
  have hr : r < Z.length := Nat.mod_lt t Z.length_pos
  refine le_antisymm ?_ ?_
  · rw [Matrix.mul_apply, finset_sum_eq_sup, Finset.sup_le_iff]
    intro v _
    rw [Matrix.mul_apply, Finset.sum_mul, finset_sum_eq_sup, Finset.sup_le_iff]
    intro u _
    by_cases hu : u ∈ Z
    · by_cases hv : v ∈ Z
      · obtain ⟨a, ha⟩ := (Z.mem_iff_exists_at u).mp hu
        obtain ⟨b, hb⟩ := (Z.mem_iff_exists_at j).mp hj
        simp only [csrC_apply, hu, ↓reduceIte, csrR_apply, hv]
        have hS_eq : (csrS A Z ^ r) u v =
            if v = Z.at (a.1 + r) then arcWeight A Z a.1 r else 0 := by
          rw [← ha, csrS_pow_apply_at]
        rw [hS_eq]
        split_ifs with hvr
        · let w := Z.at (b.1 + (Z.length - r))
          have hw_mem : w ∈ Z := Z.at_mem (b.1 + (Z.length - r))
          have harc1 : arcWeight A Z b.1 (Z.length - r) *
              arcWeight A Z (b.1 + (Z.length - r)) r = 1 := by
            rw [← arcWeight_add, Nat.sub_add_cancel hr.le, arcWeight_length hZ]
          have hwalk_le : arcWeight A Z a.1 r * csrU A Z v j *
              arcWeight A Z b.1 (Z.length - r) ≤ csrU A Z u w := by
            rw [csrU_apply, kleeneStar_apply_eq_sup, mul_assoc, mul_sup_mul]
            refine Finset.sup_le fun k _ ↦ ?_
            let A' := (cycleMean A)⁻¹ • A
            have h1 : arcWeight A Z a.1 r ≤ (A' ^ r) u v := by
              have hS := csrS_pow_apply_at A Z a.1 r v
              rw [ha, ite_eq_left_iff.mpr fun h ↦ absurd hvr h] at hS
              exact hS ▸ (matLE_iff.mp (csrS_pow_matLE A Z r)) u v
            have h2 : (((A' ^ Z.length) ^ k.1)) v j = (A' ^ (Z.length * k.1)) v j := by
              rw [← pow_mul]
            have h3 : arcWeight A Z b.1 (Z.length - r) ≤ (A' ^ (Z.length - r)) j w := by
              have hS := csrS_pow_apply_at A Z b.1 (Z.length - r) w
              rw [hb, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hS
              exact hS ▸ (matLE_iff.mp (csrS_pow_matLE A Z (Z.length - r))) j w
            have hstep := mul_le_mul' (mul_le_mul' h1 (le_of_eq h2)) h3
            refine hstep.trans ?_
            refine (mul_le_mul' (matPow_entry_mul_le A' r (Z.length * k.1) u v j) le_rfl).trans ?_
            refine (matPow_entry_mul_le A' (r + Z.length * k.1) (Z.length - r) u j w).trans ?_
            have hlen : r + Z.length * k.1 + (Z.length - r) = (k.1 + 1) * Z.length := by
              calc r + Z.length * k.1 + (Z.length - r)
                _ = Z.length * k.1 + (r + (Z.length - r)) := by
                  rw [Nat.add_assoc, Nat.add_left_comm]
                _ = Z.length * k.1 + Z.length := by rw [Nat.add_sub_cancel' hr.le]
                _ = (k.1 + 1) * Z.length := by rw [add_mul, one_mul, mul_comm]
            rw [hlen]
            exact (matLE_iff.mp (pow_mul_matLE_csrU Z (isCriticalCycle_iff.mp hZ).1
              (k.1 + 1))) u w
          have hdrop : arcWeight A Z a.1 r * csrU A Z v j ≤
              csrU A Z u w * arcWeight A Z (b.1 + (Z.length - r)) r := by
            have hmul := mul_le_mul' hwalk_le (le_refl (arcWeight A Z (b.1 + (Z.length - r)) r))
            rw [mul_assoc, harc1, mul_one] at hmul
            exact hmul
          have hmulU : csrU A Z i u * arcWeight A Z a.1 r * csrU A Z v j ≤
              csrU A Z i w * arcWeight A Z (b.1 + (Z.length - r)) r := by
            rw [mul_assoc]
            refine (mul_le_mul' le_rfl hdrop).trans ?_
            rw [← mul_assoc]
            refine mul_le_mul' ?_ le_rfl
            have hle := matMul_entry_le (csrU A Z) (csrU A Z) i u w
            rwa [csrU_mul_csrU Z (isCriticalCycle_iff.mp hZ).1] at hle
          refine hmulU.trans ?_
          have hSw : (csrS A Z ^ r) w j = arcWeight A Z (b.1 + (Z.length - r)) r := by
            have hwj : Z.at (b.1 + (Z.length - r) + r) = j := by
              rw [Nat.add_assoc, Nat.sub_add_cancel hr.le, Z.at_add_length, hb]
            rw [csrS_pow_apply_at]
            exact ite_eq_left_iff.mpr fun h ↦ absurd hwj.symm h
          have hC : csrC A Z i w = csrU A Z i w := by simp [csrC_apply, hw_mem]
          rw [← hSw, ← hC]
          exact matMul_entry_le (csrC A Z) (csrS A Z ^ r) i w j
        · simp
      · simp [csrR_apply, hv]
    · simp [csrC_apply, hu]
  · calc (csrC A Z * csrS A Z ^ r) i j
      _ = (csrC A Z * csrS A Z ^ r) i j * 1 := (mul_one _).symm
      _ ≤ (csrC A Z * csrS A Z ^ r) i j * csrR A Z j j := by
        refine mul_le_mul' le_rfl ?_
        simp only [csrR_apply, hj, ↓reduceIte]
        have h1 := (matLE_iff.mp (one_matLE_csrU A Z)) j j
        rwa [Matrix.one_apply_eq] at h1
      _ ≤ (csrC A Z * csrS A Z ^ r * csrR A Z) i j :=
        matMul_entry_le (csrC A Z * csrS A Z ^ r) (csrR A Z) i j j

end Cancellation

/-! ### 4. Main CSR Decomposition Theorem -/

section CSRDecomposition

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Explicit threshold `T_weak = 2 * (n + 1) * Z.length` for the CSR decomposition. -/
def csrTweak (n : ℕ) (Z : SimpleCycle n) : ℕ := 2 * (n + 1) * Z.length

/-- Definitional unfolding of `csrTweak`. -/
theorem csrTweak_def (n : ℕ) (Z : SimpleCycle n) :
    csrTweak n Z = 2 * (n + 1) * Z.length := by rfl

private lemma smul_inv_smul_mat {S : Type*} [Semifield S] {c : S} (hc : c ≠ 0)
    (A : Matrix (Fin n) (Fin n) S) : c • (c⁻¹ • A) = A := by
  ext i j
  simp [Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc]

/-- Lower bound of the CSR decomposition whenever `2 * (n - 1) * Z.length ≤ t`. -/
theorem csr_lower_bound_of_le {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) {t : ℕ} (ht : 2 * (n - 1) * Z.length ≤ t) :
    matLE (cycleMean A ^ t • (csrC A Z * csrS A Z ^ t * csrR A Z) + csrB A Z ^ t) (A ^ t) := by
  rw [matLE_add_iff]
  refine ⟨?_, csrB_pow_matLE A Z t⟩
  have hlam : cycleMean A ≠ 0 := (isCriticalCycle_iff.mp hZ).1
  let A' := (cycleMean A)⁻¹ • A
  have hAt : A ^ t = cycleMean A ^ t • A' ^ t := by
    conv_lhs => rw [← smul_inv_smul_mat hlam A, smul_matPow]
  rw [csrC_mul_csrS_pow_mul_csrR_mod hZ t, hAt]
  refine smul_matLE_smul _ (matLE_iff.mpr fun i j ↦ ?_)
  set r := t % Z.length
  set q := t / Z.length
  have hq_ge : 2 * (n - 1) ≤ q := by
    have hdiv := Nat.div_add_mod t Z.length
    have hlt : t < (q + 1) * Z.length := by
      rw [← hdiv, add_mul, one_mul, mul_comm q Z.length]
      exact Nat.add_lt_add_left (Nat.mod_lt t Z.length_pos) (Z.length * q)
    have hlt2 : 2 * (n - 1) * Z.length < (q + 1) * Z.length := lt_of_le_of_lt ht hlt
    exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right Z.length_pos).mp hlt2)
  rw [Matrix.mul_apply, finset_sum_eq_sup, Finset.sup_le_iff]
  intro v _
  rw [Matrix.mul_apply, Finset.sum_mul, finset_sum_eq_sup, Finset.sup_le_iff]
  intro u _
  by_cases hu : u ∈ Z
  · by_cases hv : v ∈ Z
    · obtain ⟨a, ha⟩ := (Z.mem_iff_exists_at u).mp hu
      simp only [csrC_apply, hu, ↓reduceIte, csrR_apply, hv, csrU_apply, kleeneStar_apply_eq_sup,
        ← finset_sum_eq_sup, Finset.sum_mul, Finset.mul_sum]
      rw [finset_sum_eq_sup, Finset.sup_le_iff]
      intro k₂ _
      rw [finset_sum_eq_sup, Finset.sup_le_iff]
      intro k₁ _
      have hk1 : k₁.1 ≤ n - 1 := Nat.le_pred_of_lt k₁.2
      have hk2 : k₂.1 ≤ n - 1 := Nat.le_pred_of_lt k₂.2
      have hkq : k₁.1 + k₂.1 ≤ q := le_trans (add_le_add hk1 hk2) (by omega)
      let d := q - (k₁.1 + k₂.1)
      have ht_eq : k₁.1 * Z.length + d * Z.length + r + k₂.1 * Z.length = t := by
        have hd : k₁.1 + d + k₂.1 = q := by omega
        have hdiv := Nat.div_add_mod t Z.length
        calc k₁.1 * Z.length + d * Z.length + r + k₂.1 * Z.length
          _ = (k₁.1 + d + k₂.1) * Z.length + r := by
            rw [add_right_comm _ r, ← add_mul, ← add_mul]
          _ = Z.length * q + r := by rw [hd, mul_comm]
          _ = t := hdiv
      have hcycle : 1 ≤ (A' ^ (d * Z.length)) u u := by
        have harc : (csrS A Z ^ Z.length) u u = 1 := by
          rw [← ha, csrS_pow_apply_at, Z.at_add_length]; simp [arcWeight_length hZ]
        have h1 : (1 : TropicalExt R) ≤ (A' ^ Z.length) u u :=
          harc ▸ (matLE_iff.mp (csrS_pow_matLE A Z Z.length)) u u
        have hd_le := matPow_diag_pow_le (A' ^ Z.length) u d
        rw [← pow_mul, mul_comm Z.length d] at hd_le
        exact (one_pow d).symm.le.trans ((pow_le_pow_left' h1 d).trans hd_le)
      have hleft : (((A' ^ Z.length) ^ k₁.1)) i u = (A' ^ (k₁.1 * Z.length)) i u := by
        rw [← pow_mul, mul_comm]
      have hright : (((A' ^ Z.length) ^ k₂.1)) v j = (A' ^ (k₂.1 * Z.length)) v j := by
        rw [← pow_mul, mul_comm]
      have hS : (csrS A Z ^ r) u v ≤ (A' ^ r) u v := (matLE_iff.mp (csrS_pow_matLE A Z r)) u v
      calc (((A' ^ Z.length) ^ k₁.1)) i u * (csrS A Z ^ r) u v * (((A' ^ Z.length) ^ k₂.1)) v j
        _ = (A' ^ (k₁.1 * Z.length)) i u * 1 * (csrS A Z ^ r) u v *
            (A' ^ (k₂.1 * Z.length)) v j := by rw [hleft, hright, mul_one]
        _ ≤ (A' ^ (k₁.1 * Z.length)) i u * (A' ^ (d * Z.length)) u u * (A' ^ r) u v *
            (A' ^ (k₂.1 * Z.length)) v j :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hcycle) hS) le_rfl
        _ ≤ (A' ^ (k₁.1 * Z.length + d * Z.length)) i u * (A' ^ r) u v *
            (A' ^ (k₂.1 * Z.length)) v j :=
          mul_le_mul' (mul_le_mul' (matPow_entry_mul_le A' _ _ i u u) le_rfl) le_rfl
        _ ≤ (A' ^ (k₁.1 * Z.length + d * Z.length + r)) i v *
            (A' ^ (k₂.1 * Z.length)) v j :=
          mul_le_mul' (matPow_entry_mul_le A' _ _ i u v) le_rfl
        _ ≤ (A' ^ (k₁.1 * Z.length + d * Z.length + r + k₂.1 * Z.length)) i j :=
          matPow_entry_mul_le A' _ _ i v j
        _ = (A' ^ t) i j := by rw [ht_eq]
    · simp [csrR_apply, hv]
  · simp [csrC_apply, hu]

/-- Lower bound of the CSR decomposition for `csrTweak n Z ≤ t`. -/
theorem csr_lower_bound {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) {t : ℕ} (ht : csrTweak n Z ≤ t) :
    matLE (cycleMean A ^ t • (csrC A Z * csrS A Z ^ t * csrR A Z) + csrB A Z ^ t) (A ^ t) :=
  csr_lower_bound_of_le hZ (le_trans (by
    rw [csrTweak_def]
    exact Nat.mul_le_mul_right Z.length (Nat.mul_le_mul_left 2 (by omega))) ht)

private lemma walkEnd_eq_getElem_of_pos (i : Fin n) {l : List (Fin n)} (hl : 0 < l.length) :
    walkEnd i l = l[l.length - 1] := by
  induction l generalizing i with
  | nil => simp at hl
  | cons j js ih =>
    cases js with
    | nil => simp
    | cons k ks =>
      rw [walkEnd_cons, ih j (by simp)]
      simp

private lemma walkEnd_cons_getElem (i : Fin n) (l : List (Fin n)) {p : ℕ} (hp : p ≤ l.length) :
    walkEnd i (l.take p) = (i :: l)[p]'(by simp; omega) := by
  cases p with
  | zero => simp
  | succ p =>
    have hlen : (l.take (p + 1)).length = p + 1 := List.length_take_of_le hp
    rw [walkEnd_eq_getElem_of_pos i (by omega)]
    simp [hlen]

private lemma walkEnd_take_drop_slice (x : Fin n) (l : List (Fin n)) {p q : ℕ}
    (hpq : p < q) (hq : q ≤ l.length) :
    walkEnd x ((l.drop p).take (q - p)) = l[q - 1]'(by omega) := by
  have hlen : ((l.drop p).take (q - p)).length = q - p := by
    simp [List.length_take, List.length_drop]; omega
  rw [walkEnd_eq_getElem_of_pos x (by rw [hlen]; omega)]
  simp only [hlen, List.getElem_take, List.getElem_drop]
  congr 1; omega

/-- Pigeonhole modulo-cycle-reduction lemma: any walk in a matrix with `cycleMean A' ≤ 1` can be
shortened by a multiple of `lZ` to length `< n * lZ` without decreasing its weight. -/
theorem walk_mod_reduce {A' : Matrix (Fin n) (Fin n) (TropicalExt R)}
    (hA' : cycleMean A' ≤ 1) {lZ : ℕ} (hlZ : 0 < lZ) (i : Fin n) (steps : List (Fin n)) :
    ∃ steps' : List (Fin n), steps'.length < n * lZ ∧ steps'.length ≤ steps.length ∧
      lZ ∣ (steps.length - steps'.length) ∧ walkEnd i steps' = walkEnd i steps ∧
      walkWeight A' i steps ≤ walkWeight A' i steps' := by
  suffices hgen : ∀ (m : ℕ) (steps : List (Fin n)), steps.length = m →
      ∃ steps' : List (Fin n), steps'.length < n * lZ ∧ steps'.length ≤ steps.length ∧
        lZ ∣ (steps.length - steps'.length) ∧ walkEnd i steps' = walkEnd i steps ∧
        walkWeight A' i steps ≤ walkWeight A' i steps' from
    hgen steps.length steps rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro steps hm; subst hm
    by_cases hlt : steps.length < n * lZ
    · exact ⟨steps, hlt, le_rfl, by simp, rfl, le_rfl⟩
    · have hle : n * lZ ≤ steps.length := Nat.le_of_not_lt hlt
      let f : Fin (steps.length + 1) → Fin n × Fin lZ := fun k ↦
        ((i :: steps)[k.1]'(by simp; omega), ⟨k.1 % lZ, Nat.mod_lt k.1 hlZ⟩)
      have hcard : Fintype.card (Fin n × Fin lZ) < Fintype.card (Fin (steps.length + 1)) := by
        simp only [Fintype.card_prod, Fintype.card_fin]; omega
      obtain ⟨a, b, hab_ne, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hab_val : a.1 ≠ b.1 := fun h ↦ hab_ne (Fin.ext h)
      wlog hab_lt : a.1 < b.1 generalizing a b
      · exact this b a hab_ne.symm hfab.symm (fun h ↦ hab_val h.symm) (by omega)
      let p := a.1
      let q := b.1
      have hpq : p < q := hab_lt
      have hq : q ≤ steps.length := Nat.lt_succ_iff.mp b.2
      have hp : p ≤ steps.length := hpq.le.trans hq
      have hx_eq : (i :: steps)[p]'(by simp; omega) = (i :: steps)[q]'(by simp; omega) :=
        congrArg Prod.fst hfab
      have hmod_eq : p % lZ = q % lZ := Fin.mk.inj (congrArg Prod.snd hfab)
      have hdvd_qp : lZ ∣ (q - p) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have hadd : ((q - p) % lZ + p % lZ) % lZ = p % lZ := by
          rw [← Nat.add_mod, Nat.sub_add_cancel hpq.le, hmod_eq]
        have h1 : (q - p) % lZ < lZ := Nat.mod_lt _ hlZ
        have h2 : p % lZ < lZ := Nat.mod_lt _ hlZ
        rcases Nat.lt_or_ge ((q - p) % lZ + p % lZ) lZ with hlt' | hge'
        · rw [Nat.mod_eq_of_lt hlt'] at hadd; omega
        · rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)] at hadd; omega
      let p₁ := steps.take p
      let c := (steps.drop p).take (q - p)
      let p₂ := steps.drop q
      let x := (i :: steps)[p]'(by simp; omega)
      have hc_len : c.length = q - p := by simp [c, List.length_take, List.length_drop]; omega
      have hsplit1 : p₁ ++ c = steps.take q := by
        have h1 : p₁ ++ c = (steps.take q).take p ++ ((steps.take q).drop p) := by
          simp [p₁, c, List.take_take, Nat.min_eq_left hpq.le, List.drop_take]
        rw [h1, List.take_append_drop]
      have hsplit : p₁ ++ c ++ p₂ = steps := by
        rw [hsplit1, List.take_append_drop]
      have hp1_end : walkEnd i p₁ = x := walkEnd_cons_getElem i steps hp
      have hc_end : walkEnd x c = x := by
        have hq0 : 0 < q := by omega
        have hget : (i :: steps)[q]'(by simp; omega) = steps[q - 1]'(by omega) := by
          obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
          simp [hq']
        rw [walkEnd_take_drop_slice x steps hpq hq, ← hget, ← hx_eq]
      have hend_red : walkEnd i (p₁ ++ p₂) = walkEnd i steps := by
        calc walkEnd i (p₁ ++ p₂)
          _ = walkEnd (walkEnd i p₁) p₂ := walkEnd_append i p₁ p₂
          _ = walkEnd x p₂ := by rw [hp1_end]
          _ = walkEnd (walkEnd x c) p₂ := by rw [hc_end]
          _ = walkEnd i (p₁ ++ c ++ p₂) := by simp [walkEnd_append, hp1_end]
          _ = walkEnd i steps := by rw [hsplit]
      have hw_red : walkWeight A' i steps ≤ walkWeight A' i (p₁ ++ p₂) := by
        have hw1 : walkWeight A' i steps = walkWeight A' i (p₁ ++ p₂) * walkWeight A' x c := by
          calc walkWeight A' i steps
            _ = walkWeight A' i (p₁ ++ c ++ p₂) := by rw [hsplit]
            _ = walkWeight A' i p₁ * walkWeight A' x c * walkWeight A' x p₂ := by
              simp [walkWeight_append, hp1_end, hc_end, mul_assoc]
            _ = (walkWeight A' i p₁ * walkWeight A' x p₂) * walkWeight A' x c := by ac_rfl
            _ = walkWeight A' i (p₁ ++ p₂) * walkWeight A' x c := by
              simp [walkWeight_append, hp1_end]
        have hc_ne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hc_le : walkWeight A' x c ≤ 1 :=
          (closed_walkWeight_le_cycleMean_pow A' x hc_ne hc_end).trans
            ((pow_le_pow_left' hA' c.length).trans_eq (one_pow _))
        rw [hw1]
        exact (mul_le_mul' le_rfl hc_le).trans_eq (mul_one _)
      have hlen_red : (p₁ ++ p₂).length + (q - p) = steps.length := by
        simp [p₁, p₂, hp]; omega
      have hlen_lt : (p₁ ++ p₂).length < steps.length := by omega
      obtain ⟨steps', hs'_lt, hs'_le, hdvd', hend', hw'⟩ :=
        ih (p₁ ++ p₂).length hlen_lt (p₁ ++ p₂) rfl
      refine ⟨steps', hs'_lt, hs'_le.trans (by omega), ?_, hend'.trans hend_red, hw_red.trans hw'⟩
      have hsub : steps.length - steps'.length =
          (q - p) + ((p₁ ++ p₂).length - steps'.length) := by
        omega
      rw [hsub]
      exact Nat.dvd_add hdvd_qp hdvd'

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma walkWeight_csrB_eq_of_disjoint (A : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z : SimpleCycle n) (i : Fin n) (steps : List (Fin n))
    (hdisj : ∀ v ∈ i :: steps, v ∉ Z) :
    walkWeight (csrB A Z) i steps = walkWeight A i steps := by
  induction steps generalizing i with
  | nil => simp
  | cons j js ih =>
    have hi : i ∉ Z := hdisj i (by simp)
    have hj : j ∉ Z := hdisj j (by simp)
    have htail : ∀ v ∈ j :: js, v ∉ Z := fun v hv ↦ hdisj v (by simp_all)
    rw [walkWeight_cons, walkWeight_cons, csrB_apply]
    simp only [hi, hj, or_self, ↓reduceIte, ih j htail]

private lemma walkWeight_smul {S : Type*} [CommMonoid S] (c : S) (A' : Matrix (Fin n) (Fin n) S)
    (i : Fin n) (steps : List (Fin n)) :
    walkWeight (c • A') i steps = c ^ steps.length * walkWeight A' i steps := by
  induction steps generalizing i with
  | nil => simp
  | cons j js ih =>
    rw [walkWeight_cons, walkWeight_cons, Matrix.smul_apply, smul_eq_mul, ih j,
      List.length_cons, pow_succ']
    ac_rfl

private lemma exists_walk_split_of_mem (Z : SimpleCycle n) (i : Fin n) (steps : List (Fin n))
    (h : ∃ z ∈ i :: steps, z ∈ Z) :
    ∃ (z : Fin n) (p q : List (Fin n)), z ∈ Z ∧ p ++ q = steps ∧ walkEnd i p = z := by
  obtain ⟨z, hz, hzZ⟩ := h
  rcases List.mem_cons.mp hz with rfl | hmem
  · exact ⟨z, [], steps, hzZ, rfl, walkEnd_nil z⟩
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
    exact ⟨z, l₁ ++ [z], l₂, hzZ, by simp, by simp⟩

private lemma dvd_add_compl_mod {m lZ : ℕ} (hlZ : 0 < lZ) :
    lZ ∣ (m + (lZ - m % lZ) % lZ) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
  by_cases hm : m % lZ = 0
  · simp [hm]
  · have hm_lt : m % lZ < lZ := Nat.mod_lt m hlZ
    have hc_lt : lZ - m % lZ < lZ := by omega
    rw [Nat.mod_eq_of_lt hc_lt, Nat.add_sub_cancel' hm_lt.le, Nat.mod_self]

/-- Upper bound of the CSR decomposition (valid for all `t`, in particular `csrTweak n Z ≤ t`). -/
theorem csr_upper_bound_all {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) (t : ℕ) :
    matLE (A ^ t)
      (cycleMean A ^ t • (csrC A Z * csrS A Z ^ t * csrR A Z) + csrB A Z ^ t) := by
  rw [matLE_iff]
  intro i j
  cases t with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ Z
      · refine le_trans ?_ ((matLE_iff.mp (matLE_add_left _ _)) i i)
        rw [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, one_mul]
        calc (1 : TropicalExt R)
          _ = 1 * 1 * 1 := by simp
          _ ≤ csrC A Z i i * 1 * csrR A Z i i := by
            refine mul_le_mul' (mul_le_mul' ?_ le_rfl) ?_
            · simp only [csrC_apply, hi, ↓reduceIte]
              have h1 := (matLE_iff.mp (one_matLE_csrU A Z)) i i
              rwa [Matrix.one_apply_eq] at h1
            · simp only [csrR_apply, hi, ↓reduceIte]
              have h1 := (matLE_iff.mp (one_matLE_csrU A Z)) i i
              rwa [Matrix.one_apply_eq] at h1
          _ ≤ (csrC A Z * (1 : Matrix (Fin n) (Fin n) (TropicalExt R)) * csrR A Z) i i := by
            have h1 := matMul_entry_le (csrC A Z)
              (1 : Matrix (Fin n) (Fin n) (TropicalExt R)) i i i
            rw [Matrix.one_apply_eq] at h1
            exact (mul_le_mul' h1 le_rfl).trans
              (matMul_entry_le (csrC A Z * (1 : Matrix (Fin n) (Fin n) (TropicalExt R)))
                (csrR A Z) i i i)
      · refine le_trans ?_ ((matLE_iff.mp (matLE_add_right _ _)) i i)
        simp
    · rw [Matrix.one_apply_ne hij]; exact zero_le
  | succ t =>
    set t' := t + 1
    have ht_pos : 0 < t' := Nat.succ_pos t
    obtain ⟨steps, hlen, hend, hw⟩ := exists_walk_eq_pow_apply A ht_pos i j
    rw [← hw]
    by_cases hhit : ∃ z ∈ i :: steps, z ∈ Z
    · refine le_trans ?_ ((matLE_iff.mp (matLE_add_left _ _)) i j)
      obtain ⟨z, p, q, hzZ, hpq, hp_end⟩ := exists_walk_split_of_mem Z i steps hhit
      have hlam : cycleMean A ≠ 0 := (isCriticalCycle_iff.mp hZ).1
      let A' := (cycleMean A)⁻¹ • A
      have hA : A = cycleMean A • A' := (smul_inv_smul_mat hlam A).symm
      have hq_end : walkEnd z q = j := by
        rw [← hp_end, ← walkEnd_append, hpq, hend]
      have hwalk : walkWeight A i steps =
          cycleMean A ^ t' * (walkWeight A' i p * walkWeight A' z q) := by
        conv_lhs =>
          rw [← hpq, hA, walkWeight_smul, walkWeight_append, hp_end, List.length_append]
        conv_rhs => rw [← hlen, ← hpq, List.length_append]
      rw [hwalk, Matrix.smul_apply, smul_eq_mul]
      refine mul_le_mul' le_rfl ?_
      rw [csrC_mul_csrS_pow_mul_csrR_mod hZ t']
      set lZ := Z.length
      have hlZ : 0 < lZ := Z.length_pos
      set r := t' % lZ
      set δ₁ := (lZ - p.length % lZ) % lZ
      set δ₂ := (lZ - (δ₁ + r) % lZ) % lZ
      have hdvd1 : lZ ∣ (p.length + δ₁) := dvd_add_compl_mod hlZ
      have hdvd_mid : lZ ∣ (δ₁ + r + δ₂) := dvd_add_compl_mod hlZ
      have hdvd2 : lZ ∣ (δ₂ + q.length) := by
        have hsum : (p.length + δ₁) + (δ₂ + q.length) = lZ * (t' / lZ) + (δ₁ + r + δ₂) := by
          have hpq_len : p.length + q.length = t' := by
            rw [← List.length_append, hpq, hlen]
          have hdiv := Nat.div_add_mod t' lZ
          omega
        exact (Nat.dvd_add_right hdvd1).mp (hsum ▸ dvd_add (dvd_mul_right lZ _) hdvd_mid)
      obtain ⟨a, ha⟩ := (Z.mem_iff_exists_at z).mp hzZ
      let u := Z.at (a.1 + δ₁)
      let v := Z.at (a.1 + δ₁ + r)
      have hu_mem : u ∈ Z := Z.at_mem (a.1 + δ₁)
      have hv_mem : v ∈ Z := Z.at_mem (a.1 + δ₁ + r)
      have harc_one : arcWeight A Z a.1 δ₁ * arcWeight A Z (a.1 + δ₁) r *
          arcWeight A Z (a.1 + δ₁ + r) δ₂ = 1 := by
        rw [mul_assoc, ← arcWeight_add, ← arcWeight_add, ← add_assoc,
          arcWeight_mod_length hZ, Nat.dvd_iff_mod_eq_zero.mp hdvd_mid, arcWeight_zero]
      have hleft_le : walkWeight A' i p * arcWeight A Z a.1 δ₁ ≤ csrC A Z i u := by
        have hw1 : walkWeight A' i p ≤ (A' ^ p.length) i z := by
          simpa [hp_end] using walkWeight_le_pow_apply A' i p
        have hw2 : arcWeight A Z a.1 δ₁ ≤ (A' ^ δ₁) z u := by
          have hS := csrS_pow_apply_at A Z a.1 δ₁ u
          rw [ha, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hS
          exact hS ▸ (matLE_iff.mp (csrS_pow_matLE A Z δ₁)) z u
        obtain ⟨k₁, hk₁⟩ := hdvd1
        refine (mul_le_mul' hw1 hw2).trans ?_
        refine (matPow_entry_mul_le A' p.length δ₁ i z u).trans ?_
        rw [hk₁, mul_comm lZ k₁]
        have hU := (matLE_iff.mp (pow_mul_matLE_csrU Z hlam k₁)) i u
        simpa [csrC_apply, hu_mem] using hU
      have hmid_eq : arcWeight A Z (a.1 + δ₁) r = (csrS A Z ^ r) u v := by
        rw [csrS_pow_apply_at]; simp [v]
      have hright_le : arcWeight A Z (a.1 + δ₁ + r) δ₂ * walkWeight A' z q ≤ csrR A Z v j := by
        have hw1 : arcWeight A Z (a.1 + δ₁ + r) δ₂ ≤ (A' ^ δ₂) v z := by
          have hvz : Z.at (a.1 + δ₁ + r + δ₂) = z := by
            rw [← ha]
            apply (Z.at_eq_iff).mpr
            obtain ⟨m_mid, hm_mid⟩ := hdvd_mid
            have hadd_mid : a.1 + δ₁ + r + δ₂ = a.1 + Z.length * m_mid := by
              change a.1 + δ₁ + r + δ₂ = a.1 + lZ * m_mid
              omega
            rw [hadd_mid, Nat.add_mul_mod_self_left]
          have hS := csrS_pow_apply_at A Z (a.1 + δ₁ + r) δ₂ z
          rw [hvz] at hS
          simp only [↓reduceIte] at hS
          exact hS ▸ (matLE_iff.mp (csrS_pow_matLE A Z δ₂)) v z
        have hw2 : walkWeight A' z q ≤ (A' ^ q.length) z j := by
          simpa [hq_end] using walkWeight_le_pow_apply A' z q
        obtain ⟨k₂, hk₂⟩ := hdvd2
        refine (mul_le_mul' hw1 hw2).trans ?_
        refine (matPow_entry_mul_le A' δ₂ q.length v z j).trans ?_
        rw [hk₂, mul_comm lZ k₂]
        have hU := (matLE_iff.mp (pow_mul_matLE_csrU Z hlam k₂)) v j
        simpa [csrR_apply, hv_mem] using hU
      calc walkWeight A' i p * walkWeight A' z q
        _ = walkWeight A' i p * 1 * walkWeight A' z q := by simp
        _ = (walkWeight A' i p * arcWeight A Z a.1 δ₁) * arcWeight A Z (a.1 + δ₁) r *
            (arcWeight A Z (a.1 + δ₁ + r) δ₂ * walkWeight A' z q) := by
          rw [← harc_one]; ac_rfl
        _ ≤ csrC A Z i u * (csrS A Z ^ r) u v * csrR A Z v j := by
          rw [hmid_eq]
          exact mul_le_mul' (mul_le_mul' hleft_le le_rfl) hright_le
        _ ≤ (csrC A Z * csrS A Z ^ r * csrR A Z) i j :=
          (mul_le_mul' (matMul_entry_le (csrC A Z) (csrS A Z ^ r) i u v) le_rfl).trans
            (matMul_entry_le (csrC A Z * csrS A Z ^ r) (csrR A Z) i v j)
    · refine le_trans ?_ ((matLE_iff.mp (matLE_add_right _ _)) i j)
      have hdisj : ∀ w ∈ i :: steps, w ∉ Z := fun w hw_mem hwZ ↦ hhit ⟨w, hw_mem, hwZ⟩
      rw [← walkWeight_csrB_eq_of_disjoint A Z i steps hdisj, ← hlen, ← hend]
      exact walkWeight_le_pow_apply (csrB A Z) i steps

/-- Upper bound of the CSR decomposition for `csrTweak n Z ≤ t`. -/
theorem csr_upper_bound {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) {t : ℕ} (_ht : csrTweak n Z ≤ t) :
    matLE (A ^ t) (cycleMean A ^ t • (csrC A Z * csrS A Z ^ t * csrR A Z) + csrB A Z ^ t) :=
  csr_upper_bound_all hZ t

/-- CSR decomposition theorem with explicit threshold `csrTweak n Z = 2 * (n + 1) * Z.length`. -/
theorem csr_decomposition_of_le {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) {t : ℕ} (ht : csrTweak n Z ≤ t) :
    A ^ t = cycleMean A ^ t • (csrC A Z * csrS A Z ^ t * csrR A Z) + csrB A Z ^ t :=
  matLE_antisymm (csr_upper_bound hZ ht) (csr_lower_bound hZ ht)

/-- Eventual CSR decomposition: for any critical cycle `Z` of `A`, there exists a threshold
`T_weak` such that `A ^ t = λ(A) ^ t • (C_Z * S_Z ^ t * R_Z) + B_Z ^ t` for all `t ≥ T_weak`. -/
theorem csr_decomposition (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (hZ : IsCriticalCycle A Z) :
    ∃ T_weak : ℕ, ∀ t, T_weak ≤ t →
      A ^ t = cycleMean A ^ t • (csrC A Z * csrS A Z ^ t * csrR A Z) + csrB A Z ^ t :=
  ⟨csrTweak n Z, fun _ ht ↦ csr_decomposition_of_le hZ ht⟩

/-- Modular eventual CSR decomposition: for any critical cycle `Z` of `A`, there exists `T_weak`
such that `A ^ t = λ(A) ^ t • (C_Z * S_Z ^ (t % Z.length) * R_Z) + B_Z ^ t` for `t ≥ T_weak`. -/
theorem csr_decomposition_mod (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n)
    (hZ : IsCriticalCycle A Z) :
    ∃ T_weak : ℕ, ∀ t, T_weak ≤ t →
      A ^ t = cycleMean A ^ t • (csrC A Z * csrS A Z ^ (t % Z.length) * csrR A Z) +
        csrB A Z ^ t :=
  ⟨csrTweak n Z, fun t ht ↦ by
    rw [← csrC_mul_csrS_pow_mul_csrR_mod hZ t]
    exact csr_decomposition_of_le hZ ht⟩

/-- Sharp row reduction on critical vertices: for `t ≥ (n - 1) * Z.length` and `i ∈ Z`,
`(A ^ t) i j = λ(A) ^ t * (csrS A Z ^ (t % Z.length) * csrR A Z) i j`. -/
theorem pow_apply_eq_csrS_mul_csrR_of_mem_left_of_pred_mul_le
    {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) {t : ℕ} (ht : (n - 1) * Z.length ≤ t)
    {i : Fin n} (hi : i ∈ Z) (j : Fin n) :
    (A ^ t) i j = cycleMean A ^ t * (csrS A Z ^ (t % Z.length) * csrR A Z) i j := by
  have hn : 0 < n := Fin.pos i
  cases t with
  | zero =>
    have hlZ : 0 < Z.length := Z.length_pos
    have hn1 : n - 1 = 0 := by
      rcases Nat.eq_zero_or_pos (n - 1) with h0 | hpos
      · exact h0
      · exact absurd (lt_of_lt_of_le (Nat.mul_pos hpos hlZ) ht) (Nat.not_lt_zero 0)
    have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
    subst hij
    have huniv : (Finset.univ : Finset (Fin n)) = {⟨0, hn⟩} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := k.2; omega)
    simp only [Nat.zero_mod, pow_zero, one_mul, Matrix.one_apply_eq, csrR_apply, hi, ↓reduceIte]
    rw [csrU_apply, kleeneStar_def, Matrix.sum_apply, huniv, Finset.sum_singleton]
    simp
  | succ m =>
    set t' := m + 1
    have ht_pos : 0 < t' := Nat.succ_pos m
    refine le_antisymm ?_ ?_
    · have hup := (matLE_iff.mp (csr_upper_bound_all hZ t')) i j
      rw [Matrix.add_apply, csrB_pow_apply_eq_zero_of_mem_left A Z hi j ht_pos, add_zero,
        Matrix.smul_apply, smul_eq_mul, csrC_mul_csrS_pow_mul_csrR_apply_of_mem_left hZ hi j t',
        csrS_pow_mul_csrR_mod hZ t'] at hup
      exact hup
    · have hlam : cycleMean A ≠ 0 := (isCriticalCycle_iff.mp hZ).1
      let A' := (cycleMean A)⁻¹ • A
      have hAt : (A ^ t') i j = cycleMean A ^ t' * (A' ^ t') i j := by
        conv_lhs => rw [← smul_inv_smul_mat hlam A, smul_matPow]
        rw [Matrix.smul_apply, smul_eq_mul]
      rw [hAt]
      refine mul_le_mul' le_rfl ?_
      set r := t' % Z.length
      set q := t' / Z.length
      have hq_ge : n - 1 ≤ q := by
        have hdiv := Nat.div_add_mod t' Z.length
        have hlt : t' < (q + 1) * Z.length := by
          rw [← hdiv, add_mul, one_mul, mul_comm q Z.length]
          exact Nat.add_lt_add_left (Nat.mod_lt t' Z.length_pos) (Z.length * q)
        exact Nat.lt_succ_iff.mp
          ((Nat.mul_lt_mul_right Z.length_pos).mp (lt_of_le_of_lt ht hlt))
      obtain ⟨a, ha⟩ := (Z.mem_iff_exists_at i).mp hi
      rw [Matrix.mul_apply, finset_sum_eq_sup, Finset.sup_le_iff]
      intro v _
      by_cases hv : v ∈ Z
      · simp only [csrR_apply, hv, ↓reduceIte, csrU_apply, kleeneStar_apply_eq_sup,
          ← finset_sum_eq_sup, Finset.mul_sum]
        rw [finset_sum_eq_sup, Finset.sup_le_iff]
        intro k _
        have hk : k.1 ≤ q := (Nat.le_pred_of_lt k.2).trans hq_ge
        let d := q - k.1
        have ht_eq : d * Z.length + r + k.1 * Z.length = t' := by
          have hd : d + k.1 = q := Nat.sub_add_cancel hk
          have hdiv := Nat.div_add_mod t' Z.length
          calc d * Z.length + r + k.1 * Z.length
            _ = (d + k.1) * Z.length + r := by rw [add_right_comm _ r, ← add_mul]
            _ = Z.length * q + r := by rw [hd, mul_comm]
            _ = t' := hdiv
        have hcycle : 1 ≤ (A' ^ (d * Z.length)) i i := by
          have harc : (csrS A Z ^ Z.length) i i = 1 := by
            rw [← ha, csrS_pow_apply_at, Z.at_add_length]; simp [arcWeight_length hZ]
          have h1 : (1 : TropicalExt R) ≤ (A' ^ Z.length) i i :=
            harc ▸ (matLE_iff.mp (csrS_pow_matLE A Z Z.length)) i i
          have hd_le := matPow_diag_pow_le (A' ^ Z.length) i d
          rw [← pow_mul, mul_comm Z.length d] at hd_le
          exact (one_pow d).symm.le.trans ((pow_le_pow_left' h1 d).trans hd_le)
        have hS : (csrS A Z ^ r) i v ≤ (A' ^ r) i v := (matLE_iff.mp (csrS_pow_matLE A Z r)) i v
        have hright : (((A' ^ Z.length) ^ k.1)) v j = (A' ^ (k.1 * Z.length)) v j := by
          rw [← pow_mul, mul_comm]
        calc (csrS A Z ^ r) i v * (((A' ^ Z.length) ^ k.1)) v j
          _ = 1 * (csrS A Z ^ r) i v * (A' ^ (k.1 * Z.length)) v j := by rw [hright, one_mul]
          _ ≤ (A' ^ (d * Z.length)) i i * (A' ^ r) i v * (A' ^ (k.1 * Z.length)) v j :=
            mul_le_mul' (mul_le_mul' hcycle hS) le_rfl
          _ ≤ (A' ^ (d * Z.length + r)) i v * (A' ^ (k.1 * Z.length)) v j :=
            mul_le_mul' (matPow_entry_mul_le A' _ _ i i v) le_rfl
          _ ≤ (A' ^ (d * Z.length + r + k.1 * Z.length)) i j :=
            matPow_entry_mul_le A' _ _ i v j
          _ = (A' ^ t') i j := by rw [ht_eq]
      · simp [csrR_apply, hv]

/-- Sharp column reduction on critical vertices: for `t ≥ (n - 1) * Z.length` and `j ∈ Z`,
`(A ^ t) i j = λ(A) ^ t * (csrC A Z * csrS A Z ^ (t % Z.length)) i j`. -/
theorem pow_apply_eq_csrC_mul_csrS_of_mem_right_of_pred_mul_le
    {A : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z : SimpleCycle n}
    (hZ : IsCriticalCycle A Z) {t : ℕ} (ht : (n - 1) * Z.length ≤ t)
    (i : Fin n) {j : Fin n} (hj : j ∈ Z) :
    (A ^ t) i j = cycleMean A ^ t * (csrC A Z * csrS A Z ^ (t % Z.length)) i j := by
  have hn : 0 < n := Fin.pos j
  cases t with
  | zero =>
    have hlZ : 0 < Z.length := Z.length_pos
    have hn1 : n - 1 = 0 := by
      rcases Nat.eq_zero_or_pos (n - 1) with h0 | hpos
      · exact h0
      · exact absurd (lt_of_lt_of_le (Nat.mul_pos hpos hlZ) ht) (Nat.not_lt_zero 0)
    have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
    subst hij
    have huniv : (Finset.univ : Finset (Fin n)) = {⟨0, hn⟩} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := k.2; omega)
    simp only [Nat.zero_mod, pow_zero, one_mul, mul_one, Matrix.one_apply_eq, csrC_apply, hj,
      ↓reduceIte]
    rw [csrU_apply, kleeneStar_def, Matrix.sum_apply, huniv, Finset.sum_singleton]
    simp
  | succ m =>
    set t' := m + 1
    have ht_pos : 0 < t' := Nat.succ_pos m
    refine le_antisymm ?_ ?_
    · have hup := (matLE_iff.mp (csr_upper_bound_all hZ t')) i j
      rw [Matrix.add_apply, csrB_pow_apply_eq_zero_of_mem_right A Z i hj ht_pos, add_zero,
        Matrix.smul_apply, smul_eq_mul, csrC_mul_csrS_pow_mul_csrR_apply_of_mem_right hZ i hj t',
        csrC_mul_csrS_pow_mod hZ t'] at hup
      exact hup
    · have hlam : cycleMean A ≠ 0 := (isCriticalCycle_iff.mp hZ).1
      let A' := (cycleMean A)⁻¹ • A
      have hAt : (A ^ t') i j = cycleMean A ^ t' * (A' ^ t') i j := by
        conv_lhs => rw [← smul_inv_smul_mat hlam A, smul_matPow]
        rw [Matrix.smul_apply, smul_eq_mul]
      rw [hAt]
      refine mul_le_mul' le_rfl ?_
      set r := t' % Z.length
      set q := t' / Z.length
      have hq_ge : n - 1 ≤ q := by
        have hdiv := Nat.div_add_mod t' Z.length
        have hlt : t' < (q + 1) * Z.length := by
          rw [← hdiv, add_mul, one_mul, mul_comm q Z.length]
          exact Nat.add_lt_add_left (Nat.mod_lt t' Z.length_pos) (Z.length * q)
        exact Nat.lt_succ_iff.mp
          ((Nat.mul_lt_mul_right Z.length_pos).mp (lt_of_le_of_lt ht hlt))
      obtain ⟨b, hb⟩ := (Z.mem_iff_exists_at j).mp hj
      rw [Matrix.mul_apply, finset_sum_eq_sup, Finset.sup_le_iff]
      intro u _
      by_cases hu : u ∈ Z
      · simp only [csrC_apply, hu, ↓reduceIte, csrU_apply, kleeneStar_apply_eq_sup,
          ← finset_sum_eq_sup, Finset.sum_mul]
        rw [finset_sum_eq_sup, Finset.sup_le_iff]
        intro k _
        have hk : k.1 ≤ q := (Nat.le_pred_of_lt k.2).trans hq_ge
        let d := q - k.1
        have ht_eq : k.1 * Z.length + r + d * Z.length = t' := by
          have hd : k.1 + d = q := Nat.add_sub_of_le hk
          have hdiv := Nat.div_add_mod t' Z.length
          calc k.1 * Z.length + r + d * Z.length
            _ = (k.1 + d) * Z.length + r := by rw [add_right_comm _ r, ← add_mul]
            _ = Z.length * q + r := by rw [hd, mul_comm]
            _ = t' := hdiv
        have hcycle : 1 ≤ (A' ^ (d * Z.length)) j j := by
          have harc : (csrS A Z ^ Z.length) j j = 1 := by
            rw [← hb, csrS_pow_apply_at, Z.at_add_length]; simp [arcWeight_length hZ]
          have h1 : (1 : TropicalExt R) ≤ (A' ^ Z.length) j j :=
            harc ▸ (matLE_iff.mp (csrS_pow_matLE A Z Z.length)) j j
          have hd_le := matPow_diag_pow_le (A' ^ Z.length) j d
          rw [← pow_mul, mul_comm Z.length d] at hd_le
          exact (one_pow d).symm.le.trans ((pow_le_pow_left' h1 d).trans hd_le)
        have hleft : (((A' ^ Z.length) ^ k.1)) i u = (A' ^ (k.1 * Z.length)) i u := by
          rw [← pow_mul, mul_comm]
        have hS : (csrS A Z ^ r) u j ≤ (A' ^ r) u j := (matLE_iff.mp (csrS_pow_matLE A Z r)) u j
        calc (((A' ^ Z.length) ^ k.1)) i u * (csrS A Z ^ r) u j
          _ = (A' ^ (k.1 * Z.length)) i u * (csrS A Z ^ r) u j * 1 := by rw [hleft, mul_one]
          _ ≤ (A' ^ (k.1 * Z.length)) i u * (A' ^ r) u j * (A' ^ (d * Z.length)) j j :=
            mul_le_mul' (mul_le_mul' le_rfl hS) hcycle
          _ ≤ (A' ^ (k.1 * Z.length + r)) i j * (A' ^ (d * Z.length)) j j :=
            mul_le_mul' (matPow_entry_mul_le A' _ _ i u j) le_rfl
          _ ≤ (A' ^ (k.1 * Z.length + r + d * Z.length)) i j :=
            matPow_entry_mul_le A' _ _ i j j
          _ = (A' ^ t') i j := by rw [ht_eq]
      · simp [csrC_apply, hu]

/-- Row reduction on critical vertices: for `t ≥ csrTweak n Z` and `i ∈ Z`,
`(A ^ t) i j = λ(A) ^ t * (csrS A Z ^ (t % Z.length) * csrR A Z) i j`. -/
theorem pow_apply_eq_csrS_mul_csrR_of_mem_left {A : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z : SimpleCycle n} (hZ : IsCriticalCycle A Z) {t : ℕ} (ht : csrTweak n Z ≤ t)
    {i : Fin n} (hi : i ∈ Z) (j : Fin n) :
    (A ^ t) i j = cycleMean A ^ t * (csrS A Z ^ (t % Z.length) * csrR A Z) i j :=
  pow_apply_eq_csrS_mul_csrR_of_mem_left_of_pred_mul_le hZ
    (le_trans (by rw [csrTweak_def]; exact Nat.mul_le_mul_right Z.length (by omega)) ht) hi j

/-- Column reduction on critical vertices: for `t ≥ csrTweak n Z` and `j ∈ Z`,
`(A ^ t) i j = λ(A) ^ t * (csrC A Z * csrS A Z ^ (t % Z.length)) i j`. -/
theorem pow_apply_eq_csrC_mul_csrS_of_mem_right {A : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z : SimpleCycle n} (hZ : IsCriticalCycle A Z) {t : ℕ} (ht : csrTweak n Z ≤ t)
    (i : Fin n) {j : Fin n} (hj : j ∈ Z) :
    (A ^ t) i j = cycleMean A ^ t * (csrC A Z * csrS A Z ^ (t % Z.length)) i j :=
  pow_apply_eq_csrC_mul_csrS_of_mem_right_of_pred_mul_le hZ
    (le_trans (by rw [csrTweak_def]; exact Nat.mul_le_mul_right Z.length (by omega)) ht) i hj

end CSRDecomposition

/-! ### 5. Concrete 3 × 3 Nontrivial Witness -/

section ConcreteWitness

private def ft (q : ℚ) : TropicalExt ℚ := MaxTropical.trop (q : WithBot ℚ)

private lemma ft_mul (a b : ℚ) : ft a * ft b = ft (a + b) :=
  MaxTropical.untrop_injective rfl

private lemma ft_add (a b : ℚ) : ft a + ft b = ft (max a b) :=
  MaxTropical.untrop_injective rfl

private lemma ft_one_add_one : ft (1 + 1) = ft 2 := congrArg ft (by norm_num)

private lemma ft_one_add_neg_two : ft (1 + -2) = ft (-1) := congrArg ft (by norm_num)

private lemma ft_two_add_one : ft (2 + 1) = ft 3 := congrArg ft (by norm_num)

/-- Concrete `3 × 3` matrix over `TropicalExt ℚ` with critical cycle `[0, 1]` and nontrivial
non-critical entry `A 2 2 = trop 0`. -/
def csrWitnessMatrix : Matrix (Fin 3) (Fin 3) (TropicalExt ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then ft 1
    else if i = 1 ∧ j = 0 then ft 1
    else if i = 0 ∧ j = 2 then ft (-2)
    else if i = 2 ∧ j = 2 then ft 0
    else 0

/-- Concrete critical simple cycle `Z = [0, 1]` of length `2` in `csrWitnessMatrix`. -/
def csrWitnessCycle : SimpleCycle 3 :=
  ⟨[0, 1], by decide, by decide⟩

private lemma csrWitnessMatrix_pow_two (i j : Fin 3) :
    (csrWitnessMatrix ^ 2) i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then ft 2
      else if i = 0 ∧ j = 2 then ft (-2)
      else if i = 1 ∧ j = 2 then ft (-1)
      else if i = 2 ∧ j = 2 then ft 0
      else 0 := by
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [csrWitnessMatrix, ft_mul, ft_one_add_one, ft_one_add_neg_two]

private lemma csrWitnessMatrix_pow_three (i j : Fin 3) :
    (csrWitnessMatrix ^ 3) i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ft 3
      else if i = 0 ∧ j = 2 then ft 0
      else if i = 1 ∧ j = 2 then ft (-1)
      else if i = 2 ∧ j = 2 then ft 0
      else 0 := by
  rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [csrWitnessMatrix_pow_two]
  fin_cases i <;> fin_cases j <;>
    simp [csrWitnessMatrix, ft_mul, ft_add, ft_two_add_one]

/-- The maximum cycle mean of `csrWitnessMatrix` equals `trop 1`. -/
theorem csrWitness_cycleMean :
    cycleMean csrWitnessMatrix = MaxTropical.trop ((1 : ℚ) : WithBot ℚ) := by
  rw [cycleMean_def]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  have h1 : (Finset.univ.sup fun i : Fin 3 ↦ tropRoot 1 ((csrWitnessMatrix ^ 1) i i)) = ft 0 := by
    rw [← finset_sum_eq_sup, Fin.sum_univ_three]
    simp only [pow_one, tropRoot_one]
    exact MaxTropical.untrop_injective (by simp [csrWitnessMatrix, ft])
  have h2 : (Finset.univ.sup fun i : Fin 3 ↦ tropRoot 2 ((csrWitnessMatrix ^ 2) i i)) = ft 1 := by
    rw [← finset_sum_eq_sup, Fin.sum_univ_three]
    simp only [csrWitnessMatrix_pow_two]
    exact MaxTropical.untrop_injective (by simp [ft, tropRoot_def])
  have h3 : (Finset.univ.sup fun i : Fin 3 ↦ tropRoot 3 ((csrWitnessMatrix ^ 3) i i)) = ft 0 := by
    rw [← finset_sum_eq_sup, Fin.sum_univ_three]
    simp only [csrWitnessMatrix_pow_three]
    exact MaxTropical.untrop_injective (by simp [ft, tropRoot_def])
  rw [h1, h2, h3]
  exact MaxTropical.untrop_injective (by simp [ft])

/-- `csrWitnessCycle = [0, 1]` is a critical cycle of `csrWitnessMatrix`. -/
theorem csrWitness_isCriticalCycle : IsCriticalCycle csrWitnessMatrix csrWitnessCycle := by
  rw [isCriticalCycle_iff, csrWitness_cycleMean]
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg MaxTropical.untrop h
    simp at this
  · rw [SimpleCycle.cycleWeight_def]
    change (∏ k : Fin 2,
      csrWitnessMatrix (csrWitnessCycle.at k.1) (csrWitnessCycle.at (k.1 + 1))) =
      MaxTropical.trop ((1 : ℚ) : WithBot ℚ) ^ 2
    rw [Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    have h0 : csrWitnessCycle.at 0 = 0 := by rw [SimpleCycle.at_def]; decide
    have h1 : csrWitnessCycle.at 1 = 1 := by rw [SimpleCycle.at_def]; decide
    have h2 : csrWitnessCycle.at 2 = 0 := by rw [SimpleCycle.at_def]; decide
    rw [h0, h1, h2]
    exact MaxTropical.untrop_injective (by simp [csrWitnessMatrix, ft]; norm_num)

/-- Combined `3 × 3` witness check: `cycleMean = trop 1`, `IsCriticalCycle`, nontrivial
complement entry `(csrB A Z) 2 2 ≠ 0`, and explicit CSR identity at `t = 16 = csrTweak 3 Z`. -/
theorem csrWitness_summary :
    cycleMean csrWitnessMatrix = MaxTropical.trop ((1 : ℚ) : WithBot ℚ) ∧
      IsCriticalCycle csrWitnessMatrix csrWitnessCycle ∧
      (csrB csrWitnessMatrix csrWitnessCycle) 2 2 ≠ 0 ∧
      csrWitnessMatrix ^ 16 =
        cycleMean csrWitnessMatrix ^ 16 •
          (csrC csrWitnessMatrix csrWitnessCycle *
            csrS csrWitnessMatrix csrWitnessCycle ^ (16 % csrWitnessCycle.length) *
            csrR csrWitnessMatrix csrWitnessCycle) +
          csrB csrWitnessMatrix csrWitnessCycle ^ 16 := by
  refine ⟨csrWitness_cycleMean, csrWitness_isCriticalCycle, ?_, ?_⟩
  · have h2not : (2 : Fin 3) ∉ csrWitnessCycle := by
      rw [SimpleCycle.mem_iff]; decide
    simp only [csrB_apply, h2not, or_self, ↓reduceIte]
    intro h
    have := congrArg MaxTropical.untrop h
    simp [csrWitnessMatrix, ft] at this
  · have ht : csrTweak 3 csrWitnessCycle ≤ 16 := by
      rw [csrTweak_def]; decide
    have h := csr_decomposition_of_le csrWitness_isCriticalCycle ht
    rwa [csrC_mul_csrS_pow_mul_csrR_mod csrWitness_isCriticalCycle 16] at h

end ConcreteWitness

end Papers.arxiv_2503_04555
