module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Giuseppe Grimaldi, "Homomorphic
   encryption schemes based on coding theory and polynomials", arXiv:2509.13788,
   https://arxiv.org/abs/2509.13788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2509_13788.Preliminaries

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Bogdanov–Lee's Code-Based Somewhat Homomorphic Encryption Scheme

Formalizes Section 3.3 of Giovanni Giuseppe Grimaldi,
*"Homomorphic encryption schemes based on coding theory and polynomials"* (`arXiv:2509.13788`,
`main.tex`, lines 429–477):

## Main definitions

* `Papers.arxiv_2509_13788.bogdanovLeeM`, `Papers.arxiv_2509_13788.bogdanovLeeEncrypt`,
  `Papers.arxiv_2509_13788.bogdanovLeeDecrypt`: secret Vandermonde-truncated matrix `M`,
  encryption `c = P x + m · 1 + e`, and linear decryption `∑_{i ∈ S} y_i c_i` (`main.tex:433–451`).
* `Papers.arxiv_2509_13788.IsBogdanovLeeDecryptVec`,
  `Papers.arxiv_2509_13788.IsVandermondeDecryptVec`,
  `Papers.arxiv_2509_13788.IsBogdanovLeeAttackSol`: decryption system (1) (`main.tex:446–448`),
  higher-degree Vandermonde decryption system for homomorphic multiplication, and attack system (2)
  (`main.tex:464–466`).
* `Papers.arxiv_2509_13788.BogdanovLeeParamSchedule`,
  `Papers.arxiv_2509_13788.BogdanovLeeSecurityConjecture`: explicit `Prop` formulation of the
  Bogdanov–Lee security conjecture (`main.tex:471–473`, subsequently refuted by
  Gauthier–Otmani–Tillich 2012 as noted at `main.tex:475–476`).

## Main results

* `Papers.arxiv_2509_13788.bogdanovLee_public_code_eq`: `P = M R` (`det R = 1`) generates the
  exact same linear code as `M` (`main.tex:439`).
* `Papers.arxiv_2509_13788.exists_vandermondeDecryptVec`,
  `Papers.arxiv_2509_13788.bogdanovLee_exists_decrypt_vec`: Vandermonde-determinant existence
  proof for decryption vectors (`main.tex:445–448`).
* `Papers.arxiv_2509_13788.bogdanovLee_decrypt_encrypt`,
  `Papers.arxiv_2509_13788.bogdanovLee_evalAdd_correct`,
  `Papers.arxiv_2509_13788.bogdanovLee_evalMult_correct`,
  `Papers.arxiv_2509_13788.bogdanovLee_evalMult_degree_t_counterexample`.
* `Papers.arxiv_2509_13788.bogdanovLee_attack_system_equiv`,
  `Papers.arxiv_2509_13788.bogdanovLee_decrypt_sol_mem_attack`,
  `Papers.arxiv_2509_13788.bogdanovLee_attack_system_nonunique`,
  `Papers.arxiv_2509_13788.bogdanovLee_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13788

open Finset Matrix TauCeti

/-! ### Keygen, Code Equivalence, Encrypt, and Decrypt (`main.tex:433–457`) -/

section BogdanovLeeCore

/-- Secret key matrix `M ∈ F^{n × r}` of Bogdanov–Lee's scheme (`main.tex:435`):
for `i ∈ S`, row `i` is `(a_i, a_i^2, …, a_i^t, 0, …, 0)`; for `i ∉ S`, row `i` is
`(a_i, a_i^2, …, a_i^r)` (where `t = s / 3` in the paper). -/
def bogdanovLeeM {F : Type*} [Field F] {n r : ℕ}
    (S : Finset (Fin n)) (t : ℕ) (a : Fin n → F) : Matrix (Fin n) (Fin r) F :=
  Matrix.of fun i j ↦ if i ∈ S ∧ t ≤ j.1 then 0 else a i ^ (j.1 + 1)

/-- Entrywise evaluation of `bogdanovLeeM`. -/
@[simp]
theorem bogdanovLeeM_apply {F : Type*} [Field F] {n r : ℕ}
    (S : Finset (Fin n)) (t : ℕ) (a : Fin n → F) (i : Fin n) (j : Fin r) :
    bogdanovLeeM S t a i j = if i ∈ S ∧ t ≤ j.1 then 0 else a i ^ (j.1 + 1) := by
  rfl

/-- Public key `P = M * R` with `det R = 1` generates the exact same column-space linear code as
`M` (`main.tex:437–439`). -/
theorem bogdanovLee_public_code_eq {F : Type*} [Field F] {n r : ℕ}
    (M : Matrix (Fin n) (Fin r) F) {R : Matrix (Fin r) (Fin r) F} (hR : R.det = 1) :
    (M * R)ᵀ.generatedBy = Mᵀ.generatedBy := by
  have hunit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr (by rw [hR]; exact isUnit_one)
  rcases hunit with ⟨U, rfl⟩
  ext c
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨U.val *ᵥ x, ?_⟩
    rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  · rintro ⟨x, rfl⟩
    refine ⟨U.inv *ᵥ x, ?_⟩
    rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Units.val_inv, Matrix.mul_one]

/-- Bogdanov–Lee encryption: `c = P x + m · 1 + e` (`main.tex:443`). -/
def bogdanovLeeEncrypt {F : Type*} [Field F] {n r : ℕ}
    (P : Matrix (Fin n) (Fin r) F) (m : F) (x : Fin r → F) (e : Fin n → F) : Fin n → F :=
  P *ᵥ x + (fun _ ↦ m) + e

/-- Bogdanov–Lee linear decryption output `∑_{i ∈ S} y_i c_i` (`main.tex:449`). -/
def bogdanovLeeDecrypt {F : Type*} [Field F] {n : ℕ}
    (S : Finset (Fin n)) (y c : Fin n → F) : F :=
  ∑ i ∈ S, y i * c i

/-- Decryption system \eqref{sistemabogdanov} (`main.tex:446–448`): `y` is supported on `S` and
satisfies `∑_{i ∈ S} y_i M_i = 0` and `∑_{i ∈ S} y_i = 1`. -/
def IsBogdanovLeeDecryptVec {F : Type*} [Field F] {n r : ℕ}
    (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin r) F) (y : Fin n → F) : Prop :=
  (∀ i ∉ S, y i = 0) ∧ (∑ i ∈ S, y i • M.row i = 0) ∧ (∑ i ∈ S, y i = 1)

/-- Degree-`d` Vandermonde dual system on `S`: `y` is supported on `S`, `∑_{i ∈ S} y_i = 1`, and
`∑_{i ∈ S} y_i a_i^k = 0` for all `1 ≤ k ≤ d`. -/
def IsVandermondeDecryptVec {F : Type*} [Field F] {n : ℕ}
    (S : Finset (Fin n)) (d : ℕ) (a y : Fin n → F) : Prop :=
  (∀ i ∉ S, y i = 0) ∧ (∑ i ∈ S, y i = 1) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ d → ∑ i ∈ S, y i * a i ^ k = 0

/-- Every degree-`t` Vandermonde dual vector solves \eqref{sistemabogdanov} for
`M = bogdanovLeeM S t a`. -/
theorem isVandermondeDecryptVec_implies_decryptVec {F : Type*} [Field F] {n r t : ℕ}
    {S : Finset (Fin n)} {a y : Fin n → F}
    (hy : IsVandermondeDecryptVec S t a y) :
    IsBogdanovLeeDecryptVec S (bogdanovLeeM (r := r) S t a) y := by
  refine ⟨hy.1, ?_, hy.2.1⟩
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, bogdanovLeeM_apply,
    Pi.zero_apply]
  by_cases hj : t ≤ j.1
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [hi, hj]
  · have hlt : j.1 < t := Nat.lt_of_not_le hj
    have heq : ∑ i ∈ S, y i * (if i ∈ S ∧ t ≤ j.1 then 0 else a i ^ (j.1 + 1)) =
        ∑ i ∈ S, y i * a i ^ (j.1 + 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hi, hj]
    rw [heq]
    exact hy.2.2 (j.1 + 1) (by omega) (by omega)

/-- Vandermonde-determinant existence theorem: whenever `a : Fin n → F` is injective and
`d + 1 ≤ S.card`, there exists `y : Fin n → F` solving the degree-`d` Vandermonde dual system
`IsVandermondeDecryptVec S d a y`. -/
theorem exists_vandermondeDecryptVec {F : Type*} [Field F] {n d : ℕ}
    {S : Finset (Fin n)} {a : Fin n → F}
    (ha : Function.Injective a) (hcard : d + 1 ≤ S.card) :
    ∃ y : Fin n → F, IsVandermondeDecryptVec S d a y := by
  classical
  obtain ⟨S₀, hS₀S, hS₀card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin (d + 1) ≃ S₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₀card])).symm
  let b : Fin (d + 1) → F := fun j ↦ a (e j).1
  have hb_inj : Function.Injective b := fun j₁ j₂ h ↦
    e.injective (Subtype.ext (ha h))
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) F := (Matrix.vandermonde b)ᵀ
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hlt : i < j := (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr fun heq ↦ hlt.ne (hb_inj heq).symm
  have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr hV_det
  let e0 : Fin (d + 1) → F := Pi.single (0 : Fin (d + 1)) (1 : F)
  let w : Fin (d + 1) → F := V⁻¹ *ᵥ e0
  have hVw : V *ᵥ w = e0 := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_unit, Matrix.one_mulVec]
  let y : Fin n → F := fun i ↦ if hi : i ∈ S₀ then w (e.symm ⟨i, hi⟩) else 0
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i hiS
    have hiS₀ : i ∉ S₀ := fun h ↦ hiS (hS₀S h)
    simp [y, hiS₀]
  · have hsum_S₀ : ∑ i ∈ S, y i = ∑ i ∈ S₀, y i := by
      refine (Finset.sum_subset hS₀S fun i _ hiS₀ ↦ ?_).symm
      simp [y, hiS₀]
    rw [hsum_S₀]
    have hsum_w : ∑ i ∈ S₀, y i = ∑ j : Fin (d + 1), w j := by
      refine Finset.sum_bij (fun i hi ↦ e.symm ⟨i, hi⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ congrArg Subtype.val (e.symm.injective h))
        (fun j _ ↦ ⟨(e j).1, (e j).2, by simp⟩) (fun i hi ↦ by simp [y, hi])
    rw [hsum_w]
    have h0 := congr_fun hVw 0
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Fin.val_zero, pow_zero, one_mul, e0, Pi.single_eq_same] at h0
    exact h0
  · intro k hk1 hkd
    have hsum_S₀ : ∑ i ∈ S, y i * a i ^ k = ∑ i ∈ S₀, y i * a i ^ k := by
      refine (Finset.sum_subset hS₀S fun i _ hiS₀ ↦ ?_).symm
      simp [y, hiS₀]
    rw [hsum_S₀]
    have hsum_w : ∑ i ∈ S₀, y i * a i ^ k = ∑ j : Fin (d + 1), w j * b j ^ k := by
      refine Finset.sum_bij (fun i hi ↦ e.symm ⟨i, hi⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ congrArg Subtype.val (e.symm.injective h))
        (fun j _ ↦ ⟨(e j).1, (e j).2, by simp⟩) (fun i hi ↦ by simp [y, hi, b])
    rw [hsum_w]
    have hk_fin : k < d + 1 := by omega
    have hk_eq := congr_fun hVw ⟨k, hk_fin⟩
    have hne : (⟨k, hk_fin⟩ : Fin (d + 1)) ≠ 0 := by
      intro h
      have h0 : k = 0 := congrArg Fin.val h
      omega
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      e0, Pi.single_eq_of_ne hne] at hk_eq
    have hcomm : ∑ j : Fin (d + 1), w j * b j ^ k = ∑ j : Fin (d + 1), b j ^ k * w j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm]
    exact hk_eq

/-- Existence of a decryption vector solving \eqref{sistemabogdanov} (`main.tex:445–448`) whenever
`a` is injective and `t + 1 ≤ S.card`. -/
theorem bogdanovLee_exists_decrypt_vec {F : Type*} [Field F] {n r t : ℕ}
    {S : Finset (Fin n)} {a : Fin n → F}
    (ha : Function.Injective a) (hcard : t + 1 ≤ S.card) :
    ∃ y : Fin n → F, IsBogdanovLeeDecryptVec S (bogdanovLeeM (r := r) S t a) y := by
  obtain ⟨y, hy⟩ := exists_vandermondeDecryptVec ha hcard
  exact ⟨y, isVandermondeDecryptVec_implies_decryptVec hy⟩

/-- Decryption correctness for Bogdanov–Lee's scheme (`main.tex:451`): if `y` solves
\eqref{sistemabogdanov} for `(S, M)` and `e_i = 0` for all `i ∈ S`, then decrypting
`c = (M R) x + m · 1 + e` outputs `m`. -/
theorem bogdanovLee_decrypt_encrypt {F : Type*} [Field F] {n r : ℕ}
    {S : Finset (Fin n)} {M : Matrix (Fin n) (Fin r) F} {R : Matrix (Fin r) (Fin r) F}
    {y : Fin n → F} (hy : IsBogdanovLeeDecryptVec S M y)
    (m : F) (x : Fin r → F) {e : Fin n → F} (he : ∀ i ∈ S, e i = 0) :
    bogdanovLeeDecrypt S y (bogdanovLeeEncrypt (M * R) m x e) = m := by
  unfold bogdanovLeeDecrypt
  have h1 : ∑ i ∈ S, y i * bogdanovLeeEncrypt (M * R) m x e i =
      ∑ i ∈ S, y i * ((M *ᵥ (R *ᵥ x)) i) + m * ∑ i ∈ S, y i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [bogdanovLeeEncrypt, Pi.add_apply, he i hi, add_zero, ← Matrix.mulVec_mulVec]
    ring
  rw [h1, hy.2.2, mul_one]
  have hzero : ∑ i ∈ S, y i * (M *ᵥ (R *ᵥ x)) i = 0 := by
    calc
      ∑ i ∈ S, y i * (M *ᵥ (R *ᵥ x)) i
          = ∑ i ∈ S, ∑ j : Fin r, (y i * M i j) * (R *ᵥ x) j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ = ∑ j : Fin r, (∑ i ∈ S, y i * M i j) * (R *ᵥ x) j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
      _ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hj := congr_fun hy.2.1 j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row,
              Pi.zero_apply] at hj
            rw [hj, zero_mul]
  rw [hzero, zero_add]

/-- Additive homomorphic correctness (`main.tex:454`): summing two ciphertexts adds their
messages, randomness vectors, and error vectors, and decrypts to `m₁ + m₂` when errors vanish
on `S`. -/
theorem bogdanovLee_evalAdd_correct {F : Type*} [Field F] {n r : ℕ}
    {S : Finset (Fin n)} {M : Matrix (Fin n) (Fin r) F} {R : Matrix (Fin r) (Fin r) F}
    {y : Fin n → F} (hy : IsBogdanovLeeDecryptVec S M y)
    (m₁ m₂ : F) (x₁ x₂ : Fin r → F) {e₁ e₂ : Fin n → F}
    (he₁ : ∀ i ∈ S, e₁ i = 0) (he₂ : ∀ i ∈ S, e₂ i = 0) :
    bogdanovLeeEncrypt (M * R) m₁ x₁ e₁ + bogdanovLeeEncrypt (M * R) m₂ x₂ e₂ =
      bogdanovLeeEncrypt (M * R) (m₁ + m₂) (x₁ + x₂) (e₁ + e₂) ∧
    bogdanovLeeDecrypt S y
      (bogdanovLeeEncrypt (M * R) m₁ x₁ e₁ + bogdanovLeeEncrypt (M * R) m₂ x₂ e₂) = m₁ + m₂ := by
  have heq : bogdanovLeeEncrypt (M * R) m₁ x₁ e₁ + bogdanovLeeEncrypt (M * R) m₂ x₂ e₂ =
      bogdanovLeeEncrypt (M * R) (m₁ + m₂) (x₁ + x₂) (e₁ + e₂) := by
    ext i
    simp only [bogdanovLeeEncrypt, Pi.add_apply, Matrix.mulVec_add]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact bogdanovLee_decrypt_encrypt hy (m₁ + m₂) (x₁ + x₂) fun i hi ↦ by
    simp [he₁ i hi, he₂ i hi]

/-- Sharp multiplicative homomorphic correctness (`main.tex:456`, repaired with degree-`2t` dual
decryption vector): whenever `y` solves `IsVandermondeDecryptVec S (2 * t) a y` (which exists
whenever `2 * t + 1 ≤ S.card` and `a` is injective) and `e₁, e₂` vanish on `S`, decrypting
`c₁ ⊙ c₂` with `y` recovers `m₁ * m₂`. -/
theorem bogdanovLee_evalMult_correct {F : Type*} [Field F] {n r t : ℕ}
    {S : Finset (Fin n)} {a y : Fin n → F}
    (hy : IsVandermondeDecryptVec S (2 * t) a y)
    (R : Matrix (Fin r) (Fin r) F)
    (m₁ m₂ : F) (x₁ x₂ : Fin r → F) {e₁ e₂ : Fin n → F}
    (he₁ : ∀ i ∈ S, e₁ i = 0) (he₂ : ∀ i ∈ S, e₂ i = 0) :
    let M := bogdanovLeeM (r := r) S t a
    bogdanovLeeDecrypt S y
      (hadamardProd (bogdanovLeeEncrypt (M * R) m₁ x₁ e₁)
        (bogdanovLeeEncrypt (M * R) m₂ x₂ e₂)) = m₁ * m₂ := by
  intro M
  let u : Fin r → F := R *ᵥ x₁
  let v : Fin r → F := R *ᵥ x₂
  have hc₁ : ∀ i ∈ S, bogdanovLeeEncrypt (M * R) m₁ x₁ e₁ i =
      m₁ + ∑ j : Fin r, (if j.1 < t then u j * a i ^ (j.1 + 1) else 0) := by
    intro i hi
    simp only [bogdanovLeeEncrypt, Pi.add_apply, he₁ i hi, add_zero, ← Matrix.mulVec_mulVec]
    rw [add_comm]
    congr 1
    simp only [Matrix.mulVec, dotProduct, M, bogdanovLeeM_apply, u]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjt : j.1 < t
    · have hnot : ¬ t ≤ j.1 := by omega
      simp [hi, hjt, hnot, mul_comm]
    · have hge : t ≤ j.1 := Nat.le_of_not_lt hjt
      simp [hi, hge]
  have hc₂ : ∀ i ∈ S, bogdanovLeeEncrypt (M * R) m₂ x₂ e₂ i =
      m₂ + ∑ k : Fin r, (if k.1 < t then v k * a i ^ (k.1 + 1) else 0) := by
    intro i hi
    simp only [bogdanovLeeEncrypt, Pi.add_apply, he₂ i hi, add_zero, ← Matrix.mulVec_mulVec]
    rw [add_comm]
    congr 1
    simp only [Matrix.mulVec, dotProduct, M, bogdanovLeeM_apply, v]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkt : k.1 < t
    · have hnot : ¬ t ≤ k.1 := by omega
      simp [hi, hkt, hnot, mul_comm]
    · have hge : t ≤ k.1 := Nat.le_of_not_lt hkt
      simp [hi, hge]
  have hterm1 : ∀ (j : Fin r), (∑ i ∈ S, y i *
      (if j.1 < t then u j * a i ^ (j.1 + 1) else 0)) = 0 := by
    intro j
    by_cases hjt : j.1 < t
    · simp only [hjt, ↓reduceIte]
      have hfactor : ∑ i ∈ S, y i * (u j * a i ^ (j.1 + 1)) =
          u j * ∑ i ∈ S, y i * a i ^ (j.1 + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor, hy.2.2 (j.1 + 1) (by omega) (by omega), mul_zero]
    · simp [hjt]
  have hterm2 : ∀ (k : Fin r), (∑ i ∈ S, y i *
      (if k.1 < t then v k * a i ^ (k.1 + 1) else 0)) = 0 := by
    intro k
    by_cases hkt : k.1 < t
    · simp only [hkt, ↓reduceIte]
      have hfactor : ∑ i ∈ S, y i * (v k * a i ^ (k.1 + 1)) =
          v k * ∑ i ∈ S, y i * a i ^ (k.1 + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor, hy.2.2 (k.1 + 1) (by omega) (by omega), mul_zero]
    · simp [hkt]
  have hterm3 : ∀ (j k : Fin r),
      (∑ i ∈ S, y i *
        ((if j.1 < t then u j * a i ^ (j.1 + 1) else 0) *
          (if k.1 < t then v k * a i ^ (k.1 + 1) else 0))) = 0 := by
    intro j k
    by_cases hjt : j.1 < t
    · by_cases hkt : k.1 < t
      · simp only [hjt, hkt, ↓reduceIte]
        have hfactor : ∑ i ∈ S, y i * (u j * a i ^ (j.1 + 1) * (v k * a i ^ (k.1 + 1))) =
            (u j * v k) * ∑ i ∈ S, y i * a i ^ (j.1 + k.1 + 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpow : a i ^ (j.1 + 1) * a i ^ (k.1 + 1) = a i ^ (j.1 + k.1 + 2) := by
            rw [← pow_add]
            congr 1; omega
          calc
            y i * (u j * a i ^ (j.1 + 1) * (v k * a i ^ (k.1 + 1)))
                = (u j * v k) * (y i * (a i ^ (j.1 + 1) * a i ^ (k.1 + 1))) := by ring
            _ = (u j * v k) * (y i * a i ^ (j.1 + k.1 + 2)) := by rw [hpow]
        rw [hfactor, hy.2.2 (j.1 + k.1 + 2) (by omega) (by omega), mul_zero]
      · simp [hkt]
    · simp [hjt]
  unfold bogdanovLeeDecrypt
  have hexpand : ∑ i ∈ S, y i * hadamardProd (bogdanovLeeEncrypt (M * R) m₁ x₁ e₁)
        (bogdanovLeeEncrypt (M * R) m₂ x₂ e₂) i =
      (m₁ * m₂) * (∑ i ∈ S, y i) +
      m₁ * (∑ k : Fin r, ∑ i ∈ S, y i * (if k.1 < t then v k * a i ^ (k.1 + 1) else 0)) +
      m₂ * (∑ j : Fin r, ∑ i ∈ S, y i * (if j.1 < t then u j * a i ^ (j.1 + 1) else 0)) +
      ∑ j : Fin r, ∑ k : Fin r, ∑ i ∈ S, y i *
        ((if j.1 < t then u j * a i ^ (j.1 + 1) else 0) *
          (if k.1 < t then v k * a i ^ (k.1 + 1) else 0)) := by
    have hstep1 : ∑ i ∈ S, y i * hadamardProd (bogdanovLeeEncrypt (M * R) m₁ x₁ e₁)
          (bogdanovLeeEncrypt (M * R) m₂ x₂ e₂) i =
        ∑ i ∈ S, (y i * (m₁ * m₂) +
          y i * (m₁ * ∑ k : Fin r, if k.1 < t then v k * a i ^ (k.1 + 1) else 0) +
          y i * (m₂ * ∑ j : Fin r, if j.1 < t then u j * a i ^ (j.1 + 1) else 0) +
          y i * ((∑ j : Fin r, if j.1 < t then u j * a i ^ (j.1 + 1) else 0) *
            (∑ k : Fin r, if k.1 < t then v k * a i ^ (k.1 + 1) else 0))) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [hadamardProd_apply, hc₁ i hi, hc₂ i hi]
      ring
    rw [hstep1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        · calc
            ∑ i ∈ S, y i * (m₁ * ∑ k : Fin r, if k.1 < t then v k * a i ^ (k.1 + 1) else 0)
                = ∑ i ∈ S, ∑ k : Fin r, m₁ *
                    (y i * if k.1 < t then v k * a i ^ (k.1 + 1) else 0) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ = ∑ k : Fin r, m₁ *
                  ∑ i ∈ S, y i * (if k.1 < t then v k * a i ^ (k.1 + 1) else 0) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
            _ = m₁ * ∑ k : Fin r,
                  ∑ i ∈ S, y i * (if k.1 < t then v k * a i ^ (k.1 + 1) else 0) :=
                  (Finset.mul_sum _ _ _).symm
      · calc
          ∑ i ∈ S, y i * (m₂ * ∑ j : Fin r, if j.1 < t then u j * a i ^ (j.1 + 1) else 0)
              = ∑ i ∈ S, ∑ j : Fin r, m₂ *
                  (y i * if j.1 < t then u j * a i ^ (j.1 + 1) else 0) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin r, m₂ *
                ∑ i ∈ S, y i * (if j.1 < t then u j * a i ^ (j.1 + 1) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
          _ = m₂ * ∑ j : Fin r,
                ∑ i ∈ S, y i * (if j.1 < t then u j * a i ^ (j.1 + 1) else 0) :=
                (Finset.mul_sum _ _ _).symm
    · calc
        ∑ i ∈ S, y i * ((∑ j : Fin r, if j.1 < t then u j * a i ^ (j.1 + 1) else 0) *
            (∑ k : Fin r, if k.1 < t then v k * a i ^ (k.1 + 1) else 0))
            = ∑ i ∈ S, ∑ j : Fin r, ∑ k : Fin r, y i *
                ((if j.1 < t then u j * a i ^ (j.1 + 1) else 0) *
                  (if k.1 < t then v k * a i ^ (k.1 + 1) else 0)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ j : Fin r, ∑ k : Fin r, ∑ i ∈ S, y i *
              ((if j.1 < t then u j * a i ^ (j.1 + 1) else 0) *
                (if k.1 < t then v k * a i ^ (k.1 + 1) else 0)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hexpand, hy.2.1, mul_one]
  simp only [hterm1, hterm2, hterm3, Finset.sum_const_zero, mul_zero, add_zero]

/-- Counterexample documenting `main.tex:446–456`: a solution `y` to system \eqref{sistemabogdanov}
alone (canceling only up to degree `s / 3 = 1`) does NOT decrypt the Hadamard product `c₁ ⊙ c₂`
to `m₁ * m₂` even with zero noise. Over `ZMod 5` (`n = 3, s = 3, t = 1, r = 1`, `a = (1, 2, 3)`),
`y = (2, 4, 0)` solves \eqref{sistemabogdanov}, yet decrypts `(c₁ ⊙ c₂)` for `m₁ = m₂ = 0` to
`3 ≠ 0`. -/
theorem bogdanovLee_evalMult_degree_t_counterexample :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let S : Finset (Fin 3) := Finset.univ
    let a : Fin 3 → ZMod 5 := ![1, 2, 3]
    let M : Matrix (Fin 3) (Fin 1) (ZMod 5) := bogdanovLeeM S 1 a
    let R : Matrix (Fin 1) (Fin 1) (ZMod 5) := 1
    let y : Fin 3 → ZMod 5 := ![2, 4, 0]
    let c₁ := bogdanovLeeEncrypt (M * R) 0 (fun _ ↦ 1) 0
    let c₂ := bogdanovLeeEncrypt (M * R) 0 (fun _ ↦ 1) 0
    Function.Injective a ∧ R.det = 1 ∧ IsBogdanovLeeDecryptVec S M y ∧
      bogdanovLeeDecrypt S y (hadamardProd c₁ c₂) ≠ (0 : ZMod 5) * 0 := by
  intro _ S a M R y c₁ c₂
  refine ⟨?_, Matrix.det_one, ⟨fun _ hi ↦ absurd (Finset.mem_univ _) hi, ?_, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  · ext j
    fin_cases j
    change ∑ i : Fin 3, y i * M i 0 = 0
    rw [Fin.sum_univ_three]
    decide
  · change ∑ i : Fin 3, y i = 1
    rw [Fin.sum_univ_three]
    decide
  · have hval : bogdanovLeeDecrypt S y (hadamardProd c₁ c₂) = (3 : ZMod 5) := by
      change ∑ i : Fin 3, y i * (c₁ i * c₂ i) = 3
      rw [Fin.sum_univ_three]
      decide
    rw [hval, zero_mul]
    decide

end BogdanovLeeCore

/-! ### Attack System \eqref{sistemaattacco} and Security Conjecture (`main.tex:460–476`) -/

section BogdanovLeeSecurity

/-- Attack linear system \eqref{sistemaattacco} (`main.tex:464–466`):
`∑_{i ∈ [n]} y_i A_i = 0` and `∑_{i ∈ [n]} y_i = 1`. -/
def IsBogdanovLeeAttackSol {F : Type*} [Field F] {n r : ℕ}
    (A : Matrix (Fin n) (Fin r) F) (y : Fin n → F) : Prop :=
  (∑ i : Fin n, y i • A.row i = 0) ∧ (∑ i : Fin n, y i = 1)

/-- The solution set of \eqref{sistemaattacco} is identical for `P = M * R` (`det R = 1`) and
for `M` (`main.tex:467`). -/
theorem bogdanovLee_attack_system_equiv {F : Type*} [Field F] {n r : ℕ}
    (M : Matrix (Fin n) (Fin r) F) {R : Matrix (Fin r) (Fin r) F} (hR : R.det = 1)
    (y : Fin n → F) :
    IsBogdanovLeeAttackSol (M * R) y ↔ IsBogdanovLeeAttackSol M y := by
  have hunit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr (by rw [hR]; exact isUnit_one)
  rcases hunit with ⟨U, rfl⟩
  have hmul : ∀ A : Matrix (Fin n) (Fin r) F,
      (∑ i : Fin n, y i • A.row i) = y ᵥ* A := by
    intro A; ext j
    simp [vecMul, dotProduct, Matrix.row, Finset.sum_apply, smul_eq_mul]
  unfold IsBogdanovLeeAttackSol
  rw [hmul, hmul]
  constructor
  · rintro ⟨hMR, hsum⟩
    refine ⟨?_, hsum⟩
    have h1 := congrArg (· ᵥ* U.inv) hMR
    simpa [Matrix.vecMul_vecMul, Units.val_inv_eq_inv_val] using h1
  · rintro ⟨hM, hsum⟩
    refine ⟨?_, hsum⟩
    rw [← Matrix.vecMul_vecMul, hM, Matrix.zero_vecMul]

/-- Every solution of \eqref{sistemabogdanov} (extended by `0` outside `S`) is a solution of
\eqref{sistemaattacco} (`main.tex:467`). -/
theorem bogdanovLee_decrypt_sol_mem_attack {F : Type*} [Field F] {n r : ℕ}
    {S : Finset (Fin n)} {M : Matrix (Fin n) (Fin r) F} {R : Matrix (Fin r) (Fin r) F}
    (hR : R.det = 1) {y : Fin n → F} (hy : IsBogdanovLeeDecryptVec S M y) :
    IsBogdanovLeeAttackSol (M * R) y := by
  rw [bogdanovLee_attack_system_equiv M hR]
  refine ⟨?_, ?_⟩
  · have hsub : ∑ i : Fin n, y i • M.row i = ∑ i ∈ S, y i • M.row i := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
      simp [hy.1 i hi]
    rw [hsub, hy.2.1]
  · have hsub : ∑ i : Fin n, y i = ∑ i ∈ S, y i := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
      exact hy.1 i hi
    rw [hsub, hy.2.2]

/-- Non-uniqueness of \eqref{sistemaattacco} when `r + 1 < n` (`main.tex:467`): if
\eqref{sistemaattacco} admits a solution `y₀`, then it admits a distinct solution `y₁ ≠ y₀`. -/
theorem bogdanovLee_attack_system_nonunique {F : Type*} [Field F] {n r : ℕ}
    (P : Matrix (Fin n) (Fin r) F) (hdim : r + 1 < n)
    {y₀ : Fin n → F} (hy₀ : IsBogdanovLeeAttackSol P y₀) :
    ∃ y₁ : Fin n → F, y₁ ≠ y₀ ∧ IsBogdanovLeeAttackSol P y₁ := by
  let L : (Fin n → F) →ₗ[F] (Fin r → F) × F :=
    { toFun := fun v ↦ (∑ i : Fin n, v i • P.row i, ∑ i : Fin n, v i)
      map_add' := fun v w ↦ by
        ext
        · simp [add_smul, Finset.sum_add_distrib]
        · simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext
        · simp [mul_smul, Finset.smul_sum]
        · simp [Finset.mul_sum] }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank F (Fin n → F) ≤ Module.finrank F ((Fin r → F) × F) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self] at hle
    omega
  obtain ⟨z, hz_ker, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hz_ker
  have hz_row : ∑ i : Fin n, z i • P.row i = 0 := congrArg Prod.fst hz_ker
  have hz_sum : ∑ i : Fin n, z i = 0 := congrArg Prod.snd hz_ker
  refine ⟨y₀ + z, ?_, ?_, ?_⟩
  · intro heq
    apply hz_ne
    have h1 := congrArg (· - y₀) heq
    simpa using h1
  · simp [add_smul, Finset.sum_add_distrib, hy₀.1, hz_row]
  · simp [Finset.sum_add_distrib, hy₀.2, hz_sum]

/-- Parameter schedule of the Bogdanov–Lee security conjecture (`main.tex:471–473`):
for `α ∈ (0, 1/4]`, `r = ⌊n^(1 - α/8)⌋`, `η = 1 / n^(1 - α/4)`, `s = ⌊n^(α/4)⌋`,
and `q ≥ 2^(n^α)`. -/
structure BogdanovLeeParamSchedule (α : ℝ) where
  /-- Code dimension parameter `r(n)`. -/
  r : ℕ → ℕ
  /-- Subset size parameter `s(n)`. -/
  s : ℕ → ℕ
  /-- Field order `q(n)`. -/
  q : ℕ → ℕ
  /-- Error sparsity probability `η(n)`. -/
  η : ℕ → ℝ
  /-- `r(n) = ⌊n^(1 - α/8)⌋`. -/
  r_eq : ∀ n : ℕ, r n = Nat.floor ((n : ℝ) ^ (1 - α / 8))
  /-- `s(n) = ⌊n^(α/4)⌋`. -/
  s_eq : ∀ n : ℕ, s n = Nat.floor ((n : ℝ) ^ (α / 4))
  /-- `η(n) = 1 / n^(1 - α/4)`. -/
  η_eq : ∀ n : ℕ, η n = 1 / (n : ℝ) ^ (1 - α / 4)
  /-- `q(n) ≥ 2^(n^α)`. -/
  q_ge : ∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) ^ α) ≤ (q n : ℝ)

/-- Formal statement of the Bogdanov–Lee security conjecture (`main.tex:471–473`) as a `Prop`
(not an axiom; as noted at `main.tex:475–476`, this conjecture was subsequently refuted by
Gauthier–Otmani–Tillich 2012). Stated in terms of `Cslib.Crypto.Encryption.advantage` for a
family of encryption schemes `(keyGen, encrypt)` instantiated at the Bogdanov–Lee parameters. -/
def BogdanovLeeSecurityConjecture
    (keyGen : ∀ (α : ℝ), BogdanovLeeParamSchedule α → ℕ → Cslib.ProbComp (List Bool × List Bool))
    (encrypt : ∀ (α : ℝ), BogdanovLeeParamSchedule α → ℕ → List Bool → List Bool →
      Cslib.ProbComp (List Bool)) : Prop :=
  ∀ (α : ℝ), 0 < α → α ≤ 1 / 4 → ∀ (sched : BogdanovLeeParamSchedule α),
    ∃ γ : ℝ, 0 < γ ∧
      ∀ (A : Cslib.Crypto.Encryption.WordAdversary), A.IsPPT →
        ∃ N : ℕ, ∀ n ≥ N,
          (Cslib.Crypto.Encryption.advantage
            (Cslib.Crypto.Encryption.game (keyGen α sched) (encrypt α sched) A) n : ℝ) ≤
            (2 : ℝ) ^ (-(n : ℝ) ^ γ)

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate witness for Bogdanov–Lee's scheme over `ZMod 11` with `n = 6`, `r = 3`,
`S = {0, 1, 2}` (`s = 3`, `t = 1`), distinct `a_i = i + 1`, and nontrivial determinant-`1` shear
matrix `R ≠ 1`: both decryption vectors (for addition and multiplication) exist, `P` and `M`
generate the same code, and \eqref{sistemaattacco} has multiple distinct solutions. -/
theorem bogdanovLee_nonvacuity_witness :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    let S : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ i.1 < 3
    let a : Fin 6 → ZMod 11 := fun i ↦ ((i.1 + 1 : ℕ) : ZMod 11)
    let M : Matrix (Fin 6) (Fin 3) (ZMod 11) := bogdanovLeeM S 1 a
    let R : Matrix (Fin 3) (Fin 3) (ZMod 11) :=
      Matrix.of fun i j ↦ if i = j then 1 else if i.1 = 0 ∧ j.1 = 1 then 1 else 0
    Function.Injective a ∧ R.det = 1 ∧ R ≠ 1 ∧ S.card = 3 ∧
      (M * R)ᵀ.generatedBy = Mᵀ.generatedBy ∧
      (∃ y : Fin 6 → ZMod 11, IsVandermondeDecryptVec S 2 a y ∧
        IsBogdanovLeeDecryptVec S M y ∧
        ∃ y₁ : Fin 6 → ZMod 11, y₁ ≠ y ∧ IsBogdanovLeeAttackSol (M * R) y₁) := by
  intro _ S a M R
  have ha : Function.Injective a := by
    intro i j hij
    have hi : i.1 + 1 < 11 := by omega
    have hj : j.1 + 1 < 11 := by omega
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext (by omega)
  have hRdet : R.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [R]
  have hRne : R ≠ 1 := by
    intro h1
    have h01 := congr_fun (congr_fun h1 0) 1
    simp [R] at h01
  have hScard : S.card = 3 := by decide
  obtain ⟨y, hy2⟩ := exists_vandermondeDecryptVec (d := 2) ha (by rw [hScard])
  have hy1 : IsVandermondeDecryptVec S 1 a y :=
    ⟨hy2.1, hy2.2.1, fun k hk1 hkle ↦ hy2.2.2 k hk1 (by omega)⟩
  have hydec : IsBogdanovLeeDecryptVec S M y := isVandermondeDecryptVec_implies_decryptVec hy1
  have hyatt : IsBogdanovLeeAttackSol (M * R) y := bogdanovLee_decrypt_sol_mem_attack hRdet hydec
  obtain ⟨y₁, hy₁ne, hy₁att⟩ := bogdanovLee_attack_system_nonunique (M * R) (by omega) hyatt
  exact ⟨ha, hRdet, hRne, hScard, bogdanovLee_public_code_eq M hRdet,
    ⟨y, hy2, hydec, y₁, hy₁ne, hy₁att⟩⟩

end BogdanovLeeSecurity

end Papers.arxiv_2509_13788
