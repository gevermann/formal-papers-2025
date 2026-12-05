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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2509_13788.DowerahKrishnaswamy

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The BFV Fully Homomorphic Encryption Scheme

Formalizes Section 4.3 of Giovanni Giuseppe Grimaldi,
*"Homomorphic encryption schemes based on coding theory and polynomials"* (`arXiv:2509.13788`,
`main.tex`, lines 627–698):

## Main definitions

* `Papers.arxiv_2509_13788.cyclotomicPoly`, `Papers.arxiv_2509_13788.BFVRing`,
  `Papers.arxiv_2509_13788.BFVRingMod`, `Papers.arxiv_2509_13788.ringModMap`,
  `Papers.arxiv_2509_13788.ringBasis`, `Papers.arxiv_2509_13788.ringCoeffs`,
  `Papers.arxiv_2509_13788.ringOfCoeffs`, `Papers.arxiv_2509_13788.ringLiftCentered`,
  `Papers.arxiv_2509_13788.ringLiftNonneg`, `Papers.arxiv_2509_13788.ringRoundDiv`:
  negacyclic polynomial rings `R = ℤ[x]/(x^n + 1)` and `R_q = ℤ_q[x]/(x^n + 1)`, canonical
  coefficient extraction, centered/nonnegative modular lifting, and coefficient-wise rounding
  (`main.tex:630–632`, also shared by Section 4.4).
* `Papers.arxiv_2509_13788.bfvDelta`, `Papers.arxiv_2509_13788.BFVPublicKey`,
  `Papers.arxiv_2509_13788.BFVCiphertext`, `Papers.arxiv_2509_13788.bfvPublicKey`,
  `Papers.arxiv_2509_13788.bfvEncrypt`, `Papers.arxiv_2509_13788.bfvEvalAt`,
  `Papers.arxiv_2509_13788.bfvDecrypt`, `Papers.arxiv_2509_13788.bfvDecryptNonneg`,
  `Papers.arxiv_2509_13788.bfvEvalAdd`, `Papers.arxiv_2509_13788.bfvRlk`,
  `Papers.arxiv_2509_13788.bfvEvalMult`: BFV key generation, encryption, decryption,
  homomorphic addition, relinearization key, and homomorphic multiplication (`main.tex:632–685`).
* `Papers.arxiv_2509_13788.BFVSecurityParams`, `Papers.arxiv_2509_13788.bfvAlpha`,
  `Papers.arxiv_2509_13788.bfvLindnerPeikertCondition`: Lindner–Peikert IND-CPA parameter
  inequality (`main.tex:688–697`).

## Main results

* `Papers.arxiv_2509_13788.bfv_ct_eval_eq`,
  `Papers.arxiv_2509_13788.bfv_decrypt_encrypt_of_dvd`,
  `Papers.arxiv_2509_13788.bfv_decryptNonneg_encrypt_of_dvd`,
  `Papers.arxiv_2509_13788.bfv_decrypt_encrypt_centered`,
  `Papers.arxiv_2509_13788.bfv_evalAdd_encrypt_eq`,
  `Papers.arxiv_2509_13788.bfv_evalAdd_correct_of_dvd`,
  `Papers.arxiv_2509_13788.bfv_ct_mul_poly_eq`,
  `Papers.arxiv_2509_13788.bfv_rlk_eval_eq`,
  `Papers.arxiv_2509_13788.bfv_relinearize_scaled_error`,
  `Papers.arxiv_2509_13788.bfv_evalMult_scaled_invariant_of_dvd`,
  `Papers.arxiv_2509_13788.bfv_evalMult_correct_of_dvd`.
* Counterexample for literal nonnegative `mod q` decryption (`main.tex:650`) when `p ∤ q`:
  `Papers.arxiv_2509_13788.bfv_decrypt_nonneg_mod_counterexample`.
* Non-vacuity witnesses: `Papers.arxiv_2509_13788.bfv_nonvacuity_witness`,
  `Papers.arxiv_2509_13788.bfv_lindnerPeikert_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13788

open Finset Polynomial

/-! ### Negacyclic Rings `R = ℤ[x]/(x^n + 1)` and `R_q = ℤ_q[x]/(x^n + 1)` (`main.tex:632`) -/

section NegacyclicRing

/-- The negacyclic modulus polynomial `x^n + 1` over a commutative ring `R` (`main.tex:632`). -/
def cyclotomicPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  Polynomial.X ^ n + 1

/-- Unfolding lemma for `cyclotomicPoly`. -/
theorem cyclotomicPoly_eq (R : Type*) [CommRing R] (n : ℕ) :
    cyclotomicPoly R n = Polynomial.X ^ n + 1 := by
  rfl

/-- `x^n + 1` is monic whenever `0 < n`. -/
theorem cyclotomicPoly_monic {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) :
    (cyclotomicPoly R n).Monic := by
  nontriviality R
  unfold cyclotomicPoly
  have hlt : (1 : R[X]).degree < (Polynomial.X ^ n : R[X]).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]
    exact_mod_cast hn
  exact (Polynomial.monic_X_pow n).add_of_left hlt

/-- `natDegree (x^n + 1) = n` over any nontrivial commutative ring when `0 < n`. -/
theorem cyclotomicPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    (cyclotomicPoly R n).natDegree = n := by
  unfold cyclotomicPoly
  have hlt : (1 : R[X]).natDegree < (Polynomial.X ^ n : R[X]).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
    exact hn
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- Mapping `cyclotomicPoly` along a ring homomorphism preserves `x^n + 1`. -/
theorem cyclotomicPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (cyclotomicPoly R n).map f = cyclotomicPoly S n := by
  simp [cyclotomicPoly]

/-- Integer negacyclic quotient ring `R = ℤ[x]/(x^n + 1)` (`main.tex:632`). -/
abbrev BFVRing (n : ℕ) : Type :=
  AdjoinRoot (cyclotomicPoly ℤ n)

/-- Modular negacyclic quotient ring `R_q = (ZMod q)[x]/(x^n + 1)` (`main.tex:632`). -/
abbrev BFVRingMod (q n : ℕ) : Type :=
  AdjoinRoot (cyclotomicPoly (ZMod q) n)

/-- Canonical reduction homomorphism `R = ℤ[x]/(x^n + 1) →+* R_q = ℤ_q[x]/(x^n + 1)`. -/
def ringModMap (q n : ℕ) : BFVRing n →+* BFVRingMod q n :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (cyclotomicPoly (ZMod q) n)).comp (Int.castRingHom (ZMod q)))
    (AdjoinRoot.root (cyclotomicPoly (ZMod q) n))
    (by
      rw [← Polynomial.eval₂_map, cyclotomicPoly_map]
      exact AdjoinRoot.eval₂_root (cyclotomicPoly (ZMod q) n))

/-- `ringModMap` sends constant integers to their classes in `ZMod q`. -/
theorem ringModMap_of (q n : ℕ) (a : ℤ) :
    ringModMap q n (AdjoinRoot.of (cyclotomicPoly ℤ n) a) =
      AdjoinRoot.of (cyclotomicPoly (ZMod q) n) (a : ZMod q) :=
  AdjoinRoot.lift_of _

/-- `ringModMap` sends the adjoined root `x` to the adjoined root `x`. -/
@[simp]
theorem ringModMap_root (q n : ℕ) :
    ringModMap q n (AdjoinRoot.root (cyclotomicPoly ℤ n)) =
      AdjoinRoot.root (cyclotomicPoly (ZMod q) n) :=
  AdjoinRoot.lift_root _

/-- Power basis `1, x, …, x^(n - 1)` of `AdjoinRoot (x^n + 1)` over `R` for `0 < n`. -/
def ringBasis {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    Module.Basis (Fin n) R (AdjoinRoot (cyclotomicPoly R n)) :=
  (AdjoinRoot.powerBasis' (cyclotomicPoly_monic (R := R) hn)).basis.reindex
    (finCongr (cyclotomicPoly_natDegree (R := R) hn))

/-- The `i`-th power basis element of `ringBasis hn` is `root ^ i`. -/
@[simp]
theorem ringBasis_apply {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ringBasis (R := R) hn i = AdjoinRoot.root (cyclotomicPoly R n) ^ (i : ℕ) := by
  simp only [ringBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen]
  rfl

/-- Coordinate extraction `AdjoinRoot (x^n + 1) → (Fin n → R)` in the power basis
`1, …, x^(n - 1)`. -/
def ringCoeffs {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    (x : AdjoinRoot (cyclotomicPoly R n)) : Fin n → R :=
  fun i ↦ (ringBasis (R := R) hn).repr x i

/-- Reconstruction of an element of `AdjoinRoot (x^n + 1)` from its coefficient vector
`v : Fin n → R`. -/
def ringOfCoeffs {R : Type*} [CommRing R] {n : ℕ} (_hn : 0 < n) (v : Fin n → R) :
    AdjoinRoot (cyclotomicPoly R n) :=
  ∑ i : Fin n, AdjoinRoot.of (cyclotomicPoly R n) (v i) *
    AdjoinRoot.root (cyclotomicPoly R n) ^ (i : ℕ)

/-- `ringOfCoeffs` equals the linear combination of `ringBasis` elements. -/
theorem ringOfCoeffs_eq_sum_smul {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    (v : Fin n → R) :
    ringOfCoeffs (R := R) hn v = ∑ i : Fin n, v i • ringBasis (R := R) hn i := by
  unfold ringOfCoeffs
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ringBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- `ringCoeffs` is a left inverse to `ringOfCoeffs`. -/
@[simp]
theorem ringCoeffs_ringOfCoeffs {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    (v : Fin n → R) :
    ringCoeffs (R := R) hn (ringOfCoeffs (R := R) hn v) = v := by
  ext i
  rw [ringCoeffs, ringOfCoeffs_eq_sum_smul, map_sum]
  change (Finsupp.applyAddHom i) (∑ j : Fin n, (ringBasis hn).repr (v j • ringBasis hn j)) = v i
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- `ringOfCoeffs` is a left inverse to `ringCoeffs`. -/
@[simp]
theorem ringOfCoeffs_ringCoeffs {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    (x : AdjoinRoot (cyclotomicPoly R n)) :
    ringOfCoeffs (R := R) hn (ringCoeffs (R := R) hn x) = x := by
  rw [ringOfCoeffs_eq_sum_smul]
  exact (ringBasis (R := R) hn).sum_repr x

/-- `ringCoeffs` is injective. -/
theorem ringCoeffs_injective {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    Function.Injective (ringCoeffs (R := R) hn) := fun x y h ↦ by
  rw [← ringOfCoeffs_ringCoeffs hn x, ← ringOfCoeffs_ringCoeffs hn y, h]

/-- `ringCoeffs` preserves `0`. -/
@[simp]
theorem ringCoeffs_zero {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    ringCoeffs (R := R) hn 0 = 0 := by
  ext i; simp [ringCoeffs]

/-- `ringCoeffs` preserves addition. -/
@[simp]
theorem ringCoeffs_add {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    (x y : AdjoinRoot (cyclotomicPoly R n)) :
    ringCoeffs (R := R) hn (x + y) = ringCoeffs (R := R) hn x + ringCoeffs (R := R) hn y := by
  ext i; simp [ringCoeffs]

/-- `ringCoeffs` preserves subtraction. -/
@[simp]
theorem ringCoeffs_sub {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    (x y : AdjoinRoot (cyclotomicPoly R n)) :
    ringCoeffs (R := R) hn (x - y) = ringCoeffs (R := R) hn x - ringCoeffs (R := R) hn y := by
  ext i; simp [ringCoeffs]

/-- `ringCoeffs` preserves negation. -/
@[simp]
theorem ringCoeffs_neg {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    (x : AdjoinRoot (cyclotomicPoly R n)) :
    ringCoeffs (R := R) hn (-x) = -ringCoeffs (R := R) hn x := by
  ext i; simp [ringCoeffs]

/-- `ringCoeffs` preserves scalar multiplication. -/
@[simp]
theorem ringCoeffs_smul {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    (a : R) (x : AdjoinRoot (cyclotomicPoly R n)) :
    ringCoeffs (R := R) hn (a • x) = a • ringCoeffs (R := R) hn x := by
  ext i; simp [ringCoeffs]

/-- `ringCoeffs` preserves multiplication by an integer cast. -/
@[simp]
theorem ringCoeffs_intCast_mul {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    (c : ℤ) (x : AdjoinRoot (cyclotomicPoly R n)) (i : Fin n) :
    ringCoeffs (R := R) hn ((c : AdjoinRoot (cyclotomicPoly R n)) * x) i =
      (c : R) * ringCoeffs (R := R) hn x i := by
  have hsmul : (c : AdjoinRoot (cyclotomicPoly R n)) * x = (c : R) • x := by
    rw [Algebra.smul_def, map_intCast]
  rw [hsmul, ringCoeffs_smul, Pi.smul_apply, smul_eq_mul]

/-- `ringModMap q n` reduces every power-basis coefficient modulo `q`. -/
theorem ringCoeffs_ringModMap {q n : ℕ} [Fact (1 < q)] (hn : 0 < n) (x : BFVRing n) (i : Fin n) :
    ringCoeffs (R := ZMod q) hn (ringModMap q n x) i =
      (ringCoeffs (R := ℤ) hn x i : ZMod q) := by
  have hx : ringModMap q n x =
      ringOfCoeffs (R := ZMod q) hn (fun j ↦ (ringCoeffs (R := ℤ) hn x j : ZMod q)) := by
    conv_lhs => rw [← ringOfCoeffs_ringCoeffs hn x]
    unfold ringOfCoeffs
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ringModMap_of, map_pow, ringModMap_root]
  rw [hx, ringCoeffs_ringOfCoeffs]

/-- Centered lift `R_q → R` sending each coefficient `z ∈ ZMod q` to its centered representative
in `(-q/2, q/2]`. -/
def ringLiftCentered {q n : ℕ} [Fact (1 < q)] (hn : 0 < n) (x : BFVRingMod q n) : BFVRing n :=
  ringOfCoeffs (R := ℤ) hn fun i ↦ centeredMod (q : ℤ) ((ringCoeffs (R := ZMod q) hn x i).val : ℤ)

/-- Nonnegative lift `R_q → R` sending each coefficient `z ∈ ZMod q` to `z.val ∈ [0, q)`. -/
def ringLiftNonneg {q n : ℕ} [Fact (1 < q)] (hn : 0 < n) (x : BFVRingMod q n) : BFVRing n :=
  ringOfCoeffs (R := ℤ) hn fun i ↦ ((ringCoeffs (R := ZMod q) hn x i).val : ℤ)

/-- Coefficients of `ringLiftCentered hn (ringModMap q n y)` equal `centeredMod q` of the
coefficients of `y`. -/
theorem ringCoeffs_ringLiftCentered_ringModMap {q n : ℕ} [Fact (1 < q)] (hn : 0 < n)
    (y : BFVRing n) (i : Fin n) :
    ringCoeffs (R := ℤ) hn (ringLiftCentered hn (ringModMap q n y)) i =
      centeredMod (q : ℤ) (ringCoeffs (R := ℤ) hn y i) := by
  rw [ringLiftCentered, ringCoeffs_ringOfCoeffs, ringCoeffs_ringModMap]
  refine centeredMod_eq_of_modEq ?_
  have hcast : (((ringCoeffs (R := ℤ) hn y i : ZMod q).val : ℤ) : ZMod q) =
      (ringCoeffs (R := ℤ) hn y i : ZMod q) := by
    simp
  exact (ZMod.intCast_eq_intCast_iff _ _ q).mp hcast

/-- Coefficients of `ringLiftNonneg hn (ringModMap q n y)` equal `coeff % q`. -/
theorem ringCoeffs_ringLiftNonneg_ringModMap {q n : ℕ} [Fact (1 < q)] (hn : 0 < n)
    (y : BFVRing n) (i : Fin n) :
    ringCoeffs (R := ℤ) hn (ringLiftNonneg hn (ringModMap q n y)) i =
      (ringCoeffs (R := ℤ) hn y i) % (q : ℤ) := by
  have : NeZero q := ⟨by have := Fact.out (p := 1 < q); omega⟩
  rw [ringLiftNonneg, ringCoeffs_ringOfCoeffs, ringCoeffs_ringModMap]
  have hmod : (((ringCoeffs (R := ℤ) hn y i : ZMod q).val : ℤ) : ZMod q) =
      (ringCoeffs (R := ℤ) hn y i : ZMod q) := by simp
  have hmeq : ((ringCoeffs (R := ℤ) hn y i : ZMod q).val : ℤ) ≡
      ringCoeffs (R := ℤ) hn y i [ZMOD (q : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ q).mp hmod
  have hlt : ((ringCoeffs (R := ℤ) hn y i : ZMod q).val : ℤ) < (q : ℤ) := by
    exact_mod_cast ZMod.val_lt _
  have hnn : (0 : ℤ) ≤ ((ringCoeffs (R := ℤ) hn y i : ZMod q).val : ℤ) := Int.natCast_nonneg _
  rw [← Int.emod_eq_of_lt hnn hlt]
  exact hmeq

/-- Reducing `ringLiftCentered hn x` back modulo `q` recovers `x`. -/
@[simp]
theorem ringModMap_ringLiftCentered {q n : ℕ} [Fact (1 < q)] (hn : 0 < n) (x : BFVRingMod q n) :
    ringModMap q n (ringLiftCentered hn x) = x := by
  apply ringCoeffs_injective (R := ZMod q) hn
  ext i
  rw [ringCoeffs_ringModMap, ringLiftCentered, ringCoeffs_ringOfCoeffs,
    centeredMod_intCast_zmod]
  simp

/-- Reducing `ringLiftNonneg hn x` back modulo `q` recovers `x`. -/
@[simp]
theorem ringModMap_ringLiftNonneg {q n : ℕ} [Fact (1 < q)] (hn : 0 < n) (x : BFVRingMod q n) :
    ringModMap q n (ringLiftNonneg hn x) = x := by
  apply ringCoeffs_injective (R := ZMod q) hn
  ext i
  rw [ringCoeffs_ringModMap, ringLiftNonneg, ringCoeffs_ringOfCoeffs]
  simp

/-- Coefficient-wise nearest-integer division `⌈x / D⌋` in `BFVRing n`
(`main.tex:630, 650, 673`). -/
def ringRoundDiv {n : ℕ} (hn : 0 < n) (D : ℝ) (x : BFVRing n) : BFVRing n :=
  ringOfCoeffs (R := ℤ) hn fun i ↦ roundInt (((ringCoeffs (R := ℤ) hn x i : ℤ) : ℝ) / D)

/-- Coefficients of `ringRoundDiv hn D x`. -/
@[simp]
theorem ringCoeffs_ringRoundDiv {n : ℕ} (hn : 0 < n) (D : ℝ) (x : BFVRing n) (i : Fin n) :
    ringCoeffs (R := ℤ) hn (ringRoundDiv hn D x) i =
      roundInt (((ringCoeffs (R := ℤ) hn x i : ℤ) : ℝ) / D) := by
  rw [ringRoundDiv, ringCoeffs_ringOfCoeffs]

/-- Scaled rounding residual bound: for `0 < D`, `|D * roundInt (a / D) - a| ≤ D / 2`. -/
theorem abs_mul_roundInt_div_sub_le {D : ℝ} (hD : 0 < D) (a : ℤ) :
    |D * ((roundInt ((a : ℝ) / D) : ℤ) : ℝ) - (a : ℝ)| ≤ D / 2 := by
  have h := abs_roundInt_sub_le ((a : ℝ) / D)
  have hmul := mul_le_mul_of_nonneg_left h hD.le
  have hrew : D * |((roundInt ((a : ℝ) / D) : ℤ) : ℝ) - (a : ℝ) / D| =
      |D * ((roundInt ((a : ℝ) / D) : ℤ) : ℝ) - (a : ℝ)| := by
    calc D * |((roundInt ((a : ℝ) / D) : ℤ) : ℝ) - (a : ℝ) / D|
        = |D| * |((roundInt ((a : ℝ) / D) : ℤ) : ℝ) - (a : ℝ) / D| := by rw [abs_of_pos hD]
      _ = |D * (((roundInt ((a : ℝ) / D) : ℤ) : ℝ) - (a : ℝ) / D)| := (abs_mul _ _).symm
      _ = |D * ((roundInt ((a : ℝ) / D) : ℤ) : ℝ) - (a : ℝ)| := by
          rw [mul_sub, mul_div_cancel₀ _ hD.ne']
  rw [hrew] at hmul
  linarith

end NegacyclicRing

/-! ### BFV Scheme Definitions and Exact Decryption / Homomorphic Theorems (`main.tex:632–685`) -/

section BFVScheme

/-- Scaling factor `Δ = ⌊q / p⌋` (`main.tex:632`). -/
def bfvDelta (q p : ℕ) : ℕ :=
  q / p

/-- BFV public key `pk = (-(a · s + e) mod q, a) ∈ R_q^2` (`main.tex:640`). -/
@[ext]
structure BFVPublicKey (q n : ℕ) where
  /-- First component `pk[0] = -(a · s + e) mod q`. -/
  pk0 : BFVRingMod q n
  /-- Second component `pk[1] = a`. -/
  pk1 : BFVRingMod q n

/-- BFV ciphertext `ct = (ct[0], ct[1]) ∈ R_q^2` (`main.tex:645`). -/
@[ext]
structure BFVCiphertext (q n : ℕ) where
  /-- Constant term `ct[0]`. -/
  ct0 : BFVRingMod q n
  /-- Linear term `ct[1]` multiplying the secret key `s`. -/
  ct1 : BFVRingMod q n

/-- BFV key generation for public key (`main.tex:640`):
`pk = (-(a · s + e) mod q, a)`. -/
def bfvPublicKey (q n : ℕ) (s e : BFVRing n) (a : BFVRingMod q n) : BFVPublicKey q n :=
  ⟨-(a * ringModMap q n s + ringModMap q n e), a⟩

/-- BFV encryption (`main.tex:645`):
`ct = (pk[0] · u + Δ · m + e₁ mod q, pk[1] · u + e₂ mod q)`. -/
def bfvEncrypt (q p n : ℕ) (pk : BFVPublicKey q n) (m u e₁ e₂ : BFVRing n) :
    BFVCiphertext q n :=
  ⟨pk.pk0 * ringModMap q n u + ((bfvDelta q p : ℤ) : BFVRingMod q n) * ringModMap q n m +
      ringModMap q n e₁,
    pk.pk1 * ringModMap q n u + ringModMap q n e₂⟩

/-- Linear ciphertext evaluation `ct(s) = ct[0] + s · ct[1] ∈ R_q` (`main.tex:655`). -/
def bfvEvalAt {q n : ℕ} (ct : BFVCiphertext q n) (s : BFVRing n) : BFVRingMod q n :=
  ct.ct0 + ringModMap q n s * ct.ct1

/-- BFV decryption using centered reduction modulo `q` (`main.tex:650`). -/
def bfvDecrypt {q p n : ℕ} [Fact (1 < q)] (hn : 0 < n) (s : BFVRing n) (ct : BFVCiphertext q n) :
    BFVRingMod p n :=
  ringModMap p n (ringRoundDiv hn (bfvDelta q p : ℝ) (ringLiftCentered hn (bfvEvalAt ct s)))

/-- BFV decryption using nonnegative reduction modulo `q` in `[0, q)` (literal `main.tex:650`). -/
def bfvDecryptNonneg {q p n : ℕ} [Fact (1 < q)] (hn : 0 < n) (s : BFVRing n)
    (ct : BFVCiphertext q n) : BFVRingMod p n :=
  ringModMap p n (ringRoundDiv hn (bfvDelta q p : ℝ) (ringLiftNonneg hn (bfvEvalAt ct s)))

/-- Fundamental BFV decryption-phase invariant (`main.tex:645–655`):
evaluating a fresh ciphertext `ct` at `s` cancels the `a · u · s` mask and leaves
`Δ · m + (e₁ + s · e₂ - e · u)` in `R_q`. -/
theorem bfv_ct_eval_eq (q p n : ℕ) (s e : BFVRing n) (a : BFVRingMod q n)
    (m u e₁ e₂ : BFVRing n) :
    bfvEvalAt (bfvEncrypt q p n (bfvPublicKey q n s e a) m u e₁ e₂) s =
      ((bfvDelta q p : ℤ) : BFVRingMod q n) * ringModMap q n m +
        ringModMap q n (e₁ + s * e₂ - e * u) := by
  simp only [bfvEvalAt, bfvEncrypt, bfvPublicKey, map_sub, map_add, map_mul]
  ring

/-- Core rounding recovery lemma modulo `p` when `q = p * Δ`: for any representative `r ≡ Δ * m + v
[ZMOD q]` with `2 * |v| < Δ`, `roundInt (r / Δ) ≡ m [ZMOD p]`. -/
theorem bfv_round_modEq_of_dvd {q p : ℕ} (hdvd : p ∣ q) (hΔ : 0 < bfvDelta q p)
    {m v r : ℤ} (hmod : r ≡ (bfvDelta q p : ℤ) * m + v [ZMOD (q : ℤ)])
    (hv : 2 * |v| < (bfvDelta q p : ℤ)) :
    roundInt ((r : ℝ) / (bfvDelta q p : ℝ)) ≡ m [ZMOD (p : ℤ)] := by
  have hq_eq : q = p * bfvDelta q p := by
    unfold bfvDelta
    exact (Nat.mul_div_cancel' hdvd).symm
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hr_eq : r = (m + (p : ℤ) * k) * (bfvDelta q p : ℤ) + v := by
    have hqZ : (q : ℤ) = (p : ℤ) * (bfvDelta q p : ℤ) := by exact_mod_cast hq_eq
    rw [hqZ] at hk
    linarith
  have hΔpos : (0 : ℤ) < (bfvDelta q p : ℤ) := by exact_mod_cast hΔ
  rw [hr_eq, ← Int.cast_natCast (R := ℝ) (bfvDelta q p), roundInt_div_eq hΔpos hv]
  rw [Int.modEq_iff_dvd]
  exact ⟨-k, by ring⟩

/-- Exact decryption of any ciphertext satisfying `ct(s) = Δ · m + v` in `R_q` when `p ∣ q` and
every noise coefficient satisfies `2 * |v_i| < Δ` (`main.tex:650`). -/
theorem bfv_decrypt_of_eval_eq_of_dvd {q p n : ℕ} [Fact (1 < q)] [Fact (1 < p)]
    (hn : 0 < n) (hdvd : p ∣ q) (hΔ : 0 < bfvDelta q p)
    {s m v : BFVRing n} {ct : BFVCiphertext q n}
    (heval : bfvEvalAt ct s =
      ((bfvDelta q p : ℤ) : BFVRingMod q n) * ringModMap q n m + ringModMap q n v)
    (hv : ∀ i : Fin n, 2 * |ringCoeffs (R := ℤ) hn v i| < (bfvDelta q p : ℤ)) :
    bfvDecrypt (p := p) hn s ct = ringModMap p n m := by
  apply ringCoeffs_injective (R := ZMod p) hn
  ext i
  rw [bfvDecrypt, ringCoeffs_ringModMap, ringCoeffs_ringRoundDiv, ringCoeffs_ringModMap]
  have heval' : bfvEvalAt ct s =
      ringModMap q n (((bfvDelta q p : ℤ) : BFVRing n) * m + v) := by
    rw [heval, map_add, map_mul, map_intCast]
  rw [heval', ringCoeffs_ringLiftCentered_ringModMap]
  have hmod : centeredMod (q : ℤ) (ringCoeffs (R := ℤ) hn
      (((bfvDelta q p : ℤ) : BFVRing n) * m + v) i) ≡
      (bfvDelta q p : ℤ) * ringCoeffs (R := ℤ) hn m i + ringCoeffs (R := ℤ) hn v i
      [ZMOD (q : ℤ)] := by
    have hc : ringCoeffs (R := ℤ) hn (((bfvDelta q p : ℤ) : BFVRing n) * m + v) i =
        (bfvDelta q p : ℤ) * ringCoeffs (R := ℤ) hn m i + ringCoeffs (R := ℤ) hn v i := by
      simp only [ringCoeffs_add, Pi.add_apply, ringCoeffs_intCast_mul, Int.cast_id]
    rw [hc]
    exact centeredMod_modEq (q : ℤ) _
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr (bfv_round_modEq_of_dvd hdvd hΔ hmod (hv i))

/-- Literal nonnegative `mod q` decryption (`main.tex:650`) is also exact whenever `p ∣ q` and
every noise coefficient satisfies `2 * |v_i| < Δ`. -/
theorem bfv_decryptNonneg_of_eval_eq_of_dvd {q p n : ℕ} [Fact (1 < q)] [Fact (1 < p)]
    (hn : 0 < n) (hdvd : p ∣ q) (hΔ : 0 < bfvDelta q p)
    {s m v : BFVRing n} {ct : BFVCiphertext q n}
    (heval : bfvEvalAt ct s =
      ((bfvDelta q p : ℤ) : BFVRingMod q n) * ringModMap q n m + ringModMap q n v)
    (hv : ∀ i : Fin n, 2 * |ringCoeffs (R := ℤ) hn v i| < (bfvDelta q p : ℤ)) :
    bfvDecryptNonneg (p := p) hn s ct = ringModMap p n m := by
  apply ringCoeffs_injective (R := ZMod p) hn
  ext i
  rw [bfvDecryptNonneg, ringCoeffs_ringModMap, ringCoeffs_ringRoundDiv, ringCoeffs_ringModMap]
  have heval' : bfvEvalAt ct s =
      ringModMap q n (((bfvDelta q p : ℤ) : BFVRing n) * m + v) := by
    rw [heval, map_add, map_mul, map_intCast]
  rw [heval', ringCoeffs_ringLiftNonneg_ringModMap]
  have hmod : (ringCoeffs (R := ℤ) hn (((bfvDelta q p : ℤ) : BFVRing n) * m + v) i) % (q : ℤ) ≡
      (bfvDelta q p : ℤ) * ringCoeffs (R := ℤ) hn m i + ringCoeffs (R := ℤ) hn v i
      [ZMOD (q : ℤ)] := by
    have hc : ringCoeffs (R := ℤ) hn (((bfvDelta q p : ℤ) : BFVRing n) * m + v) i =
        (bfvDelta q p : ℤ) * ringCoeffs (R := ℤ) hn m i + ringCoeffs (R := ℤ) hn v i := by
      simp only [ringCoeffs_add, Pi.add_apply, ringCoeffs_intCast_mul, Int.cast_id]
    rw [hc]
    exact Int.mod_modEq _ (q : ℤ)
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr (bfv_round_modEq_of_dvd hdvd hΔ hmod (hv i))

/-- Fresh BFV decryption correctness under centered `mod q` when `p ∣ q` (`main.tex:645–650`). -/
theorem bfv_decrypt_encrypt_of_dvd {q p n : ℕ} [Fact (1 < q)] [Fact (1 < p)]
    (hn : 0 < n) (hdvd : p ∣ q) (hΔ : 0 < bfvDelta q p)
    (s e : BFVRing n) (a : BFVRingMod q n) (m u e₁ e₂ : BFVRing n)
    (hv : ∀ i : Fin n,
      2 * |ringCoeffs (R := ℤ) hn (e₁ + s * e₂ - e * u) i| < (bfvDelta q p : ℤ)) :
    bfvDecrypt (p := p) hn s (bfvEncrypt q p n (bfvPublicKey q n s e a) m u e₁ e₂) =
      ringModMap p n m :=
  bfv_decrypt_of_eval_eq_of_dvd hn hdvd hΔ (bfv_ct_eval_eq q p n s e a m u e₁ e₂) hv

/-- Fresh BFV decryption correctness under literal nonnegative `mod q` when `p ∣ q`
(`main.tex:645–650`). -/
theorem bfv_decryptNonneg_encrypt_of_dvd {q p n : ℕ} [Fact (1 < q)] [Fact (1 < p)]
    (hn : 0 < n) (hdvd : p ∣ q) (hΔ : 0 < bfvDelta q p)
    (s e : BFVRing n) (a : BFVRingMod q n) (m u e₁ e₂ : BFVRing n)
    (hv : ∀ i : Fin n,
      2 * |ringCoeffs (R := ℤ) hn (e₁ + s * e₂ - e * u) i| < (bfvDelta q p : ℤ)) :
    bfvDecryptNonneg (p := p) hn s (bfvEncrypt q p n (bfvPublicKey q n s e a) m u e₁ e₂) =
      ringModMap p n m :=
  bfv_decryptNonneg_of_eval_eq_of_dvd hn hdvd hΔ (bfv_ct_eval_eq q p n s e a m u e₁ e₂) hv

/-- Fresh BFV decryption correctness for arbitrary `p < q` (without requiring `p ∣ q`) when
`Δ · m_i + v_i` lies in the centered fundamental interval `(-q/2, q/2]` (`main.tex:650`). -/
theorem bfv_decrypt_encrypt_centered {q p n : ℕ} [Fact (1 < q)] [Fact (1 < p)]
    (hn : 0 < n) (hΔ : 0 < bfvDelta q p)
    (s e : BFVRing n) (a : BFVRingMod q n) (m u e₁ e₂ : BFVRing n)
    (hlo : ∀ i : Fin n, -(q : ℤ) <
      2 * ((bfvDelta q p : ℤ) * ringCoeffs (R := ℤ) hn m i +
        ringCoeffs (R := ℤ) hn (e₁ + s * e₂ - e * u) i))
    (hhi : ∀ i : Fin n,
      2 * ((bfvDelta q p : ℤ) * ringCoeffs (R := ℤ) hn m i +
        ringCoeffs (R := ℤ) hn (e₁ + s * e₂ - e * u) i) ≤ (q : ℤ))
    (hv : ∀ i : Fin n,
      2 * |ringCoeffs (R := ℤ) hn (e₁ + s * e₂ - e * u) i| < (bfvDelta q p : ℤ)) :
    bfvDecrypt (p := p) hn s (bfvEncrypt q p n (bfvPublicKey q n s e a) m u e₁ e₂) =
      ringModMap p n m := by
  apply ringCoeffs_injective (R := ZMod p) hn
  ext i
  rw [bfvDecrypt, ringCoeffs_ringModMap, ringCoeffs_ringRoundDiv, ringCoeffs_ringModMap]
  have heval' : bfvEvalAt (bfvEncrypt q p n (bfvPublicKey q n s e a) m u e₁ e₂) s =
      ringModMap q n (((bfvDelta q p : ℤ) : BFVRing n) * m + (e₁ + s * e₂ - e * u)) := by
    rw [bfv_ct_eval_eq, map_add, map_mul, map_intCast]
  rw [heval', ringCoeffs_ringLiftCentered_ringModMap]
  have hc : ringCoeffs (R := ℤ) hn
      (((bfvDelta q p : ℤ) : BFVRing n) * m + (e₁ + s * e₂ - e * u)) i =
      (bfvDelta q p : ℤ) * ringCoeffs (R := ℤ) hn m i +
        ringCoeffs (R := ℤ) hn (e₁ + s * e₂ - e * u) i := by
    simp only [ringCoeffs_add, Pi.add_apply, ringCoeffs_intCast_mul, Int.cast_id]
  rw [hc]
  have hqpos : (0 : ℤ) < (q : ℤ) := by have := Fact.out (p := 1 < q); omega
  rw [centeredMod_eq_self hqpos (hlo i) (hhi i)]
  have hΔpos : (0 : ℤ) < (bfvDelta q p : ℤ) := by exact_mod_cast hΔ
  have hmul_comm : (bfvDelta q p : ℤ) * ringCoeffs (R := ℤ) hn m i +
      ringCoeffs (R := ℤ) hn (e₁ + s * e₂ - e * u) i =
      ringCoeffs (R := ℤ) hn m i * (bfvDelta q p : ℤ) +
        ringCoeffs (R := ℤ) hn (e₁ + s * e₂ - e * u) i := by ring
  rw [hmul_comm, ← Int.cast_natCast (R := ℝ) (bfvDelta q p), roundInt_div_eq hΔpos (hv i)]

/-- Counterexample documenting `main.tex:650` when `p ∤ q` and `mod q` is taken in `[0, q)`:
for `q = 19, p = 4, Δ = ⌊19/4⌋ = 4`, encrypting `m = 0` with noise `e₁ = -1` (so `2|v| = 2 < 4`)
gives `(0 - 1) mod 19 = 18`, and `⌈18 / 4⌋ mod 4 = 5 mod 4 = 1 ≠ 0`, whereas centered `mod 19`
gives `⌈-1 / 4⌋ mod 4 = 0`. -/
theorem bfv_decrypt_nonneg_mod_counterexample :
    have : Fact (1 < 19) := ⟨by decide⟩
    have : Fact (1 < 4) := ⟨by decide⟩
    let hn : 0 < 2 := by decide
    let s : BFVRing 2 := 0
    let e : BFVRing 2 := 0
    let a : BFVRingMod 19 2 := 0
    let m : BFVRing 2 := 0
    let e₁ : BFVRing 2 := -1
    let ct := bfvEncrypt 19 4 2 (bfvPublicKey 19 2 s e a) m 0 e₁ 0
    bfvDelta 19 4 = 4 ∧
      (∀ i : Fin 2, 2 * |ringCoeffs (R := ℤ) hn (e₁ + s * 0 - e * 0) i| < 4) ∧
      bfvDecryptNonneg (p := 4) hn s ct ≠ ringModMap 4 2 m ∧
      bfvDecrypt (p := 4) hn s ct = ringModMap 4 2 m := by
  intro _ _ hn s e a m e₁ ct
  have he1_coeffs : ringCoeffs (R := ℤ) hn (-1 : BFVRing 2) =
      fun i : Fin 2 ↦ if i = 0 then -1 else 0 := by
    have h1 : (-1 : BFVRing 2) =
        ringOfCoeffs (R := ℤ) hn (fun i : Fin 2 ↦ if i = 0 then -1 else 0) := by
      unfold ringOfCoeffs
      rw [Fin.sum_univ_two]
      simp
    rw [h1, ringCoeffs_ringOfCoeffs]
  have hnoise_eq : e₁ + s * 0 - e * 0 = (-1 : BFVRing 2) := by
    dsimp only [e₁, s, e]; ring
  have hnoise_bound : ∀ i : Fin 2, 2 * |ringCoeffs (R := ℤ) hn (e₁ + s * 0 - e * 0) i| < 4 := by
    intro i
    rw [hnoise_eq, he1_coeffs]
    fin_cases i <;> decide
  have hcentered : bfvDecrypt (p := 4) hn s ct = ringModMap 4 2 m := by
    refine bfv_decrypt_encrypt_centered hn (by decide) s e a m 0 e₁ 0 ?_ ?_ hnoise_bound
    · intro i
      rw [hnoise_eq, he1_coeffs]
      dsimp only [m]
      rw [ringCoeffs_zero, Pi.zero_apply]
      fin_cases i <;> decide
    · intro i
      rw [hnoise_eq, he1_coeffs]
      dsimp only [m]
      rw [ringCoeffs_zero, Pi.zero_apply]
      fin_cases i <;> decide
  have hne : bfvDecryptNonneg (p := 4) hn s ct ≠ ringModMap 4 2 m := by
    intro hEq
    have h0 := congrArg (fun x ↦ ringCoeffs (R := ZMod 4) hn x 0) hEq
    rw [bfvDecryptNonneg, ringCoeffs_ringModMap, ringCoeffs_ringRoundDiv,
      ringCoeffs_ringModMap] at h0
    have heval : bfvEvalAt ct s = ringModMap 19 2 (-1 : BFVRing 2) := by
      dsimp only [ct]
      rw [bfv_ct_eval_eq, hnoise_eq]
      dsimp only [m]
      simp
    rw [heval, ringCoeffs_ringLiftNonneg_ringModMap, he1_coeffs] at h0
    simp only [↓reduceIte, m, ringCoeffs_zero, Pi.zero_apply, Int.cast_zero] at h0
    have hmod19 : ((-1 : ℤ) % ((19 : ℕ) : ℤ)) = 18 := by decide
    have hdelta : bfvDelta 19 4 = 4 := rfl
    rw [hmod19, hdelta] at h0
    have hround : roundInt (((18 : ℤ) : ℝ) / (4 : ℕ)) = 5 := by
      have hsplit : ((18 : ℤ) : ℝ) / (4 : ℕ) = ((5 : ℤ) : ℝ) + (-(1 : ℝ) / 2) := by norm_num
      rw [hsplit]
      exact roundInt_intCast_add (by norm_num) (by norm_num)
    rw [hround] at h0
    have h5ne0 : ((5 : ℤ) : ZMod 4) ≠ 0 := by decide
    exact h5ne0 h0
  exact ⟨rfl, hnoise_bound, hne, hcentered⟩

/-! ### Homomorphic Addition (`main.tex:659`) -/

/-- BFV homomorphic addition `ct₃ = ct₁ + ct₂` componentwise in `R_q^2` (`main.tex:659`). -/
def bfvEvalAdd {q n : ℕ} (ct₁ ct₂ : BFVCiphertext q n) : BFVCiphertext q n :=
  ⟨ct₁.ct0 + ct₂.ct0, ct₁.ct1 + ct₂.ct1⟩

/-- Polynomial evaluation is additive: `ct₃(s) = ct₁(s) + ct₂(s)` (`main.tex:659`). -/
theorem bfv_evalAdd_evalAt {q n : ℕ} (ct₁ ct₂ : BFVCiphertext q n) (s : BFVRing n) :
    bfvEvalAt (bfvEvalAdd ct₁ ct₂) s = bfvEvalAt ct₁ s + bfvEvalAt ct₂ s := by
  simp only [bfvEvalAt, bfvEvalAdd]
  ring

/-- Adding two fresh BFV encryptions produces an encryption of `m₁ + m₂` with summed randomness
and noise (`main.tex:659`). -/
theorem bfv_evalAdd_encrypt_eq (q p n : ℕ) (pk : BFVPublicKey q n)
    (m₁ m₂ u₁ u₂ e₁₁ e₁₂ e₂₁ e₂₂ : BFVRing n) :
    bfvEvalAdd (bfvEncrypt q p n pk m₁ u₁ e₁₁ e₁₂) (bfvEncrypt q p n pk m₂ u₂ e₂₁ e₂₂) =
      bfvEncrypt q p n pk (m₁ + m₂) (u₁ + u₂) (e₁₁ + e₂₁) (e₁₂ + e₂₂) := by
  ext <;> simp only [bfvEvalAdd, bfvEncrypt, map_add] <;> ring

/-- Additive homomorphic correctness of BFV when `p ∣ q` and the summed noise stays below `Δ/2`
(`main.tex:659`). -/
theorem bfv_evalAdd_correct_of_dvd {q p n : ℕ} [Fact (1 < q)] [Fact (1 < p)]
    (hn : 0 < n) (hdvd : p ∣ q) (hΔ : 0 < bfvDelta q p)
    {s m₁ m₂ v₁ v₂ : BFVRing n} {ct₁ ct₂ : BFVCiphertext q n}
    (heval₁ : bfvEvalAt ct₁ s =
      ((bfvDelta q p : ℤ) : BFVRingMod q n) * ringModMap q n m₁ + ringModMap q n v₁)
    (heval₂ : bfvEvalAt ct₂ s =
      ((bfvDelta q p : ℤ) : BFVRingMod q n) * ringModMap q n m₂ + ringModMap q n v₂)
    (hv : ∀ i : Fin n, 2 * |ringCoeffs (R := ℤ) hn (v₁ + v₂) i| < (bfvDelta q p : ℤ)) :
    bfvDecrypt (p := p) hn s (bfvEvalAdd ct₁ ct₂) = ringModMap p n (m₁ + m₂) := by
  refine bfv_decrypt_of_eval_eq_of_dvd hn hdvd hΔ ?_ hv
  rw [bfv_evalAdd_evalAt, heval₁, heval₂, map_add, map_add]
  ring

/-! ### Homomorphic Multiplication and Relinearization (`main.tex:661–685`) -/

/-- Degree-2 ciphertext product expansion (`main.tex:663`):
`ct₁(s) · ct₂(s) = (ct₁[0] ct₂[0]) + (ct₁[0] ct₂[1] + ct₁[1] ct₂[0]) s + (ct₁[1] ct₂[1]) s²`. -/
theorem bfv_ct_mul_poly_eq {q n : ℕ} (ct₁ ct₂ : BFVCiphertext q n) (s : BFVRing n) :
    bfvEvalAt ct₁ s * bfvEvalAt ct₂ s =
      ct₁.ct0 * ct₂.ct0 +
      (ct₁.ct0 * ct₂.ct1 + ct₁.ct1 * ct₂.ct0) * ringModMap q n s +
      (ct₁.ct1 * ct₂.ct1) * ringModMap q n (s ^ 2) := by
  simp only [bfvEvalAt, map_pow]
  ring

/-- BFV relinearization key (`main.tex:667`):
`rlk = (-(a' · s + e') + ℓ · s² mod (q · ℓ), a') ∈ R_{q · ℓ}^2`. -/
def bfvRlk (q ℓ n : ℕ) (s e' : BFVRing n) (a' : BFVRingMod (q * ℓ) n) :
    BFVCiphertext (q * ℓ) n :=
  ⟨-(a' * ringModMap (q * ℓ) n s + ringModMap (q * ℓ) n e') +
      ((ℓ : ℤ) : BFVRingMod (q * ℓ) n) * ringModMap (q * ℓ) n (s ^ 2),
    a'⟩

/-- Evaluating `rlk` at `s` recovers `ℓ · s² - e'` in `R_{q · ℓ}` (`main.tex:667`). -/
theorem bfv_rlk_eval_eq (q ℓ n : ℕ) (s e' : BFVRing n) (a' : BFVRingMod (q * ℓ) n) :
    bfvEvalAt (bfvRlk q ℓ n s e' a') s =
      ((ℓ : ℤ) : BFVRingMod (q * ℓ) n) * ringModMap (q * ℓ) n (s ^ 2) -
        ringModMap (q * ℓ) n e' := by
  simp only [bfvEvalAt, bfvRlk]
  ring

/-- Integer-ring pre-relinearization scaled product triple `(c₀, c₁, c₂)` (`main.tex:673–679`),
computed over centered lifts of `ct₁, ct₂` before reduction modulo `q`. -/
def bfvMultScaledTriple {q p n : ℕ} [Fact (1 < q)] (hn : 0 < n)
    (ct₁ ct₂ : BFVCiphertext q n) : BFVRing n × BFVRing n × BFVRing n :=
  let a₁ := ringLiftCentered hn ct₁.ct0
  let b₁ := ringLiftCentered hn ct₁.ct1
  let a₂ := ringLiftCentered hn ct₂.ct0
  let b₂ := ringLiftCentered hn ct₂.ct1
  let ΔR : ℝ := (bfvDelta q p : ℝ)
  (ringRoundDiv hn ΔR (a₁ * a₂),
    ringRoundDiv hn ΔR (a₁ * b₂ + b₁ * a₂),
    ringRoundDiv hn ΔR (b₁ * b₂))

/-- Relinearization pair `(c_{2,0}, c_{2,1}) = (⌈c₂ · rlk[0] / ℓ⌋, ⌈c₂ · rlk[1] / ℓ⌋)`
in `BFVRing n` (`main.tex:682`). -/
def bfvRelinearizeInt {q ℓ n : ℕ} (hqℓ : 1 < q * ℓ) (hn : 0 < n)
    (c₂ : BFVRing n) (rlk : BFVCiphertext (q * ℓ) n) : BFVRing n × BFVRing n :=
  have : Fact (1 < q * ℓ) := ⟨hqℓ⟩
  let r₀ := ringLiftCentered hn rlk.ct0
  let r₁ := ringLiftCentered hn rlk.ct1
  (ringRoundDiv hn (ℓ : ℝ) (c₂ * r₀), ringRoundDiv hn (ℓ : ℝ) (c₂ * r₁))

/-- BFV homomorphic multiplication outputting `ct₃ = (c₀ + c_{2,0} mod q, c₁ + c_{2,1} mod q)`
(`main.tex:673–684`). -/
def bfvEvalMult {q p ℓ n : ℕ} [Fact (1 < q)] (hqℓ : 1 < q * ℓ) (hn : 0 < n)
    (rlk : BFVCiphertext (q * ℓ) n) (ct₁ ct₂ : BFVCiphertext q n) : BFVCiphertext q n :=
  let (c₀, c₁, c₂) := bfvMultScaledTriple (p := p) hn ct₁ ct₂
  let (c₂₀, c₂₁) := bfvRelinearizeInt hqℓ hn c₂ rlk
  ⟨ringModMap q n (c₀ + c₂₀), ringModMap q n (c₁ + c₂₁)⟩

/-- Exact scaled relinearization error decomposition (`main.tex:667, 682`):
letting `(c₂₀, c₂₁) = bfvRelinearizeInt hqℓ hn c₂ (bfvRlk q ℓ n s e' a')`, there exist integer
rounding-residual polynomials `ρ₀, ρ₁ : BFVRing n` with `|coeff ρ_k i| ≤ ℓ / 2` and an integer
wrap polynomial `K : BFVRing n` such that in `BFVRing n`,
`ℓ · (c₂₀ + s · c₂₁) = ℓ · (c₂ · s²) - c₂ · e' + (q · ℓ) · K + (ρ₀ + s · ρ₁)`. -/
theorem bfv_relinearize_scaled_error {q ℓ n : ℕ} (hqℓ : 1 < q * ℓ) (hn : 0 < n) (hℓ : 0 < ℓ)
    (s e' c₂ : BFVRing n) (a' : BFVRingMod (q * ℓ) n) :
    let rlk := bfvRlk q ℓ n s e' a'
    let (c₂₀, c₂₁) := bfvRelinearizeInt hqℓ hn c₂ rlk
    ∃ ρ₀ ρ₁ K : BFVRing n,
      (∀ i : Fin n, |(ringCoeffs (R := ℤ) hn ρ₀ i : ℝ)| ≤ (ℓ : ℝ) / 2) ∧
      (∀ i : Fin n, |(ringCoeffs (R := ℤ) hn ρ₁ i : ℝ)| ≤ (ℓ : ℝ) / 2) ∧
      ((ℓ : ℤ) : BFVRing n) * (c₂₀ + s * c₂₁) =
        ((ℓ : ℤ) : BFVRing n) * (c₂ * s ^ 2) - c₂ * e' +
          (((q * ℓ : ℕ) : ℤ) : BFVRing n) * K + (ρ₀ + s * ρ₁) := by
  have : Fact (1 < q * ℓ) := ⟨hqℓ⟩
  intro rlk
  dsimp only [bfvRelinearizeInt]
  set r₀ := ringLiftCentered hn rlk.ct0
  set r₁ := ringLiftCentered hn rlk.ct1
  set c₂₀ := ringRoundDiv hn (ℓ : ℝ) (c₂ * r₀)
  set c₂₁ := ringRoundDiv hn (ℓ : ℝ) (c₂ * r₁)
  have hmod_rlk :
      ringModMap (q * ℓ) n (r₀ + s * r₁ - (((ℓ : ℤ) : BFVRing n) * s ^ 2 - e')) = 0 := by
    rw [map_sub, map_add, map_mul, map_sub, map_mul, map_intCast,
      ringModMap_ringLiftCentered, ringModMap_ringLiftCentered]
    have h := bfv_rlk_eval_eq q ℓ n s e' a'
    dsimp only [bfvEvalAt] at h
    rw [show rlk.ct0 + ringModMap (q * ℓ) n s * rlk.ct1 =
      ((ℓ : ℤ) : BFVRingMod (q * ℓ) n) * ringModMap (q * ℓ) n (s ^ 2) -
        ringModMap (q * ℓ) n e' from h, sub_self]
  have hexK0 : ∃ K₀ : BFVRing n,
      r₀ + s * r₁ - (((ℓ : ℤ) : BFVRing n) * s ^ 2 - e') =
        (((q * ℓ : ℕ) : ℤ) : BFVRing n) * K₀ := by
    have hdiv : ∀ i : Fin n, (((q * ℓ : ℕ) : ℤ)) ∣
        ringCoeffs (R := ℤ) hn (r₀ + s * r₁ - (((ℓ : ℤ) : BFVRing n) * s ^ 2 - e')) i := by
      intro i
      have h0 := congrArg (fun z ↦ ringCoeffs (R := ZMod (q * ℓ)) hn z i) hmod_rlk
      rw [ringCoeffs_ringModMap, ringCoeffs_zero, Pi.zero_apply] at h0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q * ℓ)).mp h0
    choose kvec hkvec using hdiv
    refine ⟨ringOfCoeffs (R := ℤ) hn kvec, ?_⟩
    apply ringCoeffs_injective (R := ℤ) hn
    ext i
    rw [ringCoeffs_intCast_mul, ringCoeffs_ringOfCoeffs]
    exact hkvec i
  obtain ⟨K₀, hK₀⟩ := hexK0
  refine ⟨((ℓ : ℤ) : BFVRing n) * c₂₀ - c₂ * r₀,
    ((ℓ : ℤ) : BFVRing n) * c₂₁ - c₂ * r₁, c₂ * K₀, ?_, ?_, ?_⟩
  · intro i
    rw [ringCoeffs_sub, Pi.sub_apply, ringCoeffs_intCast_mul, ringCoeffs_ringRoundDiv]
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    simpa [Int.cast_sub, Int.cast_mul] using
      abs_mul_roundInt_div_sub_le hℓpos (ringCoeffs (R := ℤ) hn (c₂ * r₀) i)
  · intro i
    rw [ringCoeffs_sub, Pi.sub_apply, ringCoeffs_intCast_mul, ringCoeffs_ringRoundDiv]
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    simpa [Int.cast_sub, Int.cast_mul] using
      abs_mul_roundInt_div_sub_le hℓpos (ringCoeffs (R := ℤ) hn (c₂ * r₁) i)
  · have hr_eq : r₀ + s * r₁ =
        ((ℓ : ℤ) : BFVRing n) * s ^ 2 - e' + (((q * ℓ : ℕ) : ℤ) : BFVRing n) * K₀ := by
      calc r₀ + s * r₁
          = (r₀ + s * r₁ - (((ℓ : ℤ) : BFVRing n) * s ^ 2 - e')) +
              (((ℓ : ℤ) : BFVRing n) * s ^ 2 - e') := by ring
        _ = (((q * ℓ : ℕ) : ℤ) : BFVRing n) * K₀ +
              (((ℓ : ℤ) : BFVRing n) * s ^ 2 - e') := by rw [hK₀]
        _ = ((ℓ : ℤ) : BFVRing n) * s ^ 2 - e' +
              (((q * ℓ : ℕ) : ℤ) : BFVRing n) * K₀ := by ring
    calc ((ℓ : ℤ) : BFVRing n) * (c₂₀ + s * c₂₁)
        = c₂ * (r₀ + s * r₁) +
            ((((ℓ : ℤ) : BFVRing n) * c₂₀ - c₂ * r₀) +
              s * (((ℓ : ℤ) : BFVRing n) * c₂₁ - c₂ * r₁)) := by ring
      _ = c₂ * (((ℓ : ℤ) : BFVRing n) * s ^ 2 - e' + (((q * ℓ : ℕ) : ℤ) : BFVRing n) * K₀) +
            ((((ℓ : ℤ) : BFVRing n) * c₂₀ - c₂ * r₀) +
              s * (((ℓ : ℤ) : BFVRing n) * c₂₁ - c₂ * r₁)) := by rw [hr_eq]
      _ = ((ℓ : ℤ) : BFVRing n) * (c₂ * s ^ 2) - c₂ * e' +
            (((q * ℓ : ℕ) : ℤ) : BFVRing n) * (c₂ * K₀) +
            ((((ℓ : ℤ) : BFVRing n) * c₂₀ - c₂ * r₀) +
              s * (((ℓ : ℤ) : BFVRing n) * c₂₁ - c₂ * r₁)) := by ring

/-- Exact pre-relinearization scaled multiplication invariant when `p ∣ q` (`main.tex:663–679`):
if the lifted evaluations satisfy `a₁ + s b₁ = Δ m₁ + v₁ + q K₁` and
`a₂ + s b₂ = Δ m₂ + v₂ + q K₂` in `BFVRing n`, then the rounded triple `(c₀, c₁, c₂)` satisfies
`Δ · (c₀ + c₁ s + c₂ s² - Δ m₁ m₂ - q (m₁ K₂ + m₂ K₁ + p K₁ K₂)) =
 Δ · (m₁ v₂ + m₂ v₁ + p (K₁ v₂ + K₂ v₁)) + v₁ v₂ + (ρ₀ + ρ₁ s + ρ₂ s²)`
with each rounding residual `|coeff ρ_k i| ≤ Δ / 2`. -/
theorem bfv_evalMult_scaled_invariant_of_dvd {q p n : ℕ} [Fact (1 < q)]
    (hn : 0 < n) (hdvd : p ∣ q) (hΔ : 0 < bfvDelta q p)
    {s m₁ m₂ v₁ v₂ K₁ K₂ : BFVRing n} {ct₁ ct₂ : BFVCiphertext q n}
    (h1 : ringLiftCentered hn ct₁.ct0 + s * ringLiftCentered hn ct₁.ct1 =
      ((bfvDelta q p : ℤ) : BFVRing n) * m₁ + v₁ + ((q : ℤ) : BFVRing n) * K₁)
    (h2 : ringLiftCentered hn ct₂.ct0 + s * ringLiftCentered hn ct₂.ct1 =
      ((bfvDelta q p : ℤ) : BFVRing n) * m₂ + v₂ + ((q : ℤ) : BFVRing n) * K₂) :
    let (c₀, c₁, c₂) := bfvMultScaledTriple (p := p) hn ct₁ ct₂
    let ΔZ : BFVRing n := ((bfvDelta q p : ℤ) : BFVRing n)
    ∃ ρ₀ ρ₁ ρ₂ : BFVRing n,
      (∀ i : Fin n, |(ringCoeffs (R := ℤ) hn ρ₀ i : ℝ)| ≤ (bfvDelta q p : ℝ) / 2) ∧
      (∀ i : Fin n, |(ringCoeffs (R := ℤ) hn ρ₁ i : ℝ)| ≤ (bfvDelta q p : ℝ) / 2) ∧
      (∀ i : Fin n, |(ringCoeffs (R := ℤ) hn ρ₂ i : ℝ)| ≤ (bfvDelta q p : ℝ) / 2) ∧
      ΔZ * (c₀ + c₁ * s + c₂ * s ^ 2 - ΔZ * (m₁ * m₂) -
          ((q : ℤ) : BFVRing n) * (m₁ * K₂ + m₂ * K₁ + ((p : ℤ) : BFVRing n) * K₁ * K₂)) =
        ΔZ * (m₁ * v₂ + m₂ * v₁ + ((p : ℤ) : BFVRing n) * (K₁ * v₂ + K₂ * v₁)) +
          v₁ * v₂ + (ρ₀ + ρ₁ * s + ρ₂ * s ^ 2) := by
  dsimp only [bfvMultScaledTriple]
  set a₁ := ringLiftCentered hn ct₁.ct0
  set b₁ := ringLiftCentered hn ct₁.ct1
  set a₂ := ringLiftCentered hn ct₂.ct0
  set b₂ := ringLiftCentered hn ct₂.ct1
  set ΔZ : BFVRing n := ((bfvDelta q p : ℤ) : BFVRing n)
  set c₀ := ringRoundDiv hn (bfvDelta q p : ℝ) (a₁ * a₂)
  set c₁ := ringRoundDiv hn (bfvDelta q p : ℝ) (a₁ * b₂ + b₁ * a₂)
  set c₂ := ringRoundDiv hn (bfvDelta q p : ℝ) (b₁ * b₂)
  have hq_eq : ((q : ℤ) : BFVRing n) = ((p : ℤ) : BFVRing n) * ΔZ := by
    have hqn : q = p * bfvDelta q p := by
      unfold bfvDelta
      exact (Nat.mul_div_cancel' hdvd).symm
    have hqZ : (q : ℤ) = (p : ℤ) * (bfvDelta q p : ℤ) := by exact_mod_cast hqn
    dsimp only [ΔZ]
    rw [hqZ, Int.cast_mul]
  have hΔpos : (0 : ℝ) < (bfvDelta q p : ℝ) := by exact_mod_cast hΔ
  refine ⟨ΔZ * c₀ - a₁ * a₂, ΔZ * c₁ - (a₁ * b₂ + b₁ * a₂), ΔZ * c₂ - b₁ * b₂,
    ?_, ?_, ?_, ?_⟩
  · intro i
    rw [ringCoeffs_sub, Pi.sub_apply, ringCoeffs_intCast_mul, ringCoeffs_ringRoundDiv]
    simpa [Int.cast_sub, Int.cast_mul] using
      abs_mul_roundInt_div_sub_le hΔpos (ringCoeffs (R := ℤ) hn (a₁ * a₂) i)
  · intro i
    rw [ringCoeffs_sub, Pi.sub_apply, ringCoeffs_intCast_mul, ringCoeffs_ringRoundDiv]
    simpa [Int.cast_sub, Int.cast_mul] using
      abs_mul_roundInt_div_sub_le hΔpos (ringCoeffs (R := ℤ) hn (a₁ * b₂ + b₁ * a₂) i)
  · intro i
    rw [ringCoeffs_sub, Pi.sub_apply, ringCoeffs_intCast_mul, ringCoeffs_ringRoundDiv]
    simpa [Int.cast_sub, Int.cast_mul] using
      abs_mul_roundInt_div_sub_le hΔpos (ringCoeffs (R := ℤ) hn (b₁ * b₂) i)
  · have hprod : a₁ * a₂ + (a₁ * b₂ + b₁ * a₂) * s + b₁ * b₂ * s ^ 2 =
        (ΔZ * m₁ + v₁ + ((q : ℤ) : BFVRing n) * K₁) *
          (ΔZ * m₂ + v₂ + ((q : ℤ) : BFVRing n) * K₂) := by
      calc a₁ * a₂ + (a₁ * b₂ + b₁ * a₂) * s + b₁ * b₂ * s ^ 2
          = (a₁ + s * b₁) * (a₂ + s * b₂) := by ring
        _ = (ΔZ * m₁ + v₁ + ((q : ℤ) : BFVRing n) * K₁) *
              (ΔZ * m₂ + v₂ + ((q : ℤ) : BFVRing n) * K₂) := by rw [h1, h2]
    calc ΔZ * (c₀ + c₁ * s + c₂ * s ^ 2 - ΔZ * (m₁ * m₂) -
            ((q : ℤ) : BFVRing n) * (m₁ * K₂ + m₂ * K₁ + ((p : ℤ) : BFVRing n) * K₁ * K₂))
        = (a₁ * a₂ + (a₁ * b₂ + b₁ * a₂) * s + b₁ * b₂ * s ^ 2) +
            ((ΔZ * c₀ - a₁ * a₂) + (ΔZ * c₁ - (a₁ * b₂ + b₁ * a₂)) * s +
              (ΔZ * c₂ - b₁ * b₂) * s ^ 2) -
            ΔZ * (ΔZ * (m₁ * m₂) +
              ((q : ℤ) : BFVRing n) * (m₁ * K₂ + m₂ * K₁ + ((p : ℤ) : BFVRing n) * K₁ * K₂)) := by
          ring
      _ = (ΔZ * m₁ + v₁ + ((q : ℤ) : BFVRing n) * K₁) *
            (ΔZ * m₂ + v₂ + ((q : ℤ) : BFVRing n) * K₂) +
            ((ΔZ * c₀ - a₁ * a₂) + (ΔZ * c₁ - (a₁ * b₂ + b₁ * a₂)) * s +
              (ΔZ * c₂ - b₁ * b₂) * s ^ 2) -
            ΔZ * (ΔZ * (m₁ * m₂) +
              ((q : ℤ) : BFVRing n) * (m₁ * K₂ + m₂ * K₁ + ((p : ℤ) : BFVRing n) * K₁ * K₂)) := by
          rw [hprod]
      _ = ΔZ * (m₁ * v₂ + m₂ * v₁ + ((p : ℤ) : BFVRing n) * (K₁ * v₂ + K₂ * v₁)) +
            v₁ * v₂ +
            ((ΔZ * c₀ - a₁ * a₂) + (ΔZ * c₁ - (a₁ * b₂ + b₁ * a₂)) * s +
              (ΔZ * c₂ - b₁ * b₂) * s ^ 2) := by
          rw [hq_eq]
          ring

/-- Multiplicative homomorphic correctness of `bfvEvalMult` (`main.tex:673–684`): when `p ∣ q`
and the combined multiplication + relinearization noise `v_mult` in `ct₃(s) = Δ (m₁ m₂) + v_mult`
has coefficients satisfying `2 * |v_mult,i| < Δ`, `bfvDecrypt` of `bfvEvalMult` recovers
`ringModMap p n (m₁ * m₂)`. -/
theorem bfv_evalMult_correct_of_dvd {q p ℓ n : ℕ} [Fact (1 < q)] [Fact (1 < p)]
    (hqℓ : 1 < q * ℓ) (hn : 0 < n) (hdvd : p ∣ q) (hΔ : 0 < bfvDelta q p)
    (rlk : BFVCiphertext (q * ℓ) n) (s m₁ m₂ v_mult : BFVRing n)
    (ct₁ ct₂ : BFVCiphertext q n)
    (heval : bfvEvalAt (bfvEvalMult (p := p) hqℓ hn rlk ct₁ ct₂) s =
      ((bfvDelta q p : ℤ) : BFVRingMod q n) * ringModMap q n (m₁ * m₂) +
        ringModMap q n v_mult)
    (hv : ∀ i : Fin n, 2 * |ringCoeffs (R := ℤ) hn v_mult i| < (bfvDelta q p : ℤ)) :
    bfvDecrypt (p := p) hn s (bfvEvalMult (p := p) hqℓ hn rlk ct₁ ct₂) =
      ringModMap p n (m₁ * m₂) :=
  bfv_decrypt_of_eval_eq_of_dvd hn hdvd hΔ heval hv

/-! ### Lindner–Peikert Security Inequality (`main.tex:688–697`) -/

/-- Parameter tuple `(λ, n, q, σ, ε, δ)` for the Lindner–Peikert IND-CPA security estimate
(`main.tex:688–697`). -/
@[ext]
structure BFVSecurityParams where
  /-- Security parameter `λ`. -/
  lam : ℝ
  /-- Ring degree `n` (power of `2`). -/
  n : ℕ
  /-- Ciphertext modulus `q`. -/
  q : ℝ
  /-- Error distribution standard deviation `σ`. -/
  σ : ℝ
  /-- Target distinguishing advantage `ε`. -/
  ε : ℝ
  /-- Root Hermite factor `δ`. -/
  δ : ℝ

/-- Lindner–Peikert advantage factor `α = √(ln(1/ε) / π)` (`main.tex:693`). -/
def bfvAlpha (ε : ℝ) : ℝ :=
  Real.sqrt (Real.log (1 / ε) / Real.pi)

/-- Lindner–Peikert parameter safety condition (`main.tex:690, 696`):
`log₂(δ) = 1.8 / (λ + 100)` and `α · (q / σ) < 2^(2 √(n log₂(q) log₂(δ)))`. -/
def bfvLindnerPeikertCondition (P : BFVSecurityParams) : Prop :=
  0 < P.q ∧ 0 < P.σ ∧ 0 < P.ε ∧ P.ε < 1 ∧ 0 < P.δ ∧
    Real.logb 2 P.δ = (1.8 : ℝ) / (P.lam + 100) ∧
    bfvAlpha P.ε * (P.q / P.σ) <
      (2 : ℝ) ^ (2 * Real.sqrt ((P.n : ℝ) * Real.logb 2 P.q * Real.logb 2 P.δ))

/-! ### Non-Vacuity Witnesses -/

/-- Non-degenerate witness for BFV (`n = 4, p = 4, q = 64, Δ = 16, ℓ = 16`): nontrivial secret key
`s = x`, public key, nonzero messages `m₁ = 1 + x`, `m₂ = 2 + x²`, nonzero errors `e, e₁, e₂`,
demonstrating exact decryption, homomorphic addition, and exact relinearized multiplication. -/
theorem bfv_nonvacuity_witness :
    have : Fact (1 < 64) := ⟨by decide⟩
    have : Fact (1 < 4) := ⟨by decide⟩
    have : Fact (1 < 64 * 16) := ⟨by decide⟩
    let hn : 0 < 4 := by decide
    let x : BFVRing 4 := AdjoinRoot.root (cyclotomicPoly ℤ 4)
    let s : BFVRing 4 := x
    let e : BFVRing 4 := 1
    let a : BFVRingMod 64 4 := AdjoinRoot.of _ 7 + AdjoinRoot.root _ * AdjoinRoot.of _ 3
    let pk := bfvPublicKey 64 4 s e a
    let m₁ : BFVRing 4 := 1 + x
    let m₂ : BFVRing 4 := 2 + x ^ 2
    let u₁ : BFVRing 4 := 1
    let e₁₁ : BFVRing 4 := 2
    let e₁₂ : BFVRing 4 := 1
    let ct₁ := bfvEncrypt 64 4 4 pk m₁ u₁ e₁₁ e₁₂
    let ct₂ := bfvEncrypt 64 4 4 pk m₂ 0 0 0
    let rlk := bfvRlk 64 16 4 s 0 0
    bfvDelta 64 4 = 16 ∧
      bfvDecrypt (p := 4) hn s ct₁ = ringModMap 4 4 m₁ ∧
      bfvDecryptNonneg (p := 4) hn s ct₁ = ringModMap 4 4 m₁ ∧
      bfvDecrypt (p := 4) hn s (bfvEvalAdd ct₁ ct₂) = ringModMap 4 4 (m₁ + m₂) ∧
      bfvEvalAt rlk s = ((16 : ℤ) : BFVRingMod (64 * 16) 4) * ringModMap (64 * 16) 4 (s ^ 2) := by
  intro _ _ _ hn x s e a pk m₁ m₂ u₁ e₁₁ e₁₂ ct₁ ct₂ rlk
  have hv_eq : e₁₁ + s * e₁₂ - e * u₁ =
      ringOfCoeffs (R := ℤ) hn ![1, 1, 0, 0] := by
    dsimp only [e₁₁, s, e₁₂, e, u₁, x]
    unfold ringOfCoeffs
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, map_one, map_zero, pow_zero, pow_one, mul_one, zero_mul, add_zero]
    ring
  have hv_bound : ∀ i : Fin 4,
      2 * |ringCoeffs (R := ℤ) hn (e₁₁ + s * e₁₂ - e * u₁) i| < (bfvDelta 64 4 : ℤ) := by
    intro i
    rw [hv_eq, ringCoeffs_ringOfCoeffs]
    fin_cases i <;> decide
  have hdec₁ : bfvDecrypt (p := 4) hn s ct₁ = ringModMap 4 4 m₁ :=
    bfv_decrypt_encrypt_of_dvd hn (by decide) (by decide) s e a m₁ u₁ e₁₁ e₁₂ hv_bound
  have hdec₁_nn : bfvDecryptNonneg (p := 4) hn s ct₁ = ringModMap 4 4 m₁ :=
    bfv_decryptNonneg_encrypt_of_dvd hn (by decide) (by decide) s e a m₁ u₁ e₁₁ e₁₂ hv_bound
  have hadd : bfvDecrypt (p := 4) hn s (bfvEvalAdd ct₁ ct₂) = ringModMap 4 4 (m₁ + m₂) := by
    refine bfv_evalAdd_correct_of_dvd hn (by decide) (by decide)
      (bfv_ct_eval_eq 64 4 4 s e a m₁ u₁ e₁₁ e₁₂)
      (bfv_ct_eval_eq 64 4 4 s e a m₂ 0 0 0) ?_
    intro i
    have hzero : (0 : BFVRing 4) + s * 0 - e * 0 = 0 := by ring
    rw [hzero, add_zero]
    exact hv_bound i
  have hrlk : bfvEvalAt rlk s =
      ((16 : ℤ) : BFVRingMod (64 * 16) 4) * ringModMap (64 * 16) 4 (s ^ 2) := by
    dsimp only [rlk]
    rw [bfv_rlk_eval_eq, map_zero, sub_zero, Int.cast_natCast]
    rfl
  exact ⟨rfl, hdec₁, hdec₁_nn, hadd, hrlk⟩

/-- Non-degenerate witness satisfying the Lindner–Peikert security inequality (`main.tex:688–697`)
for `λ = 80`, `n = 10000`, `q = 2^16`, `σ = 4`, `ε = exp(-π)`, `δ = 2^(1/100)`. -/
theorem bfv_lindnerPeikert_witness :
    bfvLindnerPeikertCondition
      ⟨80, 10000, (2 : ℝ) ^ (16 : ℕ), 4, Real.exp (-Real.pi), (2 : ℝ) ^ ((1 : ℝ) / 100)⟩ := by
  unfold bfvLindnerPeikertCondition bfvAlpha
  dsimp only
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have hlogδ : Real.logb 2 ((2 : ℝ) ^ ((1 : ℝ) / 100)) = (1 : ℝ) / 100 :=
    Real.logb_rpow h2pos h2ne1
  have hlogq : Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) = 16 := by
    rw [← Real.rpow_natCast (2 : ℝ) 16, Real.logb_rpow h2pos h2ne1]
    norm_num
  have hα : Real.sqrt (Real.log (1 / Real.exp (-Real.pi)) / Real.pi) = 1 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, div_self Real.pi_ne_zero, Real.sqrt_one]
  refine ⟨by positivity, by norm_num, Real.exp_pos _, ?_, Real.rpow_pos_of_pos h2pos _, ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  · rw [hlogδ]
    norm_num
  · rw [hα, hlogq, hlogδ, one_mul]
    have hsqrt : Real.sqrt (((10000 : ℕ) : ℝ) * 16 * ((1 : ℝ) / 100)) = 40 := by
      have h1 : ((10000 : ℕ) : ℝ) * 16 * ((1 : ℝ) / 100) = 40 ^ 2 := by norm_num
      rw [h1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]
    rw [hsqrt]
    have hlhs : ((2 : ℝ) ^ (16 : ℕ) / 4) = (2 : ℝ) ^ (14 : ℝ) := by norm_num
    have hrhs : (2 : ℝ) ^ (2 * (40 : ℝ)) = (2 : ℝ) ^ (80 : ℝ) := by norm_num
    rw [hlhs, hrhs]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

end BFVScheme

end Papers.arxiv_2509_13788
