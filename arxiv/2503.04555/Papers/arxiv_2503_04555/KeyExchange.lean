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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2503_04555.CirculantIso
public import Papers.arxiv_2503_04555.TropicalCSR

import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tropical Two-Sided Discrete Logarithm, CSR Attack Analysis, and Triad Key Exchange

This module formalizes the two-sided discrete logarithm problem, the CSR-based shifted tropical
two-sided discrete logarithm system and algorithm of Section 4, the Stickel monomial
reinterpretation of Section 2, and the tropical triad matrix key-exchange protocol, isomorphism
reduction, and cryptanalysis of Section 6 of
"Cryptoanalysis of a tropical triad matrix semiring key exchange protocol" (`arXiv:2503.04555v1`).

## Main declarations

* `Papers.arxiv_2503_04555.IsTwoSidedDlpSol`,
  `Papers.arxiv_2503_04555.IsShiftedTwoSidedDlpSol`,
  `Papers.arxiv_2503_04555.isTwoSidedDlpSol_map_iff`: unshifted and shifted two-sided discrete
  logarithm predicates and invariance under injective semiring homomorphisms.
* `Papers.arxiv_2503_04555.ttdlCore`,
  `Papers.arxiv_2503_04555.csr_shifted_twoSided_apply_of_mem`,
  `Papers.arxiv_2503_04555.Eq5System`, `Papers.arxiv_2503_04555.TtdlUniformShift`,
  `Papers.arxiv_2503_04555.TtdlCandidate`, `Papers.arxiv_2503_04555.ttdl_completeness_of_le`,
  `Papers.arxiv_2503_04555.ttdl_soundness_on_critical_block`,
  `Papers.arxiv_2503_04555.ttdl_heuristic_counterexample`: CSR core factorization on `Z × W` at
  the sharp `(n - 1) * l_Z` threshold, shifted linear system, completeness on finite critical
  blocks, critical-block soundness, and genuine `2 × 2` heuristic false-positive counterexample.
* `Papers.arxiv_2503_04555.pubKeyA`, `Papers.arxiv_2503_04555.pubKeyB`,
  `Papers.arxiv_2503_04555.sharedKeyA`, `Papers.arxiv_2503_04555.sharedKeyB`,
  `Papers.arxiv_2503_04555.keyExchange_correctness`,
  `Papers.arxiv_2503_04555.stickelPubKey`, `Papers.arxiv_2503_04555.stickel_correctness`,
  `Papers.arxiv_2503_04555.matrixTriadTropicalIntToBlockMatrix_pubKeyA_eq_stickel_monomial`,
  `Papers.arxiv_2503_04555.keyExchange_attack_of_twoSidedDlpSol`,
  `Papers.arxiv_2503_04555.triadTwoSidedDlp_iff_block`,
  `Papers.arxiv_2503_04555.triadTwoSidedDlp_iff_tropicalInt`,
  `Papers.arxiv_2503_04555.matrixTriadTropicalIntToExt`,
  `Papers.arxiv_2503_04555.triadTwoSidedDlp_iff_tropicalExt`,
  `Papers.arxiv_2503_04555.keyExchange_attack_of_tropicalTwoSidedDlp`: Stickel polynomial and
  monomial matrix key exchange, shared-key agreement, triad-to-tropical DLP equivalence, and
  end-to-end key recovery.

## Source correspondence

* `Arkiv.tex` (`arXiv:2503.04555v1`):
  * Lines 87–90: `stickelEval`, `stickelPubKey`, `stickelSharedKeyA`,
    `stickelSharedKeyB`, `stickel_correctness`,
    `matrixTriadTropicalIntToBlockMatrix_pubKeyA_eq_stickel_monomial`,
    `matrixTriadTropicalIntToBlockMatrix_sharedKeyA_eq_stickel_monomial`.
  * Lines 163–165 (Definition): `IsTwoSidedDlpSol`, `IsShiftedTwoSidedDlpSol`.
  * Lines 233–241: `Eq5System`, `eq5System_iff_nat`.
  * Lines 245–268: `ttdlCore`, `csr_shifted_twoSided_apply_of_mem`,
    `TtdlUniformShift`, `TtdlCandidate`, `ttdlCore_period_left`, `ttdlCore_period_right`,
    `ttdl_completeness_of_le`, `ttdl_soundness_on_critical_block`,
    `ttdl_heuristic_counterexample`.
  * Lines 335–368 (Section 6 & `\ref{IsomorphismMatrix}`): `pubKeyA`, `pubKeyB`, `sharedKeyA`,
    `sharedKeyB`, `keyExchange_correctness`, `pubKey_isTwoSidedDlpSol`,
    `keyExchange_attack_of_twoSidedDlpSol`, `triadTwoSidedDlp_iff_block`,
    `triadTwoSidedDlp_iff_tropicalInt`, `matrixTriadTropicalIntToExt`,
    `triadTwoSidedDlp_iff_tropicalExt`, `keyExchange_attack_of_tropicalTwoSidedDlp`,
    `keWitness_summary`.

## Formalization Notes

* In `Arkiv.tex` (`arXiv:2503.04555v1`), lines 254–266, the candidate check
  tests `i ∈ Z, j ∈ W` only and loops up to `l_Z, l_W` inclusive (repeating `0` at `l_Z, l_W`);
  as noted at line 367 ("heuristic algorithm"), ignoring non-critical entries can admit false
  positives outside `Z × W` (`ttdl_heuristic_counterexample`).
-/

public section

namespace Papers.arxiv_2503_04555

open scoped Papers.arxiv_2503_04555

/-! ### 1. Two-Sided Discrete Logarithm Problem -/

section TwoSidedDlp

/-- Predicate asserting `U = D₁ ^ t₁ * M * D₂ ^ t₂` over a semiring `S`. -/
def IsTwoSidedDlpSol {n : ℕ} {S : Type*} [Semiring S]
    (D₁ M D₂ U : Matrix (Fin n) (Fin n) S) (t₁ t₂ : ℕ) : Prop := U = D₁ ^ t₁ * M * D₂ ^ t₂
/-- Definitional unfolding of `IsTwoSidedDlpSol`. -/
theorem isTwoSidedDlpSol_def {n : ℕ} {S : Type*} [Semiring S]
    (D₁ M D₂ U : Matrix (Fin n) (Fin n) S) (t₁ t₂ : ℕ) :
    IsTwoSidedDlpSol D₁ M D₂ U t₁ t₂ = (U = D₁ ^ t₁ * M * D₂ ^ t₂) := by rfl
/-- Characterization of `IsTwoSidedDlpSol`. -/
@[simp, grind =] theorem isTwoSidedDlpSol_iff {n : ℕ} {S : Type*} [Semiring S]
    {D₁ M D₂ U : Matrix (Fin n) (Fin n) S} {t₁ t₂ : ℕ} :
    IsTwoSidedDlpSol D₁ M D₂ U t₁ t₂ ↔ U = D₁ ^ t₁ * M * D₂ ^ t₂ := by rfl

/-- Predicate asserting `U = trop(τ) • (D₁ ^ t₁ * M * D₂ ^ t₂)` over `TropicalExt R`. -/
def IsShiftedTwoSidedDlpSol {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (D₁ M D₂ U : Matrix (Fin n) (Fin n) (TropicalExt R)) (t₁ t₂ : ℕ) (τ : R) : Prop :=
  U = MaxTropical.trop (τ : WithBot R) • (D₁ ^ t₁ * M * D₂ ^ t₂)
/-- Definitional unfolding of `IsShiftedTwoSidedDlpSol`. -/
theorem isShiftedTwoSidedDlpSol_def {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (D₁ M D₂ U : Matrix (Fin n) (Fin n) (TropicalExt R)) (t₁ t₂ : ℕ)
    (τ : R) : IsShiftedTwoSidedDlpSol D₁ M D₂ U t₁ t₂ τ =
      (U = MaxTropical.trop (τ : WithBot R) • (D₁ ^ t₁ * M * D₂ ^ t₂)) := by rfl
/-- Characterization of `IsShiftedTwoSidedDlpSol`. -/
@[simp, grind =] theorem isShiftedTwoSidedDlpSol_iff {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {D₁ M D₂ U : Matrix (Fin n) (Fin n) (TropicalExt R)} {t₁ t₂ : ℕ}
    {τ : R} : IsShiftedTwoSidedDlpSol D₁ M D₂ U t₁ t₂ τ ↔
      U = MaxTropical.trop (τ : WithBot R) • (D₁ ^ t₁ * M * D₂ ^ t₂) := by rfl

/-- Unshifted tropical two-sided DLP solutions coincide with shifted solutions at `τ = 0`. -/
theorem isTwoSidedDlpSol_iff_shifted_zero {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (D₁ M D₂ U : Matrix (Fin n) (Fin n) (TropicalExt R)) (t₁ t₂ : ℕ) :
    IsTwoSidedDlpSol D₁ M D₂ U t₁ t₂ ↔ IsShiftedTwoSidedDlpSol D₁ M D₂ U t₁ t₂ 0 := by
  have h0 : MaxTropical.trop ((0 : R) : WithBot R) = (1 : TropicalExt R) := rfl
  rw [isTwoSidedDlpSol_iff, isShiftedTwoSidedDlpSol_iff, h0, one_smul]

/-- Injective matrix semiring homomorphisms preserve and reflect two-sided DLP solutions. -/
theorem isTwoSidedDlpSol_hom_iff {n m : ℕ} {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂]
    {Φ : Matrix (Fin n) (Fin n) S₁ →+* Matrix (Fin m) (Fin m) S₂} (hΦ : Function.Injective Φ)
    (D₁ M D₂ U : Matrix (Fin n) (Fin n) S₁) (t₁ t₂ : ℕ) :
    IsTwoSidedDlpSol (Φ D₁) (Φ M) (Φ D₂) (Φ U) t₁ t₂ ↔ IsTwoSidedDlpSol D₁ M D₂ U t₁ t₂ := by
  rw [isTwoSidedDlpSol_iff, isTwoSidedDlpSol_iff, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
    hΦ.eq_iff]

/-- Entrywise application of an injective semiring homomorphism preserves and reflects two-sided
discrete logarithm solutions. -/
theorem isTwoSidedDlpSol_map_iff {n : ℕ} {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂]
    {φ : S₁ →+* S₂} (hφ : Function.Injective φ)
    (D₁ M D₂ U : Matrix (Fin n) (Fin n) S₁) (t₁ t₂ : ℕ) :
    IsTwoSidedDlpSol (D₁.map φ) (M.map φ) (D₂.map φ) (U.map φ) t₁ t₂ ↔
      IsTwoSidedDlpSol D₁ M D₂ U t₁ t₂ := by
  have hinj : Function.Injective (φ.mapMatrix : Matrix (Fin n) (Fin n) S₁ →+* _) := by
    intro A B hAB; ext i j; exact hφ (congrFun (congrFun hAB i) j)
  simpa only [RingHom.mapMatrix_apply] using isTwoSidedDlpSol_hom_iff hinj D₁ M D₂ U t₁ t₂

end TwoSidedDlp

/-! ### 2. CSR Block Identity, Shifted Linear System, and TTDL Analysis -/

section TtdlAnalysis

private lemma trop_coe_mul {R : Type*} [Add R] (a b : R) :
    MaxTropical.trop (a : WithBot R) * MaxTropical.trop (b : WithBot R) =
      MaxTropical.trop ((a + b : R) : WithBot R) :=
  MaxTropical.untrop_injective rfl

private lemma trop_coe_pow {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m : R) (k : ℕ) : (MaxTropical.trop (m : WithBot R)) ^ k =
      MaxTropical.trop (((k : R) * m : R) : WithBot R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, trop_coe_mul]
    exact congrArg (fun r : R ↦ MaxTropical.trop (r : WithBot R))
      (by simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul])

section CoreDefs
variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- CSR core matrix `S_Z ^ r₁ * R_Z * M * C_W * S_W ^ r₂` for cycles `Z, W` and remainders
`r₁, r₂`. -/
def ttdlCore (D₁ M D₂ : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z W : SimpleCycle n) (r₁ r₂ : ℕ) : Matrix (Fin n) (Fin n) (TropicalExt R) :=
  csrS D₁ Z ^ r₁ * csrR D₁ Z * M * csrC D₂ W * csrS D₂ W ^ r₂
/-- Definitional unfolding of `ttdlCore`. -/
theorem ttdlCore_def (D₁ M D₂ : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z W : SimpleCycle n) (r₁ r₂ : ℕ) : ttdlCore D₁ M D₂ Z W r₁ r₂ =
      csrS D₁ Z ^ r₁ * csrR D₁ Z * M * csrC D₂ W * csrS D₂ W ^ r₂ := by rfl
/-- Entrywise evaluation of `ttdlCore`. -/
theorem ttdlCore_apply (D₁ M D₂ : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z W : SimpleCycle n) (r₁ r₂ : ℕ) (i j : Fin n) : ttdlCore D₁ M D₂ Z W r₁ r₂ i j =
      (csrS D₁ Z ^ r₁ * csrR D₁ Z * M * csrC D₂ W * csrS D₂ W ^ r₂) i j := by rfl

/-- Modular periodicity of `ttdlCore` in the left exponent `r₁` when `Z` is critical for `D₁`. -/
theorem ttdlCore_mod_left {D₁ : Matrix (Fin n) (Fin n) (TropicalExt R)}
    (M D₂ : Matrix (Fin n) (Fin n) (TropicalExt R)) {Z : SimpleCycle n}
    (hZ : IsCriticalCycle D₁ Z) (W : SimpleCycle n) (r₁ r₂ : ℕ) :
    ttdlCore D₁ M D₂ Z W r₁ r₂ = ttdlCore D₁ M D₂ Z W (r₁ % Z.length) r₂ := by
  rw [ttdlCore_def, ttdlCore_def, csrS_pow_mul_csrR_mod hZ r₁]

/-- Modular periodicity of `ttdlCore` in the right exponent `r₂` when `W` is critical for `D₂`. -/
theorem ttdlCore_mod_right (D₁ M : Matrix (Fin n) (Fin n) (TropicalExt R))
    {D₂ : Matrix (Fin n) (Fin n) (TropicalExt R)} (Z : SimpleCycle n) {W : SimpleCycle n}
    (hW : IsCriticalCycle D₂ W) (r₁ r₂ : ℕ) :
    ttdlCore D₁ M D₂ Z W r₁ r₂ = ttdlCore D₁ M D₂ Z W r₁ (r₂ % W.length) := by
  rw [ttdlCore_def, ttdlCore_def,
    Matrix.mul_assoc (csrS D₁ Z ^ r₁ * csrR D₁ Z * M) (csrC D₂ W) (csrS D₂ W ^ r₂),
    csrC_mul_csrS_pow_mod hW r₂, ← Matrix.mul_assoc]

/-- At the upper loop bound `r₁ = Z.length`, `ttdlCore` repeats `r₁ = 0` on `Z × W`. -/
theorem ttdlCore_period_left {D₁ : Matrix (Fin n) (Fin n) (TropicalExt R)}
    (M D₂ : Matrix (Fin n) (Fin n) (TropicalExt R)) {Z : SimpleCycle n}
    (hZ : IsCriticalCycle D₁ Z) (W : SimpleCycle n) (r₂ : ℕ)
    {i j : Fin n} (_hi : i ∈ Z) (_hj : j ∈ W) :
    ttdlCore D₁ M D₂ Z W Z.length r₂ i j = ttdlCore D₁ M D₂ Z W 0 r₂ i j := by
  rw [ttdlCore_mod_left M D₂ hZ W Z.length r₂, Nat.mod_self]

/-- At the upper loop bound `r₂ = W.length`, `ttdlCore` repeats `r₂ = 0` on `Z × W`. -/
theorem ttdlCore_period_right (D₁ M : Matrix (Fin n) (Fin n) (TropicalExt R))
    {D₂ : Matrix (Fin n) (Fin n) (TropicalExt R)} (Z : SimpleCycle n) {W : SimpleCycle n}
    (hW : IsCriticalCycle D₂ W) (r₁ : ℕ) {i j : Fin n} (_hi : i ∈ Z) (_hj : j ∈ W) :
    ttdlCore D₁ M D₂ Z W r₁ W.length i j = ttdlCore D₁ M D₂ Z W r₁ 0 i j := by
  rw [ttdlCore_mod_right D₁ M Z hW r₁ W.length, Nat.mod_self]

/-- Exact CSR factorization of `(D₁ ^ t₁ * M * D₂ ^ t₂) i j` for critical vertices `i ∈ Z, j ∈ W`
once `(n - 1) * Z.length ≤ t₁` and `(n - 1) * W.length ≤ t₂`. -/
theorem csr_twoSided_pow_mul_apply_of_mem
    {D₁ M D₂ : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z W : SimpleCycle n} (hZ : IsCriticalCycle D₁ Z) (hW : IsCriticalCycle D₂ W)
    {t₁ t₂ : ℕ} (ht₁ : (n - 1) * Z.length ≤ t₁) (ht₂ : (n - 1) * W.length ≤ t₂)
    {i j : Fin n} (hi : i ∈ Z) (hj : j ∈ W) :
    (D₁ ^ t₁ * M * D₂ ^ t₂) i j = cycleMean D₁ ^ t₁ * cycleMean D₂ ^ t₂ *
        ttdlCore D₁ M D₂ Z W (t₁ % Z.length) (t₂ % W.length) i j := by
  set L := csrS D₁ Z ^ (t₁ % Z.length) * csrR D₁ Z
  set K := csrC D₂ W * csrS D₂ W ^ (t₂ % W.length)
  have hcore : ttdlCore D₁ M D₂ Z W (t₁ % Z.length) (t₂ % W.length) = L * M * K := by
    rw [ttdlCore_def, Matrix.mul_assoc (L * M) (csrC D₂ W) (csrS D₂ W ^ (t₂ % W.length))]
  rw [hcore, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [pow_apply_eq_csrS_mul_csrR_of_mem_left_of_pred_mul_le hZ ht₁ hi u,
    pow_apply_eq_csrC_mul_csrS_of_mem_right_of_pred_mul_le hW ht₂ v hj]
  ring

/-- On critical vertices `i ∈ Z, j ∈ W`, any shifted two-sided DLP solution with
`(n - 1) * Z.length ≤ t₁` and `(n - 1) * W.length ≤ t₂` factors as
`trop(τ) * λ(D₁) ^ t₁ * λ(D₂) ^ t₂` times `ttdlCore`. -/
theorem csr_shifted_twoSided_apply_of_mem
    {D₁ M D₂ U : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z W : SimpleCycle n} {t₁ t₂ : ℕ} {τ : R}
    (hZ : IsCriticalCycle D₁ Z) (hW : IsCriticalCycle D₂ W)
    (ht₁ : (n - 1) * Z.length ≤ t₁) (ht₂ : (n - 1) * W.length ≤ t₂)
    {i j : Fin n} (hi : i ∈ Z) (hj : j ∈ W)
    (hU : IsShiftedTwoSidedDlpSol D₁ M D₂ U t₁ t₂ τ) :
    U i j = MaxTropical.trop (τ : WithBot R) * cycleMean D₁ ^ t₁ * cycleMean D₂ ^ t₂ *
      ttdlCore D₁ M D₂ Z W (t₁ % Z.length) (t₂ % W.length) i j := by
  rw [isShiftedTwoSidedDlpSol_iff.mp hU, Matrix.smul_apply, smul_eq_mul,
    csr_twoSided_pow_mul_apply_of_mem hZ hW ht₁ ht₂ hi hj]
  ring

end CoreDefs

section SystemAndAlgorithm

/-- Linear equation and lower-bound inequalities relating the critical-subblock shift `β`, global
shift `τ`, cycle means `lam₁, lam₂`, cycle lengths `lZ, lW`, remainders `r₁, r₂`, and quotients
`x, y`. -/
def Eq5System {R : Type*} [Field R] [LinearOrder R]
    (n lZ lW r₁ r₂ : ℕ) (lam₁ lam₂ β τ : R) (x y : ℕ) : Prop :=
  β - τ - lam₁ * (r₁ : R) - lam₂ * (r₂ : R) =
    (lam₁ * (lZ : R)) * (x : R) + (lam₂ * (lW : R)) * (y : R) ∧
  (((n : R) - 1) * (lZ : R) - (r₁ : R)) / (lZ : R) ≤ (x : R) ∧
  (((n : R) - 1) * (lW : R) - (r₂ : R)) / (lW : R) ≤ (y : R)
/-- Definitional unfolding of `Eq5System`. -/
theorem eq5System_def {R : Type*} [Field R] [LinearOrder R]
    (n lZ lW r₁ r₂ : ℕ) (lam₁ lam₂ β τ : R) (x y : ℕ) :
    Eq5System n lZ lW r₁ r₂ lam₁ lam₂ β τ x y =
      (β - τ - lam₁ * (r₁ : R) - lam₂ * (r₂ : R) =
          (lam₁ * (lZ : R)) * (x : R) + (lam₂ * (lW : R)) * (y : R) ∧
        (((n : R) - 1) * (lZ : R) - (r₁ : R)) / (lZ : R) ≤ (x : R) ∧
        (((n : R) - 1) * (lW : R) - (r₂ : R)) / (lW : R) ≤ (y : R)) := by rfl
/-- Characterization of `Eq5System`. -/
@[simp, grind =] theorem eq5System_iff {R : Type*} [Field R] [LinearOrder R]
    {n lZ lW r₁ r₂ : ℕ} {lam₁ lam₂ β τ : R} {x y : ℕ} :
    Eq5System n lZ lW r₁ r₂ lam₁ lam₂ β τ x y ↔
      β - τ - lam₁ * (r₁ : R) - lam₂ * (r₂ : R) =
          (lam₁ * (lZ : R)) * (x : R) + (lam₂ * (lW : R)) * (y : R) ∧
        (((n : R) - 1) * (lZ : R) - (r₁ : R)) / (lZ : R) ≤ (x : R) ∧
        (((n : R) - 1) * (lW : R) - (r₂ : R)) / (lW : R) ≤ (y : R) := by rfl

/-- Over any strictly ordered field `R`, when `0 < n`, `0 < lZ`, and `0 < lW`, the fractional
lower bounds in `Eq5System` are equivalent to `(n - 1) * lZ ≤ lZ * x + r₁` and
`(n - 1) * lW ≤ lW * y + r₂`. -/
theorem eq5System_iff_nat {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n lZ lW r₁ r₂ : ℕ} (hn : 0 < n) (hlZ : 0 < lZ) (hlW : 0 < lW)
    (lam₁ lam₂ β τ : R) (x y : ℕ) :
    Eq5System n lZ lW r₁ r₂ lam₁ lam₂ β τ x y ↔
      β - τ - lam₁ * (r₁ : R) - lam₂ * (r₂ : R) =
        (lam₁ * (lZ : R)) * (x : R) + (lam₂ * (lW : R)) * (y : R) ∧
      (n - 1) * lZ ≤ lZ * x + r₁ ∧ (n - 1) * lW ≤ lW * y + r₂ := by
  have hlZ_pos : (0 : R) < (lZ : R) := Nat.cast_pos.mpr hlZ
  have hlW_pos : (0 : R) < (lW : R) := Nat.cast_pos.mpr hlW
  have hn1 : ((n : R) - 1) = ((n - 1 : ℕ) : R) := by simpa using (Nat.cast_sub hn).symm
  have hineqZ : (((n : R) - 1) * (lZ : R) - (r₁ : R)) / (lZ : R) ≤ (x : R) ↔
      (n - 1) * lZ ≤ lZ * x + r₁ := by
    rw [div_le_iff₀ hlZ_pos, sub_le_iff_le_add, hn1, mul_comm (x : R) (lZ : R)]; norm_cast
  have hineqW : (((n : R) - 1) * (lW : R) - (r₂ : R)) / (lW : R) ≤ (y : R) ↔
      (n - 1) * lW ≤ lW * y + r₂ := by
    rw [div_le_iff₀ hlW_pos, sub_le_iff_le_add, hn1, mul_comm (y : R) (lW : R)]; norm_cast
  rw [eq5System_iff, hineqZ, hineqW]

/-- Uniform finite shift condition on `Z × W`: every `Core i j` with `i ∈ Z, j ∈ W` is nonzero
and satisfies `U i j = trop(β) * Core i j`. -/
def TtdlUniformShift {n : ℕ} {R : Type*} [Add R]
    (U Core : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z W : SimpleCycle n) (β : R) : Prop :=
  ∀ i j : Fin n, i ∈ Z → j ∈ W →
    Core i j ≠ 0 ∧ U i j = MaxTropical.trop (β : WithBot R) * Core i j
/-- Definitional unfolding of `TtdlUniformShift`. -/
theorem ttdlUniformShift_def {n : ℕ} {R : Type*} [Add R]
    (U Core : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z W : SimpleCycle n) (β : R) :
    TtdlUniformShift U Core Z W β = ∀ i j : Fin n, i ∈ Z → j ∈ W →
      Core i j ≠ 0 ∧ U i j = MaxTropical.trop (β : WithBot R) * Core i j := by rfl
/-- Characterization of `TtdlUniformShift`. -/
@[simp, grind =] theorem ttdlUniformShift_iff {n : ℕ} {R : Type*} [Add R]
    {U Core : Matrix (Fin n) (Fin n) (TropicalExt R)} {Z W : SimpleCycle n} {β : R} :
    TtdlUniformShift U Core Z W β ↔ ∀ i j : Fin n, i ∈ Z → j ∈ W →
      Core i j ≠ 0 ∧ U i j = MaxTropical.trop (β : WithBot R) * Core i j := by rfl

/-- Acceptance predicate for a candidate `(r₁, r₂, x, y, β, τ)` in the CSR shifted tropical
two-sided discrete logarithm procedure on critical cycles `Z, W`. -/
def TtdlCandidate {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (D₁ M D₂ U : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z W : SimpleCycle n) (lam₁ lam₂ : R) (r₁ r₂ x y : ℕ) (β τ : R) : Prop :=
  r₁ ≤ Z.length ∧ r₂ ≤ W.length ∧ cycleMean D₁ = MaxTropical.trop (lam₁ : WithBot R) ∧
  cycleMean D₂ = MaxTropical.trop (lam₂ : WithBot R) ∧
  TtdlUniformShift U (ttdlCore D₁ M D₂ Z W r₁ r₂) Z W β ∧
  Eq5System n Z.length W.length r₁ r₂ lam₁ lam₂ β τ x y
/-- Definitional unfolding of `TtdlCandidate`. -/
theorem ttdlCandidate_def {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (D₁ M D₂ U : Matrix (Fin n) (Fin n) (TropicalExt R))
    (Z W : SimpleCycle n) (lam₁ lam₂ : R) (r₁ r₂ x y : ℕ) (β τ : R) :
    TtdlCandidate D₁ M D₂ U Z W lam₁ lam₂ r₁ r₂ x y β τ =
      (r₁ ≤ Z.length ∧ r₂ ≤ W.length ∧ cycleMean D₁ = MaxTropical.trop (lam₁ : WithBot R) ∧
        cycleMean D₂ = MaxTropical.trop (lam₂ : WithBot R) ∧
        TtdlUniformShift U (ttdlCore D₁ M D₂ Z W r₁ r₂) Z W β ∧
        Eq5System n Z.length W.length r₁ r₂ lam₁ lam₂ β τ x y) := by rfl
/-- Characterization of `TtdlCandidate`. -/
@[simp, grind =] theorem ttdlCandidate_iff {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {D₁ M D₂ U : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z W : SimpleCycle n} {lam₁ lam₂ : R} {r₁ r₂ x y : ℕ} {β τ : R} :
    TtdlCandidate D₁ M D₂ U Z W lam₁ lam₂ r₁ r₂ x y β τ ↔
      r₁ ≤ Z.length ∧ r₂ ≤ W.length ∧ cycleMean D₁ = MaxTropical.trop (lam₁ : WithBot R) ∧
      cycleMean D₂ = MaxTropical.trop (lam₂ : WithBot R) ∧
      TtdlUniformShift U (ttdlCore D₁ M D₂ Z W r₁ r₂) Z W β ∧
      Eq5System n Z.length W.length r₁ r₂ lam₁ lam₂ β τ x y := by rfl

/-- Completeness of `TtdlCandidate` on genuine shifted two-sided DLP instances satisfying
`(n - 1) * Z.length ≤ t₁`, `(n - 1) * W.length ≤ t₂`, and finite critical subblock `Z × W`. -/
theorem ttdl_completeness_of_le {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {D₁ M D₂ U : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z W : SimpleCycle n} {lam₁ lam₂ : R} {t₁ t₂ : ℕ} {τ : R}
    (hZ : IsCriticalCycle D₁ Z) (hW : IsCriticalCycle D₂ W)
    (hlam₁ : cycleMean D₁ = MaxTropical.trop (lam₁ : WithBot R))
    (hlam₂ : cycleMean D₂ = MaxTropical.trop (lam₂ : WithBot R))
    (ht₁ : (n - 1) * Z.length ≤ t₁) (ht₂ : (n - 1) * W.length ≤ t₂)
    (hU : IsShiftedTwoSidedDlpSol D₁ M D₂ U t₁ t₂ τ)
    (hfin : ∀ i j : Fin n, i ∈ Z → j ∈ W →
      ttdlCore D₁ M D₂ Z W (t₁ % Z.length) (t₂ % W.length) i j ≠ 0) :
    let r₁ := t₁ % Z.length; let r₂ := t₂ % W.length
    let x := t₁ / Z.length; let y := t₂ / W.length
    let β := τ + (t₁ : R) * lam₁ + (t₂ : R) * lam₂
    r₁ < Z.length ∧ r₂ < W.length ∧ t₁ = Z.length * x + r₁ ∧ t₂ = W.length * y + r₂ ∧
      TtdlCandidate D₁ M D₂ U Z W lam₁ lam₂ r₁ r₂ x y β τ := by
  intro r₁ r₂ x y β
  have hlZ : 0 < Z.length := Z.length_pos
  have hlW : 0 < W.length := W.length_pos
  have hr₁ : r₁ < Z.length := Nat.mod_lt t₁ hlZ
  have hr₂ : r₂ < W.length := Nat.mod_lt t₂ hlW
  have ht₁_eq : t₁ = Z.length * x + r₁ := (Nat.div_add_mod t₁ Z.length).symm
  have ht₂_eq : t₂ = W.length * y + r₂ := (Nat.div_add_mod t₂ W.length).symm
  refine ⟨hr₁, hr₂, ht₁_eq, ht₂_eq, ttdlCandidate_iff.mpr ⟨hr₁.le, hr₂.le, hlam₁, hlam₂, ?_, ?_⟩⟩
  · rw [ttdlUniformShift_iff]; intro i j hi hj
    refine ⟨hfin i j hi hj, ?_⟩
    rw [csr_shifted_twoSided_apply_of_mem hZ hW ht₁ ht₂ hi hj hU, hlam₁, hlam₂,
      trop_coe_pow, trop_coe_pow, trop_coe_mul, trop_coe_mul]
  · rw [eq5System_iff_nat (lt_of_lt_of_le hlZ Z.length_le) hlZ hlW]
    refine ⟨?_, ?_, ?_⟩
    · have ht₁_cast : (t₁ : R) = (Z.length : R) * (x : R) + (r₁ : R) := by exact_mod_cast ht₁_eq
      have ht₂_cast : (t₂ : R) = (W.length : R) * (y : R) + (r₂ : R) := by exact_mod_cast ht₂_eq
      dsimp only [β]; rw [ht₁_cast, ht₂_cast]; ring
    · rwa [← ht₁_eq]
    · rwa [← ht₂_eq]

/-- Critical-block soundness of `TtdlCandidate`: for every accepted candidate
`(r₁, r₂, x, y, β, τ)`, `U` agrees with `trop(τ) • (D₁ ^ (Z.length * x + r₁) * M *
D₂ ^ (W.length * y + r₂))` on all critical vertices `i ∈ Z, j ∈ W`. -/
theorem ttdl_soundness_on_critical_block {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {D₁ M D₂ U : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z W : SimpleCycle n} {lam₁ lam₂ : R} {r₁ r₂ x y : ℕ} {β τ : R}
    (hZ : IsCriticalCycle D₁ Z) (hW : IsCriticalCycle D₂ W)
    (hcand : TtdlCandidate D₁ M D₂ U Z W lam₁ lam₂ r₁ r₂ x y β τ)
    {i j : Fin n} (hi : i ∈ Z) (hj : j ∈ W) :
    U i j = (MaxTropical.trop (τ : WithBot R) •
        (D₁ ^ (Z.length * x + r₁) * M * D₂ ^ (W.length * y + r₂))) i j := by
  obtain ⟨_, _, hlam₁, hlam₂, hshift, heq5⟩ := ttdlCandidate_iff.mp hcand
  have hlZ : 0 < Z.length := Z.length_pos
  have hlW : 0 < W.length := W.length_pos
  obtain ⟨hlin, ht₁, ht₂⟩ :=
    (eq5System_iff_nat (Fin.pos i) hlZ hlW lam₁ lam₂ β τ x y).mp heq5
  set t₁' := Z.length * x + r₁; set t₂' := W.length * y + r₂
  have hu := (ttdlUniformShift_iff.mp hshift i j hi hj).2
  have hmod₁ : t₁' % Z.length = r₁ % Z.length := by
    dsimp only [t₁']; rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  have hmod₂ : t₂' % W.length = r₂ % W.length := by
    dsimp only [t₂']; rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  have hcore : ttdlCore D₁ M D₂ Z W (t₁' % Z.length) (t₂' % W.length) =
      ttdlCore D₁ M D₂ Z W r₁ r₂ := by
    rw [hmod₁, hmod₂, ← ttdlCore_mod_left M D₂ hZ W r₁ (r₂ % W.length),
      ← ttdlCore_mod_right D₁ M Z hW r₁ r₂]
  have hβ : β = τ + (t₁' : R) * lam₁ + (t₂' : R) * lam₂ := by
    have ht₁_cast : (t₁' : R) = (Z.length : R) * (x : R) + (r₁ : R) := by
      dsimp only [t₁']; norm_cast
    have ht₂_cast : (t₂' : R) = (W.length : R) * (y : R) + (r₂ : R) := by
      dsimp only [t₂']; norm_cast
    rw [ht₁_cast, ht₂_cast]; linarith
  rw [Matrix.smul_apply, smul_eq_mul, csr_twoSided_pow_mul_apply_of_mem hZ hW ht₁ ht₂ hi hj,
    hcore, hlam₁, hlam₂, trop_coe_pow, trop_coe_pow, ← mul_assoc, ← mul_assoc, trop_coe_mul,
    trop_coe_mul, ← hβ, hu]

end SystemAndAlgorithm

section HeuristicCounterexample

private def ft (q : ℚ) : TropicalExt ℚ := MaxTropical.trop (q : WithBot ℚ)

private def diag2 (a b : TropicalExt ℚ) : Matrix (Fin 2) (Fin 2) (TropicalExt ℚ) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0

private lemma diag2_one : diag2 1 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma diag2_mul (a₁ b₁ a₂ b₂ : TropicalExt ℚ) :
    diag2 a₁ b₁ * diag2 a₂ b₂ = diag2 (a₁ * a₂) (b₁ * b₂) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [diag2]

private lemma diag2_pow (a b : TropicalExt ℚ) (k : ℕ) :
    (diag2 a b) ^ k = diag2 (a ^ k) (b ^ k) := by
  induction k with
  | zero => simp [diag2_one]
  | succ k ih => rw [pow_succ, ih, diag2_mul, ← pow_succ, ← pow_succ]

private lemma cycleMean_diag2 {a b : ℚ} (hab : b ≤ a) :
    cycleMean (diag2 (ft a) (ft b)) = ft a := by
  rw [cycleMean_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]; simp only [Finset.sup_insert, Finset.sup_singleton]
  have h1 : (Finset.univ.sup fun i : Fin 2 ↦
      tropRoot 1 ((diag2 (ft a) (ft b) ^ 1) i i)) = ft a := by
    rw [← finset_sum_eq_sup, Fin.sum_univ_two]
    have h00 : (diag2 (ft a) (ft b) ^ 1) 0 0 = ft a := by rw [pow_one]; rfl
    have h11 : (diag2 (ft a) (ft b) ^ 1) 1 1 = ft b := by rw [pow_one]; rfl
    rw [h00, h11, tropRoot_one, tropRoot_one]; apply MaxTropical.untrop_injective
    change max (a : WithBot ℚ) (b : WithBot ℚ) = (a : WithBot ℚ)
    rw [← WithBot.coe_max, max_eq_left hab]
  have h2 : (Finset.univ.sup fun i : Fin 2 ↦
      tropRoot 2 ((diag2 (ft a) (ft b) ^ 2) i i)) = ft a := by
    rw [← finset_sum_eq_sup, Fin.sum_univ_two]
    have h00 : (diag2 (ft a) (ft b) ^ 2) 0 0 = ft ((2 : ℚ) * a) := by
      rw [diag2_pow]; exact trop_coe_pow a 2
    have h11 : (diag2 (ft a) (ft b) ^ 2) 1 1 = ft ((2 : ℚ) * b) := by
      rw [diag2_pow]; exact trop_coe_pow b 2
    have hr0 : tropRoot 2 (ft ((2 : ℚ) * a)) = ft a := by
      dsimp only [ft]; rw [tropRoot_trop_coe (by decide : 0 < 2)]
      exact congrArg (fun q : ℚ ↦ MaxTropical.trop (q : WithBot ℚ)) (by norm_num)
    have hr1 : tropRoot 2 (ft ((2 : ℚ) * b)) = ft b := by
      dsimp only [ft]; rw [tropRoot_trop_coe (by decide : 0 < 2)]
      exact congrArg (fun q : ℚ ↦ MaxTropical.trop (q : WithBot ℚ)) (by norm_num)
    rw [h00, h11, hr0, hr1]; apply MaxTropical.untrop_injective
    change max (a : WithBot ℚ) (b : WithBot ℚ) = (a : WithBot ℚ)
    rw [← WithBot.coe_max, max_eq_left hab]
  rw [h1, h2, sup_idem]

/-- First base matrix `diag(trop 2, trop 1)` for the heuristic false-positive counterexample. -/
def ttdlCounterD₁ : Matrix (Fin 2) (Fin 2) (TropicalExt ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then MaxTropical.trop ((2 : ℚ) : WithBot ℚ)
    else if i = 1 ∧ j = 1 then MaxTropical.trop ((1 : ℚ) : WithBot ℚ) else 0

/-- Second base matrix `diag(trop 2, trop 0)` for the heuristic false-positive counterexample. -/
def ttdlCounterD₂ : Matrix (Fin 2) (Fin 2) (TropicalExt ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then MaxTropical.trop ((2 : ℚ) : WithBot ℚ)
    else if i = 1 ∧ j = 1 then MaxTropical.trop ((0 : ℚ) : WithBot ℚ) else 0

/-- Target matrix `U = D₁ ^ 7 * 1 * D₂ ^ 7` for the heuristic false-positive counterexample. -/
def ttdlCounterU : Matrix (Fin 2) (Fin 2) (TropicalExt ℚ) :=
  ttdlCounterD₁ ^ 7 * 1 * ttdlCounterD₂ ^ 7

/-- Critical cycle `Z = [0]` of length `1` shared by `ttdlCounterD₁` and `ttdlCounterD₂`. -/
def ttdlCounterCycle : SimpleCycle 2 := ⟨[0], by decide, by decide⟩

private lemma isCriticalCycle_diag2 {a b : ℚ} (hab : b ≤ a) :
    IsCriticalCycle (diag2 (ft a) (ft b)) ttdlCounterCycle := by
  have hat0 : ttdlCounterCycle.at 0 = 0 := by rw [SimpleCycle.at_def]; decide
  have hat1 : ttdlCounterCycle.at 1 = 0 := by rw [SimpleCycle.at_def]; decide
  rw [isCriticalCycle_iff, cycleMean_diag2 hab]
  refine ⟨fun h ↦ by simpa [ft] using congrArg MaxTropical.untrop h, ?_⟩
  rw [SimpleCycle.cycleWeight_def]
  change (∏ k : Fin 1,
    diag2 (ft a) (ft b) (ttdlCounterCycle.at k.1) (ttdlCounterCycle.at (k.1 + 1))) = (ft a) ^ 1
  simp [hat0, hat1, diag2]

private lemma diag2_prod_pow (a₁ b₁ a₂ b₂ : ℚ) (k₁ k₂ : ℕ) :
    diag2 (ft a₁) (ft b₁) ^ k₁ * (1 : Matrix (Fin 2) (Fin 2) (TropicalExt ℚ)) *
        diag2 (ft a₂) (ft b₂) ^ k₂ =
      diag2 (ft ((k₁ : ℚ) * a₁ + (k₂ : ℚ) * a₂)) (ft ((k₁ : ℚ) * b₁ + (k₂ : ℚ) * b₂)) := by
  rw [mul_one, diag2_pow, diag2_pow, diag2_mul]; dsimp only [ft]
  rw [trop_coe_pow, trop_coe_pow, trop_coe_pow, trop_coe_pow, trop_coe_mul, trop_coe_mul]

/-- Genuine-domain counterexample showing why the critical-block check is heuristic on the full
matrix: `ttdlCounterU = D₁ ^ 7 * 1 * D₂ ^ 7` is a true unshifted two-sided DLP instance, `Z = [0]`
is critical for both `D₁` and `D₂`, and `(r₁, r₂, x, y, β, τ) = (0, 0, 6, 8, 28, 0)` satisfies
`TtdlCandidate` well above `csrTweak`, yet `(t₁', t₂') = (6, 8)` fails at the non-critical entry
`(1, 1)` (`trop 6 ≠ trop 7`). -/
theorem ttdl_heuristic_counterexample :
    IsTwoSidedDlpSol ttdlCounterD₁ 1 ttdlCounterD₂ ttdlCounterU 7 7 ∧
      IsCriticalCycle ttdlCounterD₁ ttdlCounterCycle ∧
      IsCriticalCycle ttdlCounterD₂ ttdlCounterCycle ∧
      csrTweak 2 ttdlCounterCycle ≤ ttdlCounterCycle.length * 6 + 0 ∧
      csrTweak 2 ttdlCounterCycle ≤ ttdlCounterCycle.length * 8 + 0 ∧
      TtdlCandidate ttdlCounterD₁ 1 ttdlCounterD₂ ttdlCounterU
        ttdlCounterCycle ttdlCounterCycle 2 2 0 0 6 8 28 0 ∧
      ¬ IsTwoSidedDlpSol ttdlCounterD₁ 1 ttdlCounterD₂ ttdlCounterU
        (ttdlCounterCycle.length * 6 + 0) (ttdlCounterCycle.length * 8 + 0) ∧
      ¬ IsShiftedTwoSidedDlpSol ttdlCounterD₁ 1 ttdlCounterD₂ ttdlCounterU
        (ttdlCounterCycle.length * 6 + 0) (ttdlCounterCycle.length * 8 + 0) 0 := by
  let I₂ : Matrix (Fin 2) (Fin 2) (TropicalExt ℚ) := 1
  have hD₁ : ttdlCounterD₁ = diag2 (ft 2) (ft 1) := rfl
  have hD₂ : ttdlCounterD₂ = diag2 (ft 2) (ft 0) := rfl
  have hU_def : ttdlCounterU = ttdlCounterD₁ ^ 7 * I₂ * ttdlCounterD₂ ^ 7 := rfl
  have hcm₁ : cycleMean ttdlCounterD₁ = ft 2 := by rw [hD₁]; exact cycleMean_diag2 (by norm_num)
  have hcm₂ : cycleMean ttdlCounterD₂ = ft 2 := by rw [hD₂]; exact cycleMean_diag2 (by norm_num)
  have hcrit₁ : IsCriticalCycle ttdlCounterD₁ ttdlCounterCycle :=
    hD₁ ▸ isCriticalCycle_diag2 (by norm_num)
  have hcrit₂ : IsCriticalCycle ttdlCounterD₂ ttdlCounterCycle :=
    hD₂ ▸ isCriticalCycle_diag2 (by norm_num)
  have ht6 : csrTweak 2 ttdlCounterCycle ≤ 6 := by rw [csrTweak_def]; decide
  have ht8 : csrTweak 2 ttdlCounterCycle ≤ 8 := by rw [csrTweak_def]; decide
  have ht6_pred : (2 - 1) * ttdlCounterCycle.length ≤ 6 := by decide
  have h0mem : (0 : Fin 2) ∈ ttdlCounterCycle := by rw [SimpleCycle.mem_iff]; decide
  have hcore00 :
      ttdlCore ttdlCounterD₁ I₂ ttdlCounterD₂ ttdlCounterCycle ttdlCounterCycle 0 0 0 0 =
        ft 0 := by
    have hcsr :=
      csr_twoSided_pow_mul_apply_of_mem (M := I₂) hcrit₁ hcrit₂ ht6_pred ht6_pred h0mem h0mem
    have hmod : 6 % ttdlCounterCycle.length = 0 := rfl
    rw [hmod, hcm₁, hcm₂] at hcsr
    have hlhs : (ttdlCounterD₁ ^ 6 * I₂ * ttdlCounterD₂ ^ 6) 0 0 = ft 24 := by
      rw [hD₁, hD₂, diag2_prod_pow]; exact congrArg ft (by norm_num)
    have hpow24 : (ft 2) ^ 6 * (ft 2) ^ 6 = ft 24 := by
      simp only [ft, trop_coe_pow, trop_coe_mul]
      exact congrArg (fun q : ℚ ↦ MaxTropical.trop (q : WithBot ℚ)) (by norm_num)
    rw [hlhs, hpow24] at hcsr
    have h24_ne : ft 24 ≠ 0 := fun h ↦ by simpa [ft] using congrArg MaxTropical.untrop h
    have h24_id : ft 24 * ft 0 = ft 24 := by simp [ft]
    exact mul_left_cancel₀ h24_ne (hcsr.symm.trans h24_id.symm)
  have hU00 : ttdlCounterU 0 0 = ft 28 := by
    rw [hU_def, hD₁, hD₂, diag2_prod_pow]; exact congrArg ft (by norm_num)
  have hcand : TtdlCandidate ttdlCounterD₁ 1 ttdlCounterD₂ ttdlCounterU
      ttdlCounterCycle ttdlCounterCycle 2 2 0 0 6 8 28 0 := by
    rw [ttdlCandidate_iff]
    refine ⟨by decide, by decide, hcm₁, hcm₂, ?_, ?_⟩
    · rw [ttdlUniformShift_iff]
      intro i j hi hj
      have hi0 : i = 0 := by rw [SimpleCycle.mem_iff] at hi; simpa [ttdlCounterCycle] using hi
      have hj0 : j = 0 := by rw [SimpleCycle.mem_iff] at hj; simpa [ttdlCounterCycle] using hj
      subst hi0 hj0; rw [hcore00, hU00]
      exact ⟨fun h ↦ by simpa [ft] using congrArg MaxTropical.untrop h, by simp [ft]⟩
    · rw [eq5System_iff]
      refine ⟨by norm_num [SimpleCycle.length_def, ttdlCounterCycle],
        by norm_num [SimpleCycle.length_def, ttdlCounterCycle],
        by norm_num [SimpleCycle.length_def, ttdlCounterCycle]⟩
  have hnot_sol : ¬ IsTwoSidedDlpSol ttdlCounterD₁ 1 ttdlCounterD₂ ttdlCounterU 6 8 := by
    rw [isTwoSidedDlpSol_iff]
    intro hEq
    have h11 := congrFun (congrFun hEq 1) 1
    rw [hU_def] at h11
    change (ttdlCounterD₁ ^ 7 * I₂ * ttdlCounterD₂ ^ 7) 1 1 =
      (ttdlCounterD₁ ^ 6 * I₂ * ttdlCounterD₂ ^ 8) 1 1 at h11
    rw [hD₁, hD₂, diag2_prod_pow, diag2_prod_pow] at h11
    change ft ((7 : ℚ) * 1 + (7 : ℚ) * 0) = ft ((6 : ℚ) * 1 + (8 : ℚ) * 0) at h11
    have hq := congrArg MaxTropical.untrop h11
    norm_num [ft] at hq
  have hlen1 : ttdlCounterCycle.length = 1 := rfl
  refine ⟨by rw [isTwoSidedDlpSol_iff]; rfl, hcrit₁, hcrit₂, by simpa [hlen1] using ht6,
    by simpa [hlen1] using ht8, hcand, by simpa [hlen1] using hnot_sol, ?_⟩
  rw [hlen1]
  simpa [← isTwoSidedDlpSol_iff_shifted_zero] using hnot_sol

end HeuristicCounterexample

end TtdlAnalysis

/-! ### 3. Key Exchange Protocol, Triad-to-Tropical DLP Reduction, and Cryptanalysis -/

section KeyExchangeProtocol

section SemiringProtocol
variable {n : ℕ} {S : Type*} [Semiring S]

/-- First party's public key `A = X ^ a * Y ^ b` in the matrix key-exchange protocol. -/
def pubKeyA (X Y : Matrix (Fin n) (Fin n) S) (a b : ℕ) : Matrix (Fin n) (Fin n) S := X ^ a * Y ^ b
/-- Definitional unfolding of `pubKeyA`. -/
theorem pubKeyA_def (X Y : Matrix (Fin n) (Fin n) S) (a b : ℕ) :
    pubKeyA X Y a b = X ^ a * Y ^ b := by rfl

/-- Second party's public key `B = X ^ c * Y ^ d` in the matrix key-exchange protocol. -/
def pubKeyB (X Y : Matrix (Fin n) (Fin n) S) (c d : ℕ) : Matrix (Fin n) (Fin n) S := X ^ c * Y ^ d
/-- Definitional unfolding of `pubKeyB`. -/
theorem pubKeyB_def (X Y : Matrix (Fin n) (Fin n) S) (c d : ℕ) :
    pubKeyB X Y c d = X ^ c * Y ^ d := by rfl

/-- First party's shared key `K_A = X ^ a * B * Y ^ b` computed from peer public key `B`. -/
def sharedKeyA (X Y B : Matrix (Fin n) (Fin n) S) (a b : ℕ) : Matrix (Fin n) (Fin n) S :=
  X ^ a * B * Y ^ b
/-- Definitional unfolding of `sharedKeyA`. -/
theorem sharedKeyA_def (X Y B : Matrix (Fin n) (Fin n) S) (a b : ℕ) :
    sharedKeyA X Y B a b = X ^ a * B * Y ^ b := by rfl

/-- Second party's shared key `K_B = X ^ c * A * Y ^ d` computed from peer public key `A`. -/
def sharedKeyB (X Y A : Matrix (Fin n) (Fin n) S) (c d : ℕ) : Matrix (Fin n) (Fin n) S :=
  X ^ c * A * Y ^ d
/-- Definitional unfolding of `sharedKeyB`. -/
theorem sharedKeyB_def (X Y A : Matrix (Fin n) (Fin n) S) (c d : ℕ) :
    sharedKeyB X Y A c d = X ^ c * A * Y ^ d := by rfl

/-- Evaluation of `sharedKeyA` on `pubKeyB X Y c d` simplifies to `X ^ (a + c) * Y ^ (b + d)`. -/
theorem sharedKeyA_eq_pow_add (X Y : Matrix (Fin n) (Fin n) S) (a b c d : ℕ) :
    sharedKeyA X Y (pubKeyB X Y c d) a b = X ^ (a + c) * Y ^ (b + d) := by
  rw [sharedKeyA_def, pubKeyB_def, pow_add, Nat.add_comm b d, pow_add]; simp only [mul_assoc]

/-- Evaluation of `sharedKeyB` on `pubKeyA X Y a b` simplifies to `X ^ (a + c) * Y ^ (b + d)`. -/
theorem sharedKeyB_eq_pow_add (X Y : Matrix (Fin n) (Fin n) S) (a b c d : ℕ) :
    sharedKeyB X Y (pubKeyA X Y a b) c d = X ^ (a + c) * Y ^ (b + d) := by
  rw [sharedKeyB_def, pubKeyA_def, Nat.add_comm a c, pow_add, pow_add]; simp only [mul_assoc]

/-- Protocol correctness over any semiring `S`: both parties derive `K_A = K_B`. -/
theorem keyExchange_correctness (X Y : Matrix (Fin n) (Fin n) S) (a b c d : ℕ) :
    sharedKeyA X Y (pubKeyB X Y c d) a b = sharedKeyB X Y (pubKeyA X Y a b) c d := by
  rw [sharedKeyA_eq_pow_add, sharedKeyB_eq_pow_add]

/-- Every public key `pubKeyA X Y a b` is a two-sided DLP instance with `M = 1`. -/
theorem pubKey_isTwoSidedDlpSol (X Y : Matrix (Fin n) (Fin n) S) (a b : ℕ) :
    IsTwoSidedDlpSol X 1 Y (pubKeyA X Y a b) a b := by
  rw [isTwoSidedDlpSol_iff, pubKeyA_def, mul_one]

/-- Cryptanalytic key recovery over any semiring `S`: any two-sided DLP solution `(a', b')` for
`pubKeyA X Y a b` (even when `(a', b') ≠ (a, b)`) recovers the exact shared secret key. -/
theorem keyExchange_attack_of_twoSidedDlpSol
    (X Y : Matrix (Fin n) (Fin n) S) (a b c d a' b' : ℕ)
    (hsol : IsTwoSidedDlpSol X 1 Y (pubKeyA X Y a b) a' b') :
    sharedKeyA X Y (pubKeyB X Y c d) a' b' = sharedKeyA X Y (pubKeyB X Y c d) a b := by
  have hpub : pubKeyA X Y a b = pubKeyA X Y a' b' := by
    simpa [isTwoSidedDlpSol_iff, pubKeyA_def] using hsol
  rw [keyExchange_correctness X Y a' b' c d, ← hpub, ← keyExchange_correctness X Y a b c d]

end SemiringProtocol

section TriadReduction

/-- Exact equivalence between the `n × n` triad two-sided DLP over `Triad S` and the
`(3 * n) × (3 * n)` two-sided DLP over `S` via `matrixTriadToBlockMatrix`. -/
theorem triadTwoSidedDlp_iff_block {n : ℕ} {S : Type*} [Semiring S]
    (D₁ M D₂ U : Matrix (Fin n) (Fin n) (Triad S)) (t₁ t₂ : ℕ) :
    IsTwoSidedDlpSol D₁ M D₂ U t₁ t₂ ↔
      IsTwoSidedDlpSol (matrixTriadToBlockMatrix n S D₁) (matrixTriadToBlockMatrix n S M)
        (matrixTriadToBlockMatrix n S D₂) (matrixTriadToBlockMatrix n S U) t₁ t₂ :=
  (isTwoSidedDlpSol_hom_iff (matrixTriadToBlockMatrix_injective n S) D₁ M D₂ U t₁ t₂).symm

/-- Exact equivalence between the `n × n` `TriadTropicalInt` two-sided DLP and the
`(3 * n) × (3 * n)` `TropicalInt` two-sided DLP. -/
theorem triadTwoSidedDlp_iff_tropicalInt {n : ℕ}
    (D₁ M D₂ U : Matrix (Fin n) (Fin n) TriadTropicalInt) (t₁ t₂ : ℕ) :
    IsTwoSidedDlpSol D₁ M D₂ U t₁ t₂ ↔
      IsTwoSidedDlpSol (matrixTriadTropicalIntToBlockMatrix n D₁)
        (matrixTriadTropicalIntToBlockMatrix n M) (matrixTriadTropicalIntToBlockMatrix n D₂)
        (matrixTriadTropicalIntToBlockMatrix n U) t₁ t₂ :=
  (isTwoSidedDlpSol_hom_iff (matrixTriadTropicalIntToBlockMatrix_injective n) D₁ M D₂ U t₁ t₂).symm

/-- Canonical injective semiring homomorphism embedding `n × n` `TriadTropicalInt` matrices into
`(3 * n) × (3 * n)` matrices over `TropicalExt R` for any strictly ordered ring `R`. -/
def matrixTriadTropicalIntToExt (n : ℕ) (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : Matrix (Fin n) (Fin n) TriadTropicalInt →+*
      Matrix (Fin (3 * n)) (Fin (3 * n)) (TropicalExt R) :=
  (tropicalIntToRing (R := R)).mapMatrix.comp (matrixTriadTropicalIntToBlockMatrix n)
/-- Definitional unfolding of `matrixTriadTropicalIntToExt`. -/
theorem matrixTriadTropicalIntToExt_def (n : ℕ) (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : matrixTriadTropicalIntToExt n R =
      (tropicalIntToRing (R := R)).mapMatrix.comp (matrixTriadTropicalIntToBlockMatrix n) := by rfl
/-- Entrywise evaluation of `matrixTriadTropicalIntToExt`. -/
@[simp, grind =] theorem matrixTriadTropicalIntToExt_apply (n : ℕ) (R : Type*) [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] (M : Matrix (Fin n) (Fin n) TriadTropicalInt)
    (i j : Fin (3 * n)) : matrixTriadTropicalIntToExt n R M i j =
      tropicalIntToRing (R := R) (matrixTriadTropicalIntToBlockMatrix n M i j) := by rfl

/-- `matrixTriadTropicalIntToExt n R` is injective for every strictly ordered ring `R`. -/
theorem matrixTriadTropicalIntToExt_injective (n : ℕ) (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : Function.Injective (matrixTriadTropicalIntToExt n R) := by
  intro A B hAB; apply matrixTriadTropicalIntToBlockMatrix_injective n; ext i j
  exact tropicalIntToRing_injective (congrFun (congrFun hAB i) j)

/-- Exact equivalence between the `n × n` `TriadTropicalInt` two-sided DLP and the
`(3 * n) × (3 * n)` two-sided DLP over `TropicalExt R`. -/
theorem triadTwoSidedDlp_iff_tropicalExt {n : ℕ} (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (D₁ M D₂ U : Matrix (Fin n) (Fin n) TriadTropicalInt) (t₁ t₂ : ℕ) :
    IsTwoSidedDlpSol D₁ M D₂ U t₁ t₂ ↔
      IsTwoSidedDlpSol (matrixTriadTropicalIntToExt n R D₁) (matrixTriadTropicalIntToExt n R M)
        (matrixTriadTropicalIntToExt n R D₂) (matrixTriadTropicalIntToExt n R U) t₁ t₂ :=
  (isTwoSidedDlpSol_hom_iff (matrixTriadTropicalIntToExt_injective n R) D₁ M D₂ U t₁ t₂).symm

/-- End-to-end attack reduction from `TriadTropicalInt` key exchange to the `(3 * n) × (3 * n)`
tropical two-sided DLP over `TropicalInt`. -/
theorem keyExchange_attack_of_tropicalTwoSidedDlp {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) TriadTropicalInt) (a b c d a' b' : ℕ)
    (hsol : IsTwoSidedDlpSol (matrixTriadTropicalIntToBlockMatrix n X) 1
      (matrixTriadTropicalIntToBlockMatrix n Y)
      (matrixTriadTropicalIntToBlockMatrix n (pubKeyA X Y a b)) a' b') :
    sharedKeyA X Y (pubKeyB X Y c d) a' b' = sharedKeyA X Y (pubKeyB X Y c d) a b ∧
      sharedKeyA X Y (pubKeyB X Y c d) a' b' = sharedKeyB X Y (pubKeyA X Y a b) c d := by
  have hsol_one : IsTwoSidedDlpSol (matrixTriadTropicalIntToBlockMatrix n X)
      (matrixTriadTropicalIntToBlockMatrix n 1) (matrixTriadTropicalIntToBlockMatrix n Y)
      (matrixTriadTropicalIntToBlockMatrix n (pubKeyA X Y a b)) a' b' := by rwa [map_one]
  have htriad := (triadTwoSidedDlp_iff_tropicalInt X 1 Y (pubKeyA X Y a b) a' b').mpr hsol_one
  have hA := keyExchange_attack_of_twoSidedDlpSol X Y a b c d a' b' htriad
  exact ⟨hA, hA.trans (keyExchange_correctness X Y a b c d)⟩

/-- End-to-end attack reduction from `TriadTropicalInt` key exchange to the `(3 * n) × (3 * n)`
tropical two-sided DLP over `TropicalExt R`. -/
theorem keyExchange_attack_of_tropicalExtTwoSidedDlp {n : ℕ} (R : Type*) [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R]
    (X Y : Matrix (Fin n) (Fin n) TriadTropicalInt) (a b c d a' b' : ℕ)
    (hsol : IsTwoSidedDlpSol (matrixTriadTropicalIntToExt n R X) 1
      (matrixTriadTropicalIntToExt n R Y)
      (matrixTriadTropicalIntToExt n R (pubKeyA X Y a b)) a' b') :
    sharedKeyA X Y (pubKeyB X Y c d) a' b' = sharedKeyA X Y (pubKeyB X Y c d) a b ∧
      sharedKeyA X Y (pubKeyB X Y c d) a' b' = sharedKeyB X Y (pubKeyA X Y a b) c d := by
  have hsol_one : IsTwoSidedDlpSol (matrixTriadTropicalIntToExt n R X)
      (matrixTriadTropicalIntToExt n R 1) (matrixTriadTropicalIntToExt n R Y)
      (matrixTriadTropicalIntToExt n R (pubKeyA X Y a b)) a' b' := by rwa [map_one]
  have htriad := (triadTwoSidedDlp_iff_tropicalExt R X 1 Y (pubKeyA X Y a b) a' b').mpr hsol_one
  have hA := keyExchange_attack_of_twoSidedDlpSol X Y a b c d a' b' htriad
  exact ⟨hA, hA.trans (keyExchange_correctness X Y a b c d)⟩

end TriadReduction

section StickelMonomial

/-- Evaluate a polynomial `p : Polynomial S` at an `m × m` matrix `X` over a commutative semiring
`S` via scalar diagonal matrices. -/
noncomputable def stickelEval {m : ℕ} {S : Type*} [CommSemiring S]
    (X : Matrix (Fin m) (Fin m) S) (p : Polynomial S) : Matrix (Fin m) (Fin m) S :=
  p.eval₂ (Matrix.scalar (Fin m)) X

/-- Definitional unfolding of `stickelEval`. -/
theorem stickelEval_def {m : ℕ} {S : Type*} [CommSemiring S]
    (X : Matrix (Fin m) (Fin m) S) (p : Polynomial S) :
    stickelEval X p = p.eval₂ (Matrix.scalar (Fin m)) X := by rfl

/-- Evaluating a monomial `Polynomial.X ^ k` via `stickelEval` yields `X ^ k`. -/
@[simp] theorem stickelEval_X_pow {m : ℕ} {S : Type*} [CommSemiring S]
    (X : Matrix (Fin m) (Fin m) S) (k : ℕ) :
    stickelEval X (Polynomial.X ^ k) = X ^ k := by
  rw [stickelEval_def, Polynomial.eval₂_X_pow]

/-- Two polynomial evaluations at the same matrix `X` commute over any commutative semiring `S`. -/
theorem stickelEval_mul_comm {m : ℕ} {S : Type*} [CommSemiring S]
    (X : Matrix (Fin m) (Fin m) S) (p q : Polynomial S) :
    stickelEval X p * stickelEval X q = stickelEval X q * stickelEval X p := by
  have hcomm : ∀ s : S, Commute (Matrix.scalar (Fin m) s) X := fun s ↦
    Matrix.scalar_commute s (fun r ↦ mul_comm s r) X
  let ev : Polynomial S →+* Matrix (Fin m) (Fin m) S :=
    Polynomial.eval₂RingHom' (Matrix.scalar (Fin m)) X hcomm
  change ev p * ev q = ev q * ev p
  rw [← map_mul, mul_comm p q, map_mul]

/-- Stickel public key `p₁(X) * p₂(Y)` formed from secret polynomials `p₁, p₂ : Polynomial S`. -/
noncomputable def stickelPubKey {m : ℕ} {S : Type*} [CommSemiring S]
    (X Y : Matrix (Fin m) (Fin m) S) (p₁ p₂ : Polynomial S) : Matrix (Fin m) (Fin m) S :=
  stickelEval X p₁ * stickelEval Y p₂

/-- First party's Stickel shared key `p₁(X) * B * p₂(Y)`. -/
noncomputable def stickelSharedKeyA {m : ℕ} {S : Type*} [CommSemiring S]
    (X Y B : Matrix (Fin m) (Fin m) S) (p₁ p₂ : Polynomial S) : Matrix (Fin m) (Fin m) S :=
  stickelEval X p₁ * B * stickelEval Y p₂

/-- Second party's Stickel shared key `q₁(X) * A * q₂(Y)`. -/
noncomputable def stickelSharedKeyB {m : ℕ} {S : Type*} [CommSemiring S]
    (X Y A : Matrix (Fin m) (Fin m) S) (q₁ q₂ : Polynomial S) : Matrix (Fin m) (Fin m) S :=
  stickelEval X q₁ * A * stickelEval Y q₂

/-- Shared-key agreement of the general polynomial Stickel protocol over any commutative
semiring `S`. -/
theorem stickel_correctness {m : ℕ} {S : Type*} [CommSemiring S]
    (X Y : Matrix (Fin m) (Fin m) S) (p₁ p₂ q₁ q₂ : Polynomial S) :
    stickelSharedKeyA X Y (stickelPubKey X Y q₁ q₂) p₁ p₂ =
      stickelSharedKeyB X Y (stickelPubKey X Y p₁ p₂) q₁ q₂ := by
  simp only [stickelSharedKeyA, stickelSharedKeyB, stickelPubKey]
  calc stickelEval X p₁ * (stickelEval X q₁ * stickelEval Y q₂) * stickelEval Y p₂
    _ = (stickelEval X p₁ * stickelEval X q₁) * (stickelEval Y q₂ * stickelEval Y p₂) := by
      simp only [mul_assoc]
    _ = (stickelEval X q₁ * stickelEval X p₁) * (stickelEval Y p₂ * stickelEval Y q₂) := by
      rw [stickelEval_mul_comm X p₁ q₁, stickelEval_mul_comm Y q₂ p₂]
    _ = stickelEval X q₁ * (stickelEval X p₁ * stickelEval Y p₂) * stickelEval Y q₂ := by
      simp only [mul_assoc]

/-- Under `matrixTriadTropicalIntToBlockMatrix n`, every triad public key is the `(3 * n) × (3 * n)`
tropical Stickel public key evaluated on pure monomials `X ^ a` and `X ^ b`. -/
theorem matrixTriadTropicalIntToBlockMatrix_pubKeyA_eq_stickel_monomial {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) TriadTropicalInt) (a b : ℕ) :
    matrixTriadTropicalIntToBlockMatrix n (pubKeyA X Y a b) =
      stickelPubKey (matrixTriadTropicalIntToBlockMatrix n X)
        (matrixTriadTropicalIntToBlockMatrix n Y) (Polynomial.X ^ a) (Polynomial.X ^ b) := by
  simp [pubKeyA_def, stickelPubKey, map_mul, map_pow]

/-- Under `matrixTriadTropicalIntToBlockMatrix n`, every triad shared key is the `(3 * n) × (3 * n)`
tropical Stickel shared key evaluated on pure monomials `X ^ a` and `X ^ b`. -/
theorem matrixTriadTropicalIntToBlockMatrix_sharedKeyA_eq_stickel_monomial {n : ℕ}
    (X Y B : Matrix (Fin n) (Fin n) TriadTropicalInt) (a b : ℕ) :
    matrixTriadTropicalIntToBlockMatrix n (sharedKeyA X Y B a b) =
      stickelSharedKeyA (matrixTriadTropicalIntToBlockMatrix n X)
        (matrixTriadTropicalIntToBlockMatrix n Y) (matrixTriadTropicalIntToBlockMatrix n B)
        (Polynomial.X ^ a) (Polynomial.X ^ b) := by
  simp [sharedKeyA_def, stickelSharedKeyA, map_mul, map_pow]

end StickelMonomial

/-! ### 4. Concrete Non-Commuting 2 × 2 Triad / 6 × 6 Tropical Key-Exchange Witness -/

section ConcreteKeyExchangeWitness

private def ti (k : ℤ) : TropicalInt := MaxTropical.trop (k : WithBot ℤ)

/-- First public generator `X` (`2 × 2` over `TriadTropicalInt`) for the key-exchange witness. -/
def keWitnessX : Matrix (Fin 2) (Fin 2) TriadTropicalInt :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then ⟨ti 1, ti 0, 0⟩ else if i = 0 ∧ j = 1 then ⟨ti 2, 0, ti 1⟩
    else if i = 1 ∧ j = 1 then ⟨ti 0, ti 1, 0⟩ else 0

/-- Second public generator `Y` (`2 × 2` over `TriadTropicalInt`) for the key-exchange witness. -/
def keWitnessY : Matrix (Fin 2) (Fin 2) TriadTropicalInt :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then ⟨ti 0, ti 1, 0⟩ else if i = 1 ∧ j = 0 then ⟨ti 3, 0, ti 1⟩
    else if i = 1 ∧ j = 1 then ⟨ti 1, 0, ti 2⟩ else 0

/-- Concrete non-commuting `2 × 2` (`6 × 6` tropical) key-exchange witness with `(a, b) = (2, 1)`
and `(c, d) = (1, 2)`: `keWitnessX` and `keWitnessY` do not commute, yield distinct public keys,
agree on the shared key, and satisfy the `6 × 6` tropical two-sided DLP equation. -/
theorem keWitness_summary :
    keWitnessX * keWitnessY ≠ keWitnessY * keWitnessX ∧
      pubKeyA keWitnessX keWitnessY 2 1 ≠ pubKeyB keWitnessX keWitnessY 1 2 ∧
      sharedKeyA keWitnessX keWitnessY (pubKeyB keWitnessX keWitnessY 1 2) 2 1 =
        sharedKeyB keWitnessX keWitnessY (pubKeyA keWitnessX keWitnessY 2 1) 1 2 ∧
      IsTwoSidedDlpSol (matrixTriadTropicalIntToBlockMatrix 2 keWitnessX) 1
        (matrixTriadTropicalIntToBlockMatrix 2 keWitnessY)
        (matrixTriadTropicalIntToBlockMatrix 2 (pubKeyA keWitnessX keWitnessY 2 1)) 2 1 := by
  have h1ne0 : ¬ ((1 : Fin 2) = 0) := by decide
  have h0ne1 : ¬ ((0 : Fin 2) = 1) := by decide
  refine ⟨?_, ?_, keyExchange_correctness keWitnessX keWitnessY 2 1 1 2, ?_⟩
  · intro hcomm
    have h00 := congrArg Triad.fst (congrFun (congrFun hcomm 0) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, keWitnessX, keWitnessY, Matrix.of_apply,
      h1ne0, h0ne1, false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero, add_zero,
      Triad.add_fst, Triad.mul_fst] at h00
    have hz := congrArg MaxTropical.untrop h00
    simp only [ti, MaxTropical.untrop_add, MaxTropical.untrop_mul, MaxTropical.untrop_trop] at hz
    revert hz; decide
  · intro hpub
    have h10 := congrArg Triad.fst (congrFun (congrFun hpub 1) 0)
    rw [pubKeyA_def, pubKeyB_def, pow_two, pow_one, pow_one, pow_two] at h10
    simp only [Matrix.mul_apply, Fin.sum_univ_two, keWitnessX, keWitnessY, Matrix.of_apply,
      h1ne0, h0ne1, false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero, zero_add,
      add_zero, Triad.add_fst, Triad.mul_fst, Triad.mul_snd, Triad.mul_trd, Triad.add_snd,
      Triad.add_trd] at h10
    have hz := congrArg MaxTropical.untrop h10
    simp only [ti, MaxTropical.untrop_add, MaxTropical.untrop_mul, MaxTropical.untrop_trop] at hz
    revert hz; decide
  · have h := (triadTwoSidedDlp_iff_tropicalInt keWitnessX 1 keWitnessY
      (pubKeyA keWitnessX keWitnessY 2 1) 2 1).mp
      (pubKey_isTwoSidedDlpSol keWitnessX keWitnessY 2 1)
    rwa [map_one] at h

end ConcreteKeyExchangeWitness

end KeyExchangeProtocol

end Papers.arxiv_2503_04555
