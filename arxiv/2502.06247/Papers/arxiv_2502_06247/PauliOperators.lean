module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Shibata, "Advance sharing for
   stabilizer-based quantum secret sharing schemes", arXiv:2502.06247 (v1),
   https://arxiv.org/abs/2502.06247v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Prime-Dimension Shift, Phase, and Multi-Qudit Pauli Operators

This module formalizes the single-qudit shift and phase matrices $X_p$, $Z_\omega$ for a prime
$p$ and a primitive $p$-th root of unity $\omega \in \mathbb{C}$, the single-qudit Weyl operators
$X_p^a Z_\omega^b$, and the multi-qudit operators $M(\vec{a} \mid \vec{b}) = X_p(\vec{a})
Z_\omega(\vec{b})$, together with their symplectic commutation law and Hilbert–Schmidt
orthogonality.

## Main declarations

- `Papers.arxiv_2502_06247.quditPhaseMat`: diagonal phase matrix $Z_\omega$ on `ZMod p`.
- `Papers.arxiv_2502_06247.singlePauli`: single-qudit Pauli operator $X_p^a Z_\omega^b$.
- `Papers.arxiv_2502_06247.pauliWord`, `Papers.arxiv_2502_06247.pauliXWord`,
  `Papers.arxiv_2502_06247.pauliZWord`: multi-qudit operators $M(\vec{a} \mid \vec{b})$,
  $X_p(\vec{a})$, and $Z_\omega(\vec{b})$, with `pauliWord_mul_comm`,
  `trace_conjTranspose_pauliWord_mul`, and `pauliWordBasis`.

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Section 2.1
  (`arXiv.tex:96-127`):
  - Shift and phase matrices $X_p$, $Z_\omega$ (`arXiv.tex:101-104`): `Matrix.quditShift`,
    `quditPhaseMat`.
  - Tensor products $X_p(\vec{a})$, $Z_\omega(\vec{b})$, and $M(\vec{a} \mid \vec{b})$
    (`arXiv.tex:108-110, 125`): `pauliXWord`, `pauliZWord`, `pauliWord`.
  - Symplectic inner product commutation relation (`arXiv.tex:118-122`): `pauliWord_mul_comm`
    expressed via `TauCeti.symplecticForm`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix
open scoped BigOperators

section RootHelpers

private lemma pow_val_add {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) (a b : ZMod p) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) p
  have hpow : ω ^ (a.val + b.val) = ω ^ ((a.val + b.val) % p) := by
    conv_lhs => rw [← hdiv]
    rw [pow_add, pow_mul, hω, one_pow, one_mul]
  exact hpow.symm

private lemma pow_val_natMul {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1)
    (k : ℕ) (a : ZMod p) :
    ω ^ ((k : ZMod p) * a).val = ω ^ (k * a.val) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, pow_val_add hω, ih, ← pow_add, add_mul, one_mul]

private lemma pow_val_mul {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) (a b : ZMod p) :
    ω ^ (a * b).val = ω ^ (a.val * b.val) := by
  simpa [ZMod.natCast_zmod_val] using pow_val_natMul hω a.val b

private lemma norm_eq_one_of_pow_eq_one {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) :
    ‖ω‖ = 1 := by
  have hp : p ≠ 0 := NeZero.ne p
  have hpow : ‖ω‖ ^ p = 1 := by rw [← norm_pow, hω, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hp).mp hpow

private lemma star_pow_of_pow_eq_one {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) (k : ℕ) :
    star (ω ^ k) = ω ^ (p - k % p) := by
  have h1 : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_eq_one_of_pow_eq_one hω, one_pow, Complex.ofReal_one]
  have hmul : ω ^ (p - k % p) * ω ^ k = 1 := by
    rw [← pow_add]
    have hlt : k % p < p := Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne p))
    have hdiv := Nat.div_add_mod k p
    have hadd : p - k % p + (p * (k / p) + k % p) = p * (1 + k / p) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc ω ^ (p - k % p + k)
        = ω ^ (p - k % p + (p * (k / p) + k % p)) := by rw [hdiv]
      _ = ω ^ (p * (1 + k / p)) := by rw [hadd]
      _ = (ω ^ p) ^ (1 + k / p) := by rw [pow_mul]
      _ = 1 := by rw [hω, one_pow]
  have hstar_mul : star (ω ^ k) * ω ^ k = 1 := by
    rw [star_pow, ← mul_pow, mul_comm (star ω) ω, h1, one_pow]
  have hne : ω ^ k ≠ 0 := fun h0 ↦ one_ne_zero (by
    have hz : star (ω ^ k) * ω ^ k = 0 := by rw [h0, mul_zero]
    exact hstar_mul.symm.trans hz)
  exact mul_right_cancel₀ hne (hstar_mul.trans hmul.symm)

private lemma star_pow_val {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) (a : ZMod p) :
    star (ω ^ a.val) = ω ^ (-a).val := by
  rw [star_pow_of_pow_eq_one hω]
  by_cases ha : a = 0
  · subst ha; simp [hω]
  · have hlt : a.val < p := ZMod.val_lt a
    rw [Nat.mod_eq_of_lt hlt, ZMod.neg_val]
    simp [ha]

end RootHelpers

section SingleQuditOperators

/-- Diagonal phase matrix `Z_ω` on `ZMod p` with diagonal entries `ω ^ i.val`. -/
def quditPhaseMat (p : ℕ) (ω : ℂ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal fun i : ZMod p ↦ ω ^ i.val

/-- Definitional expansion of `quditPhaseMat`. -/
theorem quditPhaseMat_def (p : ℕ) (ω : ℂ) :
    quditPhaseMat p ω = Matrix.diagonal fun i : ZMod p ↦ ω ^ i.val := by rfl

/-- Entrywise evaluation of `quditPhaseMat`. -/
@[simp, grind =]
theorem quditPhaseMat_apply (p : ℕ) (ω : ℂ) (y x : ZMod p) :
    quditPhaseMat p ω y x = if y = x then ω ^ x.val else 0 := by
  rw [quditPhaseMat_def]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- At `ω = WeylHeisenberg.rootOfUnity (1 : ZMod p)`, `quditPhaseMat p ω` equals
`Matrix.quditPhase p`. -/
theorem quditPhaseMat_rootOfUnity (p : ℕ) [NeZero p] :
    quditPhaseMat p (WeylHeisenberg.rootOfUnity (1 : ZMod p)) = Matrix.quditPhase p := by
  ext y x
  rw [quditPhaseMat_apply, Matrix.quditPhase_apply]
  split_ifs with h
  · rw [WeylHeisenberg.rootOfUnity_pow, mul_one, ZMod.natCast_zmod_val]
  · rfl

/-- Entrywise evaluation of `quditPhaseMat p ω ^ k`. -/
theorem quditPhaseMat_pow_apply {p : ℕ} [NeZero p] (ω : ℂ) (k : ℕ) (y x : ZMod p) :
    (quditPhaseMat p ω ^ k) y x = if y = x then ω ^ (k * x.val) else 0 := by
  rw [quditPhaseMat_def, Matrix.diagonal_pow]
  by_cases h : y = x
  · subst h; simp [← pow_mul, mul_comm]
  · simp [h]

/-- `quditPhaseMat p ω ^ p = 1` whenever `ω ^ p = 1`. -/
@[simp]
theorem quditPhaseMat_pow_self {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) :
    quditPhaseMat p ω ^ p = 1 := by
  ext y x
  rw [quditPhaseMat_pow_apply, Matrix.one_apply]
  split_ifs with h
  · rw [pow_mul, hω, one_pow]
  · rfl

/-- Left unitarity of `quditPhaseMat p ω`. -/
@[simp]
theorem quditPhaseMat_conjTranspose_mul_self {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) :
    (quditPhaseMat p ω)ᴴ * quditPhaseMat p ω = 1 := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.conjTranspose_apply, quditPhaseMat_apply, quditPhaseMat_apply, Matrix.one_apply]
    by_cases h : y = x
    · subst h
      simp [star_pow_val hω, ← pow_val_add hω]
    · simp [h, Ne.symm h]
  · intro z _ hz; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Right unitarity of `quditPhaseMat p ω`. -/
@[simp]
theorem quditPhaseMat_mul_conjTranspose_self {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) :
    quditPhaseMat p ω * (quditPhaseMat p ω)ᴴ = 1 := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.conjTranspose_apply, quditPhaseMat_apply, quditPhaseMat_apply, Matrix.one_apply]
    by_cases h : y = x
    · subst h
      simp [star_pow_val hω, ← pow_val_add hω]
    · simp [h]
  · intro z _ hz; simp [Ne.symm hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Fundamental Weyl commutation relation `Z_ω * X_p = ω • (X_p * Z_ω)`. -/
theorem quditPhaseMat_mul_quditShift {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) :
    quditPhaseMat p ω * Matrix.quditShift p = ω • (Matrix.quditShift p * quditPhaseMat p ω) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Finset.sum_eq_single y, Finset.sum_eq_single x]
  · simp only [quditPhaseMat_apply, Matrix.quditShift_apply, ↓reduceIte]
    split_ifs with h
    · subst h
      by_cases hp1 : p = 1
      · subst hp1
        have hx0 : x = 0 := Subsingleton.elim x 0
        have hω1 : ω = 1 := by simpa using hω
        simp [hx0, hω1]
      · have : Fact (1 < p) :=
          ⟨Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne p)))
            (Ne.symm hp1)⟩
        rw [add_comm x 1, pow_val_add hω, ZMod.val_one, pow_one, mul_one, one_mul]
    · simp
  · intro z _ hz; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; simp [Ne.symm hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Single-qudit Pauli operator `X_p^a * Z_ω^b` on `ZMod p`. -/
def singlePauli (p : ℕ) [NeZero p] (ω : ℂ) (a b : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.quditShift p ^ a.val * quditPhaseMat p ω ^ b.val

/-- Definitional expansion of `singlePauli`. -/
theorem singlePauli_def (p : ℕ) [NeZero p] (ω : ℂ) (a b : ZMod p) :
    singlePauli p ω a b = Matrix.quditShift p ^ a.val * quditPhaseMat p ω ^ b.val := by rfl

/-- Entrywise evaluation of `singlePauli p ω a b` when `ω ^ p = 1`. -/
@[simp, grind =]
theorem singlePauli_apply {p : ℕ} [NeZero p] (ω : ℂ) (a b y x : ZMod p) :
    singlePauli p ω a b y x = if y = x + a then ω ^ (b.val * x.val) else 0 := by
  rw [singlePauli_def, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.quditShift_pow_apply, quditPhaseMat_pow_apply]
    simp
  · intro z _ hz; simp [quditPhaseMat_pow_apply, hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- At `(0, 0)`, `singlePauli` equals the identity matrix. -/
@[simp]
theorem singlePauli_zero_zero (p : ℕ) [NeZero p] (ω : ℂ) :
    singlePauli p ω 0 0 = 1 := by
  ext y x; simp [Matrix.one_apply]

/-- Product law for single-qudit Pauli operators. -/
theorem singlePauli_mul {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) (a b c d : ZMod p) :
    singlePauli p ω a b * singlePauli p ω c d =
      ω ^ (b * c).val • singlePauli p ω (a + c) (b + d) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, singlePauli_apply, smul_eq_mul,
    Finset.sum_eq_single (x + c)]
  · simp only [singlePauli_apply, ↓reduceIte]
    split_ifs with h1 h2 h2
    · rw [← pow_val_mul hω b (x + c), ← pow_val_mul hω d x,
        ← pow_val_mul hω (b + d) x, ← pow_val_add hω, ← pow_val_add hω]
      have hring : b * (x + c) + d * x = b * c + (b + d) * x := by ring
      rw [hring]
    · exact (h2 (by linear_combination h1)).elim
    · exact (h1 (by linear_combination h2)).elim
    · simp
  · intro z _ hz; simp [singlePauli_apply, hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Conjugate transpose of a single-qudit Pauli operator. -/
theorem singlePauli_conjTranspose {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) (a b : ZMod p) :
    (singlePauli p ω a b)ᴴ = ω ^ (a * b).val • singlePauli p ω (-a) (-b) := by
  ext y x
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, singlePauli_apply,
    singlePauli_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · rw [← pow_val_mul hω b y, star_pow_val hω, ← pow_val_mul hω (-b) x,
      ← pow_val_add hω]
    have hring : a * b + (-b) * x = -(b * y) := by linear_combination b * h2
    rw [hring]
  · exact (h2 (by linear_combination -h1)).elim
  · exact (h1 (by linear_combination -h2)).elim
  · simp

/-- Left unitarity of `singlePauli`. -/
@[simp]
theorem singlePauli_conjTranspose_mul_self {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1)
    (a b : ZMod p) :
    (singlePauli p ω a b)ᴴ * singlePauli p ω a b = 1 := by
  rw [singlePauli_conjTranspose hω, smul_mul_assoc, singlePauli_mul hω, smul_smul,
    ← pow_val_add hω, neg_add_cancel, neg_add_cancel]
  have h0 : a * b + (-b) * a = 0 := by ring
  rw [h0, ZMod.val_zero, pow_zero, one_smul, singlePauli_zero_zero]

/-- Right unitarity of `singlePauli`. -/
@[simp]
theorem singlePauli_mul_conjTranspose_self {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1)
    (a b : ZMod p) :
    singlePauli p ω a b * (singlePauli p ω a b)ᴴ = 1 := by
  rw [singlePauli_conjTranspose hω, mul_smul_comm, singlePauli_mul hω, smul_smul,
    ← pow_val_add hω, add_neg_cancel, add_neg_cancel]
  have h0 : a * b + b * (-a) = 0 := by ring
  rw [h0, ZMod.val_zero, pow_zero, one_smul, singlePauli_zero_zero]

/-- Trace of `singlePauli p ω a b` when `ω` is a primitive `p`-th root of unity. -/
theorem trace_singlePauli {p : ℕ} [Fact p.Prime] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (a b : ZMod p) :
    (singlePauli p ω a b).trace = if a = 0 ∧ b = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb; simp [Matrix.trace, ZMod.card p]
    · simp only [true_and, hb, ↓reduceIte, Matrix.trace, Matrix.diag_apply,
        singlePauli_apply, add_zero]
      have hpos : b.val ≠ 0 := fun h ↦ hb ((ZMod.val_eq_zero b).mp h)
      have hω_pow : ω ^ b.val ≠ 1 := hω.pow_ne_one_of_pos_of_lt hpos (ZMod.val_lt b)
      have hshift : ω ^ b.val * ∑ x : ZMod p, ω ^ (b.val * x.val) =
          ∑ x : ZMod p, ω ^ (b.val * x.val) := by
        calc ω ^ b.val * ∑ x : ZMod p, ω ^ (b.val * x.val)
            = ∑ x : ZMod p, ω ^ b.val * ω ^ (b.val * x.val) := Finset.mul_sum _ _ _
          _ = ∑ x : ZMod p, ω ^ (b * (x + 1)).val := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← pow_val_mul hω.pow_eq_one b x, ← pow_val_add hω.pow_eq_one]
              have hring : b + b * x = b * (x + 1) := by ring
              rw [hring]
          _ = ∑ y : ZMod p, ω ^ (b.val * y.val) := by
              refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun x ↦ ?_
              rw [pow_val_mul hω.pow_eq_one]; rfl
      have hsub : (ω ^ b.val - 1) * ∑ x : ZMod p, ω ^ (b.val * x.val) = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω_pow)
  · simp [ha, Matrix.trace, singlePauli_apply]

end SingleQuditOperators

section MultiQuditOperators

private lemma piKronecker_smul {ι R : Type*} [Fintype ι] [CommSemiring R] {α : ι → Type*}
    (c : ι → R) (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix.piKronecker (fun i ↦ c i • M i) = (∏ i, c i) • Matrix.piKronecker M := by
  ext σ τ; simp [Matrix.piKronecker_apply, Finset.prod_mul_distrib]

/-- Multi-qudit Pauli operator `M(a | b) = X_p(a) * Z_ω(b)` on `ι → ZMod p`. -/
def pauliWord (p : ℕ) [NeZero p] (ω : ℂ) {ι : Type*} [Fintype ι] (a b : ι → ZMod p) :
    Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  Matrix.piKronecker fun j : ι ↦ singlePauli p ω (a j) (b j)

section PauliWordAPI
variable {p : ℕ} [NeZero p] {ω : ℂ} {ι : Type*} [Fintype ι]

/-- Definitional expansion of `pauliWord`. -/
theorem pauliWord_def (a b : ι → ZMod p) :
    pauliWord p ω a b = Matrix.piKronecker fun j : ι ↦ singlePauli p ω (a j) (b j) := by rfl

/-- Entrywise evaluation of `pauliWord`. -/
@[simp, grind =]
theorem pauliWord_apply (a b y x : ι → ZMod p) :
    pauliWord p ω a b y x = ∏ j : ι, singlePauli p ω (a j) (b j) (y j) (x j) := by
  rw [pauliWord_def, Matrix.piKronecker_apply]

end PauliWordAPI

/-- Pure shift operator `X_p(a) = M(a | 0)`. -/
def pauliXWord (p : ℕ) [NeZero p] (ω : ℂ) {ι : Type*} [Fintype ι] (a : ι → ZMod p) :
    Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  pauliWord p ω a 0

/-- Pure phase operator `Z_ω(b) = M(0 | b)`. -/
def pauliZWord (p : ℕ) [NeZero p] (ω : ℂ) {ι : Type*} [Fintype ι] (b : ι → ZMod p) :
    Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  pauliWord p ω 0 b

section PauliWordLemmas
variable {p : ℕ} [NeZero p] {ω : ℂ} {ι : Type*} [Fintype ι]

/-- Factorization `M(a | b) = X_p(a) * Z_ω(b)`. -/
theorem pauliWord_eq_mul_xz [DecidableEq ι] (a b : ι → ZMod p) :
    pauliWord p ω a b = pauliXWord p ω a * pauliZWord p ω b := by
  rw [pauliWord_def, pauliXWord, pauliZWord, pauliWord_def, pauliWord_def,
    Matrix.piKronecker_mul]
  congr 1; funext j; simp [singlePauli_def]

/-- `pauliWord p ω 0 0 = 1`. -/
@[simp]
theorem pauliWord_zero_zero :
    pauliWord p ω (0 : ι → ZMod p) 0 = 1 := by
  classical
  simp [pauliWord_def]

section PauliWordAlgebra

private lemma prod_pow_val_eq_pow_sum {κ : Type*} (s : Finset κ) (f : κ → ZMod p)
    (hω : ω ^ p = 1) :
    ∏ j ∈ s, ω ^ (f j).val = ω ^ (∑ j ∈ s, f j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_val_add hω]

/-- Product law for multi-qudit Pauli operators. -/
theorem pauliWord_mul [DecidableEq ι] (hω : ω ^ p = 1) (a b c d : ι → ZMod p) :
    pauliWord p ω a b * pauliWord p ω c d =
      ω ^ (b ⬝ᵥ c).val • pauliWord p ω (a + c) (b + d) := by
  rw [pauliWord_def, pauliWord_def, Matrix.piKronecker_mul]
  simp_rw [singlePauli_mul hω]
  rw [piKronecker_smul, prod_pow_val_eq_pow_sum Finset.univ (fun j ↦ b j * c j) hω]
  rfl

/-- Conjugate transpose of a multi-qudit Pauli operator. -/
theorem pauliWord_conjTranspose (hω : ω ^ p = 1) (a b : ι → ZMod p) :
    (pauliWord p ω a b)ᴴ = ω ^ (a ⬝ᵥ b).val • pauliWord p ω (-a) (-b) := by
  rw [pauliWord_def, Matrix.piKronecker_conjTranspose]
  simp_rw [singlePauli_conjTranspose hω]
  rw [piKronecker_smul, prod_pow_val_eq_pow_sum Finset.univ (fun j ↦ a j * b j) hω]
  rfl

/-- Left unitarity of `pauliWord`. -/
@[simp]
theorem pauliWord_conjTranspose_mul_self [DecidableEq ι] (hω : ω ^ p = 1) (a b : ι → ZMod p) :
    (pauliWord p ω a b)ᴴ * pauliWord p ω a b = 1 := by
  rw [pauliWord_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  simp [singlePauli_conjTranspose_mul_self hω]

/-- Right unitarity of `pauliWord`. -/
@[simp]
theorem pauliWord_mul_conjTranspose_self [DecidableEq ι] (hω : ω ^ p = 1) (a b : ι → ZMod p) :
    pauliWord p ω a b * (pauliWord p ω a b)ᴴ = 1 := by
  rw [pauliWord_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  simp [singlePauli_mul_conjTranspose_self hω]

/-- Every `pauliWord` is unitary whenever `ω ^ p = 1`. -/
theorem pauliWord_mem_unitaryGroup [DecidableEq ι] (hω : ω ^ p = 1) (a b : ι → ZMod p) :
    pauliWord p ω a b ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (pauliWord_mul_conjTranspose_self hω a b)

end PauliWordAlgebra

section PauliWordTrace
variable [Fact p.Prime]

/-- Symplectic commutation law for multi-qudit Pauli operators. -/
theorem pauliWord_mul_comm [DecidableEq ι] (hω : ω ^ p = 1) (a b c d : ι → ZMod p) :
    pauliWord p ω a b * pauliWord p ω c d =
      ω ^ (-TauCeti.symplecticForm (a, b) (c, d)).val •
        (pauliWord p ω c d * pauliWord p ω a b) := by
  rw [pauliWord_mul hω, pauliWord_mul hω, smul_smul, ← pow_val_add hω]
  have h1 : -TauCeti.symplecticForm (a, b) (c, d) + d ⬝ᵥ a = b ⬝ᵥ c := by
    rw [TauCeti.symplecticForm_apply]
    dsimp only
    rw [dotProduct_comm a d]
    ring
  rw [h1, add_comm a c, add_comm b d]

/-- Matrix trace of `pauliWord p ω a b`. -/
theorem trace_pauliWord [DecidableEq ι] (hω : IsPrimitiveRoot ω p) (a b : ι → ZMod p) :
    (pauliWord p ω a b).trace =
      if a = 0 ∧ b = 0 then ((p ^ Fintype.card ι : ℕ) : ℂ) else 0 := by
  rw [pauliWord_def, Matrix.trace_piKronecker]
  simp_rw [trace_singlePauli hω]
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    simp [Finset.prod_const, Finset.card_univ]
  · simp only [hab, ↓reduceIte]
    have hnot : ¬ ∀ j : ι, a j = 0 ∧ b j = 0 := fun h ↦
      hab ⟨funext fun j ↦ (h j).1, funext fun j ↦ (h j).2⟩
    obtain ⟨j, hj⟩ := not_forall.mp hnot
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Hilbert–Schmidt trace orthogonality of multi-qudit Pauli operators. -/
theorem trace_conjTranspose_pauliWord_mul [DecidableEq ι] (hω : IsPrimitiveRoot ω p)
    (a b c d : ι → ZMod p) :
    ((pauliWord p ω a b)ᴴ * pauliWord p ω c d).trace =
      if a = c ∧ b = d then ((p ^ Fintype.card ι : ℕ) : ℂ) else 0 := by
  rw [pauliWord_conjTranspose hω.pow_eq_one, smul_mul_assoc, pauliWord_mul hω.pow_eq_one,
    smul_smul, ← pow_val_add hω.pow_eq_one, Matrix.trace_smul, trace_pauliWord hω]
  have hiff : (-a + c = 0 ∧ -b + d = 0) ↔ (a = c ∧ b = d) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨funext fun j ↦ neg_add_eq_zero.mp (congrFun h1 j),
      funext fun j ↦ neg_add_eq_zero.mp (congrFun h2 j)⟩,
     fun ⟨rfl, rfl⟩ ↦ by simp⟩
  by_cases h : a = c ∧ b = d
  · rcases h with ⟨rfl, rfl⟩
    have h0 : a ⬝ᵥ b + (-b) ⬝ᵥ a = 0 := by
      rw [neg_dotProduct, dotProduct_comm b a, add_neg_cancel]
    rw [h0]
    simp
  · simp [mt hiff.mp h, h]

/-- Injectivity of `(a, b) ↦ pauliWord p ω a b`. -/
theorem pauliWord_injective (hω : IsPrimitiveRoot ω p) :
    Function.Injective (fun ab : (ι → ZMod p) × (ι → ZMod p) ↦ pauliWord p ω ab.1 ab.2) := by
  classical
  rintro ⟨a, b⟩ ⟨c, d⟩ heq
  dsimp only at heq
  have htr := trace_conjTranspose_pauliWord_mul hω a b c d
  rw [← heq, pauliWord_conjTranspose_mul_self hω.pow_eq_one, Matrix.trace_one,
    Fintype.card_fun, ZMod.card p] at htr
  by_cases h : a = c ∧ b = d
  · exact Prod.ext h.1 h.2
  · simp only [h, ↓reduceIte] at htr
    exact absurd htr (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

/-- Linear independence of the multi-qudit Pauli operators `{M(a | b)}`. -/
theorem linearIndependent_pauliWord (hω : IsPrimitiveRoot ω p) :
    LinearIndependent ℂ (fun ab : (ι → ZMod p) × (ι → ZMod p) ↦ pauliWord p ω ab.1 ab.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc ab
  have htr : ((pauliWord p ω ab.1 ab.2)ᴴ *
      ∑ xy : (ι → ZMod p) × (ι → ZMod p), c xy • pauliWord p ω xy.1 xy.2).trace = 0 := by
    rw [hc, mul_zero, Matrix.trace_zero]
  rw [Finset.mul_sum, Matrix.trace_sum] at htr
  simp only [mul_smul_comm, Matrix.trace_smul,
    trace_conjTranspose_pauliWord_mul hω, smul_eq_mul] at htr
  rw [Finset.sum_eq_single ab] at htr
  · simp only [and_self, ↓reduceIte] at htr
    exact (mul_eq_zero.mp htr).resolve_right
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  · intro xy _ hne
    have hnot : ¬(ab.1 = xy.1 ∧ ab.2 = xy.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The multi-qudit Pauli operators `{M(a | b)}` as a `ℂ`-basis of
`Matrix (ι → ZMod p) (ι → ZMod p) ℂ`. -/
noncomputable def pauliWordBasis (hω : IsPrimitiveRoot ω p) :
    Module.Basis ((ι → ZMod p) × (ι → ZMod p)) ℂ (Matrix (ι → ZMod p) (ι → ZMod p) ℂ) := by
  classical
  exact basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliWord hω) <| by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod,
      Fintype.card_fun, ZMod.card p, ← pow_add, ← two_mul]

/-- Evaluation of `pauliWordBasis`. -/
@[simp, grind =]
theorem pauliWordBasis_apply (hω : IsPrimitiveRoot ω p) (ab : (ι → ZMod p) × (ι → ZMod p)) :
    pauliWordBasis hω ab = pauliWord p ω ab.1 ab.2 := by
  classical
  simp [pauliWordBasis]

end PauliWordTrace

end PauliWordLemmas

end MultiQuditOperators

end Papers.arxiv_2502_06247
