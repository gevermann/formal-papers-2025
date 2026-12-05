module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Skaras, Paul Ginsparg, "Process
   Tomography for Clifford Unitaries", arXiv:2505.08069, https://arxiv.org/abs/2505.08069, DOI:
   https://doi.org/10.1103/zjfb-3jzb. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Process Tomography of Clifford Unitaries

Core definitions and foundational Pauli, Bell-state, Clifford-hierarchy, and distance APIs for the
formalization of *Process Tomography for Clifford Unitaries* (`arXiv:2505.08069`, Timothy Skaras
and Paul Ginsparg), Section II and Section IV.

## Main definitions

* `Papers.arxiv_2505_08069.pairEquivSumZMod2` and `dotProduct_bitEquiv_symm`: bijection between
  pairs of `n`-bit strings and vectors in `(ZMod 2)^{2n}` indexed by `Fin n ⊕ Fin n`, preserving
  `𝔽₂` inner products.
* `Papers.arxiv_2505_08069.pauliOp`, `pauliOpUnitary`: the Hermitian `n`-qubit Pauli operator
  `P^{a, b} = (-i)^{a · b} Z^a X^b` (eqs. (1)–(2), `eqn:PauliDecompose`).
* `Papers.arxiv_2505_08069.pauliGroup`: the `n`-qubit Pauli group `𝒫_n = {i^k P^{a, b}}`.
* `Papers.arxiv_2505_08069.cliffordHierarchy`, `cliffordGroup`: the Gottesman–Chuang hierarchy
  `𝒞_n^{(k)}` and the Clifford group `𝒞_n = 𝒞_n^{(2)}`.
* `Papers.arxiv_2505_08069.bellState`: the `2n`-qubit Bell basis state `|Φ^{i, j}⟩`
  (eq. `eqn:BellPauli`).
* `Papers.arxiv_2505_08069.stabilizerGroup`: the Pauli stabilizer subgroup `Stab(|ψ⟩)`.
* `Papers.arxiv_2505_08069.UpToGlobalPhase`, `unitaryDist`, `epsLevel`: equality up to global
  phase, the phase-insensitive Frobenius distance `D(U₁, U₂)`, and the hierarchy thresholds
  `ε^{(k)} = √2 / 2^k`.

## Main results

* `pauliOp_decompose`: eq. (`eqn:PauliDecompose`) decomposing `P^{a, b}` into single-qubit `Z` and
  `X` operators.
* `pauliOp_commute_sign`, `pauliOp_conj`, `pauliOp_transpose`, `trace_pauliOp_mul_pauliOp`,
  `sum_norm_trace_unitary_mul_pauliOp_sq`: algebraic, trace, and Parseval identities for `n`-qubit
  Pauli operators.
* `bellState_eq_pauliA`, `bellState_eq_pauliB`: eq. (`eqn:BellPauli`) expressing `|Φ^{i, j}⟩` via
  Pauli operators acting on either register of `|Φ_{2^n}⟩`.
* `eq_smul_one_of_commute_pauliZX`: Schur-type characterization that operators commuting with all
  single-qubit `Z_j` and `X_j` are scalar multiples of the identity.
-/

public section

namespace Papers.arxiv_2505_08069

open Matrix Finset Cslib.BitString Cslib.Quantum
open scoped BigOperators Kronecker Matrix.Norms.Frobenius

/-! ### Bit-string to `ZMod 2` vector conversion -/

/-- Identify a pair of `n`-bit strings `(a, b)` with a `2n`-component vector over `ZMod 2`
indexed by `Fin n ⊕ Fin n` (`Sum.inl` for the `Z`-exponent `a`, `Sum.inr` for the
`X`-exponent `b`). -/
def pairEquivSumZMod2 (n : ℕ) :
    (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n ⊕ Fin n → ZMod 2) where
  toFun p := Sum.elim (fun i ↦ bitEquiv.symm (p.1 i)) (fun i ↦ bitEquiv.symm (p.2 i))
  invFun v := (fun i ↦ bitEquiv (v (Sum.inl i)), fun i ↦ bitEquiv (v (Sum.inr i)))
  left_inv p := by
    ext i <;> simp
  right_inv v := by
    ext x
    cases x <;> simp

@[simp] theorem pairEquivSumZMod2_inl (n : ℕ) (a b : Fin n → Bool) (i : Fin n) :
    pairEquivSumZMod2 n (a, b) (Sum.inl i) = bitEquiv.symm (a i) := by
  rfl

@[simp] theorem pairEquivSumZMod2_inr (n : ℕ) (a b : Fin n → Bool) (i : Fin n) :
    pairEquivSumZMod2 n (a, b) (Sum.inr i) = bitEquiv.symm (b i) := by
  rfl

@[simp] theorem pairEquivSumZMod2_symm_fst (n : ℕ) (v : Fin n ⊕ Fin n → ZMod 2) (i : Fin n) :
    ((pairEquivSumZMod2 n).symm v).1 i = bitEquiv (v (Sum.inl i)) := by
  rfl

@[simp] theorem pairEquivSumZMod2_symm_snd (n : ℕ) (v : Fin n ⊕ Fin n → ZMod 2) (i : Fin n) :
    ((pairEquivSumZMod2 n).symm v).2 i = bitEquiv (v (Sum.inr i)) := by
  rfl

theorem pairEquivSumZMod2_add (n : ℕ) (a b c d : Fin n → Bool) :
    pairEquivSumZMod2 n (a + c, b + d) =
      pairEquivSumZMod2 n (a, b) + pairEquivSumZMod2 n (c, d) := by
  ext x
  cases x <;> simp [map_add]

theorem pairEquivSumZMod2_zero (n : ℕ) :
    pairEquivSumZMod2 n (0, 0) = 0 := by
  ext x
  cases x <;> simp

theorem pairEquivSumZMod2_symm_add (n : ℕ) (u v : Fin n ⊕ Fin n → ZMod 2) :
    (pairEquivSumZMod2 n).symm (u + v) =
      (((pairEquivSumZMod2 n).symm u).1 + ((pairEquivSumZMod2 n).symm v).1,
       ((pairEquivSumZMod2 n).symm u).2 + ((pairEquivSumZMod2 n).symm v).2) := by
  ext i <;> simp [map_add]

theorem pairEquivSumZMod2_symm_zero (n : ℕ) :
    (pairEquivSumZMod2 n).symm 0 = (0, 0) := by
  ext i <;> simp

theorem dotProduct_bitEquiv_symm {n : ℕ} (a b : Fin n → Bool) :
    (fun j ↦ bitEquiv.symm (a j)) ⬝ᵥ (fun j ↦ bitEquiv.symm (b j)) =
      bitEquiv.symm (a ⬝ᵥ b) := by
  simp only [dotProduct, map_sum, map_mul]

/-! ### Integer dot product of bit strings -/

/-- The integer dot product `a · b = ∑_j a_j b_j ∈ ℕ` of two `n`-bit strings. -/
def dotNat {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ a j && b j).card

theorem dotNat_comm {n : ℕ} (a b : Fin n → Bool) : dotNat a b = dotNat b a := by
  unfold dotNat
  congr 1
  ext j
  simp [Bool.and_comm]

@[simp] theorem dotNat_zero_left {n : ℕ} (b : Fin n → Bool) : dotNat 0 b = 0 := by
  simp [dotNat]

@[simp] theorem dotNat_zero_right {n : ℕ} (a : Fin n → Bool) : dotNat a 0 = 0 := by
  simp [dotNat]

theorem dotNat_eq_sum {n : ℕ} (a b : Fin n → Bool) :
    dotNat a b = ∑ j : Fin n, (a j && b j).toNat := by
  unfold dotNat
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases a j <;> cases b j <;> rfl

theorem zmod2_dotNat {n : ℕ} (a b : Fin n → Bool) :
    (dotNat a b : ZMod 2) = bitEquiv.symm (a ⬝ᵥ b) := by
  rw [dotNat_eq_sum, Nat.cast_sum, ← dotProduct_bitEquiv_symm, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases a j <;> cases b j <;> decide

theorem neg_one_pow_dotNat {n : ℕ} (a b : Fin n → Bool) :
    (-1 : ℂ) ^ dotNat a b = (signVal (a ⬝ᵥ b) : ℂ) := by
  have hmod : dotNat a b % 2 = (a ⬝ᵥ b).toNat := by
    have hz := zmod2_dotNat a b
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast] at hval
    cases h : a ⬝ᵥ b
    · simp only [h, bitEquiv_symm_false, ZMod.val_zero, Bool.toNat_false] at hval ⊢
      exact hval
    · simp only [h, bitEquiv_symm_true, ZMod.val_one, Bool.toNat_true] at hval ⊢
      exact hval
  have hpow : (-1 : ℂ) ^ dotNat a b = (-1 : ℂ) ^ (dotNat a b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod (dotNat a b) 2, pow_add, pow_mul]
    norm_num
  rw [hpow, hmod]
  cases a ⬝ᵥ b <;> simp [signVal]

theorem dotNat_single_left {n : ℕ} (j : Fin n) (b : Fin n → Bool) :
    dotNat (Pi.single j true) b = (b j).toNat := by
  rw [dotNat_eq_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

theorem dotNat_single_right {n : ℕ} (a : Fin n → Bool) (j : Fin n) :
    dotNat a (Pi.single j true) = (a j).toNat := by
  rw [dotNat_comm, dotNat_single_left]

/-! ### `n`-qubit Pauli operators and the Pauli group `𝒫_n` -/

/-- The Hermitian `n`-qubit Pauli operator
`P^{a, b} = (-i)^{a · b} Z^a X^b = P^{a_1 b_1} ⊗ ⋯ ⊗ P^{a_n b_n}`
(Section II, eqs. (1)–(2), `eqn:PauliDecompose`). -/
noncomputable def pauliOp {n : ℕ} (a b : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-Complex.I) ^ dotNat a b • (pauliZPow a * pauliXPow b)

/-- Single-qubit Pauli `Z_j` acting on the `j`-th qubit of an `n`-qubit register. -/
noncomputable def pauliZSingle {n : ℕ} (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliOp (Pi.single j true) 0

/-- Single-qubit Pauli `X_j` acting on the `j`-th qubit of an `n`-qubit register. -/
noncomputable def pauliXSingle {n : ℕ} (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliOp 0 (Pi.single j true)

theorem pauliOp_eq_i_pow_pauliString {n : ℕ} (a b : Fin n → Bool) :
    pauliOp a b = Complex.I ^ dotNat a b • pauliString b a := by
  rw [pauliOp, pauliZPow_mul_pauliXPow, pauliString, smul_smul, dotProduct_comm b a,
    ← neg_one_pow_dotNat, ← mul_pow]
  congr 1
  ring

@[simp] theorem pauliOp_zero (n : ℕ) :
    pauliOp (0 : Fin n → Bool) 0 = 1 := by
  simp [pauliOp, pauliZPow_zero, pauliXPow_zero]

theorem pauliZSingle_eq_pauliOp {n : ℕ} (j : Fin n) :
    pauliZSingle j = pauliOp (Pi.single j true) 0 := by
  rfl

theorem pauliXSingle_eq_pauliOp {n : ℕ} (j : Fin n) :
    pauliXSingle j = pauliOp 0 (Pi.single j true) := by
  rfl

theorem pauliZSingle_eq_pauliZPow {n : ℕ} (j : Fin n) :
    pauliZSingle j = pauliZPow (Pi.single j true) := by
  simp [pauliZSingle, pauliOp, pauliXPow_zero]

theorem pauliXSingle_eq_pauliXPow {n : ℕ} (j : Fin n) :
    pauliXSingle j = pauliXPow (Pi.single j true) := by
  simp [pauliXSingle, pauliOp, pauliZPow_zero]

theorem pauliOp_apply {n : ℕ} (a b y z : Fin n → Bool) :
    pauliOp a b y z =
      if z = y + b then (-Complex.I) ^ dotNat a b * (signVal (a ⬝ᵥ y) : ℂ) else 0 := by
  rw [pauliOp, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.sum_eq_single y (fun w _ hw ↦ by simp [pauliZPow_apply, Ne.symm hw]) (by simp)]
  simp only [pauliZPow_apply, ↓reduceIte, pauliXPow_apply, mul_ite, mul_one, mul_zero]

theorem pauliOp_isHermitian {n : ℕ} (a b : Fin n → Bool) :
    (pauliOp a b).IsHermitian := by
  have hstar : star ((-Complex.I) ^ dotNat a b) = Complex.I ^ dotNat a b := by
    rw [star_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  calc (pauliOp a b)ᴴ
      = star ((-Complex.I) ^ dotNat a b) • (pauliZPow a * pauliXPow b)ᴴ := by
        rw [pauliOp, conjTranspose_smul]
    _ = Complex.I ^ dotNat a b • pauliString b a := by
        rw [hstar, conjTranspose_mul, (pauliXPow_isHermitian b).eq,
          (pauliZPow_isHermitian a).eq, ← pauliString]
    _ = pauliOp a b := (pauliOp_eq_i_pow_pauliString a b).symm

theorem pauliOp_conjTranspose {n : ℕ} (a b : Fin n → Bool) :
    (pauliOp a b)ᴴ = pauliOp a b :=
  (pauliOp_isHermitian a b).eq

theorem pauliOp_mul_self {n : ℕ} (a b : Fin n → Bool) :
    pauliOp a b * pauliOp a b = 1 := by
  have hcomm : pauliXPow b * pauliZPow a =
      (signVal (a ⬝ᵥ b) : ℂ) • (pauliZPow a * pauliXPow b) := by
    rw [pauliZPow_mul_pauliXPow, dotProduct_comm b a, smul_smul, ← Complex.ofReal_mul,
      signVal_mul_self, Complex.ofReal_one, one_smul]
  calc pauliOp a b * pauliOp a b
      = ((-Complex.I) ^ dotNat a b * (-Complex.I) ^ dotNat a b) •
          ((pauliZPow a * pauliXPow b) * (pauliZPow a * pauliXPow b)) := by
        rw [pauliOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ((-Complex.I) ^ (dotNat a b + dotNat a b)) •
          (pauliZPow a * (pauliXPow b * pauliZPow a) * pauliXPow b) := by
        simp only [pow_add, Matrix.mul_assoc]
    _ = ((-Complex.I) ^ (dotNat a b + dotNat a b) * (signVal (a ⬝ᵥ b) : ℂ)) •
          ((pauliZPow a * pauliZPow a) * (pauliXPow b * pauliXPow b)) := by
        rw [hcomm]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = 1 := by
        rw [pauliZPow_mul_self, pauliXPow_mul_self, Matrix.mul_one, ← neg_one_pow_dotNat]
        have hphase : (-Complex.I) ^ (dotNat a b + dotNat a b) * (-1 : ℂ) ^ dotNat a b = 1 := by
          rw [← two_mul, pow_mul, ← mul_pow]
          have h1 : (-Complex.I) ^ 2 * (-1 : ℂ) = 1 := by ring_nf; simp
          rw [h1, one_pow]
        rw [hphase, one_smul]

theorem pauliOp_mem_unitaryGroup {n : ℕ} (a b : Fin n → Bool) :
    pauliOp a b ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (pauliOp_isHermitian a b).mem_unitaryGroup_of_mul_self (pauliOp_mul_self a b)

/-- The `n`-qubit Pauli operator `P^{a, b}` bundled as an element of `U(2^n)`. -/
noncomputable def pauliOpUnitary {n : ℕ} (a b : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliOp a b, pauliOp_mem_unitaryGroup a b⟩

@[simp] theorem coe_pauliOpUnitary {n : ℕ} (a b : Fin n → Bool) :
    (pauliOpUnitary a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliOp a b := by
  rfl

/-- Single-qubit Pauli `Z_j` bundled as a unitary matrix. -/
noncomputable def pauliZSingleUnitary {n : ℕ} (j : Fin n) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliOpUnitary (Pi.single j true) 0

@[simp] theorem coe_pauliZSingleUnitary {n : ℕ} (j : Fin n) :
    (pauliZSingleUnitary j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZSingle j := by
  rfl

/-- Single-qubit Pauli `X_j` bundled as a unitary matrix. -/
noncomputable def pauliXSingleUnitary {n : ℕ} (j : Fin n) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliOpUnitary 0 (Pi.single j true)

@[simp] theorem coe_pauliXSingleUnitary {n : ℕ} (j : Fin n) :
    (pauliXSingleUnitary j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXSingle j := by
  rfl

/-- Exact product of two Pauli operators `P^{a, b} P^{c, d}` as a power of `i` times
`P^{a + c, b + d}`. -/
theorem pauliOp_mul_exact {n : ℕ} (a b c d : Fin n → Bool) :
    pauliOp a b * pauliOp c d =
      ((-Complex.I) ^ dotNat a b * (-Complex.I) ^ dotNat c d *
        Complex.I ^ dotNat (a + c) (b + d) * (signVal (b ⬝ᵥ c) : ℂ)) •
        pauliOp (a + c) (b + d) := by
  have hinv : Complex.I ^ dotNat (a + c) (b + d) * (-Complex.I) ^ dotNat (a + c) (b + d) = 1 := by
    rw [← mul_pow]
    have : Complex.I * (-Complex.I) = 1 := by simp
    rw [this, one_pow]
  rw [pauliOp, pauliOp, pauliOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  have hmid :
      (pauliZPow a * pauliXPow b) * (pauliZPow c * pauliXPow d) =
        (signVal (b ⬝ᵥ c) : ℂ) • (pauliZPow (a + c) * pauliXPow (b + d)) := by
    calc (pauliZPow a * pauliXPow b) * (pauliZPow c * pauliXPow d)
        = pauliZPow a * (pauliXPow b * pauliZPow c) * pauliXPow d := by
          simp only [Matrix.mul_assoc]
      _ = pauliZPow a * ((signVal (b ⬝ᵥ c) : ℂ) • (pauliZPow c * pauliXPow b)) *
            pauliXPow d := by
          congr 2
          rw [pauliZPow_mul_pauliXPow, smul_smul, ← Complex.ofReal_mul, signVal_mul_self,
            Complex.ofReal_one, one_smul]
      _ = (signVal (b ⬝ᵥ c) : ℂ) • ((pauliZPow a * pauliZPow c) *
            (pauliXPow b * pauliXPow d)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (b ⬝ᵥ c) : ℂ) • (pauliZPow (a + c) * pauliXPow (b + d)) := by
          rw [pauliZPow_mul, pauliXPow_mul]
  rw [hmid, smul_smul]
  congr 1
  calc (-Complex.I) ^ dotNat a b * (-Complex.I) ^ dotNat c d * (signVal (b ⬝ᵥ c) : ℂ)
      = (-Complex.I) ^ dotNat a b * (-Complex.I) ^ dotNat c d * (signVal (b ⬝ᵥ c) : ℂ) *
          (Complex.I ^ dotNat (a + c) (b + d) * (-Complex.I) ^ dotNat (a + c) (b + d)) := by
        rw [hinv, mul_one]
    _ = _ := by ring

/-- Every power of `i` reduces modulo `4`. -/
private theorem i_pow_mod_four (m : ℕ) :
    Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul]
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  rw [h4, one_pow, one_mul]

/-- The product of two Pauli operators equals `i^k P^{a + c, b + d}` for some `k : Fin 4`. -/
theorem pauliOp_mul_exists_phase {n : ℕ} (a b c d : Fin n → Bool) :
    ∃ k : Fin 4, pauliOp a b * pauliOp c d = Complex.I ^ (k : ℕ) • pauliOp (a + c) (b + d) := by
  rw [pauliOp_mul_exact]
  have hnegI : (-Complex.I : ℂ) = Complex.I ^ 3 := by
    calc (-Complex.I : ℂ) = Complex.I ^ 2 * Complex.I := by rw [Complex.I_sq]; ring
      _ = Complex.I ^ 3 := by ring
  have hsign : ∃ s : ℕ, (signVal (b ⬝ᵥ c) : ℂ) = Complex.I ^ s := by
    cases b ⬝ᵥ c
    · exact ⟨0, by simp [signVal]⟩
    · exact ⟨2, by simp [signVal]⟩
  obtain ⟨s, hs⟩ := hsign
  set m := 3 * dotNat a b + 3 * dotNat c d + dotNat (a + c) (b + d) + s
  refine ⟨⟨m % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
  congr 1
  rw [hnegI, hs, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  exact i_pow_mod_four m

/-- Commutation relation for `n`-qubit Pauli operators:
`P^{a, b} P^{c, d} = (-1)^{a · d + b · c} P^{c, d} P^{a, b}`. -/
theorem pauliOp_commute_sign {n : ℕ} (a b c d : Fin n → Bool) :
    pauliOp a b * pauliOp c d =
      (signVal (a ⬝ᵥ d + b ⬝ᵥ c) : ℂ) • (pauliOp c d * pauliOp a b) := by
  rw [pauliOp_mul_exact a b c d, pauliOp_mul_exact c d a b, add_comm c a, add_comm d b,
    smul_smul]
  congr 1
  have hxor : (signVal (a ⬝ᵥ d + b ⬝ᵥ c) : ℂ) =
      (signVal (a ⬝ᵥ d) : ℂ) * (signVal (b ⬝ᵥ c) : ℂ) := by
    exact_mod_cast signVal_xor (a ⬝ᵥ d) (b ⬝ᵥ c)
  have hsq : (signVal (a ⬝ᵥ d) : ℂ) * (signVal (a ⬝ᵥ d) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a ⬝ᵥ d)
  rw [hxor, dotProduct_comm d a]
  linear_combination (-Complex.I) ^ dotNat a b * (-Complex.I) ^ dotNat c d *
    Complex.I ^ dotNat (a + c) (b + d) * (signVal (b ⬝ᵥ c) : ℂ) * (-hsq)

/-- Entrywise complex conjugation of `P^{a, b}` in the computational basis:
`(P^{a, b})^* = (-1)^{a · b} P^{a, b}` (Section III.B, line 481). -/
theorem pauliOp_conj {n : ℕ} (a b : Fin n → Bool) :
    (pauliOp a b).map star = (signVal (a ⬝ᵥ b) : ℂ) • pauliOp a b := by
  ext y z
  simp only [Matrix.map_apply, pauliOp_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [star_mul', star_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
    have hphase : Complex.I ^ dotNat a b =
        (signVal (a ⬝ᵥ b) : ℂ) * (-Complex.I) ^ dotNat a b := by
      rw [← neg_one_pow_dotNat, ← mul_pow]
      congr 1
      ring
    rw [hphase]
    ring
  · simp

theorem pauliZSingle_conj {n : ℕ} (j : Fin n) :
    (pauliZSingle j).map star = pauliZSingle j := by
  rw [pauliZSingle_eq_pauliOp, pauliOp_conj, dotProduct_zero]
  have h0 : signVal (0 : Bool) = 1 := signVal_false
  rw [h0, Complex.ofReal_one, one_smul]

theorem pauliXSingle_conj {n : ℕ} (j : Fin n) :
    (pauliXSingle j).map star = pauliXSingle j := by
  rw [pauliXSingle_eq_pauliOp, pauliOp_conj, zero_dotProduct]
  have h0 : signVal (0 : Bool) = 1 := signVal_false
  rw [h0, Complex.ofReal_one, one_smul]

/-- Transpose of `P^{a, b}`: `(P^{a, b})ᵀ = (-1)^{a · b} P^{a, b}`. -/
theorem pauliOp_transpose {n : ℕ} (a b : Fin n → Bool) :
    (pauliOp a b)ᵀ = (signVal (a ⬝ᵥ b) : ℂ) • pauliOp a b := by
  have h : (pauliOp a b)ᵀ = ((pauliOp a b)ᴴ).map star := by
    ext y z
    simp [Matrix.conjTranspose_apply]
  rw [h, pauliOp_conjTranspose, pauliOp_conj]

private theorem pi_single_false_eq_zero {n : ℕ} (k : Fin n) :
    (Pi.single k false : Fin n → Bool) = 0 := by
  ext i
  by_cases h : i = k
  · subst h; simp; rfl
  · simp [Pi.single_eq_of_ne h]

private theorem pauliZPow_eq_list_prod {n : ℕ} (a : Fin n → Bool) :
    pauliZPow a = ((List.finRange n).map fun j ↦ pauliZSingle j ^ (a j).toNat).prod := by
  suffices ∀ (l : List (Fin n)), l.Nodup →
      (l.map fun j ↦ pauliZSingle j ^ (a j).toNat).prod =
        pauliZPow (fun i ↦ if i ∈ l then a i else 0) by
    have h := this (List.finRange n) (List.nodup_finRange n)
    simpa [List.mem_finRange] using h.symm
  intro l hl
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte]
    exact pauliZPow_zero.symm
  | cons k t ih =>
    obtain ⟨hk, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, ih ht, pauliZSingle_eq_pauliZPow]
    have hpow : pauliZPow (Pi.single k true) ^ (a k).toNat =
        pauliZPow (Pi.single k (a k)) := by
      cases h : a k
      · simp [pi_single_false_eq_zero, pauliZPow_zero]
      · simp
    rw [hpow, pauliZPow_mul]
    congr 1
    ext i
    by_cases hik : i = k
    · subst hik
      simp [hk]
    · simp [hik]

private theorem pauliXPow_eq_list_prod {n : ℕ} (b : Fin n → Bool) :
    pauliXPow b = ((List.finRange n).map fun j ↦ pauliXSingle j ^ (b j).toNat).prod := by
  suffices ∀ (l : List (Fin n)), l.Nodup →
      (l.map fun j ↦ pauliXSingle j ^ (b j).toNat).prod =
        pauliXPow (fun i ↦ if i ∈ l then b i else 0) by
    have h := this (List.finRange n) (List.nodup_finRange n)
    simpa [List.mem_finRange] using h.symm
  intro l hl
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte]
    exact pauliXPow_zero.symm
  | cons k t ih =>
    obtain ⟨hk, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, ih ht, pauliXSingle_eq_pauliXPow]
    have hpow : pauliXPow (Pi.single k true) ^ (b k).toNat =
        pauliXPow (Pi.single k (b k)) := by
      cases h : b k
      · simp [pi_single_false_eq_zero, pauliXPow_zero]
      · simp
    rw [hpow, pauliXPow_mul]
    congr 1
    ext i
    by_cases hik : i = k
    · subst hik
      simp [hk]
    · simp [hik]

/-- Decomposition of `P^{a, b}` into single-qubit `Z_j` and `X_j` operators
(eq. (`eqn:PauliDecompose`), Section II):
`P^{a, b} = (-i)^{a · b} ∏_{j} Z_j^{a_j} X_j^{b_j}`. -/
theorem pauliOp_decompose {n : ℕ} (a b : Fin n → Bool) :
    pauliOp a b =
      (-Complex.I) ^ dotNat a b •
        ((List.finRange n).map fun j ↦
          pauliZSingle j ^ (a j).toNat * pauliXSingle j ^ (b j).toNat).prod := by
  suffices ∀ (l : List (Fin n)), l.Nodup →
      (l.map fun j ↦ pauliZSingle j ^ (a j).toNat * pauliXSingle j ^ (b j).toNat).prod =
        pauliZPow (fun i ↦ if i ∈ l then a i else 0) *
          pauliXPow (fun i ↦ if i ∈ l then b i else 0) by
    have h := this (List.finRange n) (List.nodup_finRange n)
    simp only [List.mem_finRange, ↓reduceIte] at h
    rw [h, pauliOp]
  intro l hl
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte]
    change (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZPow 0 * pauliXPow 0
    rw [pauliZPow_zero, pauliXPow_zero, Matrix.mul_one]
  | cons k t ih =>
    obtain ⟨hk, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, ih ht, pauliZSingle_eq_pauliZPow, pauliXSingle_eq_pauliXPow]
    have hpowZ : pauliZPow (Pi.single k true) ^ (a k).toNat = pauliZPow (Pi.single k (a k)) := by
      cases h : a k
      · simp [pi_single_false_eq_zero, pauliZPow_zero]
      · simp
    have hpowX : pauliXPow (Pi.single k true) ^ (b k).toNat = pauliXPow (Pi.single k (b k)) := by
      cases h : b k
      · simp [pi_single_false_eq_zero, pauliXPow_zero]
      · simp
    rw [hpowZ, hpowX]
    have hdot0 : Pi.single k (b k) ⬝ᵥ (fun i ↦ if i ∈ t then a i else 0) = false := by
      rw [dotProduct, Finset.sum_eq_single k]
      · simp [hk]; rfl
      · intro i _ hik
        simp [Pi.single_eq_of_ne hik]
      · simp
    have hcomm : pauliXPow (Pi.single k (b k)) *
        pauliZPow (fun i ↦ if i ∈ t then a i else 0) =
        pauliZPow (fun i ↦ if i ∈ t then a i else 0) * pauliXPow (Pi.single k (b k)) := by
      have h := pauliZPow_mul_pauliXPow (Pi.single k (b k))
        (fun i ↦ if i ∈ t then a i else 0)
      rw [hdot0, signVal_false, Complex.ofReal_one, one_smul] at h
      exact h.symm
    calc (pauliZPow (Pi.single k (a k)) * pauliXPow (Pi.single k (b k))) *
          (pauliZPow (fun i ↦ if i ∈ t then a i else 0) *
            pauliXPow (fun i ↦ if i ∈ t then b i else 0))
        = pauliZPow (Pi.single k (a k)) *
            (pauliXPow (Pi.single k (b k)) * pauliZPow (fun i ↦ if i ∈ t then a i else 0)) *
            pauliXPow (fun i ↦ if i ∈ t then b i else 0) := by
          simp only [Matrix.mul_assoc]
      _ = (pauliZPow (Pi.single k (a k)) * pauliZPow (fun i ↦ if i ∈ t then a i else 0)) *
            (pauliXPow (Pi.single k (b k)) * pauliXPow (fun i ↦ if i ∈ t then b i else 0)) := by
          rw [hcomm]
          simp only [Matrix.mul_assoc]
      _ = pauliZPow (fun i ↦ if i ∈ k :: t then a i else 0) *
            pauliXPow (fun i ↦ if i ∈ k :: t then b i else 0) := by
          rw [pauliZPow_mul, pauliXPow_mul]
          congr 2 <;>
            (ext i; by_cases hik : i = k
             · subst hik; simp [hk]
             · simp [hik])

/-- Trace of an `n`-qubit Pauli operator: `Tr(P^{a, b}) = 2^n` if `a = 0 ∧ b = 0`, else `0`. -/
theorem trace_pauliOp {n : ℕ} (a b : Fin n → Bool) :
    (pauliOp a b).trace = if a = 0 ∧ b = 0 then (2 ^ n : ℂ) else 0 := by
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [Matrix.trace_one]
  · simp only [h, ↓reduceIte, Matrix.trace, Matrix.diag_apply, pauliOp_apply]
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := fun h0 ↦ h ⟨h0, rfl⟩
      simp only [add_zero, ↓reduceIte, dotNat_zero_right, pow_zero, one_mul]
      have hsum := sum_signVal_dotProduct_mul_signVal_dotProduct a 0
      simp only [zero_dotProduct, ha, ↓reduceIte] at hsum
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      simp only [h0, mul_one] at hsum
      have hsum' : ∑ x : Fin n → Bool, (signVal (a ⬝ᵥ x) : ℂ) =
          ((∑ x : Fin n → Bool, signVal (a ⬝ᵥ x) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hsum', hsum, Complex.ofReal_zero]
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne : x ≠ x + b := by
        intro hx
        apply hb
        have := congrArg (x + ·) hx
        simpa [Cslib.BitString.add_cancel_left] using this.symm
      simp [hne]

/-- Hilbert–Schmidt orthogonality of `n`-qubit Pauli operators:
`Tr(P^{a, b} P^{c, d}) = 2^n` if `(a, b) = (c, d)`, else `0`. -/
theorem trace_pauliOp_mul_pauliOp {n : ℕ} (a b c d : Fin n → Bool) :
    (pauliOp a b * pauliOp c d).trace = if a = c ∧ b = d then (2 ^ n : ℂ) else 0 := by
  by_cases h : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := h
    simp [pauliOp_mul_self, Matrix.trace_one]
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hk⟩ := pauliOp_mul_exists_phase a b c d
    rw [hk, Matrix.trace_smul, smul_eq_mul, trace_pauliOp]
    have hne : ¬(a + c = 0 ∧ b + d = 0) := by
      rintro ⟨hac, hbd⟩
      apply h
      constructor
      · have := congrArg (· + c) hac
        simpa [Cslib.BitString.add_cancel_right] using this
      · have := congrArg (· + d) hbd
        simpa [Cslib.BitString.add_cancel_right] using this
    simp [hne]

/-- Parseval's identity in the `n`-qubit Pauli basis:
`∑_{a, b} |Tr(M P^{a, b})|² = 2^n ∑_{x, y} |M_{x, y}|²`. -/
theorem sum_norm_trace_mul_pauliOp_sq {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ‖(M * pauliOp a b).trace‖ ^ 2 =
      (2 ^ n : ℝ) * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ‖M x y‖ ^ 2 := by
  have hcomplex :
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (M * pauliOp a b).trace * star (M * pauliOp a b).trace =
        (2 ^ n : ℂ) * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          M x y * star (M x y) := by
    have htr (a b : Fin n → Bool) :
        (M * pauliOp a b).trace =
          (-Complex.I) ^ dotNat a b *
            ∑ x : Fin n → Bool, M x (x + b) * (signVal (a ⬝ᵥ (x + b)) : ℂ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, pauliOp_apply, mul_ite, mul_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single (x + b)]
      · have hxxb : (x + b) + b = x := Cslib.BitString.add_cancel_right x b
        rw [hxxb]
        simp only [↓reduceIte]
        ring
      · intro z _ hz
        have hne : x ≠ z + b := by
          intro h
          apply hz
          have := congrArg (· + b) h
          simpa [Cslib.BitString.add_cancel_right] using this.symm
        simp [hne]
      · simp
    have hphase_norm (a b : Fin n → Bool) :
        (-Complex.I) ^ dotNat a b * star ((-Complex.I) ^ dotNat a b) = 1 := by
      rw [star_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← mul_pow]
      have : (-Complex.I) * Complex.I = 1 := by simp
      rw [this, one_pow]
    have hinner (b : Fin n → Bool) :
        ∑ a : Fin n → Bool,
            (M * pauliOp a b).trace * star (M * pauliOp a b).trace =
          (2 ^ n : ℂ) * ∑ x : Fin n → Bool, M x (x + b) * star (M x (x + b)) := by
      have hexp (a : Fin n → Bool) :
          (M * pauliOp a b).trace * star (M * pauliOp a b).trace =
            ∑ x : Fin n → Bool, ∑ x' : Fin n → Bool,
              (M x (x + b) * star (M x' (x' + b))) *
                ((signVal (a ⬝ᵥ (x + b)) : ℂ) * (signVal (a ⬝ᵥ (x' + b)) : ℂ)) := by
        rw [htr a b, star_mul', star_sum]
        rw [mul_mul_mul_comm, hphase_norm, one_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single x]
      · rw [← Finset.mul_sum]
        have hsq : ∑ a : Fin n → Bool,
            (signVal (a ⬝ᵥ (x + b)) : ℂ) * (signVal (a ⬝ᵥ (x + b)) : ℂ) = (2 ^ n : ℂ) := by
          have h1 : ∀ a : Fin n → Bool,
              (signVal (a ⬝ᵥ (x + b)) : ℂ) * (signVal (a ⬝ᵥ (x + b)) : ℂ) = 1 := fun a ↦ by
            exact_mod_cast signVal_mul_self (a ⬝ᵥ (x + b))
          rw [Finset.sum_congr rfl fun a _ ↦ h1 a]
          simp
        rw [hsq, mul_comm]
      · intro x' _ hx'
        rw [← Finset.mul_sum]
        have hne : x + b ≠ x' + b := fun h ↦ hx' (by
          have := congrArg (· + b) h
          simpa [Cslib.BitString.add_cancel_right] using this.symm)
        have horth := sum_signVal_dotProduct_mul_signVal_dotProduct (x + b) (x' + b)
        simp only [hne, ↓reduceIte] at horth
        have horthC : ∑ a : Fin n → Bool,
            (signVal (a ⬝ᵥ (x + b)) : ℂ) * (signVal (a ⬝ᵥ (x' + b)) : ℂ) = 0 := by
          have : ∑ a : Fin n → Bool,
              (signVal (a ⬝ᵥ (x + b)) : ℂ) * (signVal (a ⬝ᵥ (x' + b)) : ℂ) =
            ((∑ a : Fin n → Bool, signVal ((x + b) ⬝ᵥ a) * signVal ((x' + b) ⬝ᵥ a) : ℝ) : ℂ) := by
            push_cast
            exact Finset.sum_congr rfl fun a _ ↦ by
              rw [dotProduct_comm a (x + b), dotProduct_comm a (x' + b)]
          rw [this, horth, Complex.ofReal_zero]
        rw [horthC, mul_zero]
      · simp
    rw [Finset.sum_comm]
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun b ↦ rfl
  have hnorm_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hre := congrArg Complex.re hcomplex
  have hlhs : (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      (M * pauliOp a b).trace * star (M * pauliOp a b).trace).re =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ‖(M * pauliOp a b).trace‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun b _ ↦ hnorm_re _
  have hrhs : ((2 ^ n : ℂ) * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      M x y * star (M x y)).re =
      (2 ^ n : ℝ) * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ‖M x y‖ ^ 2 := by
    have hpow : ((2 ^ n : ℝ) : ℂ) = (2 ^ n : ℂ) := by push_cast; rfl
    rw [← hpow, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ ↦ hnorm_re _
  rw [← hlhs, ← hrhs]
  exact hre

/-- Parseval's identity specialized to a unitary matrix `U ∈ U(2^n)`:
`∑_{a, b} |Tr(U P^{a, b})|² = (2^n)²`. -/
theorem sum_norm_trace_unitary_mul_pauliOp_sq {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      ‖((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliOp a b).trace‖ ^ 2 =
        (2 ^ n : ℝ) ^ 2 := by
  rw [sum_norm_trace_mul_pauliOp_sq]
  have hunit : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      ‖(U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y‖ ^ 2 = (2 ^ n : ℝ) := by
    have hU : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp U.2
      rwa [Matrix.star_eq_conjTranspose] at h
    have hrow (x : Fin n → Bool) :
        ∑ y : Fin n → Bool, ‖(U : Matrix _ _ ℂ) x y‖ ^ 2 = 1 := by
      have hx := congrFun (congrFun hU x) x
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hx
      have hre := congrArg Complex.re hx
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    simp [hrow]
  rw [hunit, sq]

/-- An operator commuting with all single-qubit `Z_j` and `X_j` is a scalar multiple of `1`. -/
theorem eq_smul_one_of_commute_pauliZX {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hZ : ∀ j : Fin n, M * pauliZSingle j = pauliZSingle j * M)
    (hX : ∀ j : Fin n, M * pauliXSingle j = pauliXSingle j * M) :
    ∃ c : ℂ, M = c • 1 := by
  have hdiag : ∀ x y : Fin n → Bool, x ≠ y → M x y = 0 := by
    intro x y hxy
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex
    have heq := congrFun (congrFun (hZ j) x) y
    simp only [pauliZSingle_eq_pauliZPow, Matrix.mul_apply, pauliZPow_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at heq
    have hdot (v : Fin n → Bool) : Pi.single j true ⬝ᵥ v = v j := by
      rw [dotProduct, Finset.sum_eq_single j]
      · simp; rfl
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij]
      · simp
    rw [hdot x, hdot y] at heq
    cases hx : x j <;> cases hy : y j
    · exact absurd (hx.trans hy.symm) hj
    · simp only [hx, hy, signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg,
        mul_neg, mul_one, one_mul] at heq
      linear_combination (1 / 2 : ℂ) * (-heq)
    · simp only [hx, hy, signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg,
        mul_one, neg_mul, one_mul] at heq
      linear_combination (1 / 2 : ℂ) * heq
    · exact absurd (hx.trans hy.symm) hj
  have hXall : ∀ b : Fin n → Bool, M * pauliXPow b = pauliXPow b * M := by
    intro b
    rw [pauliXPow_eq_list_prod]
    suffices ∀ l : List (Fin n),
        M * (l.map fun j ↦ pauliXSingle j ^ (b j).toNat).prod =
          (l.map fun j ↦ pauliXSingle j ^ (b j).toNat).prod * M from
      this (List.finRange n)
    intro l
    induction l with
    | nil => simp
    | cons k t ih =>
      rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
      have hkpow : M * pauliXSingle k ^ (b k).toNat = pauliXSingle k ^ (b k).toNat * M := by
        cases b k
        · simp
        · simpa using hX k
      rw [hkpow, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
  refine ⟨M 0 0, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have heq := congrFun (congrFun (hXall x) 0) x
    simp only [Matrix.mul_apply, pauliXPow_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul] at heq
    rw [Finset.sum_eq_single (0 : Fin n → Bool), Finset.sum_eq_single x] at heq
    · simp only [zero_add, ↓reduceIte] at heq
      exact heq.symm
    · intro z _ hz
      simp [hz]
    · simp
    · intro z _ hz
      have hne : x ≠ z + x := by
        intro h
        apply hz
        have := congrArg (· + x) h
        simpa [Cslib.BitString.add_cancel_right] using this.symm
      simp [hne]
    · simp
  · simp [hxy, hdiag x y hxy]

/-! ### The Pauli group `𝒫_n`, Gottesman–Chuang hierarchy `𝒞_n^{(k)}`, and Clifford group `𝒞_n` -/

/-- The `n`-qubit Pauli group `𝒫_n = { i^k P^{a, b} | a, b ∈ {0,1}^n, k ∈ {0,1,2,3} }`
as a subgroup of `U(2^n)` (Section II, line 108). -/
noncomputable def pauliGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := { U | ∃ (k : Fin 4) (a b : Fin n → Bool),
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = Complex.I ^ (k : ℕ) • pauliOp a b }
  one_mem' := ⟨0, 0, 0, by simp⟩
  mul_mem' := by
    rintro U V ⟨k₁, a₁, b₁, hU⟩ ⟨k₂, a₂, b₂, hV⟩
    obtain ⟨k₃, hmul⟩ := pauliOp_mul_exists_phase a₁ b₁ a₂ b₂
    refine ⟨⟨((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) % 4, Nat.mod_lt _ (by decide)⟩,
      a₁ + a₂, b₁ + b₂, ?_⟩
    rw [Submonoid.coe_mul, hU, hV, Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul,
      ← pow_add, ← pow_add]
    congr 1
    exact i_pow_mod_four _
  inv_mem' := by
    rintro U ⟨k, a, b, hU⟩
    refine ⟨⟨(3 * (k : ℕ)) % 4, Nat.mod_lt _ (by decide)⟩, a, b, ?_⟩
    change star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = _
    rw [Matrix.star_eq_conjTranspose, hU, Matrix.conjTranspose_smul,
      pauliOp_conjTranspose, star_pow, Complex.star_def, Complex.conj_I]
    have hnegI : (-Complex.I : ℂ) = Complex.I ^ 3 := by
      calc (-Complex.I : ℂ) = Complex.I ^ 2 * Complex.I := by rw [Complex.I_sq]; ring
        _ = Complex.I ^ 3 := by ring
    rw [hnegI, ← pow_mul]
    congr 1
    exact i_pow_mod_four _

theorem mem_pauliGroup_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ pauliGroup n ↔ ∃ (k : Fin 4) (a b : Fin n → Bool),
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = Complex.I ^ (k : ℕ) • pauliOp a b :=
  Iff.rfl

theorem pauliOpUnitary_mem_pauliGroup {n : ℕ} (a b : Fin n → Bool) :
    pauliOpUnitary a b ∈ pauliGroup n :=
  ⟨0, a, b, by simp⟩

theorem pauliZSingleUnitary_mem_pauliGroup {n : ℕ} (j : Fin n) :
    pauliZSingleUnitary j ∈ pauliGroup n :=
  pauliOpUnitary_mem_pauliGroup _ _

theorem pauliXSingleUnitary_mem_pauliGroup {n : ℕ} (j : Fin n) :
    pauliXSingleUnitary j ∈ pauliGroup n :=
  pauliOpUnitary_mem_pauliGroup _ _

/-- The Pauli group `𝒫_n` is finite (every element is determined by `(k, a, b)`). -/
theorem pauliGroup_finite (n : ℕ) :
    (pauliGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)).Finite := by
  let f : Fin 4 × (Fin n → Bool) × (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    fun t ↦ Complex.I ^ (t.1 : ℕ) • pauliOp t.2.1 t.2.2
  have hsub : Subtype.val '' (pauliGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)) ⊆
      Set.range f := by
    rintro M ⟨U, ⟨k, a, b, hU⟩, rfl⟩
    exact ⟨⟨k, a, b⟩, hU.symm⟩
  exact ((Set.finite_range f).subset hsub).of_finite_image (Subtype.val_injective.injOn)

/-- The `k`-th level `𝒞_n^{(k)}` of the Gottesman–Chuang hierarchy on `n` qubits
(Section II, lines 146–150), with `𝒞_n^{(1)} = 𝒫_n` and
`𝒞_n^{(k+1)} = { U ∈ U(2^n) | U 𝒫_n U† ⊆ 𝒞_n^{(k)} }` for `k ≥ 1`. -/
noncomputable def cliffordHierarchy (n : ℕ) : ℕ → Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)
  | 0 => ∅
  | 1 => (pauliGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ))
  | k + 2 => { U | ∀ P ∈ pauliGroup n, U * P * U⁻¹ ∈ cliffordHierarchy n (k + 1) }

@[simp] theorem cliffordHierarchy_one (n : ℕ) :
    cliffordHierarchy n 1 = (pauliGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)) := by
  rfl

theorem mem_cliffordHierarchy_succ_iff {n k : ℕ} (hk : 1 ≤ k)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ cliffordHierarchy n (k + 1) ↔
      ∀ P ∈ pauliGroup n, U * P * U⁻¹ ∈ cliffordHierarchy n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

/-- The `n`-qubit Clifford group `𝒞_n = { U ∈ U(2^n) | U 𝒫_n U† ⊆ 𝒫_n }`
as a subgroup of `U(2^n)` (Section II, line 144). -/
noncomputable def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := { U | ∀ P ∈ pauliGroup n, U * P * U⁻¹ ∈ pauliGroup n }
  one_mem' := by
    intro P hP
    simpa using hP
  mul_mem' := by
    intro U V hU hV P hP
    have h1 : U * V * P * (U * V)⁻¹ = U * (V * P * V⁻¹) * U⁻¹ := by group
    rw [h1]
    exact hU _ (hV P hP)
  inv_mem' := by
    intro U hU
    have hfin : Finite (pauliGroup n) := Set.Finite.to_subtype (pauliGroup_finite n)
    let φ : pauliGroup n → pauliGroup n := fun P ↦ ⟨U * P.1 * U⁻¹, hU P.1 P.2⟩
    have hinj : Function.Injective φ := by
      intro P Q hPQ
      have h1 : U * P.1 * U⁻¹ = U * Q.1 * U⁻¹ := congrArg Subtype.val hPQ
      exact Subtype.ext (by
        have h2 := congrArg (fun X ↦ U⁻¹ * X * U) h1
        simpa [mul_assoc] using h2)
    have hsurj : Function.Surjective φ := Finite.surjective_of_injective hinj
    intro Q hQ
    obtain ⟨P, hP⟩ := hsurj ⟨Q, hQ⟩
    have hPQ : U * P.1 * U⁻¹ = Q := congrArg Subtype.val hP
    have hinv : U⁻¹ * Q * U = P.1 := by
      rw [← hPQ]
      group
    rw [inv_inv, hinv]
    exact P.2

theorem mem_cliffordGroup_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ cliffordGroup n ↔ ∀ P ∈ pauliGroup n, U * P * U⁻¹ ∈ pauliGroup n :=
  Iff.rfl

theorem coe_cliffordGroup_eq_cliffordHierarchy_two (n : ℕ) :
    (cliffordGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)) = cliffordHierarchy n 2 := by
  rfl

theorem pauliGroup_le_cliffordGroup (n : ℕ) : pauliGroup n ≤ cliffordGroup n := by
  intro P hP Q hQ
  exact (pauliGroup n).mul_mem ((pauliGroup n).mul_mem hP hQ) ((pauliGroup n).inv_mem hP)

/-! ### Global phase equivalence, unitary distance `D`, and hierarchy thresholds `ε^{(k)}` -/

/-- Two unitaries agree up to a global phase: `U = e^{i θ} V` for some `θ ∈ ℝ`. -/
def UpToGlobalPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) : Prop :=
  ∃ θ : ℝ, (U : Matrix ι ι ℂ) = Complex.exp (Complex.I * θ) • (V : Matrix ι ι ℂ)

theorem upToGlobalPhase_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    UpToGlobalPhase U V ↔
      ∃ θ : ℝ, (U : Matrix ι ι ℂ) = Complex.exp (Complex.I * θ) • (V : Matrix ι ι ℂ) :=
  Iff.rfl

theorem upToGlobalPhase_iff_exists_norm_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    UpToGlobalPhase U V ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ (U : Matrix ι ι ℂ) = c • (V : Matrix ι ι ℂ) := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨Complex.exp (Complex.I * θ), ?_, hθ⟩
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · rintro ⟨c, hc, hUV⟩
    refine ⟨Complex.arg c, ?_⟩
    have hexp : Complex.exp (Complex.I * (Complex.arg c : ℂ)) = c := by
      have h := Complex.norm_mul_exp_arg_mul_I c
      rw [hc, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    rw [hexp, hUV]

theorem upToGlobalPhase_refl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : UpToGlobalPhase U U :=
  ⟨0, by simp⟩

theorem upToGlobalPhase_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Matrix.unitaryGroup ι ℂ} (h : UpToGlobalPhase U V) : UpToGlobalPhase V U := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨-θ, ?_⟩
  rw [hθ, smul_smul, ← Complex.exp_add]
  have : Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * (θ : ℂ) = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, one_smul]

theorem upToGlobalPhase_trans {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V W : Matrix.unitaryGroup ι ℂ} (h₁ : UpToGlobalPhase U V) (h₂ : UpToGlobalPhase V W) :
    UpToGlobalPhase U W := by
  obtain ⟨θ₁, h₁⟩ := h₁
  obtain ⟨θ₂, h₂⟩ := h₂
  refine ⟨θ₁ + θ₂, ?_⟩
  rw [h₁, h₂, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The phase-insensitive Frobenius distance between two `n`-qubit unitaries
(Section IV, eq. (15)):
`D(U₁, U₂) = (1 / √(2 d²)) ‖U₁ ⊗ U₁^* - U₂ ⊗ U₂^*‖₂` where `d = 2^n`. -/
noncomputable def unitaryDist {n : ℕ}
    (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : ℝ :=
  (Real.sqrt (2 * ((2 ^ n : ℝ) ^ 2)))⁻¹ *
    ‖(U₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
        (U₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).map star -
      (U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
        (U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).map star‖

theorem unitaryDist_eq {n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist U₁ U₂ =
      (Real.sqrt (2 * ((2 ^ n : ℝ) ^ 2)))⁻¹ *
        ‖(U₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
            (U₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).map star -
          (U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
            (U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).map star‖ := by
  rfl

/-- The Gottesman–Chuang hierarchy uniqueness threshold `ε^{(k)} = √2 / 2^k`
(Section IV, Lemma `lemma:LowUniqueness`). -/
noncomputable def epsLevel (k : ℕ) : ℝ :=
  Real.sqrt 2 / (2 : ℝ) ^ k

theorem epsLevel_eq (k : ℕ) : epsLevel k = Real.sqrt 2 / (2 : ℝ) ^ k := by
  rfl

theorem epsLevel_pos (k : ℕ) : 0 < epsLevel k := by
  unfold epsLevel
  positivity

theorem epsLevel_one_sq : epsLevel 1 ^ 2 = 1 / 2 := by
  unfold epsLevel
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem epsLevel_two_sq : epsLevel 2 ^ 2 = 1 / 8 := by
  unfold epsLevel
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem epsLevel_succ (k : ℕ) : epsLevel (k + 1) = epsLevel k / 2 := by
  unfold epsLevel
  rw [pow_succ, div_div]

/-! ### `2n`-qubit Bell basis states `|Φ^{i, j}⟩` and Pauli stabilizer groups -/

/-- The `2n`-qubit Bell basis state `|Φ^{i, j}⟩` on registers `𝒜` and `ℬ`
(Section II, eq. `eqn:BellPauli`). -/
noncomputable def bellState {n : ℕ} (i j : Fin n → Bool) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  WithLp.toLp 2 fun p ↦
    (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
      if p.2 = p.1 + j then (signVal (i ⬝ᵥ p.1) : ℂ) else 0

theorem bellState_apply {n : ℕ} (i j x y : Fin n → Bool) :
    (bellState i j).ofLp (x, y) =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        if y = x + j then (signVal (i ⬝ᵥ x) : ℂ) else 0 := by
  rfl

/-- `|Φ^{0, 0}⟩` is the maximally entangled state `|Φ_{2^n}⟩` (`Cslib.Quantum.maxEntangled`). -/
theorem bellState_zero_zero (n : ℕ) :
    bellState (0 : Fin n → Bool) 0 = maxEntangled (Fin n → Bool) := by
  ext ⟨x, y⟩
  rw [bellState_apply, maxEntangled_apply]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  have h0 : signVal (0 : Bool) = 1 := signVal_false
  rw [hcard]
  by_cases h : x = y
  · subst h
    simp [h0]
  · simp [h, Ne.symm h]

/-- Eq. (`eqn:BellPauli`), register `𝒜` form:
`|Φ^{i, j}⟩ = i^{i · j} (P^{i, j} ⊗ I) |Φ^{0, 0}⟩`. -/
theorem bellState_eq_pauliA {n : ℕ} (i j : Fin n → Bool) :
    (bellState i j).ofLp =
      Complex.I ^ dotNat i j •
        ((pauliOp i j ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
          (maxEntangled (Fin n → Bool)).ofLp) := by
  ext ⟨x, y⟩
  simp only [bellState_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, maxEntangled_apply]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  rw [hcard]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, mul_one, pauliOp_apply, mul_ite, mul_zero]
      split_ifs with h
      · have hphase : Complex.I ^ dotNat i j * (-Complex.I) ^ dotNat i j = 1 := by
          rw [← mul_pow]
          have : Complex.I * (-Complex.I) = 1 := by simp
          rw [this, one_pow]
        calc (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (i ⬝ᵥ x) : ℂ)
            = (Complex.I ^ dotNat i j * (-Complex.I) ^ dotNat i j) *
                ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (i ⬝ᵥ x) : ℂ)) := by
              rw [hphase, one_mul]
          _ = _ := by ring
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hby : y = b
    · subst hby
      simp [ha]
    · simp [hby]
  · simp

/-- Eq. (`eqn:BellPauli`), register `ℬ` form:
`|Φ^{i, j}⟩ = (-i)^{i · j} (I ⊗ P^{i, j}) |Φ^{0, 0}⟩`. -/
theorem bellState_eq_pauliB {n : ℕ} (i j : Fin n → Bool) :
    (bellState i j).ofLp =
      (-Complex.I) ^ dotNat i j •
        (((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ pauliOp i j) *ᵥ
          (maxEntangled (Fin n → Bool)).ofLp) := by
  ext ⟨x, y⟩
  simp only [bellState_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, maxEntangled_apply]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  rw [hcard]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, one_mul, pauliOp_eq_i_pow_pauliString, Matrix.smul_apply,
        smul_eq_mul, pauliString_apply, mul_ite, mul_zero]
      have heq : (x = y + j) ↔ (y = x + j) := by
        constructor <;> rintro rfl <;> simp [Cslib.BitString.add_cancel_right]
      rw [if_congr heq rfl rfl]
      split_ifs with h
      · have hphase : (-Complex.I) ^ dotNat i j * Complex.I ^ dotNat i j = 1 := by
          rw [← mul_pow]
          have : (-Complex.I) * Complex.I = 1 := by simp
          rw [this, one_pow]
        calc (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (i ⬝ᵥ x) : ℂ)
            = ((-Complex.I) ^ dotNat i j * Complex.I ^ dotNat i j) *
                ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (i ⬝ᵥ x) : ℂ)) := by
              rw [hphase, one_mul]
          _ = _ := by ring
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Ne.symm ha]
  · simp

/-- The `2n`-qubit Bell states are unit vectors. -/
theorem norm_bellState {n : ℕ} (i j : Fin n → Bool) : ‖bellState i j‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  have hrow (x : Fin n → Bool) :
      ∑ y : Fin n → Bool, ‖(bellState i j).ofLp (x, y)‖ ^ 2 = ((2 ^ n : ℝ))⁻¹ := by
    rw [Finset.sum_eq_single (x + j)]
    · rw [bellState_apply]
      simp only [↓reduceIte, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsq : signVal (i ⬝ᵥ x) ^ 2 = 1 := by rw [sq, signVal_mul_self]
      rw [hsq, mul_one, inv_pow, Real.sq_sqrt (by positivity)]
    · intro y _ hy
      simp [bellState_apply, hy]
    · simp
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

/-- The Pauli stabilizer subgroup `Stab(|ψ⟩) ⊆ 𝒫_n` of an `n`-qubit state `|ψ⟩`
(Section II, lines 238–241). -/
noncomputable def stabilizerGroup {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n → Bool)) :
    Subgroup (pauliGroup n) where
  carrier := { P | (P.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp = ψ.ofLp }
  one_mem' := by simp
  mul_mem' := by
    intro P Q hP hQ
    have hP' : (P.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp = ψ.ofLp := hP
    have hQ' : (Q.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp = ψ.ofLp := hQ
    change ((P.1 * Q.1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) *ᵥ ψ.ofLp = ψ.ofLp
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hQ', hP']
  inv_mem' := by
    intro P hP
    have hP' : (P.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp = ψ.ofLp := hP
    change ((P.1⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) *ᵥ ψ.ofLp = ψ.ofLp
    calc ((P.1⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) *ᵥ ψ.ofLp
        = ((P.1⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) *ᵥ
            ((P.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp) := by rw [hP']
      _ = ((P.1⁻¹ * P.1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) *ᵥ ψ.ofLp := by
          rw [Submonoid.coe_mul, Matrix.mulVec_mulVec]
      _ = ψ.ofLp := by simp

theorem mem_stabilizerGroup_iff {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n → Bool))
    (P : pauliGroup n) :
    P ∈ stabilizerGroup ψ ↔
      (P.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp = ψ.ofLp :=
  Iff.rfl

end Papers.arxiv_2505_08069
