module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saumya Shah, Patrick Rebentrost, "Efficient
   Identification of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory",
   arXiv:2511.23160, https://arxiv.org/abs/2511.23160. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2511_23160.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Hilbert-Space Operator Semantics for Pauli Hamiltonians

Connects the combinatorial Pauli-string representation (`PauliHamiltonian ι`) to the actual
complex operator algebra `Matrix (ι → Bool) (ι → Bool) ℂ` on the `2^n`-dimensional `n`-qubit
Hilbert space, reusing `Cslib.Quantum.pauliString` from `CslibFrontier`.

Formalizes the operator-level statements in Section III.1 of Saumya Shah and Patrick Rebentrost,
*Efficient Identification of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory*
(`arXiv:2511.23160`, `main.tex:162–197`).

## Main definitions

- `pauliMatrix`: the `2^n × 2^n` Hermitian tensor-product Pauli matrix `⨂_i σ_{p_i}`.
- `hamiltonianMatrix`: the operator `H = ∑_j c_j p_j` (`eq:hamdef`, `main.tex:165`).
- `qubitPermMatrix`: the unitary qubit-permutation operator `U_σ ∈ U(2^n)`.

## Main results

- `pauliMatrix_isHermitian`, `pauliMatrix_mul_self`, `pauliMatrix_mem_unitaryGroup`: every Pauli
  string matrix is Hermitian, involutory, and unitary.
- `trace_conjTranspose_pauliMatrix_mul`: Hilbert–Schmidt orthogonality
  `Tr(P_pᴴ P_q) = 2^n δ_{p, q}`.
- `linearIndependent_pauliMatrix`, `pauliMatrixBasis`: Pauli string matrices form a basis of
  `Matrix (ι → Bool) (ι → Bool) ℂ` (`main.tex:167`).
- `hamiltonianMatrix_injective`: distinct `PauliHamiltonian`s define distinct operators.
- `qubitPermMatrix_conj_hamiltonianMatrix`: `U_σ H U_σᴴ = σ(H)`.
- `mem_symmetryGroup_iff_commute` (Eq. `eq:symcom`, `main.tex:181, 195–197`):
  `σ ∈ G_H ↔ [H, U_σ] = 0 ↔ U_σ H U_σᴴ = H`.
-/

public section

namespace Papers.arxiv_2511_23160

open Matrix
open Cslib.BitString

section PauliMatrices

variable {ι : Type*}

/-- The `X`-bit vector of a Pauli string: `true` on sites where `p i ∈ {X, Y}`. -/
def pauliXBits (p : PauliString ι) : ι → Bool :=
  fun i ↦ match p i with
    | .X | .Y => true
    | .I | .Z => false

/-- The `Z`-bit vector of a Pauli string: `true` on sites where `p i ∈ {Z, Y}`. -/
def pauliZBits (p : PauliString ι) : ι → Bool :=
  fun i ↦ match p i with
    | .Z | .Y => true
    | .I | .X => false

/-- Number of `Y` factors in a Pauli string, controlling the phase `i^{#Y}` in `Y = i X Z`. -/
def pauliYCount [Fintype ι] (p : PauliString ι) : ℕ :=
  (Finset.univ.filter (fun i ↦ p i = .Y)).card

/-- A Pauli string is uniquely determined by its `(X, Z)` symplectic bit vectors. -/
theorem pauliString_eq_of_bits {p q : PauliString ι}
    (hx : pauliXBits p = pauliXBits q) (hz : pauliZBits p = pauliZBits q) : p = q := by
  funext i
  have hxi := congrFun hx i
  have hzi := congrFun hz i
  cases hp : p i <;> cases hq : q i <;> simp [pauliXBits, pauliZBits, hp, hq] at hxi hzi ⊢

@[simp]
theorem pauliXBits_permAction (σ : Equiv.Perm ι) (p : PauliString ι) (i : ι) :
    pauliXBits (permAction σ p) i = pauliXBits p (σ.symm i) := by
  simp [pauliXBits, permAction_apply]

@[simp]
theorem pauliZBits_permAction (σ : Equiv.Perm ι) (p : PauliString ι) (i : ι) :
    pauliZBits (permAction σ p) i = pauliZBits p (σ.symm i) := by
  simp [pauliZBits, permAction_apply]

@[simp]
theorem pauliYCount_permAction [Fintype ι] (σ : Equiv.Perm ι) (p : PauliString ι) :
    pauliYCount (permAction σ p) = pauliYCount p := by
  unfold pauliYCount
  refine Finset.card_nbij (fun i ↦ σ.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      permAction_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.symm.injective h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ j, by simp [hj], by simp⟩

/-- `signVal` is multiplicative over Boolean-ring addition (`Bool` XOR). -/
private theorem signVal_bool_add (a b : Bool) :
    (signVal (a + b) : ℂ) = signVal a * signVal b := by
  have hab : a + b = (a ^^ b) := rfl
  rw [hab, signVal_xor]
  simp

/-- The parity of `pauliYCount p` equals the symplectic dot product
`pauliXBits p ⬝ᵥ pauliZBits p`. -/
private theorem signVal_xBits_dot_zBits [Fintype ι] (p : PauliString ι) :
    (signVal (pauliXBits p ⬝ᵥ pauliZBits p) : ℂ) = (-1 : ℂ) ^ pauliYCount p := by
  have hdot : ∀ (s : Finset ι),
      (signVal (∑ i ∈ s, pauliXBits p i * pauliZBits p i) : ℂ) =
        (-1 : ℂ) ^ (s.filter (fun i ↦ p i = .Y)).card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [signVal]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      have hterm : pauliXBits p a * pauliZBits p a = decide (p a = .Y) := by
        cases hpa : p a <;> (simp only [pauliXBits, pauliZBits, hpa]; decide)
      rw [hterm, signVal_bool_add, ih]
      by_cases hpa : p a = .Y
      · simp only [hpa, decide_true, ↓reduceIte, signVal_true, Complex.ofReal_neg,
          Complex.ofReal_one, Finset.card_insert_of_notMem
            (fun h ↦ ha (Finset.mem_filter.1 h).1)]
        rw [pow_succ']
      · simp [hpa, signVal_false]
  simpa [dotProduct, pauliYCount] using hdot Finset.univ

variable [Fintype ι] [DecidableEq ι]

/-- The `2^n × 2^n` Hermitian Pauli string matrix `⨂_i σ_{p_i}` on `ι` qubits, constructed from
`Cslib.Quantum.pauliString` via `Y = i X Z`. -/
noncomputable def pauliMatrix (p : PauliString ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  (Complex.I ^ pauliYCount p) • Cslib.Quantum.pauliString (pauliXBits p) (pauliZBits p)

/-- Entrywise formula for `pauliMatrix p`. -/
theorem pauliMatrix_apply (p : PauliString ι) (y z : ι → Bool) :
    pauliMatrix p y z =
      if z = y + pauliXBits p then
        Complex.I ^ pauliYCount p * (signVal (pauliZBits p ⬝ᵥ z) : ℂ)
      else 0 := by
  simp only [pauliMatrix, Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.pauliString_apply]
  split_ifs <;> simp

/-- Every Pauli string matrix is Hermitian. -/
theorem pauliMatrix_isHermitian (p : PauliString ι) : (pauliMatrix p).IsHermitian := by
  rw [Matrix.IsHermitian, pauliMatrix, Matrix.conjTranspose_smul, Cslib.Quantum.pauliString,
    Matrix.conjTranspose_mul, (Cslib.Quantum.pauliZPow_isHermitian (pauliZBits p)).eq,
    (Cslib.Quantum.pauliXPow_isHermitian (pauliXBits p)).eq,
    Cslib.Quantum.pauliZPow_mul_pauliXPow, smul_smul, star_pow, Complex.star_def, Complex.conj_I,
    signVal_xBits_dot_zBits, ← mul_pow]
  simp

/-- Every Pauli string matrix squares to the identity matrix. -/
theorem pauliMatrix_mul_self (p : PauliString ι) : pauliMatrix p * pauliMatrix p = 1 := by
  have hXZ : Cslib.Quantum.pauliString (pauliXBits p) (pauliZBits p) *
      Cslib.Quantum.pauliString (pauliXBits p) (pauliZBits p) =
      (signVal (pauliXBits p ⬝ᵥ pauliZBits p) : ℂ) • 1 := by
    calc Cslib.Quantum.pauliXPow (pauliXBits p) * Cslib.Quantum.pauliZPow (pauliZBits p) *
          (Cslib.Quantum.pauliXPow (pauliXBits p) * Cslib.Quantum.pauliZPow (pauliZBits p))
        = Cslib.Quantum.pauliXPow (pauliXBits p) *
            (Cslib.Quantum.pauliZPow (pauliZBits p) * Cslib.Quantum.pauliXPow (pauliXBits p)) *
            Cslib.Quantum.pauliZPow (pauliZBits p) := by
          simp only [Matrix.mul_assoc]
      _ = Cslib.Quantum.pauliXPow (pauliXBits p) *
            ((signVal (pauliXBits p ⬝ᵥ pauliZBits p) : ℂ) •
              (Cslib.Quantum.pauliXPow (pauliXBits p) * Cslib.Quantum.pauliZPow (pauliZBits p))) *
            Cslib.Quantum.pauliZPow (pauliZBits p) := by
          rw [Cslib.Quantum.pauliZPow_mul_pauliXPow]
      _ = (signVal (pauliXBits p ⬝ᵥ pauliZBits p) : ℂ) •
            ((Cslib.Quantum.pauliXPow (pauliXBits p) *
                Cslib.Quantum.pauliXPow (pauliXBits p)) *
              (Cslib.Quantum.pauliZPow (pauliZBits p) *
                Cslib.Quantum.pauliZPow (pauliZBits p))) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (pauliXBits p ⬝ᵥ pauliZBits p) : ℂ) • 1 := by
          rw [Cslib.Quantum.pauliXPow_mul_self, Cslib.Quantum.pauliZPow_mul_self, Matrix.one_mul]
  rw [pauliMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hXZ, smul_smul,
    signVal_xBits_dot_zBits]
  have hpow : Complex.I ^ pauliYCount p * Complex.I ^ pauliYCount p * (-1 : ℂ) ^ pauliYCount p =
      1 := by
    rw [← mul_pow, ← mul_pow]
    have hI : Complex.I * Complex.I * (-1 : ℂ) = 1 := by
      rw [Complex.I_mul_I]
      norm_num
    rw [hI, one_pow]
  rw [hpow, one_smul]

/-- Every Pauli string matrix is unitary. -/
theorem pauliMatrix_mem_unitaryGroup (p : PauliString ι) :
    pauliMatrix p ∈ unitaryGroup (ι → Bool) ℂ :=
  (pauliMatrix_isHermitian p).mem_unitaryGroup_of_mul_self (pauliMatrix_mul_self p)

/-- Character orthogonality on `ι → Bool`: `∑ w, (-1)^{d · w} = 0` for any nonzero `d`. -/
private theorem sum_signVal_dotProduct_eq_zero {d : ι → Bool} (hd : d ≠ 0) :
    ∑ w : ι → Bool, (signVal (d ⬝ᵥ w) : ℂ) = 0 := by
  have hex : ∃ i : ι, d i = true := by
    by_contra hall
    push Not at hall
    apply hd
    funext i
    cases hi : d i with
    | false => rfl
    | true => exact (hall i hi).elim
  rcases hex with ⟨i₀, hi₀⟩
  let flip : (ι → Bool) → (ι → Bool) := fun w ↦ Function.update w i₀ (!w i₀)
  have hflip_inv : ∀ w, flip (flip w) = w := by
    intro w
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hflip_dot : ∀ w, d ⬝ᵥ flip w = !(d ⬝ᵥ w) := by
    intro w
    have hdiff : d ⬝ᵥ flip w + d ⬝ᵥ w = true := by
      have hlin : d ⬝ᵥ flip w + d ⬝ᵥ w = ∑ j : ι, d j * (flip w j + w j) := by
        simp only [dotProduct, ← Finset.sum_add_distrib, mul_add]
      rw [hlin, Finset.sum_eq_single i₀]
      · simp only [flip, Function.update_self, hi₀]
        cases w i₀ <;> decide
      · intro j _ hj
        simp only [flip, Function.update_of_ne hj]
        cases d j <;> cases w j <;> decide
      · intro h
        exact (h (Finset.mem_univ i₀)).elim
    cases h1 : d ⬝ᵥ w <;> cases h2 : d ⬝ᵥ flip w <;> rw [h1, h2] at hdiff <;>
      first | rfl | exact nomatch hdiff
  have hsum_eq : ∑ w : ι → Bool, (signVal (d ⬝ᵥ w) : ℂ) =
      ∑ w : ι → Bool, (signVal (d ⬝ᵥ flip w) : ℂ) := by
    refine Fintype.sum_equiv ⟨flip, flip, hflip_inv, hflip_inv⟩ _ _ (fun w ↦ ?_)
    change (signVal (d ⬝ᵥ w) : ℂ) = signVal (d ⬝ᵥ flip (flip w))
    rw [hflip_inv]
  have hneg : ∑ w : ι → Bool, (signVal (d ⬝ᵥ flip w) : ℂ) =
      -∑ w : ι → Bool, (signVal (d ⬝ᵥ w) : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hflip_dot, signVal_not, Complex.ofReal_neg]
  have htwo : (2 : ℂ) * ∑ w : ι → Bool, (signVal (d ⬝ᵥ w) : ℂ) = 0 := by
    linear_combination hsum_eq + hneg
  exact (mul_eq_zero.1 htwo).resolve_left (by norm_num)

/-- Hilbert–Schmidt orthogonality of Pauli string matrices:
`Tr(P_pᴴ P_q) = 2^n` if `p = q` and `0` otherwise. -/
theorem trace_conjTranspose_pauliMatrix_mul (p q : PauliString ι) :
    ((pauliMatrix p)ᴴ * pauliMatrix q).trace =
      if p = q then (2 : ℂ) ^ Fintype.card ι else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, (pauliMatrix_isHermitian p).eq, pauliMatrix_mul_self, Matrix.trace_one,
      Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hpq, ↓reduceIte, (pauliMatrix_isHermitian p).eq, Matrix.trace]
    by_cases hx : pauliXBits p = pauliXBits q
    · have hz : pauliZBits p ≠ pauliZBits q :=
        fun h ↦ hpq (pauliString_eq_of_bits hx h)
      have hdz : pauliZBits p + pauliZBits q ≠ 0 := by
        intro hzero
        apply hz
        funext i
        have hi := congrFun hzero i
        cases h1 : pauliZBits p i <;> cases h2 : pauliZBits q i <;>
          simp only [Pi.add_apply, Pi.zero_apply, h1, h2] at hi <;>
          first | rfl | exact nomatch hi
      have hdiag : ∀ y : ι → Bool,
          (pauliMatrix p * pauliMatrix q) y y =
            Complex.I ^ pauliYCount p * Complex.I ^ pauliYCount q *
              (signVal (pauliZBits q ⬝ᵥ pauliXBits p) : ℂ) *
              (signVal ((pauliZBits p + pauliZBits q) ⬝ᵥ (y + pauliXBits p)) : ℂ) := by
        intro y
        rw [Matrix.mul_apply, Finset.sum_eq_single (y + pauliXBits p)]
        · rw [pauliMatrix_apply, pauliMatrix_apply]
          have hyz : y = y + pauliXBits p + pauliXBits q := by
            rw [← hx, Cslib.BitString.add_cancel_right]
          simp only [↓reduceIte, hyz.symm]
          have hdot1 : (pauliZBits p + pauliZBits q) ⬝ᵥ (y + pauliXBits p) =
              pauliZBits p ⬝ᵥ (y + pauliXBits p) + pauliZBits q ⬝ᵥ (y + pauliXBits p) := by
            simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          have hdot2 : pauliZBits q ⬝ᵥ (y + pauliXBits p) =
              pauliZBits q ⬝ᵥ y + pauliZBits q ⬝ᵥ pauliXBits p := by
            simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          have hsq : (signVal (pauliZBits q ⬝ᵥ pauliXBits p) : ℂ) *
              (signVal (pauliZBits q ⬝ᵥ pauliXBits p) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one]
          rw [hdot1, hdot2, signVal_bool_add, signVal_bool_add]
          calc Complex.I ^ pauliYCount p * (signVal (pauliZBits p ⬝ᵥ (y + pauliXBits p)) : ℂ) *
                (Complex.I ^ pauliYCount q * (signVal (pauliZBits q ⬝ᵥ y) : ℂ))
              = Complex.I ^ pauliYCount p * Complex.I ^ pauliYCount q *
                  (signVal (pauliZBits p ⬝ᵥ (y + pauliXBits p)) : ℂ) *
                  (signVal (pauliZBits q ⬝ᵥ y) : ℂ) * 1 := by ring
            _ = Complex.I ^ pauliYCount p * Complex.I ^ pauliYCount q *
                  (signVal (pauliZBits p ⬝ᵥ (y + pauliXBits p)) : ℂ) *
                  (signVal (pauliZBits q ⬝ᵥ y) : ℂ) *
                  ((signVal (pauliZBits q ⬝ᵥ pauliXBits p) : ℂ) *
                    (signVal (pauliZBits q ⬝ᵥ pauliXBits p) : ℂ)) := by rw [hsq]
            _ = _ := by ring
        · intro z _ hzne
          rw [pauliMatrix_apply, ite_eq_right (fun h ↦ (hzne h).elim), zero_mul]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      simp only [Matrix.diag_apply, hdiag, ← Finset.mul_sum]
      have hshift : ∑ y : ι → Bool,
            (signVal ((pauliZBits p + pauliZBits q) ⬝ᵥ (y + pauliXBits p)) : ℂ) =
          ∑ w : ι → Bool, (signVal ((pauliZBits p + pauliZBits q) ⬝ᵥ w) : ℂ) := by
        refine Fintype.sum_equiv (Equiv.addRight (pauliXBits p)) _ _ (fun _ ↦ rfl)
      rw [hshift, sum_signVal_dotProduct_eq_zero hdz, mul_zero]
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [pauliMatrix_apply, pauliMatrix_apply]
      split_ifs with h1 h2
      · exfalso
        apply hx
        have hsum : y + pauliXBits p + pauliXBits q = y := by
          rw [← h1]
          exact h2.symm
        have hadd : pauliXBits p + pauliXBits q = 0 := by
          have := congrArg (fun u ↦ y + u) hsum
          simpa [add_assoc, Cslib.BitString.add_cancel_left, Cslib.BitString.add_self] using this
        funext i
        have hi := congrFun hadd i
        cases h2i : pauliXBits p i <;> cases h3i : pauliXBits q i <;>
          simp only [Pi.add_apply, Pi.zero_apply, h2i, h3i] at hi <;>
          first | rfl | exact nomatch hi
      · ring
      · ring
      · ring

/-- The `4^n` Pauli string matrices are linearly independent over `ℂ`. -/
theorem linearIndependent_pauliMatrix :
    LinearIndependent ℂ (pauliMatrix (ι := ι)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have htr : ((pauliMatrix q)ᴴ * ∑ p : PauliString ι, g p • pauliMatrix p).trace = 0 := by
    rw [hg, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum] at htr
  have hterm : ∑ p : PauliString ι, ((pauliMatrix q)ᴴ * g p • pauliMatrix p).trace =
      g q * (2 : ℂ) ^ Fintype.card ι := by
    rw [Finset.sum_eq_single q]
    · simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_conjTranspose_pauliMatrix_mul, ↓reduceIte]
    · intro p _ hpq
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_conjTranspose_pauliMatrix_mul, hpq.symm, ↓reduceIte, mul_zero]
    · intro h
      exact (h (Finset.mem_univ q)).elim
  rw [hterm] at htr
  exact (mul_eq_zero.1 htr).resolve_right (pow_ne_zero _ (by norm_num))

/-- The `4^n` Pauli string matrices form a basis of `Matrix (ι → Bool) (ι → Bool) ℂ`
(Sec. III.1, `main.tex:167`). -/
noncomputable def pauliMatrixBasis :
    Module.Basis (PauliString ι) ℂ (Matrix (ι → Bool) (ι → Bool) ℂ) := by
  refine basisOfLinearIndependentOfCardEqFinrank linearIndependent_pauliMatrix ?_
  rw [Module.finrank_matrix, Fintype.card_fun, Fintype.card_fun, card_pauliOp, Fintype.card_bool]
  rw [← mul_pow]
  norm_num

/-- The `2^n × 2^n` complex matrix operator `H = ∑_j c_j p_j` represented by a Pauli Hamiltonian
(Sec. III.1, Eq. `eq:hamdef`, `main.tex:164–167`). -/
noncomputable def hamiltonianMatrix (H : PauliHamiltonian ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  H.sum (fun p c ↦ c • pauliMatrix p)

/-- Alternative expression of `hamiltonianMatrix H` as a sum over all Pauli strings. -/
theorem hamiltonianMatrix_eq_sum_univ (H : PauliHamiltonian ι) :
    hamiltonianMatrix H = ∑ p : PauliString ι, H p • pauliMatrix p := by
  rw [hamiltonianMatrix, Finsupp.sum]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro p _ hp
  rw [Finsupp.notMem_support_iff] at hp
  simp [hp]

/-- Distinct Pauli Hamiltonians define distinct complex operators on the `n`-qubit Hilbert space
(Sec. III.1, `main.tex:167, 185–188`). -/
theorem hamiltonianMatrix_injective : Function.Injective (hamiltonianMatrix (ι := ι)) := by
  intro H₁ H₂ h
  have hsub : ∑ p : PauliString ι, (H₁ p - H₂ p) • pauliMatrix p = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hamiltonianMatrix_eq_sum_univ, h, sub_self]
  have hzero := Fintype.linearIndependent_iff.1 (linearIndependent_pauliMatrix (ι := ι))
    (fun p ↦ H₁ p - H₂ p) hsub
  ext p
  exact sub_eq_zero.1 (hzero p)

/-! ### Qubit-permutation unitary operators and commutation equivalence -/

omit [DecidableEq ι] in
/-- The unitary qubit-permutation operator `U_σ ∈ U(2^n)` acting on computational basis states by
permuting the `ι` qubit registers. -/
def qubitPermMatrix (σ : Equiv.Perm ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun y z ↦ if z = y ∘ σ then 1 else 0

omit [DecidableEq ι] in
@[simp]
theorem qubitPermMatrix_apply (σ : Equiv.Perm ι) (y z : ι → Bool) :
    qubitPermMatrix σ y z = if z = y ∘ σ then 1 else 0 := by rfl

omit [DecidableEq ι] in
/-- The adjoint of `U_σ` equals `U_{σ⁻¹}`. -/
theorem qubitPermMatrix_conjTranspose (σ : Equiv.Perm ι) :
    (qubitPermMatrix σ)ᴴ = qubitPermMatrix σ⁻¹ := by
  ext y z
  rw [Matrix.conjTranspose_apply, qubitPermMatrix_apply, qubitPermMatrix_apply]
  have hiff : y = z ∘ σ ↔ z = y ∘ (σ⁻¹ : Equiv.Perm ι) := by
    constructor
    · rintro rfl
      funext i
      simp
    · rintro rfl
      funext i
      simp
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact (h2 (hiff.1 h1)).elim
  · exact (h1 (hiff.2 h2)).elim
  · exact star_zero ℂ

/-- Multiplicativity of `σ ↦ U_σ`. -/
theorem qubitPermMatrix_mul (σ₁ σ₂ : Equiv.Perm ι) :
    qubitPermMatrix σ₁ * qubitPermMatrix σ₂ = qubitPermMatrix (σ₁ * σ₂) := by
  ext y z
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ σ₁)]
  · simp only [qubitPermMatrix_apply, ↓reduceIte, one_mul]
    rfl
  · intro w _ hw
    rw [qubitPermMatrix_apply, ite_eq_right (fun h ↦ (hw h).elim), zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

omit [DecidableEq ι] in
/-- `U_1 = 1`. -/
theorem qubitPermMatrix_one : qubitPermMatrix (1 : Equiv.Perm ι) = 1 := by
  ext y z
  rw [qubitPermMatrix_apply, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · rfl

/-- Every qubit permutation matrix is unitary (`U_σ ∈ U(2^n)`). -/
theorem qubitPermMatrix_mem_unitaryGroup (σ : Equiv.Perm ι) :
    qubitPermMatrix σ ∈ unitaryGroup (ι → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    qubitPermMatrix_conjTranspose, qubitPermMatrix_mul, inv_mul_cancel, qubitPermMatrix_one]

/-- Conjugating a Pauli string matrix by `U_σ` yields the permuted Pauli string matrix:
`U_σ P_p U_σᴴ = P_{σ(p)}` (Sec. III.1, `main.tex:189–192`). -/
theorem qubitPermMatrix_conj_pauliMatrix (σ : Equiv.Perm ι) (p : PauliString ι) :
    qubitPermMatrix σ * pauliMatrix p * (qubitPermMatrix σ)ᴴ = pauliMatrix (permAction σ p) := by
  ext y z
  rw [qubitPermMatrix_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single (z ∘ σ)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ σ)]
    · have hz : z = (z ∘ σ) ∘ (σ⁻¹ : Equiv.Perm ι) := by
        funext i; simp
      have hq1 : qubitPermMatrix σ y (y ∘ σ) = 1 := by
        rw [qubitPermMatrix_apply]
        simp
      have hq2 : qubitPermMatrix σ⁻¹ (z ∘ σ) z = 1 := by
        rw [qubitPermMatrix_apply, ite_eq_left_iff]
        intro h
        exact (h hz).elim
      rw [hq1, one_mul, hq2, mul_one, pauliMatrix_apply, pauliMatrix_apply,
        pauliYCount_permAction]
      have hiff : z ∘ σ = y ∘ σ + pauliXBits p ↔ z = y + pauliXBits (permAction σ p) := by
        constructor
        · intro h
          funext i
          have hi := congrFun h (σ.symm i)
          simpa [pauliXBits_permAction] using hi
        · intro h
          funext j
          have hj := congrFun h (σ j)
          simpa [pauliXBits_permAction] using hj
      have hdot : pauliZBits p ⬝ᵥ (z ∘ σ) = pauliZBits (permAction σ p) ⬝ᵥ z := by
        simp only [dotProduct, Function.comp_apply, pauliZBits_permAction]
        exact Fintype.sum_equiv σ _ _ (fun j ↦ by simp)
      split_ifs with h1 h2 h2
      · rw [hdot]
      · exact (h2 (hiff.1 h1)).elim
      · exact (h1 (hiff.2 h2)).elim
      · rfl
    · intro w _ hw
      rw [qubitPermMatrix_apply, ite_eq_right (fun h ↦ (hw h).elim), zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro w _ hw
    have hne : z ≠ w ∘ (σ⁻¹ : Equiv.Perm ι) := by
      intro h
      apply hw
      rw [h]
      funext i; simp
    rw [qubitPermMatrix_apply, ite_eq_right (fun h ↦ (hne h).elim), mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Conjugating a Hamiltonian operator by `U_σ` equals the operator of the permuted Hamiltonian:
`U_σ H U_σᴴ = σ(H)` (Sec. III.1, `main.tex:181, 194–197`). -/
theorem qubitPermMatrix_conj_hamiltonianMatrix (σ : Equiv.Perm ι) (H : PauliHamiltonian ι) :
    qubitPermMatrix σ * hamiltonianMatrix H * (qubitPermMatrix σ)ᴴ =
      hamiltonianMatrix (permActionHam σ H) := by
  rw [hamiltonianMatrix_eq_sum_univ, hamiltonianMatrix_eq_sum_univ,
    Matrix.mul_sum, Matrix.sum_mul]
  refine (Fintype.sum_equiv (permActionEquiv σ) _ _ fun p ↦ ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, qubitPermMatrix_conj_pauliMatrix,
    permActionEquiv_apply, permActionHam_apply_permAction]

/-- Operator invariance equivalence: `σ ∈ G_H` iff `U_σ H U_σᴴ = H` (`main.tex:181, 195`). -/
theorem mem_symmetryGroup_iff_conj_eq (H : PauliHamiltonian ι) (σ : Equiv.Perm ι) :
    σ ∈ symmetryGroup H ↔
      qubitPermMatrix σ * hamiltonianMatrix H * (qubitPermMatrix σ)ᴴ = hamiltonianMatrix H := by
  rw [qubitPermMatrix_conj_hamiltonianMatrix, hamiltonianMatrix_injective.eq_iff,
    mem_symmetryGroup_iff]

/-- Commutation relation equivalence (Eq. `eq:symcom`, `main.tex:181, 195–197`):
`σ ∈ G_H` iff `[H, U_σ] = H U_σ - U_σ H = 0`. -/
theorem mem_symmetryGroup_iff_commute (H : PauliHamiltonian ι) (σ : Equiv.Perm ι) :
    σ ∈ symmetryGroup H ↔
      hamiltonianMatrix H * qubitPermMatrix σ - qubitPermMatrix σ * hamiltonianMatrix H = 0 := by
  rw [mem_symmetryGroup_iff_conj_eq, sub_eq_zero]
  have hmul : qubitPermMatrix σ * (qubitPermMatrix σ)ᴴ = 1 := by
    rw [qubitPermMatrix_conjTranspose, qubitPermMatrix_mul, mul_inv_cancel, qubitPermMatrix_one]
  have hmul' : (qubitPermMatrix σ)ᴴ * qubitPermMatrix σ = 1 := by
    rw [qubitPermMatrix_conjTranspose, qubitPermMatrix_mul, inv_mul_cancel, qubitPermMatrix_one]
  constructor
  · intro h
    calc hamiltonianMatrix H * qubitPermMatrix σ
        = qubitPermMatrix σ * hamiltonianMatrix H * (qubitPermMatrix σ)ᴴ * qubitPermMatrix σ := by
          rw [h]
      _ = qubitPermMatrix σ * hamiltonianMatrix H *
            ((qubitPermMatrix σ)ᴴ * qubitPermMatrix σ) := by
          simp only [Matrix.mul_assoc]
      _ = qubitPermMatrix σ * hamiltonianMatrix H := by
          rw [hmul', Matrix.mul_one]
  · intro h
    calc qubitPermMatrix σ * hamiltonianMatrix H * (qubitPermMatrix σ)ᴴ
        = hamiltonianMatrix H * qubitPermMatrix σ * (qubitPermMatrix σ)ᴴ := by
          rw [h]
      _ = hamiltonianMatrix H * (qubitPermMatrix σ * (qubitPermMatrix σ)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = hamiltonianMatrix H := by
          rw [hmul, Matrix.mul_one]

/-- Operator-level permutation equivalence: `H₁ ∼_P H₂` iff there exists a qubit permutation
`σ ∈ S_n` such that `U_σ H₁ U_σᴴ = H₂`. -/
theorem permEquiv_iff_conj_qubitPermMatrix (H₁ H₂ : PauliHamiltonian ι) :
    PermEquiv H₁ H₂ ↔
      ∃ σ : Equiv.Perm ι,
        qubitPermMatrix σ * hamiltonianMatrix H₁ * (qubitPermMatrix σ)ᴴ =
          hamiltonianMatrix H₂ := by
  rw [permEquiv_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, by rw [qubitPermMatrix_conj_hamiltonianMatrix, hσ]⟩
  · rintro ⟨σ, hσ⟩
    rw [qubitPermMatrix_conj_hamiltonianMatrix, hamiltonianMatrix_injective.eq_iff] at hσ
    exact ⟨σ, hσ⟩

end PauliMatrices

end Papers.arxiv_2511_23160

end
