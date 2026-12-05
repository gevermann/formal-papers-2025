module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Vasavi Venkata Lakshmi, Ziaul Haque
   Choudhury, "Secure Data Access in Cloud Environments Using Quantum Cryptography",
   arXiv:2506.10028, https://arxiv.org/abs/2506.10028. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
public import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
public import CslibFrontier.Foundations.Quantum.NoCloning
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-!
# Quantum Foundations of BB84 QKD (`arXiv:2506.10028` §3.1, §3.3–3.4, §3.8)

This module formalizes the quantum-mechanical foundations invoked in Sections 3.1, 3.3, 3.4, and
3.8 of S. Vasavi Venkata Lakshmi and Ziaul Haque Choudhury, *Secure Data Access in Cloud
Environments Using Quantum Cryptography* (`arXiv:2506.10028`), built directly on the canonical
single-qubit Hilbert space `EuclideanSpace ℂ Bool` and `Cslib.Quantum` API.

## Main definitions

* `Papers.arxiv_2506_10028.BB84Basis`: the rectilinear (`+`) and diagonal (`×`) photon
  polarization bases (§3.3 Table 1, §3.4, §3.8).
* `Papers.arxiv_2506_10028.bb84State`: the four single-photon polarization states
  `|0⟩, |1⟩, |+⟩, |-⟩` (`0°`, `90°`, `45°`, `135°`) in `EuclideanSpace ℂ Bool`.
* `Papers.arxiv_2506_10028.bb84POVM`: the projective measurement POVM in the rectilinear (`Z`) or
  diagonal (`X`) basis.
* `Papers.arxiv_2506_10028.observableExpect`, `Papers.arxiv_2506_10028.observableVar`:
  expectation value and variance of a `±1` single-qubit observable.

## Main results

* `Papers.arxiv_2506_10028.bb84State_inner_norm_sq_diff` and
  `Papers.arxiv_2506_10028.bb84POVM_measure_diff`: the rectilinear and diagonal bases are
  mutually unbiased, so measuring in the mismatched basis produces a uniform random bit independent
  of Alice's encoded bit (§3.4, §3.8).
* `Papers.arxiv_2506_10028.bb84POVM_measure_same`: measuring in the matching basis recovers
  Alice's bit deterministically (§3.8).
* `Papers.arxiv_2506_10028.bb84_uncertainty_variance_sum` and
  `Papers.arxiv_2506_10028.bb84_no_simultaneous_eigenstate`: Heisenberg / Bloch-sphere
  uncertainty between the rectilinear (`Z`) and diagonal (`X`) observables (§3.1, §4.2).
* `Papers.arxiv_2506_10028.not_exists_unitary_clone_bb84_apparatus`: no unitary evolution, even
  with an arbitrary finite-dimensional ancilla apparatus, can clone the four BB84 states, alongside
  upstream recalls of the Wootters–Zurek no-cloning theorem (§3.1, citing [23]).
* `Papers.arxiv_2506_10028.chsh_classical_value`,
  `Papers.arxiv_2506_10028.chsh_quantum_value`, and
  `Papers.arxiv_2506_10028.chsh_bell_violation`: classical bound `3/4`, quantum EPR value
  `cos²(π/8)`, and Bell / CHSH inequality violation (`3/4 < cos²(π/8)`, §3.1).
-/

public section

namespace Papers.arxiv_2506_10028

open Cslib.Quantum Cslib.Quantum.Gate Cslib.Probability.PMF Matrix
open scoped InnerProductSpace TensorProduct Kronecker

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-! ### BB84 polarization bases and states (§3.3 Table 1, §3.4, §3.8) -/

/-- The two photon polarization bases of the BB84 protocol (`arXiv:2506.10028` §3.3 Table 1, §3.4,
§3.8): `rectilinear` (`+`: horizontal `0°` / vertical `90°`) and `diagonal` (`×`: `45°` /
`135°`). -/
inductive BB84Basis : Type
  | rectilinear
  | diagonal
  deriving DecidableEq, Repr

/-- Flip between the rectilinear and diagonal BB84 polarization bases. -/
def BB84Basis.other : BB84Basis → BB84Basis
  | .rectilinear => .diagonal
  | .diagonal => .rectilinear

/-- `BB84Basis.other` maps rectilinear to diagonal. -/
@[simp]
theorem BB84Basis.other_rectilinear : BB84Basis.rectilinear.other = .diagonal := by rfl

/-- `BB84Basis.other` maps diagonal to rectilinear. -/
@[simp]
theorem BB84Basis.other_diagonal : BB84Basis.diagonal.other = .rectilinear := by rfl

/-- `BB84Basis.other` is an involution. -/
@[simp]
theorem BB84Basis.other_other (b : BB84Basis) : b.other.other = b := by
  cases b <;> rfl

/-- `BB84Basis.other` always returns the distinct basis. -/
theorem BB84Basis.other_ne (b : BB84Basis) : b.other ≠ b := by
  cases b <;> decide

/-- Two distinct BB84 bases are opposites under `BB84Basis.other`. -/
theorem BB84Basis.eq_other_of_ne {a b : BB84Basis} (h : a ≠ b) : a = b.other := by
  cases a <;> cases b <;> simp_all

/-- Canonical equivalence between `BB84Basis` and `Bool`. -/
def bb84BasisEquivBool : BB84Basis ≃ Bool where
  toFun
    | .rectilinear => false
    | .diagonal => true
  invFun
    | false => .rectilinear
    | true => .diagonal
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintypeBB84Basis : Fintype BB84Basis :=
  Fintype.ofEquiv Bool bb84BasisEquivBool.symm

instance instNonemptyBB84Basis : Nonempty BB84Basis := ⟨.rectilinear⟩

/-- There are exactly two BB84 polarization bases. -/
theorem card_bb84Basis : Fintype.card BB84Basis = 2 := by
  rw [Fintype.card_congr bb84BasisEquivBool, Fintype.card_bool]

/-- Sum over `BB84Basis` splits into the rectilinear and diagonal summands. -/
theorem sum_bb84Basis {M : Type*} [AddCommMonoid M] (f : BB84Basis → M) :
    ∑ b : BB84Basis, f b = f .rectilinear + f .diagonal := by
  rw [← Equiv.sum_comp bb84BasisEquivBool.symm, Fintype.sum_bool, add_comm]
  rfl

/-- The four BB84 single-photon polarization states in `EuclideanSpace ℂ Bool` (`arXiv:2506.10028`
§3.3 Table 1, §3.8):
- rectilinear `false` ↦ `|0⟩` (horizontal, `0°`),
- rectilinear `true` ↦ `|1⟩` (vertical, `90°`),
- diagonal `false` ↦ `|+⟩ = H |0⟩` (`45°`),
- diagonal `true` ↦ `|-⟩ = H |1⟩` (`135°`). -/
noncomputable def bb84State : BB84Basis → Bool → EuclideanSpace ℂ Bool
  | .rectilinear, x => ket x
  | .diagonal, x => WithLp.toLp 2 (hadamardMatrix *ᵥ (ket x).ofLp)

/-- Coordinate evaluation of a rectilinear BB84 polarization state. -/
theorem bb84State_rectilinear_apply (x y : Bool) :
    (bb84State .rectilinear x).ofLp y = if y = x then 1 else 0 :=
  ket_apply x y

/-- Coordinate evaluation of a diagonal BB84 polarization state. -/
theorem bb84State_diagonal_apply (x y : Bool) :
    (bb84State .diagonal x).ofLp y =
      (if y && x then -1 else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
  simp only [bb84State, Matrix.mulVec, dotProduct, Fintype.sum_bool, ket_apply,
    hadamardMatrix]
  cases x <;> cases y <;> simp

/-- Every BB84 polarization state is a unit vector in `ℂ²`. -/
theorem norm_bb84State (b : BB84Basis) (x : Bool) : ‖bb84State b x‖ = 1 := by
  cases b with
  | rectilinear => exact norm_ket x
  | diagonal =>
    have hsq : ‖bb84State .diagonal x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [bb84State_diagonal_apply]
      cases x <;> simp <;> norm_num
    nlinarith [norm_nonneg (bb84State .diagonal x)]

/-- Explicit complex inner product between any two BB84 polarization states in the same basis. -/
theorem inner_bb84State_same (b : BB84Basis) (x y : Bool) :
    ⟪bb84State b x, bb84State b y⟫_ℂ = if x = y then 1 else 0 := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  cases b with
  | rectilinear =>
    cases x <;> cases y <;> simp [bb84State_rectilinear_apply]
  | diagonal =>
    have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have habs : (|Real.sqrt 2| : ℝ) = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg 2)
    have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      exact_mod_cast sqrt_two_sq
    cases x <;> cases y <;>
      simp [bb84State_diagonal_apply, Complex.conj_ofReal, h2, habs, hsq] <;>
      norm_num

/-- Each BB84 basis (`rectilinear` or `diagonal`) forms an orthonormal basis of `ℂ²`. -/
theorem orthonormal_bb84State (b : BB84Basis) : Orthonormal ℂ (bb84State b) := by
  rw [orthonormal_iff_ite]
  intro x y
  exact inner_bb84State_same b x y

/-- Squared overlap between two BB84 states in the same basis is `1` iff the bits match. -/
theorem bb84State_inner_norm_sq_same (b : BB84Basis) (x y : Bool) :
    ‖⟪bb84State b x, bb84State b y⟫_ℂ‖ ^ 2 = if x = y then 1 else 0 := by
  rw [inner_bb84State_same]
  split_ifs <;> simp

/-- Mutually unbiased bases property (`arXiv:2506.10028` §3.4 item 2): any rectilinear state and any
diagonal state have squared inner product `1 / 2`. -/
theorem bb84State_inner_norm_sq_diff {b₁ b₂ : BB84Basis} (hb : b₁ ≠ b₂) (x y : Bool) :
    ‖⟪bb84State b₁ x, bb84State b₂ y⟫_ℂ‖ ^ 2 = 1 / 2 := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · cases x <;> cases y <;>
      simp [bb84State_rectilinear_apply, bb84State_diagonal_apply]
  · cases x <;> cases y <;>
      simp [bb84State_rectilinear_apply, bb84State_diagonal_apply]
  · exact absurd rfl hb

/-! ### BB84 projective measurement POVMs and Born rule (§3.4, §3.8) -/

/-- The single-qubit projective measurement POVM in a BB84 basis (`arXiv:2506.10028` §3.4, §3.8):
rectilinear measurement is the Pauli-`Z` observable POVM (`|0⟩⟨0|, |1⟩⟨1|`), and diagonal
measurement is the Pauli-`X` observable POVM (`|+⟩⟨+|, |-⟩⟨-|`). -/
noncomputable def bb84POVM : BB84Basis → POVM Bool Bool
  | .rectilinear => POVM.ofObservable pauliZ pauliZ_isHermitian pauliZ_mul_self
  | .diagonal => POVM.ofObservable pauliX pauliX_isHermitian pauliX_mul_self

/-- The rectilinear BB84 POVM coincides with the canonical computational-basis POVM `POVM.basis`. -/
theorem bb84POVM_rectilinear_eq_basis : bb84POVM .rectilinear = POVM.basis := by
  ext y i j
  simp only [bb84POVM, POVM.ofObservable_effect, POVM.basis_effect]
  cases y <;> cases i <;> cases j <;> simp [Matrix.single] <;> norm_num

/-- Born-rule probability when measuring a BB84 state in the matching basis (`arXiv:2506.10028`
§3.8, `paper.md:140-141`): Bob recovers Alice's bit `x` with certainty. -/
theorem bb84POVM_prob_same (b : BB84Basis) (x y : Bool) :
    (bb84POVM b).prob (bb84State b x) y = if y = x then 1 else 0 := by
  cases b with
  | rectilinear =>
    rw [bb84POVM_rectilinear_eq_basis, POVM.prob_basis, bb84State_rectilinear_apply]
    split_ifs <;> simp
  | diagonal =>
    simp only [POVM.prob, bb84POVM, POVM.ofObservable_effect, dotProduct, Fintype.sum_bool,
      Matrix.mulVec]
    cases x <;> cases y <;>
      simp [bb84State_diagonal_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] <;>
      ring_nf <;> rw [sqrt_two_sq] <;> norm_num

/-- Born-rule probability when measuring a BB84 state in the opposite basis (`arXiv:2506.10028` §3.4
item 2, §3.8): each classical outcome `0` or `1` occurs with exact probability `1 / 2`. -/
theorem bb84POVM_prob_diff {b₁ b₂ : BB84Basis} (hb : b₁ ≠ b₂) (x y : Bool) :
    (bb84POVM b₂).prob (bb84State b₁ x) y = 1 / 2 := by
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · simp only [POVM.prob, bb84POVM, POVM.ofObservable_effect, dotProduct, Fintype.sum_bool,
      Matrix.mulVec]
    cases x <;> cases y <;>
      simp [bb84State_rectilinear_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  · rw [bb84POVM_rectilinear_eq_basis, POVM.prob_basis, bb84State_diagonal_apply]
    cases x <;> cases y <;> simp
  · exact absurd rfl hb

/-- Exact measurement outcome PMF when Bob chooses Alice's basis: deterministic recovery
`PMF.pure x` (`arXiv:2506.10028` §3.8). -/
theorem bb84POVM_measure_same (b : BB84Basis) (x : Bool) :
    (bb84POVM b).measure (bb84State b x) (norm_bb84State b x) = PMF.pure x := by
  ext y
  rw [POVM.measure_apply, bb84POVM_prob_same, PMF.pure_apply]
  split_ifs <;> simp

/-- Exact measurement outcome PMF when Bob chooses the opposite basis: uniform random bit
`uniformOfFintype Bool`, independent of Alice's bit `x` (`arXiv:2506.10028` §3.4 item 2, §3.8). -/
theorem bb84POVM_measure_diff {b₁ b₂ : BB84Basis} (hb : b₁ ≠ b₂) (x : Bool) :
    (bb84POVM b₂).measure (bb84State b₁ x) (norm_bb84State b₁ x) = uniformOfFintype Bool := by
  ext y
  rw [POVM.measure_apply, bb84POVM_prob_diff hb x y, uniformOfFintype_apply, Fintype.card_bool]
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-! ### Uncertainty relation for rectilinear (`Z`) and diagonal (`X`) bases (§3.1, §4.2) -/

/-- Real expectation value `⟨ψ|O|ψ⟩` of a single-qubit observable `O` on state `ψ`. -/
noncomputable def observableExpect (O : Matrix Bool Bool ℂ) (ψ : EuclideanSpace ℂ Bool) : ℝ :=
  (star ψ.ofLp ⬝ᵥ (O *ᵥ ψ.ofLp)).re

/-- Variance `1 - ⟨ψ|O|ψ⟩²` of a `±1` observable (`O² = I`) on a unit qubit state `ψ`. -/
noncomputable def observableVar (O : Matrix Bool Bool ℂ) (ψ : EuclideanSpace ℂ Bool) : ℝ :=
  1 - observableExpect O ψ ^ 2

/-- Bloch-sphere inequality for the two BB84 observables: for every unit qubit state `ψ`,
`⟨Z⟩² + ⟨X⟩² ≤ 1`. -/
theorem pauliZ_sq_add_pauliX_sq_le_one {ψ : EuclideanSpace ℂ Bool} (hψ : ‖ψ‖ = 1) :
    observableExpect pauliZ ψ ^ 2 + observableExpect pauliX ψ ^ 2 ≤ 1 := by
  set a : ℂ := ψ.ofLp false
  set b : ℂ := ψ.ofLp true
  have hnorm : a.re ^ 2 + a.im ^ 2 + (b.re ^ 2 + b.im ^ 2) = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool] at hsq
    have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    change ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 at hsq
    linarith
  have hZ : observableExpect pauliZ ψ = (a.re ^ 2 + a.im ^ 2) - (b.re ^ 2 + b.im ^ 2) := by
    simp only [observableExpect, dotProduct, Fintype.sum_bool, pauliZ_mulVec, Pi.star_apply,
      Complex.star_def, a, b]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    ring
  have hX : observableExpect pauliX ψ = 2 * (a.re * b.re + a.im * b.im) := by
    simp only [observableExpect, dotProduct, Fintype.sum_bool, pauliX_mulVec, Pi.star_apply,
      Complex.star_def, Bool.not_false, Bool.not_true, a, b]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hZ, hX]
  nlinarith [sq_nonneg (a.re * b.im - a.im * b.re), hnorm]

/-- Heisenberg-type variance uncertainty relation for the BB84 observables (`arXiv:2506.10028` §3.1,
§4.2): every unit qubit state satisfies `Var_ψ(Z) + Var_ψ(X) ≥ 1`. -/
theorem bb84_uncertainty_variance_sum {ψ : EuclideanSpace ℂ Bool} (hψ : ‖ψ‖ = 1) :
    1 ≤ observableVar pauliZ ψ + observableVar pauliX ψ := by
  simp only [observableVar]
  linarith [pauliZ_sq_add_pauliX_sq_le_one hψ]

/-- No unit qubit state has deterministic outcomes in both BB84 bases simultaneously: zero variance
in the rectilinear (`Z`) basis forces maximal variance `1` in the diagonal (`X`) basis, and
conversely (`arXiv:2506.10028` §3.1, §3.4). -/
theorem bb84_no_simultaneous_eigenstate {ψ : EuclideanSpace ℂ Bool} (hψ : ‖ψ‖ = 1) :
    (observableVar pauliZ ψ = 0 → observableVar pauliX ψ = 1) ∧
    (observableVar pauliX ψ = 0 → observableVar pauliZ ψ = 1) := by
  have hle := pauliZ_sq_add_pauliX_sq_le_one hψ
  constructor
  · intro hZ
    have hZsq : observableExpect pauliZ ψ ^ 2 = 1 := by
      simp only [observableVar] at hZ; linarith
    have hX0 : observableExpect pauliX ψ ^ 2 = 0 := by
      nlinarith [sq_nonneg (observableExpect pauliX ψ)]
    simp only [observableVar, hX0, sub_zero]
  · intro hX
    have hXsq : observableExpect pauliX ψ ^ 2 = 1 := by
      simp only [observableVar] at hX; linarith
    have hZ0 : observableExpect pauliZ ψ ^ 2 = 0 := by
      nlinarith [sq_nonneg (observableExpect pauliZ ψ)]
    simp only [observableVar, hZ0, sub_zero]

/-! ### Quantum no-cloning theorem (§3.1, citing Wootters–Zurek [23]) -/

/-- Linear no-cloning theorem (`arXiv:2506.10028` §3.1, citing [23]), recalling
`Cslib.Quantum.not_exists_linearMap_clone`. -/
theorem noCloning_linearMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (h : 1 < Module.rank ℂ E) (e : E) :
    ¬ ∃ L : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E, ∀ ψ : E, ‖ψ‖ = 1 → L (ψ ⊗ₜ e) = ψ ⊗ₜ ψ :=
  not_exists_linearMap_clone h e

/-- Matrix no-cloning theorem (`arXiv:2506.10028` §3.1, citing [23]), recalling
`Cslib.Quantum.not_exists_matrix_clone`. -/
theorem noCloning_matrix {ι : Type*} [Fintype ι] [Nontrivial ι]
    (e : EuclideanSpace ℂ ι) :
    ¬ ∃ U : Matrix (ι × ι) (ι × ι) ℂ,
      ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
        U *ᵥ (prodState ψ e).ofLp = (prodState ψ ψ).ofLp := by
  classical
  exact not_exists_matrix_clone e

/-- Kraus-channel no-cloning theorem for density matrices (`arXiv:2506.10028` §3.1, citing [23]),
recalling `Cslib.Quantum.not_exists_kraus_clone`. -/
theorem noCloning_kraus {ι α : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (s : Finset α) :
    ¬ ∃ K : α → Matrix (ι × ι) ι ℂ,
      (∑ j ∈ s, (K j)ᴴ * K j = 1) ∧
      ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ →
        ∑ j ∈ s, K j * ρ * (K j)ᴴ = ρ ⊗ₖ ρ :=
  not_exists_kraus_clone s

/-- BB84-specific no-cloning theorem (`arXiv:2506.10028` §3.1, §3.8): no unitary evolution with
any finite-dimensional ancilla apparatus can clone even the four BB84 polarization states
`{|0⟩, |1⟩, |+⟩, |-⟩}`, because `|0⟩` and `|+⟩` are neither orthogonal nor collinear. -/
theorem not_exists_unitary_clone_bb84_apparatus {α : Type*} [Fintype α] [DecidableEq α]
    (e : EuclideanSpace ℂ Bool) (he : ‖e‖ = 1)
    (a₀ : EuclideanSpace ℂ α) (ha₀ : ‖a₀‖ = 1) :
    ¬ ∃ U : Matrix ((Bool × Bool) × α) ((Bool × Bool) × α) ℂ,
      U ∈ unitaryGroup ((Bool × Bool) × α) ℂ ∧
      ∀ (b : BB84Basis) (x : Bool),
        ∃ a : EuclideanSpace ℂ α, ‖a‖ = 1 ∧
          U *ᵥ (prodState (prodState (bb84State b x) e) a₀).ofLp =
            (prodState (prodState (bb84State b x) (bb84State b x)) a).ofLp := by
  rintro ⟨U, hU, hclone⟩
  obtain ⟨a0, ha0, hU0⟩ := hclone .rectilinear false
  obtain ⟨aPlus, haPlus, hUPlus⟩ := hclone .diagonal false
  have horth := inner_eq_zero_or_exists_smul_of_unitary_clone_apparatus hU
    (norm_bb84State .rectilinear false) (norm_bb84State .diagonal false) he ha₀ hU0 hUPlus
  rcases horth with hzero | ⟨c, _, hsmul⟩
  · have hhalf := bb84State_inner_norm_sq_diff (by decide : BB84Basis.rectilinear ≠ .diagonal)
      false false
    rw [hzero, norm_zero, zero_pow two_ne_zero] at hhalf
    norm_num at hhalf
  · have ht := congrArg (fun v : EuclideanSpace ℂ Bool => v.ofLp true) hsmul
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, bb84State_rectilinear_apply,
      bb84State_diagonal_apply, Bool.true_eq_false, ↓reduceIte, Bool.and_false, Bool.false_eq_true,
      mul_zero, one_mul] at ht
    have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)))
    exact hne ht

/-! ### Bell / CHSH inequality violation in entanglement-based QKD (§3.1) -/

/-- Classical (local hidden-variable) CHSH bound is `3 / 4` (`arXiv:2506.10028` §3.1), recalling
`Cslib.PCP.TwoProverGame.value_chsh`. -/
theorem chsh_classical_value : Cslib.PCP.TwoProverGame.chsh.value = 3 / 4 :=
  Cslib.PCP.TwoProverGame.value_chsh

/-- Quantum EPR CHSH winning probability equals `cos²(π / 8)` (`arXiv:2506.10028` §3.1), recalling
`Cslib.PCP.TwoProverGame.quantumValue_chsh`. -/
theorem chsh_quantum_value :
    Cslib.PCP.TwoProverGame.chsh.quantumValue = Real.cos (Real.pi / 8) ^ 2 :=
  Cslib.PCP.TwoProverGame.quantumValue_chsh

/-- Entangled quantum states strictly violate the classical Bell / CHSH bound (`arXiv:2506.10028`
§3.1, `paper.md:86`), recalling `Cslib.PCP.TwoProverGame.value_chsh_lt_quantumValue_chsh`. -/
theorem chsh_bell_violation :
    Cslib.PCP.TwoProverGame.chsh.value < Cslib.PCP.TwoProverGame.chsh.quantumValue :=
  Cslib.PCP.TwoProverGame.value_chsh_lt_quantumValue_chsh

end Papers.arxiv_2506_10028
