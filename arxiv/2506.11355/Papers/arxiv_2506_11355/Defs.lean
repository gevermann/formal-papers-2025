module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Single-Qubit Quantum State Certification (`arXiv:2506.11355`)

Core quantum-state, single-qubit basis, decision tree (DT) basis, phase-state,
product-projector oracle (`def:access model`), and adaptive single-qubit measurement protocol
definitions used across the formalization of Meghal Gupta, William He, and Ryan O'Donnell,
*Few Single-Qubit Measurements Suffice to Certify Any Quantum State* (`arXiv:2506.11355`).

## Main definitions

* `Qubit`: the single-qubit Hilbert space `EuclideanSpace ℂ Bool`.
* `SingleQubitBasis`: an orthonormal pair of single-qubit states `{|b⟩, |b⊥⟩}`.
* `pureStateFidelity`: fidelity `⟨hyp|ρ|hyp⟩` of a density matrix `ρ` with a pure state `|hyp⟩`.
* `DTBasis`: inductive depth-`n` binary decision tree basis for `n` qubits (Section 2.1).
* `IsPhaseState`: phase-state predicate with respect to a finite orthonormal basis (Section 2.1).
* `SingleQubitProjector`, `ProductProjectorQuery`, `stateOracle`: the product-projector oracle
  access model (`def:access model`, Section 2.4).
* `SingleQubitAdaptive`, `OracleSingleQubitProtocol`: adaptive single-qubit measurement protocols
  with explicit query, measurement, and step counts, compiling to genuine `Cslib.Quantum.POVM`s.
-/

public section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-! ### Single-qubit states, bases, and fidelity -/

/-- The single-qubit Hilbert space `ℂ²`, indexed by `Bool` (`false = 0`, `true = 1`). -/
abbrev Qubit : Type := EuclideanSpace ℂ Bool

/-- Computational basis state `|0⟩` for a single qubit. -/
noncomputable def ketZero : Qubit := ket false

/-- Computational basis state `|1⟩` for a single qubit. -/
noncomputable def ketOne : Qubit := ket true

/-- Plus state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : Qubit :=
  WithLp.toLp 2 (fun _ : Bool ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))

/-- Minus state `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def ketMinus : Qubit :=
  WithLp.toLp 2 (fun b : Bool ↦
    if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))

/-- Y-eigenstate `|i⟩ = (|0⟩ + i |1⟩) / √2`. -/
noncomputable def ketI : Qubit :=
  WithLp.toLp 2 (fun b : Bool ↦
    if b then Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))

@[simp]
theorem ketZero_ofLp (b : Bool) : ketZero.ofLp b = if b = false then 1 else 0 := by
  simp [ketZero, ket_apply]

@[simp]
theorem ketOne_ofLp (b : Bool) : ketOne.ofLp b = if b = true then 1 else 0 := by
  simp [ketOne, ket_apply]

@[simp]
theorem ketPlus_ofLp (b : Bool) : ketPlus.ofLp b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

@[simp]
theorem ketMinus_ofLp (b : Bool) :
    ketMinus.ofLp b =
      if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

@[simp]
theorem ketI_ofLp (b : Bool) :
    ketI.ofLp b = if b then Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

/-- Norm of `|0⟩` is `1`. -/
theorem norm_ketZero : ‖ketZero‖ = 1 := norm_ket false

/-- Norm of `|1⟩` is `1`. -/
theorem norm_ketOne : ‖ketOne‖ = 1 := norm_ket true

/-- Norm of `|+⟩` is `1`. -/
theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have hsq : ‖ketPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketPlus_ofLp, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketPlus]

/-- Norm of `|-⟩` is `1`. -/
theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  have hsq : ‖ketMinus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketMinus_ofLp, ↓reduceIte, Bool.false_eq_true, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketMinus]

/-- Norm of `|i⟩` is `1`. -/
theorem norm_ketI : ‖ketI‖ = 1 := by
  have hsq : ‖ketI‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketI_ofLp, ↓reduceIte, Bool.false_eq_true, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketI]

/-- Canonical orthogonal complement `(-conj ψ₁, conj ψ₀)` of a single-qubit vector `ψ`. -/
noncomputable def orthoQubit (ψ : Qubit) : Qubit :=
  WithLp.toLp 2 (fun b : Bool ↦ if b then star (ψ.ofLp false) else -star (ψ.ofLp true))

@[simp]
theorem orthoQubit_ofLp_false (ψ : Qubit) :
    (orthoQubit ψ).ofLp false = -star (ψ.ofLp true) := by
  rfl

@[simp]
theorem orthoQubit_ofLp_true (ψ : Qubit) :
    (orthoQubit ψ).ofLp true = star (ψ.ofLp false) := by
  rfl

/-- `orthoQubit` preserves the Euclidean norm. -/
theorem norm_orthoQubit (ψ : Qubit) : ‖orthoQubit ψ‖ = ‖ψ‖ := by
  have hsq : ‖orthoQubit ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool, Fintype.sum_bool]
    simp only [orthoQubit_ofLp_false, orthoQubit_ofLp_true, norm_neg, norm_star]
    ring
  nlinarith [norm_nonneg (orthoQubit ψ), norm_nonneg ψ]

/-- `orthoQubit ψ` is orthogonal to `ψ`. -/
theorem inner_self_orthoQubit (ψ : Qubit) : inner ℂ ψ (orthoQubit ψ) = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  simp only [RCLike.inner_apply, orthoQubit_ofLp_false, orthoQubit_ofLp_true,
    starRingEnd_apply]
  ring

/-- A single-qubit orthonormal basis `{|b⟩, |b⊥⟩}` indexed by `Bool`. -/
@[ext]
structure SingleQubitBasis where
  /-- The two orthonormal basis vectors (`false` = `|b⟩`, `true` = `|b⊥⟩`). -/
  vec : Bool → Qubit
  /-- Orthonormality of the two basis vectors. -/
  orthonormal : Orthonormal ℂ vec

namespace SingleQubitBasis

/-- The computational basis `{|0⟩, |1⟩}`. -/
noncomputable def computational : SingleQubitBasis where
  vec := fun b ↦ ket b
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [PiLp.inner_apply, Fintype.sum_bool]
    cases a <;> cases b <;> simp [ket_apply]

@[simp]
theorem computational_vec (b : Bool) : computational.vec b = ket b := by
  rfl

/-- Complete any unit single-qubit vector `ψ` to a `SingleQubitBasis` with `vec false = ψ`. -/
noncomputable def ofUnitVec (ψ : Qubit) (hψ : ‖ψ‖ = 1) : SingleQubitBasis where
  vec := fun b ↦ if b then orthoQubit ψ else ψ
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro a b
    cases a <;> cases b
    · simp [hψ]
    · simp [inner_self_orthoQubit]
    · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [← inner_conj_symm, inner_self_orthoQubit, map_zero]
    · simp [norm_orthoQubit, hψ]

@[simp]
theorem ofUnitVec_false (ψ : Qubit) (hψ : ‖ψ‖ = 1) : (ofUnitVec ψ hψ).vec false = ψ := by
  rfl

@[simp]
theorem ofUnitVec_true (ψ : Qubit) (hψ : ‖ψ‖ = 1) :
    (ofUnitVec ψ hψ).vec true = orthoQubit ψ := by
  rfl

/-- The Hadamard basis `{|+⟩, |-⟩}`. -/
noncomputable def hadamard : SingleQubitBasis where
  vec := fun b ↦ if b then ketMinus else ketPlus
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro a b
    cases a <;> cases b
    · simp [norm_ketPlus]
    · rw [PiLp.inner_apply, Fintype.sum_bool]
      simp only [RCLike.inner_apply, ↓reduceIte, Bool.false_eq_true, ketPlus_ofLp, ketMinus_ofLp,
        Complex.conj_ofReal]
      ring
    · rw [PiLp.inner_apply, Fintype.sum_bool]
      simp only [RCLike.inner_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        ketPlus_ofLp, ketMinus_ofLp, map_neg, Complex.conj_ofReal]
      ring
    · simp [norm_ketMinus]

/-- Norm of each basis vector is `1`. -/
theorem norm_vec (B : SingleQubitBasis) (b : Bool) : ‖B.vec b‖ = 1 :=
  B.orthonormal.1 b

/-- Inner product between basis vectors is Kronecker delta. -/
theorem inner_vec (B : SingleQubitBasis) (a b : Bool) :
    inner ℂ (B.vec a) (B.vec b) = if a = b then 1 else 0 :=
  orthonormal_iff_ite.mp B.orthonormal a b

/-- The `OrthonormalBasis` of `Qubit` determined by `B`. -/
noncomputable def toOrthonormalBasis (B : SingleQubitBasis) : OrthonormalBasis Bool ℂ Qubit :=
  OrthonormalBasis.mkOfOrthogonalEqBot B.orthonormal (by
    rw [Submodule.orthogonal_eq_bot_iff]
    exact B.orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by
      simp [finrank_euclideanSpace]))

@[simp]
theorem toOrthonormalBasis_apply (B : SingleQubitBasis) (b : Bool) :
    B.toOrthonormalBasis b = B.vec b := by
  simp [toOrthonormalBasis]

/-- Rank-one projector `|B_b⟩⟨B_b|` onto outcome `b`. -/
noncomputable def projector (B : SingleQubitBasis) (b : Bool) : Matrix Bool Bool ℂ :=
  pureState (B.vec b)

/-- Completeness relation `|B_0⟩⟨B_0| + |B_1⟩⟨B_1| = I`. -/
theorem sum_projector (B : SingleQubitBasis) : ∑ b : Bool, B.projector b = 1 := by
  ext x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hrep := B.toOrthonormalBasis.sum_repr' (ket y)
  have hval := congr_arg (fun v : Qubit ↦ v.ofLp x) hrep
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    toOrthonormalBasis_apply, ket_apply] at hval
  have hinner : ∀ b : Bool, inner ℂ (B.vec b) (ket y) = star ((B.vec b).ofLp y) := by
    intro b
    rw [PiLp.inner_apply, Fintype.sum_bool]
    cases y <;> simp [RCLike.inner_apply, ket_apply]
  simp_rw [hinner] at hval
  rw [← hval]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [projector, pureState_apply, mul_comm]

/-- Projective 1-qubit `POVM` associated to `B`. -/
noncomputable def toPOVM (B : SingleQubitBasis) : POVM Bool Bool where
  effect := B.projector
  posSemidef := fun b ↦ posSemidef_pureState (B.vec b)
  sum_effect := B.sum_projector

@[simp]
theorem toPOVM_effect (B : SingleQubitBasis) (b : Bool) :
    B.toPOVM.effect b = pureState (B.vec b) := by
  rfl

end SingleQubitBasis

/-! ### Orthonormal-basis POVMs and pure-state fidelity -/

/-- Any orthonormal basis `b` of `EuclideanSpace ℂ κ` induces a projective `POVM`. -/
noncomputable def povmOfOrthonormalBasis {A κ : Type*} [Fintype A] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis A ℂ (EuclideanSpace ℂ κ)) : POVM A κ where
  effect a := pureState (b a)
  posSemidef a := posSemidef_pureState (b a)
  sum_effect := by
    ext x y
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hrep := b.sum_repr' (ket y)
    have hval := congr_arg (fun v : EuclideanSpace ℂ κ ↦ v.ofLp x) hrep
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ket_apply] at hval
    have hinner : ∀ a : A, inner ℂ (b a) (ket y) = star ((b a).ofLp y) := by
      intro a
      rw [PiLp.inner_apply]
      simp [RCLike.inner_apply, ket_apply]
    simp_rw [hinner] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pureState_apply, mul_comm]

@[simp]
theorem povmOfOrthonormalBasis_effect {A κ : Type*} [Fintype A] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis A ℂ (EuclideanSpace ℂ κ)) (a : A) :
    (povmOfOrthonormalBasis b).effect a = pureState (b a) := by
  rfl

/-- Measuring a pure state `ψ` in an orthonormal-basis POVM yields `‖⟪b a, ψ⟫‖²`. -/
theorem povmOfOrthonormalBasis_prob {A κ : Type*} [Fintype A] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis A ℂ (EuclideanSpace ℂ κ)) (ψ : EuclideanSpace ℂ κ) (a : A) :
    (povmOfOrthonormalBasis b).prob ψ a = ‖inner ℂ (b a) ψ‖ ^ 2 := by
  have hcalc : star ψ.ofLp ⬝ᵥ (pureState (b a) *ᵥ ψ.ofLp) =
      star (inner ℂ (b a) ψ) * inner ℂ (b a) ψ := by
    simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, star_sum, star_mul', star_star, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [POVM.prob, povmOfOrthonormalBasis_effect, hcalc, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Fidelity `⟨hyp|ρ|hyp⟩` of a (possibly mixed) state `ρ` with a pure state `|hyp⟩`. -/
noncomputable def pureStateFidelity {ι : Type*} [Fintype ι]
    (hyp : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  (star hyp.ofLp ⬝ᵥ (ρ *ᵥ hyp.ofLp)).re

/-- Pure-state fidelity equals `Re Tr(|hyp⟩⟨hyp| ρ)`. -/
theorem pureStateFidelity_eq_trace_mul {ι : Type*} [Fintype ι]
    (hyp : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) :
    pureStateFidelity hyp ρ = (pureState hyp * ρ).trace.re := by
  unfold pureStateFidelity
  congr 1
  simp only [dotProduct, mulVec, trace, diag_apply, Matrix.mul_apply, pureState_apply,
    Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Fidelity between two pure states `|hyp⟩` and `|lab⟩⟨lab|` is `‖⟪hyp, lab⟫‖²`. -/
theorem pureStateFidelity_pureState {ι : Type*} [Fintype ι]
    (hyp lab : EuclideanSpace ℂ ι) :
    pureStateFidelity hyp (pureState lab) = ‖inner ℂ hyp lab‖ ^ 2 := by
  have hcalc : star hyp.ofLp ⬝ᵥ (pureState lab *ᵥ hyp.ofLp) =
      inner ℂ hyp lab * star (inner ℂ hyp lab) := by
    simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, star_sum, star_mul', star_star, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [pureStateFidelity, hcalc, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Linearity of pure-state fidelity in convex combinations of matrices. -/
theorem pureStateFidelity_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hyp : EuclideanSpace ℂ ι) (w : κ → ℝ) (ρ : κ → Matrix ι ι ℂ) :
    pureStateFidelity hyp (∑ k, w k • ρ k) = ∑ k, w k * pureStateFidelity hyp (ρ k) := by
  simp only [pureStateFidelity, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, Complex.re_sum, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Spectral decomposition of a density matrix as a `PMF`-weighted mixture of pure states. -/
theorem exists_pmf_pureState_decomposition {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ (p : PMF ι) (v : ι → EuclideanSpace ℂ ι),
      (∀ i, ‖v i‖ = 1) ∧ ρ = ∑ i, (p i).toReal • pureState (v i) := by
  classical
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hev_nonneg : ∀ i, 0 ≤ hH.eigenvalues i := fun i ↦ hρ.posSemidef.eigenvalues_nonneg i
  have hev_sum : ∑ i, hH.eigenvalues i = 1 := by
    have htr : ρ.trace = 1 := hρ.trace_eq_one
    rw [hH.trace_eq_sum_eigenvalues] at htr
    have hre := congr_arg Complex.re htr
    simpa only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re,
      Complex.one_re] using hre
  let p : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (hH.eigenvalues i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hev_nonneg i), hev_sum, ENNReal.ofReal_one])
  refine ⟨p, fun i ↦ hH.eigenvectorBasis i, fun i ↦ hH.eigenvectorBasis.orthonormal.1 i, ?_⟩
  ext x y
  conv_lhs => rw [hH.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Matrix.star_apply, Matrix.smul_apply, pureState_apply, Complex.real_smul, p,
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hev_nonneg i)]
    rw [hH.eigenvectorUnitary_apply, hH.eigenvectorUnitary_apply]
    ring
  · intro j _ hji
    simp [diagonal_apply_ne _ hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Pure-state fidelity is nonnegative for any density matrix. -/
theorem pureStateFidelity_nonneg {ι : Type*} [Fintype ι]
    (hyp : EuclideanSpace ℂ ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ pureStateFidelity hyp ρ :=
  hρ.posSemidef.re_dotProduct_nonneg hyp.ofLp

/-- Pure-state fidelity is at most `1` for unit `hyp` and density matrix `ρ`. -/
theorem pureStateFidelity_le_one {ι : Type*} [Fintype ι]
    {hyp : EuclideanSpace ℂ ι} (hhyp : ‖hyp‖ = 1) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    pureStateFidelity hyp ρ ≤ 1 := by
  obtain ⟨p, v, hv, hdecomp⟩ := exists_pmf_pureState_decomposition hρ
  rw [hdecomp, pureStateFidelity_sum_smul]
  calc ∑ i, (p i).toReal * pureStateFidelity hyp (pureState (v i))
      ≤ ∑ i, (p i).toReal * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [pureStateFidelity_pureState]
        have hcs : ‖inner ℂ hyp (v i)‖ ≤ ‖hyp‖ * ‖v i‖ := norm_inner_le_norm hyp (v i)
        rw [hhyp, hv i, mul_one] at hcs
        nlinarith [norm_nonneg (inner ℂ hyp (v i))]
    _ = ∑ i, (p i).toReal := by simp
    _ = 1 := by
        have hsum := p.tsum_coe
        rw [tsum_fintype] at hsum
        have hne : ∀ i, p i ≠ ⊤ := fun i ↦ PMF.apply_ne_top p i
        rw [← ENNReal.toReal_sum (fun i _ ↦ hne i), hsum, ENNReal.toReal_one]

/-! ### Multi-qubit tensor operations, slicing, and conditioning -/

/-- Prepend a single-qubit state `φ` to an `n`-qubit state `ψ`: `|φ⟩ ⊗ |ψ⟩`. -/
noncomputable def tensorHead {n : ℕ} (φ : Qubit) (ψ : Qubits n) : Qubits (n + 1) :=
  WithLp.toLp 2 (fun x : Fin (n + 1) → Bool ↦ φ.ofLp (x 0) * ψ.ofLp (Fin.tail x))

@[simp]
theorem tensorHead_ofLp {n : ℕ} (φ : Qubit) (ψ : Qubits n) (x : Fin (n + 1) → Bool) :
    (tensorHead φ ψ).ofLp x = φ.ofLp (x 0) * ψ.ofLp (Fin.tail x) := by
  rfl

/-- Inner product of `tensorHead` vectors factors multiplicatively. -/
theorem inner_tensorHead {n : ℕ} (φ₁ φ₂ : Qubit) (ψ₁ ψ₂ : Qubits n) :
    inner ℂ (tensorHead φ₁ ψ₁) (tensorHead φ₂ ψ₂) = inner ℂ φ₁ φ₂ * inner ℂ ψ₁ ψ₂ := by
  let heq : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun x ↦ (x 0, Fin.tail x)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun x ↦ Fin.cons_self_tail x
      right_inv := fun ⟨b, t⟩ ↦ Prod.ext (by simp) (by simp) }
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  simp only [heq, Equiv.coe_fn_symm_mk, tensorHead_ofLp, Fin.cons_zero, Fin.tail_cons,
    RCLike.inner_apply, starRingEnd_apply, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Norm of `tensorHead φ ψ` is `‖φ‖ * ‖ψ‖`. -/
theorem norm_tensorHead {n : ℕ} (φ : Qubit) (ψ : Qubits n) :
    ‖tensorHead φ ψ‖ = ‖φ‖ * ‖ψ‖ := by
  have hsq : ‖tensorHead φ ψ‖ ^ 2 = (‖φ‖ * ‖ψ‖) ^ 2 := by
    have h := inner_tensorHead φ φ ψ ψ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ((‖tensorHead φ ψ‖ ^ 2 : ℝ) : ℂ) = (((‖φ‖ * ‖ψ‖) ^ 2 : ℝ) : ℂ) := by
      push_cast
      simpa only [RCLike.ofReal_eq_complex_ofReal, mul_pow] using h
    exact_mod_cast h'
  nlinarith [norm_nonneg (tensorHead φ ψ), mul_nonneg (norm_nonneg φ) (norm_nonneg ψ)]

/-- Reindex an `m`-qubit register along a bijection `e : Fin m ≃ Fin m'`. -/
noncomputable def reIndexQubits {m m' : ℕ} (e : Fin m ≃ Fin m') :
    Qubits m ≃ₗᵢ[ℂ] Qubits m' :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl Bool))

@[simp]
theorem reIndexQubits_ofLp {m m' : ℕ} (e : Fin m ≃ Fin m') (ψ : Qubits m) (x : Fin m' → Bool) :
    (reIndexQubits e ψ).ofLp x = ψ.ofLp (x ∘ e) := by
  rfl

/-- Unnormalized slice of an `(n + 1)`-qubit state on first qubit computational outcome `b`. -/
noncomputable def sliceFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool) : Qubits n :=
  WithLp.toLp 2 (fun y : Fin n → Bool ↦ ψ.ofLp (Fin.cons b y))

@[simp]
theorem sliceFirstQubit_ofLp {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool) (y : Fin n → Bool) :
    (sliceFirstQubit ψ b).ofLp y = ψ.ofLp (Fin.cons b y) := by
  rfl

/-- Decomposition `ψ = |0⟩ ⊗ ψ⁰ + |1⟩ ⊗ ψ¹`. -/
theorem eq_sum_tensorHead_sliceFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) :
    ψ = tensorHead (ket false) (sliceFirstQubit ψ false) +
        tensorHead (ket true) (sliceFirstQubit ψ true) := by
  ext x
  simp only [WithLp.ofLp_add, Pi.add_apply, tensorHead_ofLp, ket_apply, sliceFirstQubit_ofLp]
  cases hx : x 0 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]
    exact congrArg ψ.ofLp (by
      funext i
      refine Fin.cases (by simp [hx]) (fun j ↦ by simp [Fin.tail]) i)
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul, zero_add]
    exact congrArg ψ.ofLp (by
      funext i
      refine Fin.cases (by simp [hx]) (fun j ↦ by simp [Fin.tail]) i)

/-- Inner product expands over the first qubit's computational basis. -/
theorem inner_eq_sum_sliceFirstQubit {n : ℕ} (ψ φ : Qubits (n + 1)) :
    inner ℂ ψ φ =
      inner ℂ (sliceFirstQubit ψ false) (sliceFirstQubit φ false) +
      inner ℂ (sliceFirstQubit ψ true) (sliceFirstQubit φ true) := by
  conv_lhs => rw [eq_sum_tensorHead_sliceFirstQubit ψ, eq_sum_tensorHead_sliceFirstQubit φ]
  simp only [inner_add_left, inner_add_right, inner_tensorHead]
  have h00 : inner ℂ (ket false : Qubit) (ket false) = 1 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]; simp [ket_apply]
  have h11 : inner ℂ (ket true : Qubit) (ket true) = 1 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]; simp [ket_apply]
  have h01 : inner ℂ (ket false : Qubit) (ket true) = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]; simp [ket_apply]
  have h10 : inner ℂ (ket true : Qubit) (ket false) = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]; simp [ket_apply]
  rw [h00, h11, h01, h10]
  ring

/-- Norm squared decomposes as `‖ψ⁰‖² + ‖ψ¹‖²`. -/
theorem norm_sq_eq_sum_sliceFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) :
    ‖ψ‖ ^ 2 = ‖sliceFirstQubit ψ false‖ ^ 2 + ‖sliceFirstQubit ψ true‖ ^ 2 := by
  have h := inner_eq_sum_sliceFirstQubit ψ ψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖ψ‖ ^ 2 : ℝ) : ℂ) =
      (((‖sliceFirstQubit ψ false‖ ^ 2 + ‖sliceFirstQubit ψ true‖ ^ 2 : ℝ) : ℂ)) := by
    push_cast
    simpa only [RCLike.ofReal_eq_complex_ofReal] using h
  exact_mod_cast h'

/-- Normalize a vector in `Qubits m`, falling back to `|0...0⟩` when the vector is zero. -/
noncomputable def normalizeOrKetZero {m : ℕ} (v : Qubits m) : Qubits m :=
  if ‖v‖ = 0 then ket (fun _ ↦ false) else ((‖v‖⁻¹ : ℝ) : ℂ) • v

/-- `normalizeOrKetZero v` always has norm `1`. -/
theorem norm_normalizeOrKetZero {m : ℕ} (v : Qubits m) : ‖normalizeOrKetZero v‖ = 1 := by
  unfold normalizeOrKetZero
  split_ifs with hv
  · exact norm_ket _
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hv]

/-- `v = ‖v‖ • normalizeOrKetZero v` unconditionally (including `v = 0`). -/
theorem smul_normalizeOrKetZero {m : ℕ} (v : Qubits m) :
    ((‖v‖ : ℝ) : ℂ) • normalizeOrKetZero v = v := by
  unfold normalizeOrKetZero
  split_ifs with hv
  · rw [hv, Complex.ofReal_zero, zero_smul, (norm_eq_zero.mp hv).symm]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hv, Complex.ofReal_one, one_smul]

/-- Explicit normalized form of `normalizeOrKetZero v` when `‖v‖ ≠ 0`. -/
theorem normalizeOrKetZero_eq_smul_of_ne_zero {m : ℕ} {v : Qubits m} (hv : ‖v‖ ≠ 0) :
    normalizeOrKetZero v = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
  simp [normalizeOrKetZero, hv]

/-- Post-measurement normalized state after measuring the first qubit in computational basis. -/
noncomputable def condFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool) : Qubits n :=
  normalizeOrKetZero (sliceFirstQubit ψ b)

/-- `condFirstQubit ψ b` always has unit norm. -/
theorem norm_condFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool) :
    ‖condFirstQubit ψ b‖ = 1 :=
  norm_normalizeOrKetZero _

/-- Unconditional scaling identity `‖ψ^b‖ • |ψ^b⟩ = ψ^b`. -/
theorem smul_condFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool) :
    ((‖sliceFirstQubit ψ b‖ : ℝ) : ℂ) • condFirstQubit ψ b = sliceFirstQubit ψ b :=
  smul_normalizeOrKetZero _

/-- Explicit normalized form of `condFirstQubit ψ b` when `sliceFirstQubit ψ b` is nonzero. -/
theorem condFirstQubit_eq_smul_of_ne_zero {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool)
    (h : ‖sliceFirstQubit ψ b‖ ≠ 0) :
    condFirstQubit ψ b = ((‖sliceFirstQubit ψ b‖⁻¹ : ℝ) : ℂ) • sliceFirstQubit ψ b := by
  simp [condFirstQubit, normalizeOrKetZero, h]

/-- Fallback value of `condFirstQubit ψ b` when `sliceFirstQubit ψ b` has norm zero. -/
theorem condFirstQubit_eq_ketZero_of_eq_zero {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool)
    (h : ‖sliceFirstQubit ψ b‖ = 0) :
    condFirstQubit ψ b = ket (fun _ ↦ false) := by
  simp [condFirstQubit, normalizeOrKetZero, h]

/-- Unnormalized prefix slice after measuring the first `k` qubits in the computational basis
and observing `x : Fin k → Bool`. -/
noncomputable def slicePrefix {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n)
    (x : Fin k → Bool) : Qubits (n - k) :=
  WithLp.toLp 2 (fun y : Fin (n - k) → Bool ↦
    ψ.ofLp (fun i : Fin n ↦
      if h : i.val < k then x ⟨i.val, h⟩
      else y ⟨i.val - k, by omega⟩))

@[simp]
theorem slicePrefix_ofLp {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n)
    (x : Fin k → Bool) (y : Fin (n - k) → Bool) :
    (slicePrefix hk ψ x).ofLp y =
      ψ.ofLp (fun i : Fin n ↦
        if h : i.val < k then x ⟨i.val, h⟩ else y ⟨i.val - k, by omega⟩) := by
  rfl

/-- Post-measurement normalized state `|ψ^x⟩` after measuring the first `k` qubits of `ψ` in the
computational basis and observing `x : Fin k → Bool`. -/
noncomputable def condPrefix {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n)
    (x : Fin k → Bool) : Qubits (n - k) :=
  normalizeOrKetZero (slicePrefix hk ψ x)

/-- `condPrefix hk ψ x` always has unit norm. -/
theorem norm_condPrefix {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) (x : Fin k → Bool) :
    ‖condPrefix hk ψ x‖ = 1 :=
  norm_normalizeOrKetZero _

/-- Unconditional scaling identity `‖slicePrefix hk ψ x‖ • condPrefix hk ψ x = slicePrefix`. -/
theorem smul_condPrefix {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) (x : Fin k → Bool) :
    ((‖slicePrefix hk ψ x‖ : ℝ) : ℂ) • condPrefix hk ψ x = slicePrefix hk ψ x :=
  smul_normalizeOrKetZero _

/-- Explicit normalized form of `condPrefix` when `slicePrefix` is nonzero. -/
theorem condPrefix_eq_smul_of_ne_zero {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) (x : Fin k → Bool)
    (h : ‖slicePrefix hk ψ x‖ ≠ 0) :
    condPrefix hk ψ x = ((‖slicePrefix hk ψ x‖⁻¹ : ℝ) : ℂ) • slicePrefix hk ψ x := by
  simp [condPrefix, normalizeOrKetZero, h]

/-- Fallback value of `condPrefix` when `slicePrefix` has norm zero. -/
theorem condPrefix_eq_ketZero_of_eq_zero {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) (x : Fin k → Bool)
    (h : ‖slicePrefix hk ψ x‖ = 0) :
    condPrefix hk ψ x = ket (fun _ ↦ false) := by
  simp [condPrefix, normalizeOrKetZero, h]

/-- At `k = 0`, `slicePrefix` is the original state `ψ`. -/
theorem slicePrefix_zero {n : ℕ} (ψ : Qubits n) (x : Fin 0 → Bool) :
    slicePrefix (Nat.zero_le n) ψ x = ψ := by
  ext y
  simp [slicePrefix_ofLp]

/-- At `k = 0`, `condPrefix` of a unit state `ψ` is `ψ`. -/
theorem condPrefix_zero {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (x : Fin 0 → Bool) :
    condPrefix (Nat.zero_le n) ψ x = ψ := by
  rw [condPrefix, slicePrefix_zero, normalizeOrKetZero, hψ]
  simp

/-- At `k = n`, every two unit vectors in `Qubits (n - n)` have fidelity `1`. -/
theorem inner_norm_sq_eq_one_of_zero_qubits {m : ℕ} (hm : m = 0) {u v : Qubits m}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖inner ℂ u v‖ ^ 2 = 1 := by
  subst hm
  have hu' : ‖u.ofLp Fin.elim0‖ = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Finset.sum_eq_single Fin.elim0
      (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at hsq
    nlinarith [norm_nonneg (u.ofLp Fin.elim0)]
  have hv' : ‖v.ofLp Fin.elim0‖ = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Finset.sum_eq_single Fin.elim0
      (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at hsq
    nlinarith [norm_nonneg (v.ofLp Fin.elim0)]
  rw [PiLp.inner_apply, Finset.sum_eq_single Fin.elim0
    (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [RCLike.inner_apply, norm_mul, starRingEnd_apply, norm_star, hu', hv']
  norm_num

/-! ### Decision Tree (DT) Bases and Phase States (Section 2.1) -/

/-- A depth-`n` binary **decision tree (DT) basis** for `(ℂ²)^{⊗ n}` (Section 2.1, Definition):
each internal node carries a single-qubit orthonormal basis `{|b⟩, |b⊥⟩}` labeling its two
outgoing edges, and each child is an `(n - 1)`-qubit DT basis. -/
inductive DTBasis : ℕ → Type
  /-- Depth-0 DT basis (single leaf). -/
  | leaf : DTBasis 0
  /-- Internal node with a single-qubit basis and two child subtrees for outcomes `false`/`true`. -/
  | node {n : ℕ} (root : SingleQubitBasis) (left right : DTBasis n) : DTBasis (n + 1)

namespace DTBasis

/-- The product state `|ℓ⟩` attached to leaf `ℓ : Fin n → Bool` of a DT basis. -/
noncomputable def leafVec : {n : ℕ} → DTBasis n → (Fin n → Bool) → Qubits n
  | 0, .leaf, _ => ket Fin.elim0
  | _ + 1, .node root left right, ℓ =>
    tensorHead (root.vec (ℓ 0)) ((if ℓ 0 then right else left).leafVec (Fin.tail ℓ))

@[simp]
theorem leafVec_leaf (ℓ : Fin 0 → Bool) :
    DTBasis.leaf.leafVec ℓ = ket Fin.elim0 := by
  rfl

@[simp]
theorem leafVec_node {n : ℕ} (root : SingleQubitBasis) (left right : DTBasis n)
    (ℓ : Fin (n + 1) → Bool) :
    (DTBasis.node root left right).leafVec ℓ =
      tensorHead (root.vec (ℓ 0)) ((if ℓ 0 then right else left).leafVec (Fin.tail ℓ)) := by
  rfl

/-- The leaves of any DT basis form an orthonormal family in `Qubits n`. -/
theorem orthonormal {n : ℕ} (T : DTBasis n) : Orthonormal ℂ T.leafVec := by
  induction T with
  | leaf =>
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp [leafVec_leaf, inner_self_eq_norm_sq_to_K, norm_ket]
  | node root left right ihL ihR =>
    rw [orthonormal_iff_ite]
    intro a b
    rw [leafVec_node, leafVec_node, inner_tensorHead, root.inner_vec]
    by_cases h0 : a 0 = b 0
    · simp only [h0, ↓reduceIte, one_mul]
      by_cases htail : Fin.tail a = Fin.tail b
      · have hab : a = b := by
          rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h0, htail]
        simp only [hab, ↓reduceIte]
        cases hb : b 0
        · simpa [htail] using orthonormal_iff_ite.mp ihL (Fin.tail a) (Fin.tail b)
        · simpa [htail] using orthonormal_iff_ite.mp ihR (Fin.tail a) (Fin.tail b)
      · have hab : a ≠ b := fun h ↦ htail (congr_arg Fin.tail h)
        simp only [hab, ↓reduceIte]
        cases hb : b 0
        · simpa [htail] using orthonormal_iff_ite.mp ihL (Fin.tail a) (Fin.tail b)
        · simpa [htail] using orthonormal_iff_ite.mp ihR (Fin.tail a) (Fin.tail b)
    · have hab : a ≠ b := fun h ↦ h0 (congr_fun h 0)
      simp [h0, hab]

/-- Every leaf vector of a DT basis has unit norm. -/
theorem norm_leafVec {n : ℕ} (T : DTBasis n) (ℓ : Fin n → Bool) : ‖T.leafVec ℓ‖ = 1 :=
  T.orthonormal.1 ℓ

/-- The orthonormal basis `{|ℓ⟩ : ℓ ∈ {0,1}^n}` of `Qubits n` associated to a DT basis. -/
noncomputable def toOrthonormalBasis {n : ℕ} (T : DTBasis n) :
    OrthonormalBasis (Fin n → Bool) ℂ (Qubits n) :=
  OrthonormalBasis.mkOfOrthogonalEqBot T.orthonormal (by
    rw [Submodule.orthogonal_eq_bot_iff]
    exact T.orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by
      simp [finrank_euclideanSpace]))

@[simp]
theorem toOrthonormalBasis_apply {n : ℕ} (T : DTBasis n) (ℓ : Fin n → Bool) :
    T.toOrthonormalBasis ℓ = T.leafVec ℓ := by
  simp [toOrthonormalBasis]

/-- Projective `POVM` corresponding to measuring in the DT basis `T`. -/
noncomputable def toPOVM {n : ℕ} (T : DTBasis n) : POVM (Fin n → Bool) (Fin n → Bool) :=
  povmOfOrthonormalBasis T.toOrthonormalBasis

@[simp]
theorem toPOVM_effect {n : ℕ} (T : DTBasis n) (ℓ : Fin n → Bool) :
    T.toPOVM.effect ℓ = pureState (T.leafVec ℓ) := by
  simp [toPOVM]

/-- Probability of measuring leaf `ℓ` on pure state `ψ` in DT basis `T`. -/
theorem toPOVM_prob {n : ℕ} (T : DTBasis n) (ψ : Qubits n) (ℓ : Fin n → Bool) :
    T.toPOVM.prob ψ ℓ = ‖inner ℂ (T.leafVec ℓ) ψ‖ ^ 2 := by
  simp [toPOVM, povmOfOrthonormalBasis_prob]

/-- Product DT basis using the same single-qubit basis `B` at every internal node. -/
noncomputable def constant (B : SingleQubitBasis) : (n : ℕ) → DTBasis n
  | 0 => .leaf
  | n + 1 => .node B (constant B n) (constant B n)

@[simp]
theorem constant_zero (B : SingleQubitBasis) : constant B 0 = .leaf := by
  rfl

@[simp]
theorem constant_succ (B : SingleQubitBasis) (n : ℕ) :
    constant B (n + 1) = .node B (constant B n) (constant B n) := by
  rfl

end DTBasis

/-- A vector `φ` in a finite-dimensional complex inner product space is a **phase state** in an
orthonormal basis `L = {|1⟩, ..., |d⟩}` (Section 2.1, Definition) if
`φ = d^{-1/2} ∑_ℓ ω_ℓ |ℓ⟩` for unit-modulus phases `ω_ℓ` (`‖ω_ℓ‖ = 1`). -/
def IsPhaseState {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : OrthonormalBasis ι ℂ E) (φ : E) : Prop :=
  ∃ ω : ι → ℂ, (∀ ℓ, ‖ω ℓ‖ = 1) ∧
    φ = ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)) • ∑ ℓ, ω ℓ • L ℓ

/-- Extract unit-modulus phases witnessing `IsPhaseState L φ`. -/
theorem IsPhaseState.exists_phases {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : OrthonormalBasis ι ℂ E} {φ : E} (h : IsPhaseState L φ) :
    ∃ ω : ι → ℂ, (∀ ℓ, ‖ω ℓ‖ = 1) ∧
      φ = ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)) • ∑ ℓ, ω ℓ • L ℓ :=
  h

/-- Characterization of phase states: `φ` is a phase state in `L` iff every basis outcome has
equal probability `(Fintype.card ι)⁻¹` (Section 2.1, Definition). -/
theorem isPhaseState_iff {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : OrthonormalBasis ι ℂ E) (φ : E) :
    IsPhaseState L φ ↔ ∀ ℓ, ‖inner ℂ (L ℓ) φ‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
  classical
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr hd_pos
  constructor
  · rintro ⟨ω, hω, rfl⟩ ℓ
    rw [inner_smul_right, inner_sum]
    have hsum : ∑ i : ι, inner ℂ (L ℓ) (ω i • L i) = ω ℓ := by
      simp only [inner_smul_right, orthonormal_iff_ite.mp L.orthonormal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum, norm_mul, hω ℓ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos hsqrt_pos, inv_pow, Real.sq_sqrt hd_pos.le]
  · intro hprob
    let ω : ι → ℂ := fun ℓ ↦ ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * inner ℂ (L ℓ) φ
    refine ⟨ω, ?_, ?_⟩
    · intro ℓ
      have hsq : ‖ω ℓ‖ ^ 2 = 1 := by
        simp only [ω, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos,
          mul_pow, Real.sq_sqrt hd_pos.le, hprob ℓ]
        exact mul_inv_cancel₀ hd_pos.ne'
      nlinarith [norm_nonneg (ω ℓ)]
    · have hrep := L.sum_repr' φ
      rw [← hrep]
      simp only [ω, smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hsqrt_pos.ne',
        Complex.ofReal_one, one_mul]

/-- Every phase state has unit norm. -/
theorem IsPhaseState.norm_eq_one {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : OrthonormalBasis ι ℂ E} {φ : E} (hφ : IsPhaseState L φ) : ‖φ‖ = 1 := by
  have hprob := (isPhaseState_iff L φ).mp hφ
  have hsq : ‖φ‖ ^ 2 = 1 := by
    rw [← L.sum_sq_norm_inner_right φ]
    simp only [hprob, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  nlinarith [norm_nonneg φ]

/-! ### Product-projector oracle access model (`def:access model`, Section 2.4) -/

/-- A single-qubit orthogonal projector `Π_k` on `ℂ²` (Hermitian and idempotent). -/
@[ext]
structure SingleQubitProjector where
  /-- Matrix representation of the projector in the computational basis. -/
  mat : Matrix Bool Bool ℂ
  /-- Hermiticity `Πᴴ = Π`. -/
  isHermitian : mat.IsHermitian
  /-- Idempotence `Π² = Π`. -/
  idempotent : mat * mat = mat

namespace SingleQubitProjector

/-- Identity projector `Id` on a single qubit. -/
def id : SingleQubitProjector where
  mat := 1
  isHermitian := isHermitian_one
  idempotent := Matrix.one_mul 1

@[simp]
theorem id_mat : SingleQubitProjector.id.mat = 1 := by
  rfl

/-- Rank-one projector `|u⟩⟨u|` for a unit single-qubit vector `u`. -/
noncomputable def rankOne (u : Qubit) (hu : ‖u‖ = 1) : SingleQubitProjector where
  mat := pureState u
  isHermitian := (posSemidef_pureState u).isHermitian
  idempotent := pureState_mul_self_of_norm_eq_one u hu

@[simp]
theorem rankOne_mat (u : Qubit) (hu : ‖u‖ = 1) : (rankOne u hu).mat = pureState u := by
  rfl

/-- Projector onto outcome `b` of a `SingleQubitBasis`. -/
noncomputable def ofBasis (B : SingleQubitBasis) (b : Bool) : SingleQubitProjector :=
  rankOne (B.vec b) (B.norm_vec b)

@[simp]
theorem ofBasis_mat (B : SingleQubitBasis) (b : Bool) :
    (ofBasis B b).mat = pureState (B.vec b) := by
  rfl

/-- Every `SingleQubitProjector` is positive semidefinite. -/
theorem posSemidef (P : SingleQubitProjector) : P.mat.PosSemidef := by
  have h : P.mat = P.matᴴ * P.mat := by rw [P.isHermitian.eq, P.idempotent]
  rw [h]
  exact posSemidef_conjTranspose_mul_self P.mat

end SingleQubitProjector

/-- Tensor product `⨂_{i=0}^{n-1} M_i` of `n` single-qubit matrices on `(ℂ²)^{⊗ n}`. -/
def tensorProductOp {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ ∏ i : Fin n, M i (x i) (y i)

@[simp]
theorem tensorProductOp_apply {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    tensorProductOp M x y = ∏ i : Fin n, M i (x i) (y i) := by
  rfl

/-- Tensor product of identities is the identity matrix. -/
theorem tensorProductOp_one (n : ℕ) :
    tensorProductOp (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  rw [tensorProductOp_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Tensor product preserves matrix multiplication coordinatewise. -/
theorem tensorProductOp_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorProductOp A * tensorProductOp B = tensorProductOp (fun i ↦ A i * B i) := by
  ext x y
  rw [Matrix.mul_apply, tensorProductOp_apply]
  have hprod : ∏ i : Fin n, ∑ b : Bool, A i (x i) b * B i b (y i) =
      ∑ z : Fin n → Bool, ∏ i : Fin n, A i (x i) (z i) * B i (z i) (y i) :=
    Fintype.prod_sum (fun i b ↦ A i (x i) b * B i b (y i))
  calc ∑ z : Fin n → Bool, tensorProductOp A x z * tensorProductOp B z y
      = ∑ z : Fin n → Bool, ∏ i : Fin n, A i (x i) (z i) * B i (z i) (y i) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [tensorProductOp_apply, tensorProductOp_apply, Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ b : Bool, A i (x i) b * B i b (y i) := hprod.symm
    _ = ∏ i : Fin n, (A i * B i) (x i) (y i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mul_apply]

/-- Conjugate transpose of a tensor product is the tensor product of conjugate transposes. -/
theorem tensorProductOp_conjTranspose {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorProductOp A)ᴴ = tensorProductOp (fun i ↦ (A i)ᴴ) := by
  ext x y
  simp only [conjTranspose_apply, tensorProductOp_apply, star_prod]

/-- Additivity of `tensorProductOp` in a single coordinate `i`. -/
theorem tensorProductOp_update_add {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (A B : Matrix Bool Bool ℂ) :
    tensorProductOp (Function.update M i (A + B)) =
      tensorProductOp (Function.update M i A) + tensorProductOp (Function.update M i B) := by
  ext x y
  rw [Matrix.add_apply, tensorProductOp_apply, tensorProductOp_apply, tensorProductOp_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∀ (C : Matrix Bool Bool ℂ),
      ∏ j ∈ Finset.univ.erase i, Function.update M i C j (x j) (y j) =
      ∏ j ∈ Finset.univ.erase i, M j (x j) (y j) := by
    intro C
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest (A + B), hrest A, hrest B, Function.update_self, Function.update_self,
    Function.update_self, Matrix.add_apply, add_mul]

/-- A query `Π = Π_1 ⊗ ... ⊗ Π_n` to the product-projector oracle (`def:access model`). -/
abbrev ProductProjectorQuery (n : ℕ) : Type := Fin n → SingleQubitProjector

/-- The matrix `Π_1 ⊗ ... ⊗ Π_n` of a `ProductProjectorQuery`. -/
def ProductProjectorQuery.toMatrix {n : ℕ} (q : ProductProjectorQuery n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorProductOp (fun i ↦ (q i).mat)

@[simp]
theorem ProductProjectorQuery.toMatrix_apply {n : ℕ} (q : ProductProjectorQuery n)
    (x y : Fin n → Bool) :
    q.toMatrix x y = ∏ i : Fin n, (q i).mat (x i) (y i) := by
  rfl

/-- Every product-projector query matrix is positive semidefinite. -/
theorem ProductProjectorQuery.posSemidef {n : ℕ} (q : ProductProjectorQuery n) :
    q.toMatrix.PosSemidef := by
  have hH : q.toMatrix.IsHermitian := by
    change q.toMatrixᴴ = q.toMatrix
    rw [ProductProjectorQuery.toMatrix, tensorProductOp_conjTranspose]
    congr 1; funext i; exact (q i).isHermitian.eq
  have hI : q.toMatrix * q.toMatrix = q.toMatrix := by
    rw [ProductProjectorQuery.toMatrix, tensorProductOp_mul]
    congr 1; funext i; exact (q i).idempotent
  have h : q.toMatrix = q.toMatrixᴴ * q.toMatrix := by rw [hH.eq, hI]
  rw [h]
  exact posSemidef_conjTranspose_mul_self q.toMatrix

/-- The product-projector oracle of a pure state `|ψ⟩` (`def:access model`, Section 2.4):
on query `Π = Π_1 ⊗ ... ⊗ Π_n`, it returns `⟨ψ|Π|ψ⟩`. -/
noncomputable def stateOracle {n : ℕ} (ψ : Qubits n) : ProductProjectorQuery n → ℝ :=
  fun q ↦ (star ψ.ofLp ⬝ᵥ (q.toMatrix *ᵥ ψ.ofLp)).re

/-- Explicit formula for `stateOracle ψ q`. -/
theorem stateOracle_apply {n : ℕ} (ψ : Qubits n) (q : ProductProjectorQuery n) :
    stateOracle ψ q = (star ψ.ofLp ⬝ᵥ (q.toMatrix *ᵥ ψ.ofLp)).re := by
  rfl

/-- `stateOracle ψ q` is always nonnegative. -/
theorem stateOracle_nonneg {n : ℕ} (ψ : Qubits n) (q : ProductProjectorQuery n) :
    0 ≤ stateOracle ψ q :=
  q.posSemidef.re_dotProduct_nonneg ψ.ofLp

/-! ### Adaptive single-qubit measurement protocols and oracle protocols -/

/-- An adaptive single-qubit measurement protocol on `n` qubits producing an output in `α`,
indexed by the set `measured` of qubits already measured. -/
inductive SingleQubitAdaptive (n : ℕ) (α : Type) : Finset (Fin n) → Type
  /-- Halt and output `out`. -/
  | done {measured : Finset (Fin n)} (out : α) : SingleQubitAdaptive n α measured
  /-- Measure an unmeasured qubit `qubit` in single-qubit basis `basis`, branching on outcome. -/
  | measure {measured : Finset (Fin n)} (qubit : Fin n) (hfresh : qubit ∉ measured)
      (basis : SingleQubitBasis)
      (next : Bool → SingleQubitAdaptive n α (insert qubit measured)) :
      SingleQubitAdaptive n α measured

namespace SingleQubitAdaptive

/-- Worst-case number of single-qubit measurements along any branch. -/
def measDepth {n : ℕ} {α : Type} : {m : Finset (Fin n)} → SingleQubitAdaptive n α m → ℕ
  | _, .done _ => 0
  | _, .measure _ _ _ next => 1 + max (next false).measDepth (next true).measDepth

/-- Recursive POVM effect matrix accumulated along measurement branches. -/
noncomputable def effect {n : ℕ} {α : Type} [DecidableEq α] :
    {m : Finset (Fin n)} → SingleQubitAdaptive n α m →
      ProductProjectorQuery n → α → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | _, .done out, acc, a => if a = out then acc.toMatrix else 0
  | _, .measure i _ B next, acc, a =>
    (next false).effect (Function.update acc i (.ofBasis B false)) a +
    (next true).effect (Function.update acc i (.ofBasis B true)) a

@[simp]
theorem effect_done {n : ℕ} {α : Type} [DecidableEq α] {m : Finset (Fin n)}
    (out : α) (acc : ProductProjectorQuery n) (a : α) :
    (SingleQubitAdaptive.done (measured := m) out).effect acc a =
      if a = out then acc.toMatrix else 0 := by
  rfl

@[simp]
theorem effect_measure {n : ℕ} {α : Type} [DecidableEq α] {m : Finset (Fin n)}
    (i : Fin n) (hfresh : i ∉ m) (B : SingleQubitBasis)
    (next : Bool → SingleQubitAdaptive n α (insert i m))
    (acc : ProductProjectorQuery n) (a : α) :
    (SingleQubitAdaptive.measure i hfresh B next).effect acc a =
      (next false).effect (Function.update acc i (.ofBasis B false)) a +
      (next true).effect (Function.update acc i (.ofBasis B true)) a := by
  rfl

/-- Every effect of a `SingleQubitAdaptive` protocol is positive semidefinite. -/
theorem effect_posSemidef {n : ℕ} {α : Type} [DecidableEq α] {m : Finset (Fin n)}
    (P : SingleQubitAdaptive n α m) (acc : ProductProjectorQuery n) (a : α) :
    (P.effect acc a).PosSemidef := by
  induction P generalizing acc with
  | done out =>
    simp only [effect]
    split_ifs
    · exact acc.posSemidef
    · exact PosSemidef.zero
  | measure i hfresh B next ih =>
    simp only [effect]
    exact (ih false _).add (ih true _)

/-- Effects over all outcomes sum to `acc.toMatrix` whenever unmeasured qubits carry `Id`. -/
theorem sum_effect {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {m : Finset (Fin n)}
    (P : SingleQubitAdaptive n α m) (acc : ProductProjectorQuery n)
    (hacc : ∀ j, j ∉ m → acc j = .id) :
    ∑ a : α, P.effect acc a = acc.toMatrix := by
  induction P generalizing acc with
  | done out =>
    simp [effect]
  | @measure m' i hfresh B next ih =>
    simp only [effect, Finset.sum_add_distrib]
    have hacc' : ∀ b j, j ∉ insert i m' → Function.update acc i (.ofBasis B b) j = .id := by
      intro b j hj
      rw [Finset.mem_insert, not_or] at hj
      rw [Function.update_of_ne hj.1]
      exact hacc j hj.2
    rw [ih false _ (hacc' false), ih true _ (hacc' true)]
    change tensorProductOp (fun j ↦ (Function.update acc i (.ofBasis B false) j).mat) +
      tensorProductOp (fun j ↦ (Function.update acc i (.ofBasis B true) j).mat) =
      tensorProductOp (fun j ↦ (acc j).mat)
    have hupd : ∀ b : Bool,
        (fun j ↦ (Function.update acc i (.ofBasis B b) j).mat) =
        Function.update (fun j ↦ (acc j).mat) i (B.projector b) := by
      intro b; funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        rfl
      · simp [Function.update_of_ne hj]
    rw [hupd false, hupd true, ← tensorProductOp_update_add]
    have hsum : B.projector false + B.projector true = 1 := by
      have h := B.sum_projector
      rw [Fintype.sum_bool, add_comm] at h
      exact h
    rw [hsum]
    congr 1; funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, hacc j hfresh]
      rfl
    · rw [Function.update_of_ne hj]

/-- Compile a root `SingleQubitAdaptive` protocol to a genuine `Cslib.Quantum.POVM`. -/
noncomputable def toPOVM {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : SingleQubitAdaptive n α ∅) : POVM α (Fin n → Bool) where
  effect := P.effect (fun _ ↦ .id)
  posSemidef := P.effect_posSemidef _
  sum_effect := by
    rw [P.sum_effect (fun _ ↦ .id) (fun _ _ ↦ rfl)]
    exact tensorProductOp_one n

/-- Effect of `P.toPOVM` at outcome `a`. -/
@[simp]
theorem toPOVM_effect {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : SingleQubitAdaptive n α ∅) (a : α) :
    P.toPOVM.effect a = P.effect (fun _ ↦ .id) a := by
  rfl

/-- Exact probability of outcome `a` on pure state `ψ` for a `SingleQubitAdaptive` protocol. -/
theorem toPOVM_prob {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : SingleQubitAdaptive n α ∅) (ψ : Qubits n) (a : α) :
    P.toPOVM.prob ψ a = (star ψ.ofLp ⬝ᵥ (P.effect (fun _ ↦ .id) a *ᵥ ψ.ofLp)).re := by
  rfl

end SingleQubitAdaptive

/-- An adaptive single-qubit measurement algorithm interacting with a classical state description
strictly via product-projector oracle queries (`def:access model`). -/
inductive OracleSingleQubitProtocol (n : ℕ) (α : Type) : Finset (Fin n) → Type
  /-- Halt and output `out`. -/
  | done {measured : Finset (Fin n)} (out : α) : OracleSingleQubitProtocol n α measured
  /-- Query the product-projector oracle at `q`, branching on its real response. -/
  | query {measured : Finset (Fin n)} (q : ProductProjectorQuery n)
      (next : ℝ → OracleSingleQubitProtocol n α measured) :
      OracleSingleQubitProtocol n α measured
  /-- Measure an unmeasured qubit `qubit` in single-qubit basis `basis`, branching on outcome. -/
  | measure {measured : Finset (Fin n)} (qubit : Fin n) (hfresh : qubit ∉ measured)
      (basis : SingleQubitBasis)
      (next : Bool → OracleSingleQubitProtocol n α (insert qubit measured)) :
      OracleSingleQubitProtocol n α measured

namespace OracleSingleQubitProtocol

/-- Instantiate an `OracleSingleQubitProtocol` against a concrete oracle `O`. -/
def evalOracle {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ) :
    {m : Finset (Fin n)} → OracleSingleQubitProtocol n α m → SingleQubitAdaptive n α m
  | _, .done out => .done out
  | _, .query q next => (next (O q)).evalOracle O
  | _, .measure i hfresh B next => .measure i hfresh B (fun b ↦ (next b).evalOracle O)

@[simp]
theorem evalOracle_done {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (out : α) :
    (OracleSingleQubitProtocol.done (measured := m) out).evalOracle O = .done out := by
  rfl

@[simp]
theorem evalOracle_query {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (q : ProductProjectorQuery n)
    (next : ℝ → OracleSingleQubitProtocol n α m) :
    (OracleSingleQubitProtocol.query q next).evalOracle O = (next (O q)).evalOracle O := by
  rfl

@[simp]
theorem evalOracle_measure {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (i : Fin n) (hfresh : i ∉ m) (B : SingleQubitBasis)
    (next : Bool → OracleSingleQubitProtocol n α (insert i m)) :
    (OracleSingleQubitProtocol.measure i hfresh B next).evalOracle O =
      .measure i hfresh B (fun b ↦ (next b).evalOracle O) := by
  rfl

/-- Worst-case oracle query count when evaluated against oracle `O`. -/
def queryCount {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ) :
    {m : Finset (Fin n)} → OracleSingleQubitProtocol n α m → ℕ
  | _, .done _ => 0
  | _, .query q next => 1 + (next (O q)).queryCount O
  | _, .measure _ _ _ next => max ((next false).queryCount O) ((next true).queryCount O)

@[simp]
theorem queryCount_done {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (out : α) :
    (OracleSingleQubitProtocol.done (measured := m) out).queryCount O = 0 := by
  rfl

@[simp]
theorem queryCount_query {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (q : ProductProjectorQuery n)
    (next : ℝ → OracleSingleQubitProtocol n α m) :
    (OracleSingleQubitProtocol.query q next).queryCount O = 1 + (next (O q)).queryCount O := by
  rfl

@[simp]
theorem queryCount_measure {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (i : Fin n) (hfresh : i ∉ m) (B : SingleQubitBasis)
    (next : Bool → OracleSingleQubitProtocol n α (insert i m)) :
    (OracleSingleQubitProtocol.measure i hfresh B next).queryCount O =
      max ((next false).queryCount O) ((next true).queryCount O) := by
  rfl

/-- Worst-case number of single-qubit measurements when evaluated against oracle `O`. -/
def measCount {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ) :
    {m : Finset (Fin n)} → OracleSingleQubitProtocol n α m → ℕ
  | _, .done _ => 0
  | _, .query q next => (next (O q)).measCount O
  | _, .measure _ _ _ next => 1 + max ((next false).measCount O) ((next true).measCount O)

@[simp]
theorem measCount_done {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (out : α) :
    (OracleSingleQubitProtocol.done (measured := m) out).measCount O = 0 := by
  rfl

@[simp]
theorem measCount_query {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (q : ProductProjectorQuery n)
    (next : ℝ → OracleSingleQubitProtocol n α m) :
    (OracleSingleQubitProtocol.query q next).measCount O = (next (O q)).measCount O := by
  rfl

@[simp]
theorem measCount_measure {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (i : Fin n) (hfresh : i ∉ m) (B : SingleQubitBasis)
    (next : Bool → OracleSingleQubitProtocol n α (insert i m)) :
    (OracleSingleQubitProtocol.measure i hfresh B next).measCount O =
      1 + max ((next false).measCount O) ((next true).measCount O) := by
  rfl

/-- Worst-case total steps (queries + single-qubit measurements) against oracle `O`. -/
def stepCount {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ) :
    {m : Finset (Fin n)} → OracleSingleQubitProtocol n α m → ℕ
  | _, .done _ => 0
  | _, .query q next => 1 + (next (O q)).stepCount O
  | _, .measure _ _ _ next => 1 + max ((next false).stepCount O) ((next true).stepCount O)

/-- `stepCount` is bounded by `queryCount + measCount`. -/
theorem stepCount_le {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ) {m : Finset (Fin n)}
    (P : OracleSingleQubitProtocol n α m) :
    P.stepCount O ≤ P.queryCount O + P.measCount O := by
  induction P with
  | done _ => simp [stepCount, queryCount, measCount]
  | query q next ih =>
    simp only [stepCount, queryCount, measCount]
    have := ih (O q)
    omega
  | measure i hfresh B next ih =>
    simp only [stepCount, queryCount, measCount]
    have h0 := ih false
    have h1 := ih true
    omega

/-- Induced `POVM` of an oracle protocol evaluated on oracle `O`. -/
noncomputable def toPOVM {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : OracleSingleQubitProtocol n α ∅) (O : ProductProjectorQuery n → ℝ) :
    POVM α (Fin n → Bool) :=
  (P.evalOracle O).toPOVM

@[simp]
theorem toPOVM_effect {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : OracleSingleQubitProtocol n α ∅) (O : ProductProjectorQuery n → ℝ) (a : α) :
    (P.toPOVM O).effect a = (P.evalOracle O).effect (fun _ ↦ .id) a := by
  rfl

end OracleSingleQubitProtocol

end Papers.arxiv_2506_11355
