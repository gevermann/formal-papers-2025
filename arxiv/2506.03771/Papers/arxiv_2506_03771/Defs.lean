module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatpong Katanyukul, "Toward Entailment
   Checking: Explore Eigenmarking Search", arXiv:2506.03771, https://arxiv.org/abs/2506.03771.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import PaperLib.LinearAlgebra.Matrix.Permutative.Grover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Eigenmarking Search (`arXiv:2506.03771`)

Shared definitions, quantum operators, and evaluation metrics for Tatpong Katanyukul,
*"Toward Entailment Checking: Explore Eigenmarking Search"* (`arXiv:2506.03771`,
`main.tex`).

## Main definitions

- **Propositional logic & entailment** (`main.tex:152-173`):
  `evalProp`, `Entails`, `Satisfiable`, `entailmentViolation` on `Cslib.Logic.PL.Proposition`.
- **Quantum gates and operators** (`main.tex:209-295, 494-563`):
  `notMatrix` (alias of `Cslib.Quantum.pauliX`), `hadamardMatrix` (alias of
  `Cslib.Quantum.Gate.hadamardMatrix`), `phaseRotMatrix` (`R_z(θ) = diag(1, e^{iθ})`),
  `avgMatrix` (`A`), `inversionAboutMeanMatrix` (`2A - I`), `inversionAboutMean`,
  `phaseOracleOp` (`U_f`), `ctrlPhaseRot` (`CR(θ)`), `multiCtrlPhaseRot` (`MCR(θ)`),
  and `uniformState`.
- **Evaluation metrics** (`main.tex:592-763`):
  `markingFactor`, `winningMargin`, `worstCaseDistinguishability`,
  `averageCaseDistinguishability`, and `relDistinguishability`.
-/

public section

namespace Papers.arxiv_2506_03771

open Complex Finset Matrix Cslib.Quantum Cslib.Logic.PL

/-! ### Propositional Semantics and Entailment (Section 2, `main.tex:152-173`) -/

/-- Truth-value evaluation of a propositional formula `Cslib.Logic.PL.Proposition Atom` under a
Boolean model (assignment) `v : Atom → Bool` (`main.tex:154-173`). -/
def evalProp {Atom : Type*} (v : Atom → Bool) : Proposition Atom → Bool
  | .atom x => v x
  | .falsum => false
  | .and a b => evalProp v a && evalProp v b
  | .or a b => evalProp v a || evalProp v b
  | .imp a b => !evalProp v a || evalProp v b

@[simp] theorem evalProp_atom {Atom : Type*} (v : Atom → Bool) (x : Atom) :
    evalProp v (.atom x) = v x := by rfl

@[simp] theorem evalProp_falsum {Atom : Type*} (v : Atom → Bool) :
    evalProp v .falsum = false := by rfl

@[simp] theorem evalProp_and {Atom : Type*} (v : Atom → Bool) (a b : Proposition Atom) :
    evalProp v (.and a b) = (evalProp v a && evalProp v b) := by rfl

@[simp] theorem evalProp_or {Atom : Type*} (v : Atom → Bool) (a b : Proposition Atom) :
    evalProp v (.or a b) = (evalProp v a || evalProp v b) := by rfl

@[simp] theorem evalProp_imp {Atom : Type*} (v : Atom → Bool) (a b : Proposition Atom) :
    evalProp v (.imp a b) = (!evalProp v a || evalProp v b) := by rfl

@[simp] theorem evalProp_bot {Atom : Type*} (v : Atom → Bool) :
    evalProp v (⊥ : Proposition Atom) = false := by rfl

theorem evalProp_neg {Atom : Type*} (v : Atom → Bool) (a : Proposition Atom) :
    evalProp v a.neg = !evalProp v a := by
  change evalProp v (.imp a ⊥) = !evalProp v a
  simp

/-- Semantic entailment `α ⊨ β`: every truth assignment making `α` true also makes `β` true
(`main.tex:154-161`). -/
def Entails {Atom : Type*} (α β : Proposition Atom) : Prop :=
  ∀ v : Atom → Bool, evalProp v α = true → evalProp v β = true

theorem entails_iff {Atom : Type*} {α β : Proposition Atom} :
    Entails α β ↔ ∀ v : Atom → Bool, evalProp v α = true → evalProp v β = true := by
  rfl

/-- Semantic satisfiability of a propositional formula (`main.tex:172`). -/
def Satisfiable {Atom : Type*} (φ : Proposition Atom) : Prop :=
  ∃ v : Atom → Bool, evalProp v φ = true

theorem satisfiable_iff {Atom : Type*} {φ : Proposition Atom} :
    Satisfiable φ ↔ ∃ v : Atom → Bool, evalProp v φ = true := by
  rfl

/-- Entailment violation indicator `f(x) = 1 ↔ (α ∧ ¬β)(x)` on `n` propositional symbols,
encoding entailment checking as an `n`-qubit search oracle (`main.tex:140-142, 169-172`). -/
def entailmentViolation {n : ℕ} (α β : Proposition (Fin n)) (x : Fin n → Bool) : Bool :=
  evalProp x (.and α β.neg)

theorem entailmentViolation_eq_true_iff {n : ℕ} (α β : Proposition (Fin n))
    (x : Fin n → Bool) :
    entailmentViolation α β x = true ↔ evalProp x α = true ∧ evalProp x β = false := by
  simp [entailmentViolation]

theorem entailmentViolation_eq_evalProp {n : ℕ} (α β : Proposition (Fin n))
    (x : Fin n → Bool) :
    entailmentViolation α β x = evalProp x (.and α β.neg) := by rfl

/-! ### Quantum Gates and Operators (Sections 2–4, `main.tex:209-295, 494-563`) -/

/-- The single-qubit NOT operator `X = [[0, 1], [1, 0]]` (`main.tex:210`), referencing
`Cslib.Quantum.pauliX`. -/
noncomputable abbrev notMatrix : Matrix Bool Bool ℂ := Cslib.Quantum.pauliX

/-- The single-qubit Hadamard operator `H = (1/√2)[[1, 1], [1, -1]]` (`main.tex:212`),
referencing `Cslib.Quantum.Gate.hadamardMatrix`. -/
noncomputable abbrev hadamardMatrix : Matrix Bool Bool ℂ := Cslib.Quantum.Gate.hadamardMatrix

/-- Single-qubit phase rotation gate `R_z(θ) = diag(1, e^{iθ})` (`main.tex:263`). -/
noncomputable def phaseRotMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.exp (↑θ * Complex.I) else 1

theorem phaseRotMatrix_apply (θ : ℝ) (b c : Bool) :
    phaseRotMatrix θ b c =
      if b = c then (if b then Complex.exp (↑θ * Complex.I) else 1) else 0 := by
  by_cases h : b = c
  · subst h
    simp [phaseRotMatrix]
  · simp [phaseRotMatrix, h]

@[simp] theorem phaseRotMatrix_false_false (θ : ℝ) :
    phaseRotMatrix θ false false = 1 := by
  simp [phaseRotMatrix]

@[simp] theorem phaseRotMatrix_true_true (θ : ℝ) :
    phaseRotMatrix θ true true = Complex.exp (↑θ * Complex.I) := by
  simp [phaseRotMatrix]

@[simp] theorem phaseRotMatrix_false_true (θ : ℝ) :
    phaseRotMatrix θ false true = 0 := by
  simp [phaseRotMatrix]

@[simp] theorem phaseRotMatrix_true_false (θ : ℝ) :
    phaseRotMatrix θ true false = 0 := by
  simp [phaseRotMatrix]

/-- `R_z(π)` equals the Pauli-Z gate `diag(1, -1)` (`main.tex:260-263`). -/
theorem phaseRotMatrix_pi_eq_pauliZ : phaseRotMatrix Real.pi = Cslib.Quantum.pauliZ := by
  ext b c
  cases b <;> cases c <;>
    simp [phaseRotMatrix_apply, Cslib.Quantum.pauliZ_apply, Complex.exp_pi_mul_I]

/-- `R_z(π / 2)` is the `S` phase gate `diag(1, i)` (`main.tex:495`). -/
theorem phaseRotMatrix_pi_div_two_true_true :
    phaseRotMatrix (Real.pi / 2) true true = Complex.I := by
  rw [phaseRotMatrix_true_true]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- `R_z(-π / 2)` is `diag(1, -i)` (`main.tex:505`). -/
theorem phaseRotMatrix_neg_pi_div_two_true_true :
    phaseRotMatrix (-(Real.pi / 2)) true true = -Complex.I := by
  rw [phaseRotMatrix_true_true]
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

/-- `R_z(θ)` is unitary for every angle `θ : ℝ`. -/
theorem phaseRotMatrix_mem_unitaryGroup (θ : ℝ) :
    phaseRotMatrix θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [phaseRotMatrix_apply, ← Complex.exp_conj, ← Complex.exp_add]

/-- The uniform averaging matrix `A` with every entry equal to `1 / |ι|` (`main.tex:290-295`). -/
noncomputable def avgMatrix (ι : Type*) [Fintype ι] : Matrix ι ι ℂ :=
  Matrix.of fun _ _ => ((Fintype.card ι : ℂ))⁻¹

theorem avgMatrix_apply {ι : Type*} [Fintype ι] (i j : ι) :
    avgMatrix ι i j = ((Fintype.card ι : ℂ))⁻¹ := by rfl

/-- The inversion-about-the-mean matrix `2 A - I` (`main.tex:288-295`). -/
noncomputable def inversionAboutMeanMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ :=
  (2 : ℂ) • avgMatrix ι - 1

theorem inversionAboutMeanMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    inversionAboutMeanMatrix ι i j =
      (2 : ℂ) / (Fintype.card ι : ℂ) - if i = j then 1 else 0 := by
  simp [inversionAboutMeanMatrix, avgMatrix, Matrix.one_apply, div_eq_mul_inv]

/-- On `Fin N`, `2A - I` coincides with `PaperLib`'s `Matrix.groverMatrix N ℂ`. -/
theorem inversionAboutMeanMatrix_fin_eq_groverMatrix (N : ℕ) :
    inversionAboutMeanMatrix (Fin N) = Matrix.groverMatrix N ℂ := by
  ext i j
  simp [inversionAboutMeanMatrix_apply, Matrix.groverMatrix_apply]

/-- `2 A - I` is Hermitian on any finite basis. -/
theorem inversionAboutMeanMatrix_isHermitian (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (inversionAboutMeanMatrix ι).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.conjTranspose_apply, inversionAboutMeanMatrix_apply]
  · simp [Matrix.conjTranspose_apply, inversionAboutMeanMatrix_apply, h, Ne.symm h]

/-- `2 A - I` is involutive on any nonempty finite basis: `(2A - I)² = I`. -/
theorem inversionAboutMeanMatrix_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    inversionAboutMeanMatrix ι * inversionAboutMeanMatrix ι = 1 := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : ι,
      inversionAboutMeanMatrix ι i k * inversionAboutMeanMatrix ι k j =
        (2 / (Fintype.card ι : ℂ)) ^ 2 -
          (if i = k then (2 : ℂ) / (Fintype.card ι : ℂ) else 0) -
          (if k = j then (2 : ℂ) / (Fintype.card ι : ℂ) else 0) +
          (if i = k ∧ k = j then 1 else 0) := by
    intro k
    simp only [inversionAboutMeanMatrix_apply]
    by_cases hik : i = k
    · subst hik
      by_cases hkj : i = j <;> simp [hkj] <;> ring
    · by_cases hkj : k = j
      · subst hkj
        simp [hik]
        ring
      · simp [hik, hkj]
        ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have h1 : ∑ k : ι, (if i = k then (2 : ℂ) / (Fintype.card ι : ℂ) else 0) =
      2 / (Fintype.card ι : ℂ) := by
    simp
  have h2 : ∑ k : ι, (if k = j then (2 : ℂ) / (Fintype.card ι : ℂ) else 0) =
      2 / (Fintype.card ι : ℂ) := by
    simp
  have h3 : ∑ k : ι, (if i = k ∧ k = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Ne.symm hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ite_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h
      · exact absurd (h.1.trans h.2) hij
      · rfl
  rw [h1, h2, h3]
  field_simp [hcard]
  ring

/-- `2 A - I` is unitary on any nonempty finite basis. -/
theorem inversionAboutMeanMatrix_mem_unitaryGroup (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    inversionAboutMeanMatrix ι ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    inversionAboutMeanMatrix_isHermitian ι]
  exact inversionAboutMeanMatrix_mul_self ι

/-- The inversion-about-the-mean operator `2 A - I` acting on `EuclideanSpace ℂ ι`
(`main.tex:288, 509, 556`). -/
noncomputable def inversionAboutMean (ι : Type*) [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 (inversionAboutMeanMatrix ι *ᵥ ψ.ofLp)
  map_add' ψ φ := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c ψ := by
    ext i
    simp [Matrix.mulVec_smul]

/-- Entrywise formula for inversion about the mean:
`((2A - I) ψ)_p = 2 · (|ι|⁻¹ ∑_q ψ_q) - ψ_p`. -/
theorem inversionAboutMean_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (p : ι) :
    (inversionAboutMean ι ψ).ofLp p =
      2 * (((Fintype.card ι : ℂ))⁻¹ * ∑ q : ι, ψ.ofLp q) - ψ.ofLp p := by
  change (inversionAboutMeanMatrix ι *ᵥ ψ.ofLp) p = _
  simp only [Matrix.mulVec, dotProduct, inversionAboutMeanMatrix_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [← Finset.mul_sum]
  ring

/-- Inversion about the mean preserves vector norms on any nonempty finite basis. -/
theorem norm_inversionAboutMean {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ψ : EuclideanSpace ℂ ι) :
    ‖inversionAboutMean ι ψ‖ = ‖ψ‖ := by
  let U : Matrix.unitaryGroup ι ℂ :=
    ⟨inversionAboutMeanMatrix ι, inversionAboutMeanMatrix_mem_unitaryGroup ι⟩
  have hU : inversionAboutMean ι ψ = Cslib.Quantum.unitaryEquiv U ψ := by
    ext p
    rfl
  rw [hU]
  exact (Cslib.Quantum.unitaryEquiv U).norm_map ψ

/-- Controlled phase oracle `U_{f, θ} = ∑_{f(x)=1} |x⟩⟨x| ⊗ R_z(θ) + ∑_{f(x)=0} |x⟩⟨x| ⊗ I`
on input register `ι` and ancilla `y : Bool` (`main.tex:260, 495, 553`). -/
noncomputable def phaseOracleOp {ι : Type*} (f : ι → Bool) (θ : ℝ) :
    EuclideanSpace ℂ (ι × Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι × Bool) where
  toFun ψ := WithLp.toLp 2 fun p =>
    (if f p.1 && p.2 then Complex.exp (↑θ * Complex.I) else 1) * ψ.ofLp p
  map_add' ψ φ := by
    ext p
    simp [mul_add]
  map_smul' c ψ := by
    ext p
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem phaseOracleOp_apply {ι : Type*} (f : ι → Bool) (θ : ℝ)
    (ψ : EuclideanSpace ℂ (ι × Bool)) (p : ι × Bool) :
    (phaseOracleOp f θ ψ).ofLp p =
      (if f p.1 && p.2 then Complex.exp (↑θ * Complex.I) else 1) * ψ.ofLp p := by rfl

/-- The controlled phase oracle `U_{f, θ}` preserves norms. -/
theorem norm_phaseOracleOp {ι : Type*} [Fintype ι] (f : ι → Bool) (θ : ℝ)
    (ψ : EuclideanSpace ℂ (ι × Bool)) :
    ‖phaseOracleOp f θ ψ‖ = ‖ψ‖ := by
  have hsq : ‖phaseOracleOp f θ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [phaseOracleOp_apply, norm_mul]
    split_ifs
    · rw [Complex.norm_exp_ofReal_mul_I, one_mul]
    · simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Two-qubit controlled phase rotation `CR(θ) = I ⊗ |0⟩⟨0| + R_z(θ) ⊗ |1⟩⟨1|`
(`main.tex:506`). -/
noncomputable def ctrlPhaseRot (θ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun p => if p.1 && p.2 then Complex.exp (↑θ * Complex.I) else 1

theorem ctrlPhaseRot_apply (θ : ℝ) (p q : Bool × Bool) :
    ctrlPhaseRot θ p q =
      if p = q then (if p.1 && p.2 then Complex.exp (↑θ * Complex.I) else 1) else 0 := by
  by_cases h : p = q
  · subst h
    simp [ctrlPhaseRot]
  · simp [ctrlPhaseRot, h]

theorem norm_ctrlPhaseRot_diag (θ : ℝ) (p : Bool × Bool) :
    ‖ctrlPhaseRot θ p p‖ = 1 := by
  simp only [ctrlPhaseRot_apply, ite_true]
  split_ifs
  · exact Complex.norm_exp_ofReal_mul_I θ
  · exact norm_one

/-- `CR(θ)` is unitary for every angle `θ : ℝ`. -/
theorem ctrlPhaseRot_mem_unitaryGroup (θ : ℝ) :
    ctrlPhaseRot θ ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [ctrlPhaseRot_apply, ← Complex.exp_conj, ← Complex.exp_add]

/-- Multi-controlled phase rotation
`MCR(θ) = |target⟩⟨target| ⊗ R_z(θ) + ∑_{x ≠ target} |x⟩⟨x| ⊗ I` (`main.tex:532-533, 555`). -/
noncomputable def multiCtrlPhaseRot {ι : Type*} [DecidableEq ι] (target : ι) (θ : ℝ) :
    EuclideanSpace ℂ (ι × Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι × Bool) :=
  phaseOracleOp (fun x => decide (x = target)) θ

theorem multiCtrlPhaseRot_apply {ι : Type*} [DecidableEq ι] (target : ι) (θ : ℝ)
    (ψ : EuclideanSpace ℂ (ι × Bool)) (p : ι × Bool) :
    (multiCtrlPhaseRot target θ ψ).ofLp p =
      (if p.1 = target ∧ p.2 = true then Complex.exp (↑θ * Complex.I) else 1) * ψ.ofLp p := by
  simp [multiCtrlPhaseRot, phaseOracleOp_apply]

/-- `MCR(θ)` preserves norms. -/
theorem norm_multiCtrlPhaseRot {ι : Type*} [Fintype ι] [DecidableEq ι] (target : ι) (θ : ℝ)
    (ψ : EuclideanSpace ℂ (ι × Bool)) :
    ‖multiCtrlPhaseRot target θ ψ‖ = ‖ψ‖ :=
  norm_phaseOracleOp _ _ _

/-- The uniform superposition `|ι|^{-1/2} ∑_{x ∈ ι} |x⟩` on a finite basis `ι`. -/
noncomputable def uniformState (ι : Type*) [Fintype ι] : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun _ => (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)

theorem uniformState_apply {ι : Type*} [Fintype ι] (p : ι) :
    (uniformState ι).ofLp p = (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by rfl

/-- The uniform superposition on any nonempty finite basis is a unit vector. -/
theorem norm_uniformState (ι : Type*) [Fintype ι] [Nonempty ι] :
    ‖uniformState ι‖ = 1 := by
  have hsq : ‖uniformState ι‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hpos]
  nlinarith [norm_nonneg (uniformState ι)]

/-- Applying `H^{⊗ k}` (via `Cslib.Quantum.hadamardTransform`) to the ground state `|0…0⟩`
produces the uniform superposition `uniformState (Fin k → Bool)` (`main.tex:275-280, 499, 552`). -/
theorem hadamardTransform_ket_zero_eq_uniformState (k : ℕ) :
    hadamardTransform (Equiv.prodPUnit (Fin k → Bool)).symm
        (ket (fun _ : Fin k => false)) = uniformState (Fin k → Bool) := by
  ext p
  rw [hadamardTransform_ket, uniformState_apply]
  simp only [Equiv.prodPUnit_symm_apply, ite_true, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool]
  have hdot : (fun _ : Fin k => false) ⬝ᵥ p = false := by
    change (∑ x : Fin k, (0 : Bool) * p x) = (0 : Bool)
    simp
  rw [hdot, Cslib.BitString.signVal_false]
  push_cast
  ring

/-! ### Evaluation Metrics (Section 5, `main.tex:592-763`) -/

/-- Marking factor `M = (w - w₀) / (w + w₀)` (`main.tex:596`, Eq. `\eqref{eq: marking factor}`). -/
noncomputable def markingFactor (w w₀ : ℝ) : ℝ :=
  (w - w₀) / (w + w₀)

theorem markingFactor_eq (w w₀ : ℝ) : markingFactor w w₀ = (w - w₀) / (w + w₀) := by rfl

theorem markingFactor_eq_zero_iff {w w₀ : ℝ} (hsum : w + w₀ ≠ 0) :
    markingFactor w w₀ = 0 ↔ w = w₀ := by
  simp [markingFactor, div_eq_zero_iff, sub_eq_zero, hsum]

theorem markingFactor_pos_iff {w w₀ : ℝ} (hsum : 0 < w + w₀) :
    0 < markingFactor w w₀ ↔ w₀ < w := by
  simp [markingFactor, div_pos_iff_of_pos_right hsum, sub_pos]

theorem markingFactor_neg_iff {w w₀ : ℝ} (hsum : 0 < w + w₀) :
    markingFactor w w₀ < 0 ↔ w < w₀ := by
  simp [markingFactor, div_neg_iff, hsum.not_gt, hsum, sub_neg]

theorem markingFactor_nonneg_iff {w w₀ : ℝ} (hsum : 0 < w + w₀) :
    0 ≤ markingFactor w w₀ ↔ w₀ ≤ w := by
  simp [markingFactor, div_nonneg_iff, hsum.le, hsum.not_ge, sub_nonneg]

/-- The marking factor lies in `[-1, 1]` for nonnegative `w, w₀` with `w + w₀ > 0`. -/
theorem markingFactor_mem_Icc {w w₀ : ℝ} (hw : 0 ≤ w) (hw₀ : 0 ≤ w₀) (hsum : 0 < w + w₀) :
    markingFactor w w₀ ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · rw [markingFactor, le_div_iff₀ hsum]
    linarith
  · rw [markingFactor, div_le_iff₀ hsum]
    linarith

/-- Scale invariance of the marking factor: multiplying counts by any `c > 0` leaves `M`
unchanged, so exact Born probabilities and expected counts yield identical marking factors. -/
theorem markingFactor_mul_left {c : ℝ} (hc : c ≠ 0) (w w₀ : ℝ) :
    markingFactor (c * w) (c * w₀) = markingFactor w w₀ := by
  simp only [markingFactor, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hc]

/-- Relative winning margin `W = (c - c') / c'` (`main.tex:688`,
Eq. `\eqref{eq: winning margin}`). -/
noncomputable def winningMargin (c c' : ℝ) : ℝ :=
  (c - c') / c'

theorem winningMargin_eq (c c' : ℝ) : winningMargin c c' = (c - c') / c' := by rfl

theorem winningMargin_pos_iff {c c' : ℝ} (hc' : 0 < c') :
    0 < winningMargin c c' ↔ c' < c := by
  simp [winningMargin, div_pos_iff_of_pos_right hc', sub_pos]

theorem winningMargin_eq_zero_iff {c c' : ℝ} (hc' : c' ≠ 0) :
    winningMargin c c' = 0 ↔ c = c' := by
  simp [winningMargin, div_eq_zero_iff, sub_eq_zero, hc']

/-- Scale invariance of the relative winning margin. -/
theorem winningMargin_mul_left {s : ℝ} (hs : s ≠ 0) (c c' : ℝ) :
    winningMargin (s * c) (s * c') = winningMargin c c' := by
  simp only [winningMargin, ← mul_sub, mul_div_mul_left _ _ hs]

/-- Worst-case distinguishability `D = min_{i > 0} m_i - M₀` over `K ≥ 1` positive-winner
scenarios (`main.tex:750`). -/
noncomputable def worstCaseDistinguishability {K : ℕ} (hK : 0 < K)
    (mPos : Fin K → ℝ) (M₀ : ℝ) : ℝ :=
  (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) mPos) - M₀

theorem worstCaseDistinguishability_eq {K : ℕ} (hK : 0 < K) (mPos : Fin K → ℝ) (M₀ : ℝ) :
    worstCaseDistinguishability hK mPos M₀ =
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) mPos) - M₀ :=
  by rfl

theorem worstCaseDistinguishability_pos_iff {K : ℕ} (hK : 0 < K) (mPos : Fin K → ℝ) (M₀ : ℝ) :
    0 < worstCaseDistinguishability hK mPos M₀ ↔ ∀ i : Fin K, M₀ < mPos i := by
  simp [worstCaseDistinguishability, sub_pos, Finset.lt_inf'_iff]

/-- Average-case distinguishability `d = (∏_{i = 1}^K (M̄_i - M̄₀))^{1/K}` (`main.tex:758`). -/
noncomputable def averageCaseDistinguishability {K : ℕ} (Mbar : Fin K → ℝ) (Mbar₀ : ℝ) : ℝ :=
  (∏ i : Fin K, (Mbar i - Mbar₀)) ^ ((K : ℝ)⁻¹)

theorem averageCaseDistinguishability_eq {K : ℕ} (Mbar : Fin K → ℝ) (Mbar₀ : ℝ) :
    averageCaseDistinguishability Mbar Mbar₀ = (∏ i : Fin K, (Mbar i - Mbar₀)) ^ ((K : ℝ)⁻¹) :=
  by rfl

theorem averageCaseDistinguishability_pos {K : ℕ} {Mbar : Fin K → ℝ} {Mbar₀ : ℝ}
    (h : ∀ i : Fin K, Mbar₀ < Mbar i) :
    0 < averageCaseDistinguishability Mbar Mbar₀ := by
  unfold averageCaseDistinguishability
  apply Real.rpow_pos_of_pos
  exact Finset.prod_pos fun i _ => sub_pos.mpr (h i)

/-- Relative distinguishability `D / |M̄₀|` or `d / |M̄₀|` (`main.tex:774, 795`). -/
noncomputable def relDistinguishability (D Mbar₀ : ℝ) : ℝ :=
  D / |Mbar₀|

theorem relDistinguishability_eq (D Mbar₀ : ℝ) :
    relDistinguishability D Mbar₀ = D / |Mbar₀| := by rfl

theorem relDistinguishability_pos {D Mbar₀ : ℝ} (hD : 0 < D) (hM : Mbar₀ ≠ 0) :
    0 < relDistinguishability D Mbar₀ :=
  div_pos hD (abs_pos.mpr hM)

/-! ### Shared Bit-String Counting and Ancilla Marginal Probability Helpers -/

/-- The all-ones `n`-bit string `1…1` (`main.tex:533, 555`). -/
def allOnes (n : ℕ) : Fin n → Bool := Function.const (Fin n) true

@[simp] theorem allOnes_apply (n : ℕ) (i : Fin n) : allOnes n i = true := by rfl

/-- Number of winning inputs `m = |{x ∈ {0,1}^n : f(x) = 1}|`. -/
def winCount {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  #(Finset.univ.filter fun x => f x = true)

theorem winCount_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    winCount f = #(Finset.univ.filter fun x => f x = true) := by rfl

/-- Winning fraction `λ = winCount f / 2^n ∈ [0, 1]`. -/
noncomputable def winFrac {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (winCount f : ℝ) / ((2 ^ n : ℕ) : ℝ)

theorem winFrac_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    winFrac f = (winCount f : ℝ) / ((2 ^ n : ℕ) : ℝ) := by rfl

theorem winCount_le {n : ℕ} (f : (Fin n → Bool) → Bool) : winCount f ≤ 2 ^ n := by
  calc
    winCount f ≤ #(Finset.univ : Finset (Fin n → Bool)) := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp [Fintype.card_fin, Fintype.card_bool]

theorem winCount_eq_zero_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    winCount f = 0 ↔ ∀ x : Fin n → Bool, f x = false := by
  simp [winCount, Finset.filter_eq_empty_iff]

theorem winCount_pos_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 < winCount f ↔ ∃ x : Fin n → Bool, f x = true := by
  simp [winCount, Finset.card_pos, Finset.filter_nonempty_iff]

theorem winCount_eq_pow_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    winCount f = 2 ^ n ↔ ∀ x : Fin n → Bool, f x = true := by
  have huniv : #(Finset.univ : Finset (Fin n → Bool)) = 2 ^ n := by
    simp [Fintype.card_fin, Fintype.card_bool]
  rw [winCount, ← huniv, Finset.card_filter_eq_iff]
  simp

theorem winCount_lt_pow_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    winCount f < 2 ^ n ↔ ∃ x : Fin n → Bool, f x = false := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hall : ∀ x : Fin n → Bool, f x = true := fun x => Bool.eq_true_of_not_eq_false (hno x)
    have heq := (winCount_eq_pow_iff f).mpr hall
    omega
  · intro ⟨x, hx⟩
    have hne : winCount f ≠ 2 ^ n := by
      intro heq
      have ht := (winCount_eq_pow_iff f).mp heq x
      rw [hx] at ht
      cases ht
    have hle := winCount_le f
    omega

theorem winFrac_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) : 0 ≤ winFrac f := by
  unfold winFrac
  positivity

theorem winFrac_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) : winFrac f ≤ 1 := by
  unfold winFrac
  rw [div_le_one (by positivity)]
  exact_mod_cast winCount_le f

theorem winFrac_pos_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 < winFrac f ↔ ∃ x : Fin n → Bool, f x = true := by
  rw [winFrac, div_pos_iff_of_pos_right (by positivity), Nat.cast_pos, winCount_pos_iff]

theorem winFrac_lt_one_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    winFrac f < 1 ↔ ∃ x : Fin n → Bool, f x = false := by
  rw [winFrac, div_lt_one (by positivity), ← winCount_lt_pow_iff]
  exact Nat.cast_lt

theorem winFrac_eq_zero_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    winFrac f = 0 ↔ ∀ x : Fin n → Bool, f x = false := by
  rw [winFrac, div_eq_zero_iff]
  simp [winCount_eq_zero_iff]

theorem winFrac_eq_one_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    winFrac f = 1 ↔ ∀ x : Fin n → Bool, f x = true := by
  have hpos : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  rw [winFrac, div_eq_one_iff_eq hpos, Nat.cast_inj, winCount_eq_pow_iff]

/-- Evaluating a sum over `{0, 1}^n` of a two-valued function depending only on `f x`. -/
theorem sum_if_win {n : ℕ} (f : (Fin n → Bool) → Bool) (a b : ℂ) :
    ∑ x : Fin n → Bool, (if f x then a else b) =
      (winCount f : ℂ) * a + (((2 ^ n - winCount f : ℕ) : ℂ)) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hT : #(Finset.univ.filter fun x : Fin n → Bool => f x = true) = winCount f := rfl
  have hF : #(Finset.univ.filter fun x : Fin n → Bool => ¬ f x = true) = 2 ^ n - winCount f := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Bool))) (p := fun x => f x = true)
    have huniv : #(Finset.univ : Finset (Fin n → Bool)) = 2 ^ n := by
      simp [Fintype.card_fin, Fintype.card_bool]
    rw [hT, huniv] at hsplit
    omega
  rw [hT, hF]

/-- Marginal Born measurement probability on the main register `α`, summing over the ancilla qubit
`y : Bool` via `Cslib.Quantum.measureProb`. -/
noncomputable def ancillaMarginalProb {α : Type*} [DecidableEq α]
    (ψ : EuclideanSpace ℂ (α × Bool)) (a : α) : ℝ :=
  measureProb ψ {(a, false), (a, true)}

theorem ancillaMarginalProb_eq {α : Type*} [DecidableEq α]
    (ψ : EuclideanSpace ℂ (α × Bool)) (a : α) :
    ancillaMarginalProb ψ a = ‖ψ.ofLp (a, false)‖ ^ 2 + ‖ψ.ofLp (a, true)‖ ^ 2 := by
  unfold ancillaMarginalProb measureProb
  rw [Finset.sum_pair (by simp)]

theorem ancillaMarginalProb_nonneg {α : Type*} [DecidableEq α]
    (ψ : EuclideanSpace ℂ (α × Bool)) (a : α) :
    0 ≤ ancillaMarginalProb ψ a :=
  measureProb_nonneg ψ _

theorem sum_ancillaMarginalProb {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ (α × Bool)) :
    ∑ a : α, ancillaMarginalProb ψ a = ‖ψ‖ ^ 2 := by
  simp only [ancillaMarginalProb_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_bool]
  refine Finset.sum_congr rfl fun a _ => by ring

end Papers.arxiv_2506_03771
