module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sounak Bhowmik, Travis S. Humble, Himanshu
   Thapliyal, "Quantum Properties Trojans (QuPTs) for Attacking Quantum Neural Networks",
   arXiv:2507.08202, https://arxiv.org/abs/2507.08202. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08202.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Class-A QuPT: Unitary Noise-Injector Trojan and Depolarizing Noise Accumulation

This module formalizes Section IV-A (`main.tex:143-182`) and the depolarizing-channel Kraus
model of Section V-B (`main.tex:262, 287`) of Bhowmik, Humble, and Thapliyal,
*Quantum Properties Trojans (QuPTs) for Attacking Quantum Neural Networks* (`arXiv:2507.08202`).

## Main definitions

* `Papers.arxiv_2507_08202.classABlock` and `classAOperator`: unitary noise-injector pair
  `U† U` and depth-`d` product `∏ U_i† U_i` (`main.tex:144`).
* `Papers.arxiv_2507_08202.classACircuitBlock` and `classACircuit`: gate-level circuit
  realization `C ++ C†` and iterated blocks.
* `Papers.arxiv_2507_08202.classAFigure3bLayer` and `classAFigure3bCircuit`: concrete Fig. 3(b)
  attack circuit built from Hadamard, CNOT ring, Ising `XX`/`YY`/`ZZ`, and SWAP gates
  (`main.tex:153, 171`).
* `Papers.arxiv_2507_08202.noisyOp` and `noiseInjectorPerturbation`: noisy operator execution
  `Ũ = N_U ∘ U` and cumulative perturbation `δ` from Eq. (1) (`eqn: noise_injector`,
  `main.tex:145-149`).
* `Papers.arxiv_2507_08202.depolarizingChannel` and `depolarizingKraus`: `n`-qubit
  depolarizing CPTP channel with explicit Pauli-string Kraus operators (`main.tex:287`).
* `Papers.arxiv_2507_08202.noisyClassABlock` and `noisyClassA`: depolarizing-noise execution
  of a single `U† U` pair and a depth-`d` Class-A injector on density matrices.

## Main results

* `Papers.arxiv_2507_08202.classAOperator_eq_one`, `classACircuit_eval_eq_id`,
  `qnn_output_classA_noiseless`: exact noiseless stealthiness (`∏ U_i† U_i = I`).
* `Papers.arxiv_2507_08202.eqn_noise_injector`: exact operator identity
  `(N_{U†} U†)(N_U U) = U† U + δ = I + δ` (`main.tex:145-147`).
* `Papers.arxiv_2507_08202.depolarizingKraus_completeness` and `depolarizingKraus_action`:
  Pauli-string Kraus realization via `Cslib.Quantum.sum_pauliTwirl`.
* `Papers.arxiv_2507_08202.noisyClassA_eq`: `d` noisy `U_i† U_i` pairs yield
  `depolarizingChannel n (1 - (1 - p)^(2d)) ρ`.
* `Papers.arxiv_2507_08202.densityExpectation_noisyClassA_of_trace_zero` and
  `tendsto_norm_densityExpectation_noisyClassA`: traceless observables (including Pauli-`Z`)
  remain unchanged at `p = 0` and decay exponentially as `(1 - p)^(2d) → 0` for `0 < p ≤ 1`.
-/

public section

namespace Papers.arxiv_2507_08202

open Cslib.Quantum Matrix Finset Filter
open scoped Topology ComplexOrder

/-! ### Noiseless Class-A QuPT (`main.tex:144, 170`) -/

/-- A single Class-A noise-injector block `U† U` for a unitary operator `U` (`main.tex:144`). -/
noncomputable def classABlock {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  U⁻¹ * U

/-- Every noiseless `U† U` block equals the identity operator (`main.tex:144`). -/
@[simp]
theorem classABlock_eq_one {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    classABlock U = 1 :=
  inv_mul_cancel U

/-- Depth-`d` Class-A operator `∏_{i=1}^d (U_i† ∘ U_i)` (`main.tex:144`). -/
noncomputable def classAOperator {n : ℕ} (Us : List (unitaryGroup (Fin n → Bool) ℂ)) :
    unitaryGroup (Fin n → Bool) ℂ :=
  (Us.map classABlock).prod

/-- A depth-`d` composition of noiseless `U_i† U_i` pairs equals the identity (`main.tex:144`). -/
@[simp]
theorem classAOperator_eq_one {n : ℕ} (Us : List (unitaryGroup (Fin n → Bool) ℂ)) :
    classAOperator Us = 1 := by
  induction Us with
  | nil => simp [classAOperator]
  | cons U rest ih =>
    simp only [classAOperator, List.map_cons, List.prod_cons, classABlock_eq_one, one_mul]
    exact ih

/-- Gate-level Class-A circuit block `C ++ C†`. -/
noncomputable def classACircuitBlock {n : ℕ} (C : Circuit n) : Circuit n :=
  C ++ circuitDagger C

/-- Gate-level depth-`d` Class-A circuit concatenating `C_i ++ C_i†`. -/
noncomputable def classACircuit {n : ℕ} (Cs : List (Circuit n)) : Circuit n :=
  (Cs.map classACircuitBlock).flatten

/-- Matrix of a single Class-A circuit block is `1`. -/
@[simp]
theorem classACircuitBlock_matrix {n : ℕ} (C : Circuit n) :
    (classACircuitBlock C).matrix = 1 :=
  circuit_append_dagger_matrix C

/-- Matrix of a depth-`d` Class-A circuit is `1` (`main.tex:144, 170`). -/
@[simp]
theorem classACircuit_matrix_eq_one {n : ℕ} (Cs : List (Circuit n)) :
    (classACircuit Cs).matrix = 1 := by
  induction Cs with
  | nil => simp [classACircuit]
  | cons C rest ih =>
    simp only [classACircuit, List.map_cons, List.flatten_cons, Circuit.matrix_append,
      classACircuitBlock_matrix, mul_one]
    exact ih

/-- Noiseless Class-A circuit evaluation leaves every `n`-qubit state invariant. -/
@[simp]
theorem classACircuit_eval_eq_id {n : ℕ} (Cs : List (Circuit n)) (ψ : Qubits n) :
    (classACircuit Cs).eval ψ = ψ := by
  simp [Circuit.eval, unitaryEquiv_one]

/-- Noiseless stealthiness: inserting a Class-A QuPT leaves the QNN output unchanged
(`main.tex:151, 303`). -/
theorem qnn_output_classA_noiseless {n : ℕ} {Data Param : Type*} (q : QNN n Data Param)
    (Us : List (unitaryGroup (Fin n → Bool) ℂ)) (x : Data) (θ : Param) :
    q.outputWithTrojan (classAOperator Us) x θ = q.output x θ := by
  simp [classAOperator_eq_one]

/-- Gate-level noiseless stealthiness on a QNN. -/
theorem qnn_output_classACircuit_noiseless {n : ℕ} {Data Param : Type*} (q : QNN n Data Param)
    (Cs : List (Circuit n)) (x : Data) (θ : Param) :
    q.outputWithTrojan (classACircuit Cs).matrix x θ = q.output x θ := by
  simp [classACircuit_matrix_eq_one]

/-! ### Concrete Fig. 3(b) Class-A attack circuit (`main.tex:153, 171`) -/

/-- Embedding a single wire `i : Fin n` into `Fin 1 ↪ Fin n`. -/
def singleWireEmb {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Evaluation of `singleWireEmb i` on any `k : Fin 1`. -/
@[simp]
theorem singleWireEmb_apply {n : ℕ} (i : Fin n) (k : Fin 1) : singleWireEmb i k = i := by
  rfl

/-- Embedding two distinct wires `(i, j)` into `Fin 2 ↪ Fin n`. -/
def pairWireEmb {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨fun k ↦ if k = 0 then i else j, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab.symm hij
    · rfl⟩

/-- Evaluation of `pairWireEmb i j hij` on `0` and `1`. -/
@[simp]
theorem pairWireEmb_apply_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    pairWireEmb i j hij 0 = i := by
  rfl

/-- Evaluation of `pairWireEmb i j hij` on `1`. -/
@[simp]
theorem pairWireEmb_apply_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    pairWireEmb i j hij 1 = j := by
  rfl

/-- Ring-neighbor wire `(i + 1) mod n` for `n ≥ 2`, strictly distinct from `i`. -/
private def ringNext {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private theorem ringNext_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : i ≠ ringNext hn i := by
  intro h
  have hv : i.val = (i.val + 1) % n := congrArg Fin.val h
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv; omega

/-- A ring of a two-qubit gate `G` placed on `(i, (i + 1) mod n)` for `i ∈ Fin n`. -/
noncomputable def gateRing {n : ℕ} (hn : 2 ≤ n) (G : Gate 2) : Circuit n :=
  (List.finRange n).map fun i ↦
    PlacedGate.mk 2 G (pairWireEmb i (ringNext hn i) (ringNext_ne hn i))

/-- One layer of the Fig. 3(b) attack circuit `U_i`: Hadamard on every qubit followed by rings of
CNOT, Ising `XX(φ)`, `YY(ω)`, `ZZ(θ)`, and SWAP gates (`main.tex:153, 171`). -/
noncomputable def classAFigure3bLayer {n : ℕ} (hn : 2 ≤ n) (φ ω θ : ℝ) : Circuit n :=
  (List.finRange n).map (fun i ↦ PlacedGate.mk 1 Gate.hadamard (singleWireEmb i)) ++
    gateRing hn Gate.cnot ++
    gateRing hn (isingXXGate φ) ++
    gateRing hn (isingYYGate ω) ++
    gateRing hn (isingZZGate θ) ++
    gateRing hn swapGate

/-- Depth-`d` Fig. 3(b) attack circuit `U_i` built by repeating parameterized layers
(`d = 3`, `50` repetitions in `main.tex:153`). -/
noncomputable def classAFigure3bCircuit {n : ℕ} (hn : 2 ≤ n)
    (angles : List (ℝ × ℝ × ℝ)) : Circuit n :=
  (angles.map fun p ↦ classAFigure3bLayer hn p.1 p.2.1 p.2.2).flatten

/-- Any repetition of Fig. 3(b) Class-A `U_i† U_i` blocks acts as the identity in a noiseless
simulator (`main.tex:153, 170-171`). -/
theorem classAFigure3b_noiseless_stealth {n : ℕ} (hn : 2 ≤ n)
    (blocks : List (List (ℝ × ℝ × ℝ))) (ψ : Qubits n) :
    (classACircuit (blocks.map (classAFigure3bCircuit hn))).eval ψ = ψ :=
  classACircuit_eval_eq_id _ ψ

/-! ### Equation (1): Noisy operator formulation (`eqn: noise_injector`, `main.tex:145-149`) -/

/-- Noisy gate execution `Ũ = N_U ∘ U` (`main.tex:145-149`). -/
def noisyOp {ι : Type*} [Fintype ι] (N U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  N * U

/-- Cumulative error operator `δ = (N_{U†} U†)(N_U U) - I` for a noisy `U† U` block
(`eqn: noise_injector`, `main.tex:145-149`). -/
def noiseInjectorPerturbation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N_U N_Udag : Matrix ι ι ℂ) (U : unitaryGroup ι ℂ) : Matrix ι ι ℂ :=
  noisyOp N_Udag (U : Matrix ι ι ℂ)ᴴ * noisyOp N_U (U : Matrix ι ι ℂ) - 1

/-- **Equation (1) (`eqn: noise_injector`, `main.tex:145-147`)**:
`Ũ† ∘ Ũ = (N_{U†} ∘ U†) ∘ (N_U ∘ U) = U† U + δ = I + δ`. -/
theorem eqn_noise_injector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N_U N_Udag : Matrix ι ι ℂ) (U : unitaryGroup ι ℂ) :
    noisyOp N_Udag (U : Matrix ι ι ℂ)ᴴ * noisyOp N_U (U : Matrix ι ι ℂ) =
      (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) + noiseInjectorPerturbation N_U N_Udag U ∧
    (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) + noiseInjectorPerturbation N_U N_Udag U =
      1 + noiseInjectorPerturbation N_U N_Udag U := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [hU]
  refine ⟨?_, rfl⟩
  simp [noiseInjectorPerturbation]

/-- In the noiseless limit `N_U = I` and `N_{U†} = I`, the perturbation `δ` vanishes. -/
@[simp]
theorem noiseInjectorPerturbation_noiseless {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) :
    noiseInjectorPerturbation (1 : Matrix ι ι ℂ) 1 U = 0 := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  simp [noiseInjectorPerturbation, noisyOp, hU]

/-- Additive perturbation expansion: writing `N_U = I + ε₁` and `N_{U†} = I + ε₂`,
`δ = U† ε₁ U + ε₂ + ε₂ U† ε₁ U`. -/
theorem noiseInjectorPerturbation_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε₁ ε₂ : Matrix ι ι ℂ) (U : unitaryGroup ι ℂ) :
    noiseInjectorPerturbation (1 + ε₁) (1 + ε₂) U =
      (U : Matrix ι ι ℂ)ᴴ * ε₁ * (U : Matrix ι ι ℂ) + ε₂ +
        ε₂ * (U : Matrix ι ι ℂ)ᴴ * ε₁ * (U : Matrix ι ι ℂ) := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  simp only [noiseInjectorPerturbation, noisyOp, add_mul, mul_add, one_mul, Matrix.mul_assoc]
  rw [hU, mul_one]
  abel

/-! ### `n`-qubit depolarizing channel and Pauli-string Kraus operators (`main.tex:287`) -/

/-- The `n`-qubit depolarizing quantum channel with depolarizing probability `p`:
`𝒟_p(ρ) = (1 - p) ρ + (p / 2^n) Tr(ρ) I` (`main.tex:287`). -/
noncomputable def depolarizingChannel (n : ℕ) (p : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ +
    ((p / (2 ^ n : ℝ) : ℝ) : ℂ) • (ρ.trace • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))

/-- Explicit Pauli-string Kraus operators for the `n`-qubit depolarizing channel (`main.tex:287`):
`K_none = √(1 - p) I` and `K_{a,b} = √(p / 4^n) X^a Z^b`. -/
noncomputable def depolarizingKraus (n : ℕ) (p : ℝ) :
    Option ((Fin n → Bool) × (Fin n → Bool)) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | none => ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  | some (a, b) => ((Real.sqrt (p / (4 ^ n : ℝ)) : ℝ) : ℂ) • pauliString a b

/-- Completeness of the depolarizing Kraus operators (`∑_k K_k† K_k = I`) for `0 ≤ p ≤ 1`. -/
theorem depolarizingKraus_completeness (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ k : Option ((Fin n → Bool) × (Fin n → Bool)),
      (depolarizingKraus n p k)ᴴ * depolarizingKraus n p k = 1 := by
  rw [Fintype.sum_option]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hp4 : 0 ≤ p / (4 ^ n : ℝ) := by positivity
  have hnone : (depolarizingKraus n p none)ᴴ * depolarizingKraus n p none =
      ((1 - p : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    simp only [depolarizingKraus, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Complex.star_def,
      Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1p]
  have hsome : ∀ x : (Fin n → Bool) × (Fin n → Bool),
      (depolarizingKraus n p (some x))ᴴ * depolarizingKraus n p (some x) =
        ((p / (4 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rintro ⟨a, b⟩
    have hU : (pauliString a b)ᴴ * pauliString a b = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup a b)
    simp only [depolarizingKraus, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, hU]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp4]
  rw [hnone]
  simp_rw [hsome, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hcard : (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℂ) = ((4 ^ n : ℝ) : ℂ) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h4 : (2 ^ n * 2 ^ n : ℕ) = 4 ^ n := by
      rw [← mul_pow]; norm_num
    rw [h4]
    norm_cast
  rw [hcard]
  have hmul : ((4 ^ n : ℝ) : ℂ) * ((p / (4 ^ n : ℝ) : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (by positivity)]
  rw [hmul, ← add_smul]
  have hadd : ((1 - p : ℝ) : ℂ) + (p : ℂ) = 1 := by
    rw [← Complex.ofReal_add]; norm_num
  rw [hadd, one_smul]

/-- Kraus operator representation of the `n`-qubit depolarizing channel via
`Cslib.Quantum.sum_pauliTwirl` (`main.tex:287`). -/
theorem depolarizingKraus_action (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∑ k : Option ((Fin n → Bool) × (Fin n → Bool)),
      depolarizingKraus n p k * ρ * (depolarizingKraus n p k)ᴴ =
      depolarizingChannel n p ρ := by
  rw [Fintype.sum_option]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hp4 : 0 ≤ p / (4 ^ n : ℝ) := by positivity
  have hnone : depolarizingKraus n p none * ρ * (depolarizingKraus n p none)ᴴ =
      ((1 - p : ℝ) : ℂ) • ρ := by
    simp only [depolarizingKraus, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, Complex.star_def,
      Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1p]
  have hsome : ∀ x : (Fin n → Bool) × (Fin n → Bool),
      depolarizingKraus n p (some x) * ρ * (depolarizingKraus n p (some x))ᴴ =
        ((p / (4 ^ n : ℝ) : ℝ) : ℂ) • (pauliString x.1 x.2 * ρ * (pauliString x.1 x.2)ᴴ) := by
    rintro ⟨a, b⟩
    simp only [depolarizingKraus, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp4]
  rw [hnone]
  simp_rw [hsome, ← Finset.smul_sum]
  rw [Fintype.sum_prod_type, sum_pauliTwirl, Fintype.card_fin, smul_smul]
  have hcoeff : ((p / (4 ^ n : ℝ) : ℝ) : ℂ) * ((2 : ℂ) ^ n * ρ.trace) =
      ((p / (2 ^ n : ℝ) : ℝ) : ℂ) * ρ.trace := by
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hreal : p / (4 ^ n : ℝ) * (2 : ℝ) ^ n = p / (2 ^ n : ℝ) := by
      rw [h4, div_mul_eq_div_div, div_mul_cancel₀ _ h2ne]
    calc
      ((p / (4 ^ n : ℝ) : ℝ) : ℂ) * ((2 : ℂ) ^ n * ρ.trace)
          = (((p / (4 ^ n : ℝ) * (2 : ℝ) ^ n : ℝ) : ℂ)) * ρ.trace := by
            push_cast; ring
      _ = ((p / (2 ^ n : ℝ) : ℝ) : ℂ) * ρ.trace := by rw [hreal]
  rw [depolarizingChannel, smul_smul, hcoeff]

/-- At `p = 0` (ideal simulator), the depolarizing channel is the identity. -/
@[simp]
theorem depolarizingChannel_zero (n : ℕ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    depolarizingChannel n 0 ρ = ρ := by
  simp [depolarizingChannel]

/-- Trace preservation of the depolarizing channel: `Tr(𝒟_p(ρ)) = Tr(ρ)`. -/
@[simp]
theorem trace_depolarizingChannel (n : ℕ) (p : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (depolarizingChannel n p ρ).trace = ρ.trace := by
  simp only [depolarizingChannel, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hmul : ((p / (2 ^ n : ℝ) : ℝ) : ℂ) * (ρ.trace * ((2 ^ n : ℕ) : ℂ)) = (p : ℂ) * ρ.trace := by
    calc
      ((p / (2 ^ n : ℝ) : ℝ) : ℂ) * (ρ.trace * ((2 ^ n : ℕ) : ℂ))
          = (((p / (2 ^ n : ℝ) * (2 ^ n : ℝ) : ℝ) : ℂ)) * ρ.trace := by
            push_cast; ring
      _ = (p : ℂ) * ρ.trace := by rw [div_mul_cancel₀ _ h2ne]
  rw [hmul, ← add_mul]
  have h1 : ((1 - p : ℝ) : ℂ) + (p : ℂ) = 1 := by
    rw [← Complex.ofReal_add]; norm_num
  rw [h1, one_mul]

/-- The depolarizing channel maps density matrices to density matrices for `0 ≤ p ≤ 1`. -/
theorem isDensityMatrix_depolarizingChannel (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolarizingChannel n p ρ) := by
  refine ⟨?_, ?_⟩
  · rw [depolarizingChannel, hρ.trace_eq_one, one_smul]
    have h1 : (((1 - p : ℝ) : ℂ) • ρ).PosSemidef := by
      have hreal : (1 - p : ℝ) • ρ = ((1 - p : ℝ) : ℂ) • ρ := by
        ext i j; simp [Complex.real_smul]
      rw [← hreal]
      exact Matrix.PosSemidef.smul (α := ℝ) hρ.posSemidef (sub_nonneg.mpr hp1)
    have h2 : (((p / (2 ^ n : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).PosSemidef := by
      have hreal : (p / (2 ^ n : ℝ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          ((p / (2 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [← hreal]
      exact Matrix.PosSemidef.smul (α := ℝ) Matrix.PosSemidef.one (by positivity)
    exact h1.add h2
  · rw [trace_depolarizingChannel, hρ.trace_eq_one]

/-- Unitary equivariance of the depolarizing channel:
`𝒟_p(U ρ U†) = U 𝒟_p(ρ) U†`. -/
theorem depolarizingChannel_conj_unitary (n : ℕ) (p : ℝ)
    (U : unitaryGroup (Fin n → Bool) ℂ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    depolarizingChannel n p ((U : Matrix _ _ ℂ) * ρ * (U : Matrix _ _ ℂ)ᴴ) =
      (U : Matrix _ _ ℂ) * depolarizingChannel n p ρ * (U : Matrix _ _ ℂ)ᴴ := by
  have hU : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hU' : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have htr : ((U : Matrix _ _ ℂ) * ρ * (U : Matrix _ _ ℂ)ᴴ).trace = ρ.trace := by
    rw [Matrix.trace_mul_cycle, hU', one_mul]
  simp only [depolarizingChannel, htr, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, hU]

/-- Composition law of depolarizing channels:
`𝒟_q(𝒟_p(ρ)) = 𝒟_{1 - (1 - p)(1 - q)}(ρ)`. -/
theorem depolarizingChannel_comp (n : ℕ) (p q : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    depolarizingChannel n q (depolarizingChannel n p ρ) =
      depolarizingChannel n (1 - (1 - p) * (1 - q)) ρ := by
  rw [depolarizingChannel, trace_depolarizingChannel, depolarizingChannel, depolarizingChannel]
  simp only [smul_add, smul_smul, add_assoc]
  congr 1
  · congr 1; push_cast; ring
  · rw [← add_smul]
    congr 1
    push_cast
    ring

/-! ### Noisy Class-A block and depth-`d` depolarizing degradation (`main.tex:145-151, 287`) -/

/-- Noisy execution of one Class-A `U† U` block under depolarizing noise of rate `p`:
apply `U`, depolarize with `p`, apply `U†`, depolarize with `p`. -/
noncomputable def noisyClassABlock (n : ℕ) (p : ℝ) (U : unitaryGroup (Fin n → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  depolarizingChannel n p
    ((U : Matrix _ _ ℂ)ᴴ *
      depolarizingChannel n p ((U : Matrix _ _ ℂ) * ρ * (U : Matrix _ _ ℂ)ᴴ) *
      (U : Matrix _ _ ℂ))

/-- A single noisy `U† U` block cancels the unitary `U` and accumulates depolarizing error
`1 - (1 - p)²`, realizing `I + δ` on density matrices (`eqn: noise_injector`, `main.tex:145`). -/
theorem noisyClassABlock_eq (n : ℕ) (p : ℝ) (U : unitaryGroup (Fin n → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    noisyClassABlock n p U ρ = depolarizingChannel n (1 - (1 - p) ^ 2) ρ := by
  have hU' : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [noisyClassABlock, depolarizingChannel_conj_unitary]
  have hcancel : (U : Matrix _ _ ℂ)ᴴ *
      ((U : Matrix _ _ ℂ) * depolarizingChannel n p ρ * (U : Matrix _ _ ℂ)ᴴ) *
      (U : Matrix _ _ ℂ) = depolarizingChannel n p ρ := by
    calc
      (U : Matrix _ _ ℂ)ᴴ *
          ((U : Matrix _ _ ℂ) * depolarizingChannel n p ρ * (U : Matrix _ _ ℂ)ᴴ) *
          (U : Matrix _ _ ℂ)
          = ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * depolarizingChannel n p ρ *
              ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) := by
            simp only [Matrix.mul_assoc]
      _ = depolarizingChannel n p ρ := by rw [hU', one_mul, mul_one]
  rw [hcancel, depolarizingChannel_comp, sq]

/-- Depth-`d` noisy Class-A injector executing a list `Us` of noisy `U_i† U_i` pairs. -/
noncomputable def noisyClassA (n : ℕ) (p : ℝ) :
    List (unitaryGroup (Fin n → Bool) ℂ) →
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ →
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [], ρ => ρ
  | U :: rest, ρ => noisyClassA n p rest (noisyClassABlock n p U ρ)

/-- Depth-`d` noisy Class-A execution yields depolarizing rate `1 - (1 - p)^(2d)`. -/
theorem noisyClassA_eq (n : ℕ) (p : ℝ) (Us : List (unitaryGroup (Fin n → Bool) ℂ))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    noisyClassA n p Us ρ = depolarizingChannel n (1 - (1 - p) ^ (2 * Us.length)) ρ := by
  induction Us generalizing ρ with
  | nil => simp [noisyClassA]
  | cons U rest ih =>
    rw [noisyClassA, noisyClassABlock_eq, ih, depolarizingChannel_comp, List.length_cons]
    congr 2
    have hexp : (1 - p) ^ 2 * (1 - p) ^ (2 * rest.length) =
        (1 - p) ^ (2 * (rest.length + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    linarith

/-- The noisy Class-A injector preserves valid density matrices for `0 ≤ p ≤ 1`. -/
theorem isDensityMatrix_noisyClassA (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Us : List (unitaryGroup (Fin n → Bool) ℂ))
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (noisyClassA n p Us ρ) := by
  rw [noisyClassA_eq]
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hpow0 : 0 ≤ (1 - p) ^ (2 * Us.length) := pow_nonneg h1p0 _
  have hpow1 : (1 - p) ^ (2 * Us.length) ≤ 1 := pow_le_one₀ h1p0 h1p1
  exact isDensityMatrix_depolarizingChannel n (sub_nonneg.mpr hpow1) (by linarith) hρ

/-- Observable expectation scaling under a depth-`d` noisy Class-A injector: for any traceless
observable `M` (`Tr(M) = 0`, such as Pauli-`Z`), `Tr(M ℰ_A^{(d)}(ρ)) = (1 - p)^(2d) Tr(M ρ)`. -/
theorem densityExpectation_noisyClassA_of_trace_zero (n : ℕ) (p : ℝ)
    (Us : List (unitaryGroup (Fin n → Bool) ℂ))
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.trace = 0)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    densityExpectation M (noisyClassA n p Us ρ) =
      (((1 - p) ^ (2 * Us.length) : ℝ) : ℂ) * densityExpectation M ρ := by
  rw [noisyClassA_eq, depolarizingChannel, densityExpectation_add, densityExpectation_smul,
    densityExpectation_smul, densityExpectation_smul, densityExpectation_one, hM]
  simp

/-- Specialized to Pauli-`Z` on wire `i` (`main.tex:114, 278`): the expectation value shrinks by
`(1 - p)^(2d)`. -/
theorem densityExpectation_noisyClassA_wirePauliZ (n : ℕ) (i : Fin n) (p : ℝ)
    (Us : List (unitaryGroup (Fin n → Bool) ℂ))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    densityExpectation (wirePauliZ n i) (noisyClassA n p Us ρ) =
      (((1 - p) ^ (2 * Us.length) : ℝ) : ℂ) * densityExpectation (wirePauliZ n i) ρ :=
  densityExpectation_noisyClassA_of_trace_zero n p Us (trace_wirePauliZ n i) ρ

/-- In an ideal simulator (`p = 0`), even a noisy Class-A channel has zero impact on observable
expectations (`main.tex:151, 303`). -/
theorem densityExpectation_noisyClassA_ideal (n : ℕ)
    (Us : List (unitaryGroup (Fin n → Bool) ℂ))
    (M ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    densityExpectation M (noisyClassA n 0 Us ρ) = densityExpectation M ρ := by
  simp [noisyClassA_eq]

/-- Under strictly positive depolarizing noise `0 < p ≤ 1` and nonempty Class-A depth `Us ≠ []`,
any nonzero traceless observable expectation strictly decreases in magnitude. -/
theorem norm_densityExpectation_noisyClassA_lt (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Us : List (unitaryGroup (Fin n → Bool) ℂ)} (hUs : Us ≠ [])
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.trace = 0)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hexp : densityExpectation M ρ ≠ 0) :
    ‖densityExpectation M (noisyClassA n p Us ρ)‖ < ‖densityExpectation M ρ‖ := by
  rw [densityExpectation_noisyClassA_of_trace_zero n p Us hM ρ, norm_mul, Complex.norm_real]
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p < 1 := by linarith
  have hlen : 0 < 2 * Us.length := by
    have : 0 < Us.length := List.length_pos_of_ne_nil hUs
    omega
  have hpow0 : 0 ≤ (1 - p) ^ (2 * Us.length) := pow_nonneg h1p0 _
  have hpow1 : (1 - p) ^ (2 * Us.length) < 1 := pow_lt_one₀ h1p0 h1p1 (by omega)
  rw [Real.norm_of_nonneg hpow0]
  have hnorm : 0 < ‖densityExpectation M ρ‖ := norm_pos_iff.mpr hexp
  nlinarith

/-- Asymptotic destruction of QNN signal (`main.tex:151`): for any positive depolarizing rate
`0 < p ≤ 1` and traceless observable `M`, the expected signal magnitude vanishes as depth
`d → ∞`. -/
theorem tendsto_norm_densityExpectation_noisyClassA (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (Us : ℕ → unitaryGroup (Fin n → Bool) ℂ)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.trace = 0)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Tendsto
      (fun d : ℕ ↦
        ‖densityExpectation M (noisyClassA n p (List.ofFn fun i : Fin d ↦ Us i) ρ)‖)
      atTop (𝓝 0) := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p < 1 := by linarith
  have hsq0 : 0 ≤ (1 - p) ^ 2 := sq_nonneg (1 - p)
  have hsq1 : (1 - p) ^ 2 < 1 := pow_lt_one₀ h1p0 h1p1 (by norm_num)
  have hbase : Tendsto (fun d : ℕ ↦ ((1 - p) ^ 2) ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hsq0 hsq1
  have hscaled : Tendsto (fun d : ℕ ↦ ((1 - p) ^ 2) ^ d * ‖densityExpectation M ρ‖)
      atTop (𝓝 (0 * ‖densityExpectation M ρ‖)) :=
    hbase.mul_const ‖densityExpectation M ρ‖
  rw [zero_mul] at hscaled
  refine hscaled.congr fun d ↦ ?_
  rw [densityExpectation_noisyClassA_of_trace_zero n p _ hM ρ, List.length_ofFn, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h1p0 _), pow_mul]

/-- The IonQ Aria-1 noisy simulator depolarizing rates `r_{1q} = 5×10⁻⁴` and `r_{2q} = 13.3×10⁻³`
reported in Table I and Section V-B (`main.tex:262, 287`) lie strictly in `(0, 1)`. -/
theorem ionqAria1_rates_mem_Ioo :
    (0 < (5 / 10000 : ℝ) ∧ (5 / 10000 : ℝ) < 1) ∧
    (0 < (133 / 10000 : ℝ) ∧ (133 / 10000 : ℝ) < 1) := by
  norm_num

end Papers.arxiv_2507_08202
