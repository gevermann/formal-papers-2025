module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu Phu Le, Phuc Hao Do, Vo Hoang Long
   Nguyen, Nang Hung Van Nguyen, "A Non-Monotonic Relationship: An Empirical Analysis of Hybrid
   Quantum Classifiers for Unseen Ransomware Detection", arXiv:2509.07924,
   https://arxiv.org/abs/2509.07924. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Core: Variational Quantum Classifier (`arXiv:2509.07924`, §3.4.2 Eqs. (4)–(8))

Formalizes the Variational Quantum Classifier (VQC) components from Section 3.4.2, Equations
(4)–(8) (`main.tex:189–215`) of Le et al. (`arXiv:2509.07924`) on the canonical `CslibFrontier`
quantum circuit and state-space carriers (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`,
`Cslib.Quantum.Circuit`, `Cslib.Quantum.pauliZPow`, `Cslib.Quantum.ket`,
`Cslib.Quantum.prodState`):

* **Equation (4)** (`zzFeatureMapMatrix`, `zzFeatureMapUnitary`): the diagonal matrix-exponential
  product `∏_j exp(-i x_j Z_j) ∏_{j<k} exp(-i (x_j - x_k)² Z_j Z_k)`, proved unitary and equal to
  the explicit computational-basis phase diagonal `zzFeatureMapMatrix_eq_diagonal`.
* **Equations (5)–(6)** (`literalEncodedState`, `realAmplitudesRY`, `realAmplitudesCircuit`,
  `vqcFinalState`): state preparation and the hardware-efficient `RealAmplitudes` ansatz built
  from single-qubit `R_y` rotations and CNOT entangling gates.
* **Equations (7)–(8)** (`vqcExpectation`, `pauliZ0Observable`, `vqcMSECost`): real expectation
  values in `[-1, 1]` for every Hermitian involutive observable (including `Z_0 ⊗ I_{n-1}`), and
  MSE cost bounds `[0, 4]` with zero-loss characterization.
* **Literal Eq. (4)–(7) collapse vs. Hadamard-initialized `ZZFeatureMap`**: proves that literal
  Equations (4)–(5) (without an initial `H^{⊗ n}` layer) send `|0⟩^{⊗ n}` to a global phase
  `e^{-i φ(x)} |0⟩^{⊗ n}`, making the literal Eq. (7) expectation value completely independent of
  the input `x` (`literalVqcExpectation_indep_of_input`) and bounding literal MSE below by label
  variance (`literalVqcMSECost_ge_labelVariance`); by contrast, prepending `H^{⊗ n}` produces a
  genuinely entangled 2-qubit state (`hadamardZZEncodedState_entangled`) and non-constant
  `RealAmplitudes` VQC predictions spanning `[-1, 1]` (`hadamardVqcExpectation_depends_on_input`).
-/

public section

namespace Papers.arxiv_2509_07924

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Pauli-Z operators and Equation (4) feature map -/

/-- Single-qubit Pauli-Z operator `Z_j` acting on qubit `j` of an `n`-qubit register
(`main.tex:194–196`), built directly from `Cslib.Quantum.pauliZPow`. -/
noncomputable def pauliZOn {n : ℕ} (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZPow (Pi.single j true)

/-- Two-qubit Pauli interaction `Z_j Z_k` on qubits `j, k` (`main.tex:194`). -/
noncomputable def pauliZZOn {n : ℕ} (j k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZOn j * pauliZOn k

/-- Single-qubit phase factor `exp(-i x_j Z_j)` from Equation (4) (`main.tex:194`). -/
noncomputable def zzSingleExp {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (x j : ℂ)) • pauliZOn j)

/-- Two-qubit entangling phase factor `exp(-i (x_j - x_k)² Z_j Z_k)` from Equation (4)
(`main.tex:194`). -/
noncomputable def zzPairExp {n : ℕ} (x : Fin n → ℝ) (j k : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * ((x j - x k) ^ 2 : ℂ)) • pauliZZOn j k)

/-- First product `∏_{j=1}^n exp(-i x_j Z_j)` in Equation (4) (`main.tex:194`). -/
noncomputable def zzSingleLayer {n : ℕ} (x : Fin n → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((List.finRange n).map (zzSingleExp x)).prod

/-- Second product `∏_{j<k} exp(-i (x_j - x_k)² Z_j Z_k)` in Equation (4) (`main.tex:194`). -/
noncomputable def zzPairLayer {n : ℕ} (x : Fin n → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((List.finRange n).flatMap fun j ↦
    ((List.finRange n).filter (fun k ↦ decide (j < k))).map (zzPairExp x j)).prod

/-- The feature map operator `U_{Φ(x)}` from Section 3.4.2, Equation (4) (`main.tex:193–195`). -/
noncomputable def zzFeatureMapMatrix {n : ℕ} (x : Fin n → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  zzSingleLayer x * zzPairLayer x

/-- Classical phase accumulated by basis state `|b⟩` under `U_{Φ(x)}` in Equation (4). -/
def zzPhase {n : ℕ} (x : Fin n → ℝ) (b : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, signVal (b j) * x j +
    ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k),
      signVal (b j ^^ b k) * (x j - x k) ^ 2

private lemma single_dotProduct_bool {n : ℕ} (j : Fin n) (b : Fin n → Bool) :
    (Pi.single j true : Fin n → Bool) ⬝ᵥ b = b j := by
  rw [dotProduct, Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same]
    cases b j <;> rfl
  · intro i _ hi
    simp only [Pi.single_eq_of_ne hi]
    cases b i <;> rfl
  · simp

private lemma pauliZOn_eq_diagonal {n : ℕ} (j : Fin n) :
    pauliZOn j = Matrix.diagonal (fun b : Fin n → Bool ↦ (signVal (b j) : ℂ)) := by
  ext y z
  rw [pauliZOn, pauliZPow_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    rw [single_dotProduct_bool]
  · rfl

private lemma pauliZZOn_eq_diagonal {n : ℕ} (j k : Fin n) :
    pauliZZOn j k =
      Matrix.diagonal (fun b : Fin n → Bool ↦ (signVal (b j ^^ b k) : ℂ)) := by
  rw [pauliZZOn, pauliZOn_eq_diagonal, pauliZOn_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext b
  exact_mod_cast (signVal_xor (b j) (b k)).symm

private lemma exp_smul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (d : ι → ℂ) :
    NormedSpace.exp (c • Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ Complex.exp (c * d i)) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [NormedSpace.exp_eq_tsum_rat]
  have hhas : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (c • d) ^ k)
      (fun j ↦ Complex.exp (c * d j)) := by
    rw [Pi.hasSum]
    intro j
    have hs := NormedSpace.expSeries_div_hasSum_exp (c * d j)
    rw [← Complex.exp_eq_exp_ℂ] at hs
    refine hs.congr_fun fun k ↦ ?_
    simp [Pi.pow_apply, Pi.smul_apply, Rat.smul_def, div_eq_inv_mul]
  exact congr_fun hhas.tsum_eq i

private lemma zzSingleExp_eq_diagonal {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    zzSingleExp x j = Matrix.diagonal (fun b : Fin n → Bool ↦
      Complex.exp (-Complex.I * ((signVal (b j) * x j : ℝ) : ℂ))) := by
  rw [zzSingleExp, pauliZOn_eq_diagonal, exp_smul_diagonal]
  congr 1
  funext b
  congr 1
  push_cast
  ring

private lemma zzPairExp_eq_diagonal {n : ℕ} (x : Fin n → ℝ) (j k : Fin n) :
    zzPairExp x j k = Matrix.diagonal (fun b : Fin n → Bool ↦
      Complex.exp (-Complex.I * ((signVal (b j ^^ b k) * (x j - x k) ^ 2 : ℝ) : ℂ))) := by
  rw [zzPairExp, pauliZZOn_eq_diagonal, exp_smul_diagonal]
  congr 1
  funext b
  congr 1
  push_cast
  ring

private lemma list_prod_diagonal {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (l : List β) (f : β → ι → ℂ) :
    (l.map fun a ↦ Matrix.diagonal (f a)).prod =
      Matrix.diagonal (fun i ↦ (l.map fun a ↦ f a i).prod) := by
  induction l with
  | nil =>
    simp [Matrix.diagonal_one]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

private lemma list_prod_complex_exp {β : Type*} (l : List β) (f : β → ℂ) :
    (l.map fun a ↦ Complex.exp (f a)).prod = Complex.exp (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, Complex.exp_add]

private lemma list_sum_map_finRange {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ j : Fin n, f j := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  rw [← List.sum_toFinset _ hnodup]
  congr 1
  ext j
  simp

private lemma list_sum_filter_finRange {n : ℕ} (p : Fin n → Bool) (f : Fin n → ℝ) :
    (((List.finRange n).filter p).map f).sum =
      ∑ k ∈ Finset.univ.filter (fun k ↦ p k = true), f k := by
  have hnodup : ((List.finRange n).filter p).Nodup :=
    (List.nodup_finRange n).filter p
  rw [← List.sum_toFinset _ hnodup]
  congr 1
  ext k
  simp

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- Closed-form diagonal spectral representation of Equation (4) (`main.tex:193–195`):
`U_{Φ(x)}` is diagonal in the computational basis with phase `exp(-i * zzPhase x b)` on `|b⟩`. -/
theorem zzFeatureMapMatrix_eq_diagonal {n : ℕ} (x : Fin n → ℝ) :
    zzFeatureMapMatrix x =
      Matrix.diagonal (fun b : Fin n → Bool ↦ Complex.exp (-Complex.I * (zzPhase x b : ℂ))) := by
  have h1 : zzSingleLayer x = Matrix.diagonal (fun b : Fin n → Bool ↦
      Complex.exp (-Complex.I * ((∑ j : Fin n, signVal (b j) * x j : ℝ) : ℂ))) := by
    rw [zzSingleLayer]
    have hmap : (List.finRange n).map (zzSingleExp x) =
        (List.finRange n).map (fun j ↦ Matrix.diagonal (fun b : Fin n → Bool ↦
          Complex.exp (-Complex.I * ((signVal (b j) * x j : ℝ) : ℂ)))) :=
      List.map_congr_left fun j _ ↦ zzSingleExp_eq_diagonal x j
    rw [hmap, list_prod_diagonal]
    congr 1
    funext b
    rw [list_prod_complex_exp]
    congr 1
    have hsum : ((List.finRange n).map fun j ↦
          -Complex.I * ((signVal (b j) * x j : ℝ) : ℂ)).sum =
        -Complex.I * ((((List.finRange n).map fun j ↦ signVal (b j) * x j).sum : ℝ) : ℂ) := by
      induction (List.finRange n) with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, ih, Complex.ofReal_add]
        ring
    rw [hsum, list_sum_map_finRange]
  have h2 : zzPairLayer x = Matrix.diagonal (fun b : Fin n → Bool ↦
      Complex.exp (-Complex.I *
        ((∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k),
          signVal (b j ^^ b k) * (x j - x k) ^ 2 : ℝ) : ℂ))) := by
    rw [zzPairLayer]
    let pairs : List (Fin n × Fin n) :=
      (List.finRange n).flatMap fun j ↦
        ((List.finRange n).filter (fun k ↦ decide (j < k))).map fun k ↦ (j, k)
    have hflat : ((List.finRange n).flatMap fun j ↦
          ((List.finRange n).filter (fun k ↦ decide (j < k))).map (zzPairExp x j)) =
        pairs.map fun p ↦ Matrix.diagonal (fun b : Fin n → Bool ↦
          Complex.exp (-Complex.I *
            ((signVal (b p.1 ^^ b p.2) * (x p.1 - x p.2) ^ 2 : ℝ) : ℂ))) := by
      simp only [pairs, List.map_flatMap, List.map_map]
      congr 1
      funext j
      congr 1
      funext k
      exact zzPairExp_eq_diagonal x j k
    rw [hflat, list_prod_diagonal]
    congr 1
    funext b
    rw [list_prod_complex_exp]
    congr 1
    have hsum : (pairs.map fun p ↦ -Complex.I *
          ((signVal (b p.1 ^^ b p.2) * (x p.1 - x p.2) ^ 2 : ℝ) : ℂ)).sum =
        -Complex.I * (((pairs.map fun p ↦
          signVal (b p.1 ^^ b p.2) * (x p.1 - x p.2) ^ 2).sum : ℝ) : ℂ) := by
      induction pairs with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, ih, Complex.ofReal_add]
        ring
    rw [hsum]
    congr 2
    simp only [pairs, List.map_flatMap, List.map_map, Function.comp_def]
    rw [list_sum_flatMap, list_sum_map_finRange]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [decide_eq_true_eq] using
      list_sum_filter_finRange (fun k : Fin n ↦ decide (j < k))
        (fun k ↦ signVal (b j ^^ b k) * (x j - x k) ^ 2)
  rw [zzFeatureMapMatrix, h1, h2, Matrix.diagonal_mul_diagonal]
  congr 1
  funext b
  rw [← Complex.exp_add, zzPhase, Complex.ofReal_add]
  congr 1
  ring

/-- The Equation (4) feature map matrix `U_{Φ(x)}` is unitary. -/
theorem zzFeatureMapMatrix_mem_unitaryGroup {n : ℕ} (x : Fin n → ℝ) :
    zzFeatureMapMatrix x ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [zzFeatureMapMatrix_eq_diagonal, Matrix.mem_unitaryGroup_iff]
  rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin n → Bool) (α := ℂ) using 1
  congr 1
  funext b
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have hzero : -Complex.I * (zzPhase x b : ℂ) + -(-Complex.I) * (zzPhase x b : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- The Equation (4) feature map packaged as an element of `Matrix.unitaryGroup`. -/
noncomputable def zzFeatureMapUnitary {n : ℕ} (x : Fin n → ℝ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨zzFeatureMapMatrix x, zzFeatureMapMatrix_mem_unitaryGroup x⟩

/-! ### Computational initial state, `RealAmplitudes` ansatz, and Equations (5)–(8) -/

/-- The `n`-qubit computational basis initial state `|0⟩^{⊗ n}` (`main.tex:198, 203`). -/
noncomputable def allZeroKet (n : ℕ) : Qubits n :=
  ket (fun _ : Fin n ↦ false)

/-- Literal Equation (5) (`main.tex:197–199`): `|ψ(x)⟩ = U_{Φ(x)} |0⟩^{⊗ n}`. -/
noncomputable def literalEncodedState {n : ℕ} (x : Fin n → ℝ) : Qubits n :=
  unitaryEquiv (zzFeatureMapUnitary x) (allZeroKet n)

/-- Single-qubit Y-rotation matrix `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
used in the `RealAmplitudes` ansatz (`main.tex:201`). -/
noncomputable def ryMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦ match b, c with
  | false, false => (Real.cos (θ / 2) : ℂ)
  | false, true => -(Real.sin (θ / 2) : ℂ)
  | true, false => (Real.sin (θ / 2) : ℂ)
  | true, true => (Real.cos (θ / 2) : ℂ)

/-- `R_y(θ)` is a real orthogonal (hence unitary) single-qubit matrix. -/
theorem ryMatrix_mem_unitaryGroup (θ : ℝ) : ryMatrix θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  have hsc : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) = 1 := by
    exact_mod_cast by
      simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
  cases b <;> cases c <;>
    simp only [ryMatrix, Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal, map_neg,
      Matrix.one_apply, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] <;>
    first | exact hsc | (linear_combination hsc) | ring

/-- Single-qubit `R_y(θ)` rotation packaged as a `Cslib.Quantum.Gate 1` (`main.tex:201`). -/
noncomputable def realAmplitudesRY (θ : ℝ) : Gate 1 :=
  ⟨(ryMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (ryMatrix_mem_unitaryGroup θ)⟩

private lemma realAmplitudesRY_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (realAmplitudesRY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      ryMatrix θ (y 0) (x 0) :=
  rfl

/-- Helper wire embedding selecting a single qubit `j : Fin n`. -/
def singleWire {n : ℕ} (j : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩

private lemma singleWire_apply {n : ℕ} (j : Fin n) (a : Fin 1) : singleWire j a = j := rfl

/-- Helper wire embedding selecting two distinct qubits `j ≠ k : Fin n`. -/
def pairWires {n : ℕ} (j k : Fin n) (hjk : j ≠ k) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i.1 = 0 then j else k, by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hjk
    · exact absurd h.symm hjk
    · rfl⟩

/-- Single layer of `R_y` rotations on every qubit `j : Fin n` (`main.tex:201`). -/
noncomputable def ryLayer {n : ℕ} (θ : Fin n → ℝ) : Circuit n :=
  (List.finRange n).map fun j ↦ PlacedGate.mk 1 (realAmplitudesRY (θ j)) (singleWire j)

/-- Linear chain of CNOT entangling gates on adjacent qubits `(j, j + 1)` (`main.tex:201`). -/
noncomputable def cnotChainLayer (n : ℕ) : Circuit n :=
  (List.finRange (n - 1)).map fun (j : Fin (n - 1)) ↦
    let hj0 : j.1 < n := by omega
    let hj1 : j.1 + 1 < n := by omega
    let w0 : Fin n := ⟨j.1, hj0⟩
    let w1 : Fin n := ⟨j.1 + 1, hj1⟩
    PlacedGate.mk 2 Gate.cnot (pairWires w0 w1 (by
      intro h
      have hv : j.1 = j.1 + 1 := congr_arg Fin.val h
      omega))

/-- Hardware-efficient `RealAmplitudes` ansatz circuit of depth `L` (`main.tex:201–204`):
alternates `R_y` rotation layers and CNOT entangling layers, ending with a final `R_y` layer. -/
noncomputable def realAmplitudesCircuit (n : ℕ) :
    (L : ℕ) → (Fin (L + 1) → Fin n → ℝ) → Circuit n
  | 0, θ => ryLayer (θ 0)
  | L + 1, θ =>
    ryLayer (θ 0) ++ cnotChainLayer n ++ realAmplitudesCircuit n L (fun i ↦ θ i.succ)

/-- Equation (6) (`main.tex:202–204`): final quantum state `|ψ_final⟩ = U |ψ_encoded⟩`. -/
noncomputable def vqcFinalState {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (ψ : Qubits n) : Qubits n :=
  unitaryEquiv U ψ

/-- Equation (7) (`main.tex:206–209`): real expectation value `⟨ψ | M | ψ⟩`. -/
noncomputable def vqcExpectation {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : Qubits n) : ℝ :=
  Complex.re (inner ℂ ψ (WithLp.toLp 2 (M *ᵥ ψ.ofLp)))

/-- Standard VQC Pauli observable `Z_0 ⊗ I_{n-1}` from Section 3.4.2 (`main.tex:206`). -/
noncomputable def pauliZ0Observable (n : ℕ) (hn : 0 < n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZOn (⟨0, hn⟩ : Fin n)

/-- Equation (8) (`main.tex:211–214`): mean squared error (MSE) cost function
`C(θ) = (1 / N_train) ∑_i (f(x_i, θ) - y_i)²`. -/
noncomputable def vqcMSECost {n m : ℕ} {P : Type*}
    (f : (Fin n → ℝ) → P → ℝ) (xs : Fin m → Fin n → ℝ) (ys : Fin m → Bool) (θ : P) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, (f (xs i) θ - if ys i then (1 : ℝ) else 0) ^ 2

/-- The initial computational basis state `|0⟩^{⊗ n}` has unit norm. -/
theorem norm_allZeroKet (n : ℕ) : ‖allZeroKet n‖ = 1 := by
  rw [allZeroKet, norm_ket]

/-- Both the encoded state `|ψ(x)⟩` and the final state `U |ψ(x)⟩` have unit norm. -/
theorem norm_literalEncodedState {n : ℕ} (x : Fin n → ℝ) :
    ‖literalEncodedState x‖ = 1 := by
  rw [literalEncodedState, LinearIsometryEquiv.norm_map, norm_allZeroKet]

/-- Expectation value of a real scalar multiple of the identity observable `c • I`:
`⟨ψ | c I | ψ⟩ = c * ‖ψ‖²`. -/
theorem vqcExpectation_smul_one {n : ℕ} (c : ℝ) (ψ : Qubits n) :
    vqcExpectation ((c : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ψ =
      c * ‖ψ‖ ^ 2 := by
  have hmul : WithLp.toLp 2
      (((c : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ ψ.ofLp) =
      (c : ℂ) • ψ := by
    ext b
    simp [Matrix.smul_mulVec]
  rw [vqcExpectation, hmul, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]

/-- On an empty training set (`m = 0`), the totalized MSE cost evaluates to `0`. -/
theorem vqcMSECost_zero_samples {n : ℕ} {P : Type*}
    (f : (Fin n → ℝ) → P → ℝ) (xs : Fin 0 → Fin n → ℝ) (ys : Fin 0 → Bool) (θ : P) :
    vqcMSECost f xs ys θ = 0 := by
  simp [vqcMSECost]

/-- Applying any unitary ansatz preserves state normalization. -/
theorem norm_vqcFinalState {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    ‖vqcFinalState U ψ‖ = 1 := by
  rw [vqcFinalState, LinearIsometryEquiv.norm_map, hψ]

/-- The observable `Z_0 ⊗ I_{n-1}` is Hermitian and involutive (`M² = I`). -/
theorem pauliZ0Observable_isHermitian (n : ℕ) (hn : 0 < n) :
    (pauliZ0Observable n hn).IsHermitian :=
  pauliZPow_isHermitian _

/-- The observable `Z_0 ⊗ I_{n-1}` squares to the identity matrix. -/
theorem pauliZ0Observable_mul_self (n : ℕ) (hn : 0 < n) :
    pauliZ0Observable n hn * pauliZ0Observable n hn = 1 :=
  pauliZPow_mul_self _

/-- **Expectation Value Reality and Range (Equation (7), `main.tex:206–209`)**:
for any Hermitian involutive observable `M` (`Mᴴ = M`, `M² = I`, including `Z_0 ⊗ I_{n-1}`) and
any unit quantum state `ψ` (`‖ψ‖ = 1`), the complex inner product `⟨ψ | M | ψ⟩` is purely real
and `vqcExpectation M ψ ∈ [-1, 1]`. -/
theorem vqcExpectation_real_and_mem_Icc {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : M.IsHermitian) (hM2 : M * M = 1)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    Complex.im (inner ℂ ψ (WithLp.toLp 2 (M *ᵥ ψ.ofLp))) = 0 ∧
      vqcExpectation M ψ ∈ Set.Icc (-1 : ℝ) 1 := by
  have him : Complex.im (inner ℂ ψ (WithLp.toLp 2 (M *ᵥ ψ.ofLp))) = 0 := by
    have hconj : starRingEnd ℂ (inner ℂ ψ (WithLp.toLp 2 (M *ᵥ ψ.ofLp))) =
        inner ℂ ψ (WithLp.toLp 2 (M *ᵥ ψ.ofLp)) := by
      rw [inner_conj_symm]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hab : star (M b a) = M a b := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH a) b
      rw [hab]
      ring
    exact Complex.conj_eq_iff_im.mp hconj
  have hU : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    hH.mem_unitaryGroup_of_mul_self hM2
  have hnormM : ‖WithLp.toLp 2 (M *ᵥ ψ.ofLp)‖ = 1 := by
    have heq : WithLp.toLp 2 (M *ᵥ ψ.ofLp) = unitaryEquiv ⟨M, hU⟩ ψ := rfl
    rw [heq, LinearIsometryEquiv.norm_map, hψ]
  have habs : |vqcExpectation M ψ| ≤ 1 := by
    calc
      |vqcExpectation M ψ| ≤ ‖inner ℂ ψ (WithLp.toLp 2 (M *ᵥ ψ.ofLp))‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖ψ‖ * ‖WithLp.toLp 2 (M *ᵥ ψ.ofLp)‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hψ, hnormM, mul_one]
  exact ⟨him, abs_le.mp habs⟩

/-- **MSE Cost Function Bounds and Zero-Loss Characterization (Equation (8), `main.tex:211–214`)**:
for `m > 0` training samples and any predictor `f` taking values in `[-1, 1]`, the MSE cost lies
in `[0, 4]` and vanishes if and only if `f` matches every training label exactly. -/
theorem vqcMSECost_mem_Icc_and_eq_zero_iff {n m : ℕ} {P : Type*} (hm : 0 < m)
    (f : (Fin n → ℝ) → P → ℝ) (xs : Fin m → Fin n → ℝ) (ys : Fin m → Bool) (θ : P)
    (hf : ∀ i : Fin m, f (xs i) θ ∈ Set.Icc (-1 : ℝ) 1) :
    vqcMSECost f xs ys θ ∈ Set.Icc 0 4 ∧
      (vqcMSECost f xs ys θ = 0 ↔ ∀ i : Fin m, f (xs i) θ = if ys i then 1 else 0) := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnn : 0 ≤ vqcMSECost f xs ys θ := by
    rw [vqcMSECost]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hle4 : vqcMSECost f xs ys θ ≤ 4 := by
    rw [vqcMSECost, one_div, inv_mul_le_iff₀ hm']
    have hterm : ∀ i : Fin m, (f (xs i) θ - if ys i then (1 : ℝ) else 0) ^ 2 ≤ 4 := by
      intro i
      obtain ⟨hlo, hhi⟩ := hf i
      cases ys i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> nlinarith
    calc
      ∑ i : Fin m, (f (xs i) θ - if ys i then (1 : ℝ) else 0) ^ 2
          ≤ ∑ _i : Fin m, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (m : ℝ) * 4 := by simp
  refine ⟨⟨hnn, hle4⟩, ?_⟩
  rw [vqcMSECost, mul_eq_zero, one_div, inv_eq_zero]
  have hne : (m : ℝ) ≠ 0 := ne_of_gt hm'
  simp only [hne, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · intro h i _
    rw [h i, sub_self, zero_pow two_ne_zero]

/-! ### Global-phase collapse of literal Equations (4)–(7) -/

/-- Exact global phase on `|0⟩^{⊗ n}` under Equation (4):
`φ(x) = ∑_j x_j + ∑_{j<k} (x_j - x_k)²`. -/
def zzZeroPhase {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j + ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k),
    (x j - x k) ^ 2

/-- On the all-zero bitstring `|0⟩^{⊗ n}`, `zzPhase x (fun _ ↦ false)` equals `zzZeroPhase x`. -/
theorem zzPhase_allZero {n : ℕ} (x : Fin n → ℝ) :
    zzPhase x (fun _ ↦ false) = zzZeroPhase x := by
  simp [zzPhase, zzZeroPhase, signVal_false]

/-- **Global-Phase Collapse of Literal Equations (4)–(5) (`main.tex:193–199`)**:
without an initial Hadamard layer `H^{⊗ n}`, the diagonal `ZZFeatureMap` operator maps
`|0⟩^{⊗ n}` to a scalar global phase times `|0⟩^{⊗ n}`:
`U_{Φ(x)} |0⟩^{⊗ n} = exp(-i * zzZeroPhase x) • |0⟩^{⊗ n}`. -/
theorem literalEncodedState_eq_globalPhase {n : ℕ} (x : Fin n → ℝ) :
    literalEncodedState x =
      Complex.exp (-Complex.I * (zzZeroPhase x : ℂ)) • allZeroKet n := by
  ext b
  simp only [literalEncodedState, unitaryEquiv_apply, zzFeatureMapUnitary,
    zzFeatureMapMatrix_eq_diagonal, allZeroKet, Matrix.mulVec_diagonal, ket_apply,
    PiLp.smul_apply, smul_eq_mul]
  by_cases hb : b = fun _ ↦ false
  · subst hb
    simp [zzPhase_allZero]
  · simp [hb]

/-- **Input-Independence of Literal Equations (4)–(7) (`main.tex:193–209`)**:
under the literal Equations (4)–(5) without an initial `H^{⊗ n}` layer, for every unitary ansatz
`U`, every observable `M`, and every pair of feature vectors `x₁, x₂ ∈ ℝ^n`, the VQC expectation
value `⟨ψ_final(x) | M | ψ_final(x)⟩` is independent of `x` and equals
`⟨0^{⊗ n} | Uᴴ M U | 0^{⊗ n}⟩`. -/
theorem literalVqcExpectation_indep_of_input {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (x₁ x₂ : Fin n → ℝ) :
    vqcExpectation M (vqcFinalState U (literalEncodedState x₁)) =
      vqcExpectation M (vqcFinalState U (literalEncodedState x₂)) := by
  have hconst : ∀ x : Fin n → ℝ,
      vqcExpectation M (vqcFinalState U (literalEncodedState x)) =
        vqcExpectation M (vqcFinalState U (allZeroKet n)) := by
    intro x
    set c : ℂ := Complex.exp (-Complex.I * (zzZeroPhase x : ℂ))
    have hc : star c * c = 1 := by
      simp only [c, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      have h0 : -(-Complex.I) * (zzZeroPhase x : ℂ) + -Complex.I * (zzZeroPhase x : ℂ) = 0 := by
        ring
      rw [h0, Complex.exp_zero]
    have hpsi : vqcFinalState U (literalEncodedState x) = c • vqcFinalState U (allZeroKet n) := by
      rw [literalEncodedState_eq_globalPhase, vqcFinalState, map_smul, vqcFinalState]
    have hMpsi : WithLp.toLp 2 (M *ᵥ (c • vqcFinalState U (allZeroKet n)).ofLp) =
        c • WithLp.toLp 2 (M *ᵥ (vqcFinalState U (allZeroKet n)).ofLp) := by
      ext b
      simp [Matrix.mulVec_smul]
    rw [vqcExpectation, hpsi, hMpsi, inner_smul_left, inner_smul_right, ← mul_assoc]
    have hstar : starRingEnd ℂ c * c = 1 := hc
    rw [hstar, one_mul, vqcExpectation]
  rw [hconst x₁, hconst x₂]

/-- **MSE Floor Under Literal Equations (4)–(8)**: because the literal VQC predictor is constant
in `x`, its MSE on any dataset `(xs, ys)` with `m > 0` is at least the empirical label variance
`p̄ (1 - p̄)`, where `p̄ = (1 / m) ∑_i y_i`. -/
theorem literalVqcMSECost_ge_labelVariance {n m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (xs : Fin m → Fin n → ℝ) (ys : Fin m → Bool) :
    let yBar : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, if ys i then (1 : ℝ) else 0
    yBar * (1 - yBar) ≤
      vqcMSECost (fun x (_ : Unit) ↦ vqcExpectation M (vqcFinalState U (literalEncodedState x)))
        xs ys () := by
  intro yBar
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm'
  set c : ℝ := vqcExpectation M (vqcFinalState U (literalEncodedState (fun _ ↦ 0)))
  have hconst : ∀ i : Fin m,
      vqcExpectation M (vqcFinalState U (literalEncodedState (xs i))) = c :=
    fun i ↦ literalVqcExpectation_indep_of_input M U (xs i) (fun _ ↦ 0)
  have hsq : ∀ i : Fin m, (if ys i then (1 : ℝ) else 0) ^ 2 = if ys i then 1 else 0 := by
    intro i
    cases ys i <;> simp
  have hsum_y : ∑ i : Fin m, (if ys i then (1 : ℝ) else 0) = (m : ℝ) * yBar := by
    dsimp [yBar]
    field_simp [hmne]
  have hexpand :
      vqcMSECost (fun x (_ : Unit) ↦ vqcExpectation M (vqcFinalState U (literalEncodedState x)))
        xs ys () = (c - yBar) ^ 2 + yBar * (1 - yBar) := by
    rw [vqcMSECost]
    simp_rw [hconst]
    have hsplit : ∑ i : Fin m, (c - if ys i then (1 : ℝ) else 0) ^ 2 =
        (m : ℝ) * c ^ 2 - 2 * c * (∑ i : Fin m, if ys i then (1 : ℝ) else 0) +
          ∑ i : Fin m, (if ys i then (1 : ℝ) else 0) ^ 2 := by
      have hpt : ∀ i : Fin m, (c - if ys i then (1 : ℝ) else 0) ^ 2 =
          c ^ 2 - 2 * c * (if ys i then (1 : ℝ) else 0) +
            (if ys i then (1 : ℝ) else 0) ^ 2 := fun i ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsplit]
    simp_rw [hsq]
    rw [hsum_y]
    field_simp [hmne]
    ring
  rw [hexpand]
  linarith [sq_nonneg (c - yBar)]

/-! ### Repaired Hadamard-initialized `ZZFeatureMap`: entanglement & feature sensitivity -/

/-- Layer of Hadamard gates `H^{⊗ n}` acting on all `n` qubits (standard Qiskit `ZZFeatureMap`
initialization absent from literal Equations (4)–(5)). -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map fun j ↦ PlacedGate.mk 1 Gate.hadamard (singleWire j)

/-- Hadamard-initialized `ZZFeatureMap` state `|ψ_H(x)⟩ = U_{Φ(x)} H^{⊗ n} |0⟩^{⊗ n}`. -/
noncomputable def hadamardZZEncodedState {n : ℕ} (x : Fin n → ℝ) : Qubits n :=
  unitaryEquiv (zzFeatureMapUnitary x) (Circuit.eval (hadamardLayer n) (allZeroKet n))

private lemma hadamard_placed_eval_apply {n : ℕ} (j : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((PlacedGate.mk 1 Gate.hadamard (singleWire j)).eval ψ).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℝ) *
        (ψ.ofLp (Function.update y j false) +
          (if y j then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y j true)) := by
  let g : PlacedGate n := PlacedGate.mk 1 Gate.hadamard (singleWire j)
  change (g.eval ψ).ofLp y = _
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply]
  have hsupp : ∀ x : Fin n → Bool,
      (∀ i : Fin n, (¬∃ a : Fin 1, g.wires a = i) → y i = x i) ↔
        x = Function.update y j false ∨ x = Function.update y j true := by
    intro x
    constructor
    · intro h
      cases hx : x j with
      | false =>
        left
        funext i
        by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update_of_ne hi, (h i (by simp [g, singleWire_apply, Ne.symm hi])).symm]
      | true =>
        right
        funext i
        by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update_of_ne hi, (h i (by simp [g, singleWire_apply, Ne.symm hi])).symm]
    · rintro (rfl | rfl) i hi
      · have hij : i ≠ j := by intro h; exact hi ⟨0, h.symm⟩
        simp [Function.update_of_ne hij]
      · have hij : i ≠ j := by intro h; exact hi ⟨0, h.symm⟩
        simp [Function.update_of_ne hij]
  have hne : Function.update y j false ≠ Function.update y j true := by
    intro h
    have := congr_fun h j
    simp at this
  rw [Finset.sum_eq_add (Function.update y j false) (Function.update y j true) hne]
  · have hf : ∀ i : Fin n, (¬∃ a : Fin 1, g.wires a = i) → y i = Function.update y j false i :=
      (hsupp _).mpr (Or.inl rfl)
    have ht : ∀ i : Fin n, (¬∃ a : Fin 1, g.wires a = i) → y i = Function.update y j true i :=
      (hsupp _).mpr (Or.inr rfl)
    have hite : ∀ {P : Prop} [Decidable P] {a b : ℂ}, P → (if P then a else b) = a := by
      intro P _ a b hP
      split_ifs
      rfl
    rw [hite hf, hite ht]
    simp only [g, Gate.hadamard_apply, Function.comp_apply, singleWire_apply,
      Function.update_self, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false]
    ring
  · intro x _ hxt
    split_ifs with h1
    · exfalso
      exact ((hsupp x).mp h1).elim hxt.1 hxt.2
    · exact zero_mul _
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hadamardLayer_prefix_eval {n : ℕ} :
    ∀ (k : ℕ), k ≤ n → ∀ (z : Fin n → Bool),
      (Circuit.eval
        (((List.finRange n).take k).map fun j ↦
          PlacedGate.mk 1 Gate.hadamard (singleWire j))
        (allZeroKet n)).ofLp z =
      if ∀ j : Fin n, k ≤ j.1 → z j = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k else 0 := by
  intro k
  induction k with
  | zero =>
    intro _ z
    simp only [List.take_zero, List.map_nil, Circuit.eval_nil, allZeroKet, ket_apply, pow_zero]
    by_cases hz : z = fun _ ↦ false
    · subst hz; simp
    · have hnot : ¬∀ j : Fin n, 0 ≤ j.1 → z j = false := by
        intro hall
        apply hz
        funext j
        exact hall j (Nat.zero_le _)
      rw [ite_eq_right (fun h ↦ absurd h hz), ite_eq_right (fun h ↦ absurd h hnot)]
  | succ k ih =>
    intro hk z
    have hkn : k < n := hk
    have htake : (List.finRange n).take (k + 1) =
        (List.finRange n).take k ++ [⟨k, hkn⟩] := by
      have hlen : k < (List.finRange n).length := by simp [hkn]
      rw [List.take_succ_eq_append_getElem hlen]
      simp
    rw [htake, List.map_append, List.map_singleton, Circuit.eval_append,
      Circuit.eval_cons, Circuit.eval_nil, hadamard_placed_eval_apply]
    rw [ih (Nat.le_of_lt hkn), ih (Nat.le_of_lt hkn)]
    have htrue_zero : ¬∀ j : Fin n, k ≤ j.1 → Function.update z ⟨k, hkn⟩ true j = false := by
      intro hall
      have := hall ⟨k, hkn⟩ le_rfl
      simp at this
    rw [ite_eq_right (fun h ↦ absurd h htrue_zero), mul_zero, add_zero]
    have hcond : (∀ j : Fin n, k ≤ j.1 → Function.update z ⟨k, hkn⟩ false j = false) ↔
        ∀ j : Fin n, k + 1 ≤ j.1 → z j = false := by
      constructor
      · intro h j hj
        have hne : j ≠ ⟨k, hkn⟩ := by
          intro heq
          have hv : j.1 = k := congr_arg Fin.val heq
          omega
        simpa [Function.update_of_ne hne] using h j (by omega)
      · intro h j hj
        by_cases hjk : j = ⟨k, hkn⟩
        · subst hjk; simp
        · have hj1 : k + 1 ≤ j.1 := by
            have : j.1 ≠ k := fun heq ↦ hjk (Fin.ext heq)
            omega
          simpa [Function.update_of_ne hjk] using h j hj1
    split_ifs with h1 h2 h3
    · rw [pow_succ']
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h3) h1
    · rw [mul_zero]

/-- Applying the Hadamard layer `H^{⊗ n}` to `|0⟩^{⊗ n}` yields the uniform superposition
`2^{-n/2} ∑_z |z⟩`. -/
theorem hadamardLayer_allZeroKet_apply (n : ℕ) (z : Fin n → Bool) :
    (Circuit.eval (hadamardLayer n) (allZeroKet n)).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  have h := hadamardLayer_prefix_eval n le_rfl z
  have htake : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le (by simp)]
  rw [htake] at h
  have hvac : ∀ j : Fin n, n ≤ j.1 → z j = false := fun j hj ↦ absurd j.2 (not_lt.mpr hj)
  simpa [hadamardLayer, hvac] using h

/-- Explicit computational-basis amplitudes of the Hadamard-initialized `ZZFeatureMap` state
`U_{Φ(x)} H^{⊗ n} |0⟩^{⊗ n}`. -/
theorem hadamardZZEncodedState_apply {n : ℕ} (x : Fin n → ℝ) (z : Fin n → Bool) :
    (hadamardZZEncodedState x).ofLp z =
      Complex.exp (-Complex.I * (zzPhase x z : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  simp only [hadamardZZEncodedState, unitaryEquiv_apply, zzFeatureMapUnitary,
    zzFeatureMapMatrix_eq_diagonal, Matrix.mulVec_diagonal, hadamardLayer_allZeroKet_apply]

/-- **Genuine Entanglement under Hadamard-Initialized `ZZFeatureMap`**:
for `n = 2` and feature vector `x = (0, √(π/4))`, the state `U_{Φ(x)} H^{⊗ 2} |0⟩^{⊗ 2}` is
entangled (not equal to any bipartite product state `φ₀ ⊗ φ₁` via `Cslib.Quantum.prodState`). -/
theorem hadamardZZEncodedState_entangled :
    let x : Fin 2 → ℝ := ![0, Real.sqrt (Real.pi / 4)]
    ¬∃ (φ₀ φ₁ : EuclideanSpace ℂ Bool),
      ∀ z : Fin 2 → Bool,
        (hadamardZZEncodedState x).ofLp z = (prodState φ₀ φ₁).ofLp (z 0, z 1) := by
  intro x
  rintro ⟨φ₀, φ₁, hprod⟩
  let b00 : Fin 2 → Bool := fun i ↦ if i.1 = 0 then false else false
  let b11 : Fin 2 → Bool := fun i ↦ if i.1 = 0 then true else true
  let b01 : Fin 2 → Bool := fun i ↦ if i.1 = 0 then false else true
  let b10 : Fin 2 → Bool := fun i ↦ if i.1 = 0 then true else false
  have hdet :
      (hadamardZZEncodedState x).ofLp b00 * (hadamardZZEncodedState x).ofLp b11 =
        (hadamardZZEncodedState x).ofLp b01 * (hadamardZZEncodedState x).ofLp b10 := by
    rw [hprod b00, hprod b11, hprod b01, hprod b10]
    simp only [prodState_apply, b00, b11, b01, b10, Fin.val_zero, Fin.val_one, ite_true,
      one_ne_zero, ite_false]
    ring
  rw [hadamardZZEncodedState_apply, hadamardZZEncodedState_apply,
    hadamardZZEncodedState_apply, hadamardZZEncodedState_apply] at hdet
  have hscale : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) ^ 2 ≠ 0 := by
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    exact pow_ne_zero 2 (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (inv_ne_zero h2)))
  have hexp_eq :
      Complex.exp (-Complex.I * ((zzPhase x b00 + zzPhase x b11 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((zzPhase x b01 + zzPhase x b10 : ℝ) : ℂ)) := by
    have hmul :
        Complex.exp (-Complex.I * ((zzPhase x b00 + zzPhase x b11 : ℝ) : ℂ)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) ^ 2 =
          Complex.exp (-Complex.I * ((zzPhase x b01 + zzPhase x b10 : ℝ) : ℂ)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) ^ 2 := by
      have hlhs :
          Complex.exp (-Complex.I * (zzPhase x b00 : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 *
            (Complex.exp (-Complex.I * (zzPhase x b11 : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) =
          Complex.exp (-Complex.I * ((zzPhase x b00 + zzPhase x b11 : ℝ) : ℂ)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) ^ 2 := by
        rw [Complex.ofReal_add, mul_add, Complex.exp_add]
        ring
      have hrhs :
          Complex.exp (-Complex.I * (zzPhase x b01 : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 *
            (Complex.exp (-Complex.I * (zzPhase x b10 : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) =
          Complex.exp (-Complex.I * ((zzPhase x b01 + zzPhase x b10 : ℝ) : ℂ)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) ^ 2 := by
        rw [Complex.ofReal_add, mul_add, Complex.exp_add]
        ring
      exact hlhs.symm.trans (hdet.trans hrhs)
    exact mul_right_cancel₀ hscale hmul
  have hsq : (x 0 - x 1) ^ 2 = Real.pi / 4 := by
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_sub, neg_sq]
    exact Real.sq_sqrt (by positivity)
  have hfilter0 : Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 2) < k) = {1} := by
    ext k; fin_cases k <;> simp
  have hfilter1 : Finset.univ.filter (fun k : Fin 2 ↦ (1 : Fin 2) < k) = ∅ := by
    ext k; fin_cases k <;> simp
  have hdiag : zzPhase x b00 + zzPhase x b11 = Real.pi / 2 := by
    simp only [zzPhase, Fin.sum_univ_two, hfilter0, hfilter1, Finset.sum_singleton,
      Finset.sum_empty, b00, b11, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false,
      Bool.xor_self, signVal_false, signVal_true, one_mul, neg_one_mul]
    linarith [hsq]
  have hanti : zzPhase x b01 + zzPhase x b10 = -(Real.pi / 2) := by
    simp only [zzPhase, Fin.sum_univ_two, hfilter0, hfilter1, Finset.sum_singleton,
      Finset.sum_empty, b01, b10, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false,
      Bool.false_bne, Bool.true_bne, Bool.not_false, signVal_false, signVal_true,
      one_mul, neg_one_mul]
    linarith [hsq]
  rw [hdiag, hanti] at hexp_eq
  have hl : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hr : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
    have : -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = Real.pi / 2 * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_div_two_mul_I]
  rw [hl, hr] at hexp_eq
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination -hexp_eq
  have hI0 : Complex.I = 0 := (mul_eq_zero.mp h2I).resolve_left (by norm_num)
  exact Complex.I_ne_zero hI0

/-- **Feature Sensitivity under Hadamard-Initialized `ZZFeatureMap` + `RealAmplitudes`**:
with a single `RealAmplitudes` layer (`R_y(π/2)`) and observable `Z_0`, the Hadamard-initialized
VQC expectation value attains `-1` on `x₁ = ![0]` and `+1` on `x₂ = ![π/2]`, spanning the full
observable interval `[-1, 1]`. -/
theorem hadamardVqcExpectation_depends_on_input :
    let U := Circuit.matrix (realAmplitudesCircuit 1 0 (fun _ _ ↦ Real.pi / 2))
    let M := pauliZ0Observable 1 (by omega)
    vqcExpectation M (vqcFinalState U (hadamardZZEncodedState ![0])) = -1 ∧
      vqcExpectation M (vqcFinalState U (hadamardZZEncodedState ![Real.pi / 2])) = 1 := by
  intro U M
  have hcos : Real.cos (Real.pi / 2 / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [h2]
    linarith [hsq]
  have hsin : Real.sin (Real.pi / 2 / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [h2]
    linarith [hsq]
  have hU_apply : ∀ (ψ : Qubits 1) (y : Fin 1 → Bool),
      (vqcFinalState U ψ).ofLp y =
        (ryMatrix (Real.pi / 2) (y 0) false) * ψ.ofLp (fun _ ↦ false) +
          (ryMatrix (Real.pi / 2) (y 0) true) * ψ.ofLp (fun _ ↦ true) := by
    intro ψ y
    let g : PlacedGate 1 := PlacedGate.mk 1 (realAmplitudesRY (Real.pi / 2)) (singleWire 0)
    have hUeq : U = g.matrix := by
      simp [U, g, realAmplitudesCircuit, ryLayer, List.finRange_succ]
    rw [vqcFinalState, hUeq]
    change (g.eval ψ).ofLp y = _
    simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      PlacedGate.matrix_apply]
    have htriv : ∀ x : Fin 1 → Bool,
        ∀ j : Fin 1, (¬∃ a : Fin 1, g.wires a = j) → y j = x j := by
      intro x j hj
      exfalso
      exact hj ⟨0, Subsingleton.elim _ _⟩
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ ↦ false, fun _ ↦ true} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hf : f 0 with
      | false => left; funext i; fin_cases i; exact hf
      | true => right; funext i; fin_cases i; exact hf
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
      intro h; have := congr_fun h 0; simp at this
    rw [huniv, Finset.sum_pair hne]
    split_ifs with h1 h2 h3
    · simp only [g, realAmplitudesRY_apply, Function.comp_apply, singleWire_apply]
    · exact absurd (htriv _) h2
    · exact absurd (htriv _) h1
    · exact absurd (htriv _) h1
  have hexp_formula : ∀ x : Fin 1 → ℝ,
      vqcExpectation M (vqcFinalState U (hadamardZZEncodedState x)) =
        ‖(vqcFinalState U (hadamardZZEncodedState x)).ofLp (fun _ ↦ false)‖ ^ 2 -
          ‖(vqcFinalState U (hadamardZZEncodedState x)).ofLp (fun _ ↦ true)‖ ^ 2 := by
    intro x
    set φ := vqcFinalState U (hadamardZZEncodedState x)
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ ↦ false, fun _ ↦ true} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hf : f 0 with
      | false => left; funext i; fin_cases i; exact hf
      | true => right; funext i; fin_cases i; exact hf
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
      intro h; have := congr_fun h 0; simp at this
    rw [vqcExpectation, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [M, pauliZ0Observable, pauliZOn_eq_diagonal, Matrix.mulVec_diagonal,
      Pi.star_apply, huniv, Finset.sum_pair hne, signVal_false, signVal_true,
      Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]
    rw [Complex.add_re, neg_mul, Complex.neg_re]
    have hnorm : ∀ z : ℂ, Complex.re (z * star z) = ‖z‖ ^ 2 := by
      intro z
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm, hnorm, sub_eq_add_neg]
  have hphase1 : ∀ (x : Fin 1 → ℝ) (b : Fin 1 → Bool),
      zzPhase x b = signVal (b 0) * x 0 := by
    intro x b
    rw [zzPhase, Fin.sum_univ_one, Fin.sum_univ_one]
    have hf : Finset.univ.filter (fun k : Fin 1 ↦ (0 : Fin 1) < k) = ∅ := by
      ext k; fin_cases k; simp
    rw [hf, Finset.sum_empty, add_zero]
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  constructor
  · rw [hexp_formula, hU_apply, hU_apply]
    simp only [hadamardZZEncodedState_apply, hphase1, Matrix.cons_val_fin_one, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, pow_one, ryMatrix, hcos, hsin]
    have h0 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 0 := by ring
    have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [hinv2]; norm_num
    rw [h0, h1]
    norm_num
  · rw [hexp_formula, hU_apply, hU_apply]
    simp only [hadamardZZEncodedState_apply, hphase1, Matrix.cons_val_fin_one, signVal_false,
      signVal_true, one_mul, neg_one_mul, pow_one, ryMatrix, hcos, hsin]
    have hexp_neg : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      have : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have hexp_pos : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
      have : -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = Real.pi / 2 * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_div_two_mul_I]
    rw [hexp_neg, hexp_pos]
    have h0 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
        -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
        -Complex.I := by
      calc
        _ = -Complex.I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
        _ = -Complex.I := by rw [hinv2]; ring
    have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 0 := by ring
    rw [h0, h1]
    simp

/-- Non-degenerate intended-domain 4-qubit witness (`main.tex:131, 182, 261`) verifying
`RealAmplitudes` normalization, `Z_0 ⊗ I_3` expectation range `[-1, 1]`, and MSE bounds `[0, 4]`
on a 2-sample labeled training set. -/
theorem vqc_fourQubit_nonvacuous_witness :
    let U := Circuit.matrix (realAmplitudesCircuit 4 1 (fun _ j ↦ (j.1 : ℝ) + 1))
    let M := pauliZ0Observable 4 (by omega)
    let xs : Fin 2 → Fin 4 → ℝ := ![![1, 2, 3, 4], ![-1, 0, 1, 2]]
    let ys : Fin 2 → Bool := ![true, false]
    ‖vqcFinalState U (hadamardZZEncodedState (xs 0))‖ = 1 ∧
      vqcExpectation M (vqcFinalState U (hadamardZZEncodedState (xs 0))) ∈ Set.Icc (-1 : ℝ) 1 ∧
      vqcMSECost (fun x (_ : Unit) ↦ vqcExpectation M (vqcFinalState U (hadamardZZEncodedState x)))
        xs ys () ∈ Set.Icc 0 4 := by
  intro U M xs ys
  have hnorm : ∀ x : Fin 4 → ℝ, ‖vqcFinalState U (hadamardZZEncodedState x)‖ = 1 := by
    intro x
    rw [vqcFinalState, hadamardZZEncodedState, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, Circuit.norm_eval, allZeroKet, norm_ket]
  have hmem : ∀ x : Fin 4 → ℝ,
      vqcExpectation M (vqcFinalState U (hadamardZZEncodedState x)) ∈ Set.Icc (-1 : ℝ) 1 :=
    fun x ↦ (vqcExpectation_real_and_mem_Icc M (pauliZ0Observable_isHermitian 4 (by omega))
      (pauliZ0Observable_mul_self 4 (by omega)) _ (hnorm x)).2
  exact ⟨hnorm (xs 0), hmem (xs 0),
    (vqcMSECost_mem_Icc_and_eq_zero_iff (by omega) _ xs ys () (fun i ↦ hmem (xs i))).1⟩

end Papers.arxiv_2509_07924

end
