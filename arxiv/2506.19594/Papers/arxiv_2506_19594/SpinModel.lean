module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Azimi-Mousolou, Davoud Mirzaei,
   "Numerical solution of quantum Landau-Lifshitz-Gilbert equation", arXiv:2506.19594 (v1),
   https://arxiv.org/abs/2506.19594v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.TriangularLattice
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.Lindblad
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spin-1/2 Quantum Lattice Models, Triangular Torus Geometry, and Initial States

This module formalizes the quantum spin-$\frac{1}{2}$ model, Heisenberg–DMI–Zeeman
Hamiltonian (`Eq. (6.1)`), site spin operators (`Eq. (6.2)`), 16-spin periodic triangular
lattice geometry (`Figure 1`), pure/mixed initial density matrices, and configuration indexing
from Section 6 of Vahid Azimi-Mousolou and Davoud Mirzaei, *"Numerical solution of quantum
Landau-Lifshitz-Gilbert equation"* (`arXiv:2506.19594v1`).

## Main declarations

* `Papers.arxiv_2506_19594.pauliMatrix`: bridged to `QuantumInformation.pauli{X,Y,Z}Mat` and
  proved equal to `TauCeti.pauli (Pi.single v 1)`.
* `Papers.arxiv_2506_19594.not_mem_specialUnitaryGroup_pauliMatrix` and
  `Papers.arxiv_2506_19594.neg_I_smul_pauliMatrix_mem_specialUnitaryGroup`: resolution of the
  $\mathrm{SU}(2)$ vs. $\mathrm{U}(2)$ remark in `main_doc.tex:363`.
* `Papers.arxiv_2506_19594.SiteSpinConfig`, `Papers.arxiv_2506_19594.SpinConfig`,
  `Papers.arxiv_2506_19594.genSitePauliMatrix`, `Papers.arxiv_2506_19594.spinOp`,
  `Papers.arxiv_2506_19594.spinDot`, `Papers.arxiv_2506_19594.spinCross`,
  `Papers.arxiv_2506_19594.spinHamiltonian`, `Papers.arxiv_2506_19594.latticeSpinHamiltonian`,
  and `Papers.arxiv_2506_19594.twoSpinBenchmarkHamiltonian`.
* `Papers.arxiv_2506_19594.triangularTorus16`: 16-vertex periodic triangular lattice graph
  on `Fin 4 × Fin 4`, proved 6-regular, translation-invariant, quotient-compatible with
  `SimpleGraph.triangularLatticeGraph`, and equipped with perpendicular in-plane DMI vectors.
* `Papers.arxiv_2506_19594.afDensityMatrix`, `Papers.arxiv_2506_19594.ghzDensityMatrix`,
  `Papers.arxiv_2506_19594.wDensityMatrix`, `Papers.arxiv_2506_19594.initialSpinDensity`:
  expressed using `QuantumInformation.ketbraMatrix` and verified as `Matrix.IsDensityMatrix`.
* `Papers.arxiv_2506_19594.spinConfigToNat` and
  `Papers.arxiv_2506_19594.oneBasedIndex`: resolution of the $n=9$ vs. $n=16$ typographical
  discrepancies in `main_doc.tex:422-423,496`.

## Formalization Notes

* `main_doc.tex:363`: $\sigma_x, \sigma_y, \sigma_z$ have determinant $-1$ and lie in
  $\mathrm{U}(2) \setminus \mathrm{SU}(2)$, whereas $-\mathrm{i}\sigma_v \in \mathrm{SU}(2)$.
* `main_doc.tex:422-423,496`: the $16$-spin state lives in dimension $2^{16} \times 2^{16}$ with
  $\ket{\mathrm{AF}_1}$ at $0$-based index $21845$ ($1$-based $21846$), while $2^9 \times 2^9$
  and $1$-based index $171$ correspond to $n = 9$.
-/

public section

namespace Papers.arxiv_2506_19594

open scoped ComplexOrder Matrix

/-! ### Pauli Matrices and Canonical Bridges -/

/-- Single-qubit Pauli matrices $\sigma_x, \sigma_y, \sigma_z \in M_2(\mathbb{C})$ indexed by
`v : Fin 3`, bridged directly to `QuantumInformation.pauliXMat`, `QuantumInformation.pauliYMat`,
and `QuantumInformation.pauliZMat`. -/
noncomputable def pauliMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => QuantumInformation.pauliXMat.map Complex.ofReal
  | ⟨1, _⟩ => QuantumInformation.pauliYMat
  | ⟨2, _⟩ => QuantumInformation.pauliZMat.map Complex.ofReal

/-- Definitional expansion of `pauliMatrix`. -/
theorem pauliMatrix_def (v : Fin 3) :
    pauliMatrix v =
      match v with
      | ⟨0, _⟩ => QuantumInformation.pauliXMat.map Complex.ofReal
      | ⟨1, _⟩ => QuantumInformation.pauliYMat
      | ⟨2, _⟩ => QuantumInformation.pauliZMat.map Complex.ofReal  := by rfl

/-- At direction $0$ ($x$), `pauliMatrix 0` is the complexified Pauli-$X$ matrix. -/
@[simp, grind =]
theorem pauliMatrix_zero :
    pauliMatrix 0 = QuantumInformation.pauliXMat.map Complex.ofReal  := by rfl

/-- At direction $1$ ($y$), `pauliMatrix 1` is the Pauli-$Y$ matrix. -/
@[simp, grind =]
theorem pauliMatrix_one :
    pauliMatrix 1 = QuantumInformation.pauliYMat  := by rfl

/-- At direction $2$ ($z$), `pauliMatrix 2` is the complexified Pauli-$Z$ matrix. -/
@[simp, grind =]
theorem pauliMatrix_two :
    pauliMatrix 2 = QuantumInformation.pauliZMat.map Complex.ofReal  := by rfl

/-- Entrywise evaluation of `pauliMatrix` against `TauCeti.pauli (Pi.single v 1)`. -/
theorem pauliMatrix_eq_tauCeti_pauli (v : Fin 3) :
    pauliMatrix v = TauCeti.pauli (Pi.single v 1) := by
  fin_cases v <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply]

/-- Every single-qubit Pauli matrix $\sigma_v$ ($v \in \{x, y, z\}$) is Hermitian. -/
theorem isHermitian_pauliMatrix (v : Fin 3) : (pauliMatrix v).IsHermitian := by
  rw [pauliMatrix_eq_tauCeti_pauli]
  exact TauCeti.isHermitian_pauli (Pi.single v 1)

/-- Conjugate-transpose invariance of `pauliMatrix v`. -/
theorem conjTranspose_pauliMatrix (v : Fin 3) :
    (pauliMatrix v)ᴴ = pauliMatrix v :=
  isHermitian_pauliMatrix v

/-- Every single-qubit Pauli matrix has trace zero. -/
theorem trace_pauliMatrix (v : Fin 3) : (pauliMatrix v).trace = 0 := by
  rw [pauliMatrix_eq_tauCeti_pauli]
  exact TauCeti.trace_pauli (Pi.single v 1)

/-- Every single-qubit Pauli matrix has determinant $-1$. -/
theorem det_pauliMatrix (v : Fin 3) : (pauliMatrix v).det = -1 := by
  fin_cases v <;> simp [Matrix.det_fin_two]

/-- Every single-qubit Pauli matrix is an involution: $\sigma_v^2 = I_2$. -/
theorem pauliMatrix_mul_self (v : Fin 3) : pauliMatrix v * pauliMatrix v = 1 := by
  fin_cases v <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every single-qubit Pauli matrix belongs to $\mathrm{U}(2)$. -/
theorem pauliMatrix_mem_unitaryGroup (v : Fin 3) :
    pauliMatrix v ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_pauliMatrix,
    pauliMatrix_mul_self]

/-- Errata check for `main_doc.tex:363`: each Pauli matrix has determinant $-1 \neq 1$ and
therefore does not belong to $\mathrm{SU}(2)$. -/
theorem not_mem_specialUnitaryGroup_pauliMatrix (v : Fin 3) :
    pauliMatrix v ∉ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro hv
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp hv).2
  rw [det_pauliMatrix v] at hdet
  norm_num at hdet

/-- The phases $-\mathrm{i}\sigma_v$ do belong to $\mathrm{SU}(2)$. -/
theorem neg_I_smul_pauliMatrix_mem_specialUnitaryGroup (v : Fin 3) :
    ((-Complex.I) • pauliMatrix v) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose]
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_pauliMatrix, pauliMatrix_mul_self,
      show (-Complex.I) * Complex.I = 1 by simp, one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin, det_pauliMatrix]
    simp

/-- Computational spin-$\frac{1}{2}$ basis eigenvalue identity $\sigma_z \ket{i} = (-1)^i \ket{i}$
for $i \in \{0, 1\}$. -/
theorem pauliMatrix_two_mulVec_single (i : Fin 2) :
    (pauliMatrix 2).mulVec (Pi.single i (1 : ℂ)) =
      ((-1 : ℂ) ^ (i : ℕ)) • Pi.single i (1 : ℂ) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-! ### Generic Many-Site Tensor Product Spin Operators -/

/-- Spin-$\frac{1}{2}$ configuration space on an arbitrary finite site type `V`. -/
abbrev SiteSpinConfig (V : Type*) : Type _ := V → Fin 2

/-- Computational configuration space `Fin n → Fin 2` of dimension $2^n$. -/
abbrev SpinConfig (n : ℕ) : Type := SiteSpinConfig (Fin n)

/-- Cardinality of `SpinConfig n` is $2^n$. -/
theorem card_spinConfig (n : ℕ) : Fintype.card (SpinConfig n) = 2 ^ n := by
  simp [SpinConfig, SiteSpinConfig]

/-- Tensor product of local $2 \times 2$ complex matrices over a finite site set `V`. -/
noncomputable def genTensorProdMatrix {V : Type*} [Fintype V]
    (M : V → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ :=
  Matrix.of fun x y ↦ ∏ l : V, M l (x l) (y l)

/-- Definitional expansion of `genTensorProdMatrix`. -/
theorem genTensorProdMatrix_def {V : Type*} [Fintype V]
    (M : V → Matrix (Fin 2) (Fin 2) ℂ) :
    genTensorProdMatrix M = Matrix.of fun x y ↦ ∏ l : V, M l (x l) (y l)  := by rfl

/-- Entrywise evaluation of `genTensorProdMatrix`. -/
@[simp, grind =]
theorem genTensorProdMatrix_apply {V : Type*} [Fintype V]
    (M : V → Matrix (Fin 2) (Fin 2) ℂ) (x y : SiteSpinConfig V) :
    genTensorProdMatrix M x y = ∏ l : V, M l (x l) (y l)  := by rfl

/-- Multiplication distributes over site tensor products. -/
theorem genTensorProdMatrix_mul {V : Type*} [Fintype V] [DecidableEq V]
    (M N : V → Matrix (Fin 2) (Fin 2) ℂ) :
    genTensorProdMatrix M * genTensorProdMatrix N = genTensorProdMatrix (fun l ↦ M l * N l) := by
  ext x z
  simp only [genTensorProdMatrix, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun l a ↦ M l (x l) a * N l a (z l))).symm

private theorem prod_ite_site_eq {V : Type*} [Fintype V]
    (x y : SiteSpinConfig V) [Decidable (x = y)] :
    (∏ l : V, if x l = y l then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨l, hl⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

/-- Tensor product of local identity matrices equals the global identity matrix. -/
theorem genTensorProdMatrix_one {V : Type*} [Fintype V] :
    genTensorProdMatrix (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [genTensorProdMatrix_apply, Matrix.one_apply]
  exact prod_ite_site_eq x y

/-- Site Pauli tensor-product operator $\sigma_v^{(i)}$ acting at site `i : V`. -/
noncomputable def genSitePauliMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (v : Fin 3) : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ :=
  genTensorProdMatrix (fun l ↦ if l = i then pauliMatrix v else 1)

/-- Definitional expansion of `genSitePauliMatrix`. -/
theorem genSitePauliMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (v : Fin 3) :
    genSitePauliMatrix i v =
      genTensorProdMatrix (fun l ↦ if l = i then pauliMatrix v else 1)  := by rfl

/-- Entrywise evaluation of `genSitePauliMatrix`. -/
@[simp, grind =]
theorem genSitePauliMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (v : Fin 3) (x y : SiteSpinConfig V) :
    genSitePauliMatrix i v x y =
      ∏ l : V, (if l = i then pauliMatrix v else 1) (x l) (y l)  := by rfl

/-- Site spin-$\frac{1}{2}$ operator $S_i^v = \frac{\hbar}{2}\sigma_v^{(i)}$ at site `i : V`. -/
noncomputable def genSpinOp {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i : V) (v : Fin 3) :
    Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ :=
  ((hbar / 2 : ℝ) : ℂ) • genSitePauliMatrix i v

/-- Definitional expansion of `genSpinOp`. -/
theorem genSpinOp_def {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i : V) (v : Fin 3) :
    genSpinOp hbar i v = ((hbar / 2 : ℝ) : ℂ) • genSitePauliMatrix i v  := by rfl

/-- Entrywise evaluation of `genSpinOp`. -/
@[simp, grind =]
theorem genSpinOp_apply {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i : V) (v : Fin 3) (x y : SiteSpinConfig V) :
    genSpinOp hbar i v x y = ((hbar / 2 : ℝ) : ℂ) * genSitePauliMatrix i v x y  := by rfl

private theorem isHermitian_ofReal_smul {M : Type*} (c : ℝ) {A : Matrix M M ℂ}
    (hA : A.IsHermitian) : ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.eq]

private theorem isHermitian_sum {M ι : Type*} (s : Finset ι) (f : ι → Matrix M M ℂ)
    (hf : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha ↦ (hf a ha).eq

/-- Every site Pauli tensor-product matrix is Hermitian. -/
theorem isHermitian_genSitePauliMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (v : Fin 3) : (genSitePauliMatrix i v).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, genSitePauliMatrix_apply, genSitePauliMatrix_apply, star_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  split_ifs with h
  · exact congrFun (congrFun (isHermitian_pauliMatrix v).eq (x l)) (y l)
  · simp [Matrix.one_apply, eq_comm]

/-- Every site spin operator $S_i^v$ is Hermitian. -/
theorem isHermitian_genSpinOp {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i : V) (v : Fin 3) : (genSpinOp hbar i v).IsHermitian :=
  isHermitian_ofReal_smul (hbar / 2) (isHermitian_genSitePauliMatrix i v)

/-- Site Pauli matrices at distinct sites commute. -/
theorem genSitePauliMatrix_comm_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} (hij : i ≠ j) (u v : Fin 3) :
    genSitePauliMatrix i u * genSitePauliMatrix j v =
      genSitePauliMatrix j v * genSitePauliMatrix i u := by
  rw [genSitePauliMatrix_def, genSitePauliMatrix_def, genTensorProdMatrix_mul,
    genTensorProdMatrix_mul]
  congr 1
  ext l a b
  by_cases hli : l = i <;> by_cases hlj : l = j
  · exact False.elim (hij (hli ▸ hlj))
  · simp [hli, hij]
  · simp [hlj, Ne.symm hij]
  · simp [hli, hlj]

/-- Site spin operators at distinct sites commute. -/
theorem genSpinOp_comm_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) {i j : V} (hij : i ≠ j) (u v : Fin 3) :
    genSpinOp hbar i u * genSpinOp hbar j v = genSpinOp hbar j v * genSpinOp hbar i u := by
  simp only [genSpinOp_def, Matrix.smul_mul, Matrix.mul_smul,
    genSitePauliMatrix_comm_of_ne hij u v]

/-- Every site Pauli matrix squares to $1$. -/
theorem genSitePauliMatrix_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (v : Fin 3) :
    genSitePauliMatrix i v * genSitePauliMatrix i v = 1 := by
  rw [genSitePauliMatrix_def, genTensorProdMatrix_mul, ← genTensorProdMatrix_one]
  congr 1
  ext l a b
  split_ifs
  · exact congrFun (congrFun (pauliMatrix_mul_self v) a) b
  · simp

/-- Self-product identity for spin operators: $(S_i^v)^2 = (\hbar / 2)^2 I$. -/
theorem genSpinOp_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i : V) (v : Fin 3) :
    genSpinOp hbar i v * genSpinOp hbar i v =
      (((hbar / 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ) := by
  rw [genSpinOp_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    genSitePauliMatrix_mul_self, ← Complex.ofReal_mul, ← sq]

/-- Site Pauli matrix on `Fin n` (`Eq. (6.2)`). -/
noncomputable abbrev sitePauliMatrix {n : ℕ} (i : Fin n) (v : Fin 3) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  genSitePauliMatrix i v

/-- Spin-$\frac{1}{2}$ operator $S_i^v = \frac{\hbar}{2}\sigma_v^{(i)}$ on `Fin n`
(`Eq. (6.2)`). -/
noncomputable abbrev spinOp {n : ℕ} (hbar : ℝ) (i : Fin n) (v : Fin 3) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  genSpinOp hbar i v

/-- Spin vector dot product $\mathbf{S}_i \cdot \mathbf{S}_j$ on a finite site type `V`. -/
noncomputable def genSpinDot {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i j : V) : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ :=
  ∑ v : Fin 3, genSpinOp hbar i v * genSpinOp hbar j v

/-- Definitional expansion of `genSpinDot`. -/
theorem genSpinDot_def {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i j : V) :
    genSpinDot hbar i j = ∑ v : Fin 3, genSpinOp hbar i v * genSpinOp hbar j v  := by rfl

/-- Spin vector cross product $[\mathbf{S}_i \times \mathbf{S}_j]_v$ on a site type `V`. -/
noncomputable def genSpinCross {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i j : V) (v : Fin 3) :
    Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ :=
  match v with
  | ⟨0, _⟩ => genSpinOp hbar i 1 * genSpinOp hbar j 2 - genSpinOp hbar i 2 * genSpinOp hbar j 1
  | ⟨1, _⟩ => genSpinOp hbar i 2 * genSpinOp hbar j 0 - genSpinOp hbar i 0 * genSpinOp hbar j 2
  | ⟨2, _⟩ => genSpinOp hbar i 0 * genSpinOp hbar j 1 - genSpinOp hbar i 1 * genSpinOp hbar j 0

/-- Definitional expansion of `genSpinCross`. -/
theorem genSpinCross_def {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i j : V) (v : Fin 3) :
    genSpinCross hbar i j v =
      match v with
      | ⟨0, _⟩ => genSpinOp hbar i 1 * genSpinOp hbar j 2 - genSpinOp hbar i 2 * genSpinOp hbar j 1
      | ⟨1, _⟩ => genSpinOp hbar i 2 * genSpinOp hbar j 0 - genSpinOp hbar i 0 * genSpinOp hbar j 2
      | ⟨2, _⟩ =>
        genSpinOp hbar i 0 * genSpinOp hbar j 1 - genSpinOp hbar i 1 * genSpinOp hbar j 0 :=
  by rfl

/-- Spin vector dot product on `Fin n`. -/
noncomputable abbrev spinDot {n : ℕ} (hbar : ℝ) (i j : Fin n) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  genSpinDot hbar i j

/-- Definitional expansion of `spinDot`. -/
theorem spinDot_def {n : ℕ} (hbar : ℝ) (i j : Fin n) :
    spinDot hbar i j = ∑ v : Fin 3, spinOp hbar i v * spinOp hbar j v  := by rfl

/-- Spin vector cross product on `Fin n`. -/
noncomputable abbrev spinCross {n : ℕ} (hbar : ℝ) (i j : Fin n) (v : Fin 3) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  genSpinCross hbar i j v

/-- Definitional expansion of `spinCross`. -/
theorem spinCross_def {n : ℕ} (hbar : ℝ) (i j : Fin n) (v : Fin 3) :
    spinCross hbar i j v =
      match v with
      | ⟨0, _⟩ => spinOp hbar i 1 * spinOp hbar j 2 - spinOp hbar i 2 * spinOp hbar j 1
      | ⟨1, _⟩ => spinOp hbar i 2 * spinOp hbar j 0 - spinOp hbar i 0 * spinOp hbar j 2
      | ⟨2, _⟩ => spinOp hbar i 0 * spinOp hbar j 1 - spinOp hbar i 1 * spinOp hbar j 0  := by rfl

/-- Component $0$ ($x$) of `genSpinCross`. -/
@[simp, grind =]
theorem genSpinCross_zero {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i j : V) :
    genSpinCross hbar i j 0 =
      genSpinOp hbar i 1 * genSpinOp hbar j 2 - genSpinOp hbar i 2 * genSpinOp hbar j 1  := by rfl

/-- Component $1$ ($y$) of `genSpinCross`. -/
@[simp, grind =]
theorem genSpinCross_one {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i j : V) :
    genSpinCross hbar i j 1 =
      genSpinOp hbar i 2 * genSpinOp hbar j 0 - genSpinOp hbar i 0 * genSpinOp hbar j 2  := by rfl

/-- Component $2$ ($z$) of `genSpinCross`. -/
@[simp, grind =]
theorem genSpinCross_two {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i j : V) :
    genSpinCross hbar i j 2 =
      genSpinOp hbar i 0 * genSpinOp hbar j 1 - genSpinOp hbar i 1 * genSpinOp hbar j 0  := by rfl

private theorem isHermitian_genSpinOp_mul_same {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i j : V) (v : Fin 3) :
    (genSpinOp hbar i v * genSpinOp hbar j v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (isHermitian_genSpinOp hbar i v).eq,
    (isHermitian_genSpinOp hbar j v).eq]
  by_cases hij : i = j
  · subst hij; rfl
  · exact genSpinOp_comm_of_ne hbar (Ne.symm hij) v v

private theorem isHermitian_genSpinOp_mul_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) {i j : V} (hij : i ≠ j) (u v : Fin 3) :
    (genSpinOp hbar i u * genSpinOp hbar j v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (isHermitian_genSpinOp hbar i u).eq,
    (isHermitian_genSpinOp hbar j v).eq, genSpinOp_comm_of_ne hbar (Ne.symm hij) v u]

/-- The spin dot product $\mathbf{S}_i \cdot \mathbf{S}_j$ is Hermitian. -/
theorem isHermitian_genSpinDot {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) (i j : V) : (genSpinDot hbar i j).IsHermitian :=
  isHermitian_sum Finset.univ (fun v ↦ genSpinOp hbar i v * genSpinOp hbar j v)
    fun v _ ↦ isHermitian_genSpinOp_mul_same hbar i j v

/-- For distinct sites $i \neq j$, every spin cross-product component is Hermitian. -/
theorem isHermitian_genSpinCross_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (hbar : ℝ) {i j : V} (hij : i ≠ j) (v : Fin 3) :
    (genSpinCross hbar i j v).IsHermitian := by
  fin_cases v <;>
    exact (isHermitian_genSpinOp_mul_of_ne hbar hij _ _).sub
      (isHermitian_genSpinOp_mul_of_ne hbar hij _ _)

/-! ### Heisenberg–DMI–Zeeman Spin Hamiltonians -/

/-- Gyromagnetic coupling constant $\mu = -\frac{\mu_B g}{\hbar}$. -/
noncomputable def gyromagneticConst (muB g hbar : ℝ) : ℝ := -(muB * g) / hbar

/-- Definitional expansion of `gyromagneticConst`. -/
theorem gyromagneticConst_def (muB g hbar : ℝ) :
    gyromagneticConst muB g hbar = -(muB * g) / hbar  := by rfl

/-- Evaluation lemma for `gyromagneticConst`. -/
@[simp, grind =]
theorem gyromagneticConst_apply (muB g hbar : ℝ) :
    gyromagneticConst muB g hbar = -(muB * g) / hbar  := by rfl

/-- Nearest-neighbor Heisenberg–DMI–Zeeman spin Hamiltonian on an interaction graph `G`. -/
noncomputable def latticeSpinHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbar J : ℝ) (D : V → V → Fin 3 → ℝ)
    (mu : ℝ) (B : Fin 3 → ℝ) :
    Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ :=
  ((2 * J / hbar ^ 2 : ℝ) : ℂ) •
      (∑ i : V, ∑ j : V, if G.Adj i j then genSpinDot hbar i j else 0) +
    ((2 / hbar ^ 2 : ℝ) : ℂ) •
      (∑ i : V, ∑ j : V,
        if G.Adj i j then ∑ v : Fin 3, (D i j v : ℂ) • genSpinCross hbar i j v else 0) -
    (mu : ℂ) • (∑ i : V, ∑ v : Fin 3, (B v : ℂ) • genSpinOp hbar i v)

/-- Definitional expansion of `latticeSpinHamiltonian`. -/
theorem latticeSpinHamiltonian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbar J : ℝ) (D : V → V → Fin 3 → ℝ)
    (mu : ℝ) (B : Fin 3 → ℝ) :
    latticeSpinHamiltonian G hbar J D mu B =
      ((2 * J / hbar ^ 2 : ℝ) : ℂ) •
          (∑ i : V, ∑ j : V, if G.Adj i j then genSpinDot hbar i j else 0) +
        ((2 / hbar ^ 2 : ℝ) : ℂ) •
          (∑ i : V, ∑ j : V,
            if G.Adj i j then ∑ v : Fin 3, (D i j v : ℂ) • genSpinCross hbar i j v else 0) -
        (mu : ℂ) • (∑ i : V, ∑ v : Fin 3, (B v : ℂ) • genSpinOp hbar i v)  := by rfl

/-- Under antisymmetric DMI vectors $D_{ij} = -D_{ji}$, `latticeSpinHamiltonian` is
Hermitian. -/
theorem isHermitian_latticeSpinHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbar J : ℝ) (D : V → V → Fin 3 → ℝ)
    (mu : ℝ) (B : Fin 3 → ℝ) :
    (latticeSpinHamiltonian G hbar J D mu B).IsHermitian := by
  refine ((isHermitian_ofReal_smul (2 * J / hbar ^ 2) ?_).add
    (isHermitian_ofReal_smul (2 / hbar ^ 2) ?_)).sub
    (isHermitian_ofReal_smul mu ?_)
  · refine isHermitian_sum Finset.univ _ fun i _ ↦
      isHermitian_sum Finset.univ _ fun j _ ↦ ?_
    split_ifs
    · exact isHermitian_genSpinDot hbar i j
    · exact Matrix.isHermitian_zero
  · refine isHermitian_sum Finset.univ _ fun i _ ↦
      isHermitian_sum Finset.univ _ fun j _ ↦ ?_
    split_ifs with hadj
    · exact isHermitian_sum Finset.univ _ fun v _ ↦
        isHermitian_ofReal_smul (D i j v)
          (isHermitian_genSpinCross_of_ne hbar (G.ne_of_adj hadj) v)
    · exact Matrix.isHermitian_zero
  · exact isHermitian_sum Finset.univ _ fun i _ ↦
      isHermitian_sum Finset.univ _ fun v _ ↦
        isHermitian_ofReal_smul (B v) (isHermitian_genSpinOp hbar i v)

/-- All-pairs Heisenberg–DMI–Zeeman Hamiltonian (`Eq. (6.1)`, `main_doc.tex:356`) on `Fin n`. -/
noncomputable def spinHamiltonian {n : ℕ} (hbar J : ℝ) (D : Fin n → Fin n → Fin 3 → ℝ)
    (mu : ℝ) (B : Fin 3 → ℝ) : Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  ((2 * J / hbar ^ 2 : ℝ) : ℂ) • (∑ i : Fin n, ∑ j : Fin n, spinDot hbar i j) +
    ((2 / hbar ^ 2 : ℝ) : ℂ) •
      (∑ i : Fin n, ∑ j : Fin n, ∑ v : Fin 3, (D i j v : ℂ) • spinCross hbar i j v) -
    (mu : ℂ) • (∑ i : Fin n, ∑ v : Fin 3, (B v : ℂ) • spinOp hbar i v)

/-- Definitional expansion of `spinHamiltonian`. -/
theorem spinHamiltonian_def {n : ℕ} (hbar J : ℝ) (D : Fin n → Fin n → Fin 3 → ℝ)
    (mu : ℝ) (B : Fin 3 → ℝ) :
    spinHamiltonian hbar J D mu B =
      ((2 * J / hbar ^ 2 : ℝ) : ℂ) • (∑ i : Fin n, ∑ j : Fin n, spinDot hbar i j) +
        ((2 / hbar ^ 2 : ℝ) : ℂ) •
          (∑ i : Fin n, ∑ j : Fin n, ∑ v : Fin 3, (D i j v : ℂ) • spinCross hbar i j v) -
        (mu : ℂ) • (∑ i : Fin n, ∑ v : Fin 3, (B v : ℂ) • spinOp hbar i v)  := by rfl

/-- Under antisymmetric DMI vectors $D_{ij} = -D_{ji}$, `spinHamiltonian` is Hermitian. -/
theorem isHermitian_spinHamiltonian {n : ℕ} (hbar J : ℝ) (D : Fin n → Fin n → Fin 3 → ℝ)
    (mu : ℝ) (B : Fin 3 → ℝ) (hD : ∀ i j v, D i j v = -D j i v) :
    (spinHamiltonian hbar J D mu B).IsHermitian := by
  refine ((isHermitian_ofReal_smul (2 * J / hbar ^ 2) ?_).add
    (isHermitian_ofReal_smul (2 / hbar ^ 2) ?_)).sub
    (isHermitian_ofReal_smul mu ?_)
  · exact isHermitian_sum Finset.univ _ fun i _ ↦
      isHermitian_sum Finset.univ _ fun j _ ↦ isHermitian_genSpinDot hbar i j
  · refine isHermitian_sum Finset.univ _ fun i _ ↦
      isHermitian_sum Finset.univ _ fun j _ ↦
        isHermitian_sum Finset.univ _ fun v _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hD0 : D i i v = 0 := by linarith [hD i i v]
      rw [hD0, Complex.ofReal_zero, zero_smul]
      exact Matrix.isHermitian_zero
    · exact isHermitian_ofReal_smul (D i j v) (isHermitian_genSpinCross_of_ne hbar hij v)
  · exact isHermitian_sum Finset.univ _ fun i _ ↦
      isHermitian_sum Finset.univ _ fun v _ ↦
        isHermitian_ofReal_smul (B v) (isHermitian_genSpinOp hbar i v)

/-- On the complete graph `(⊤ : SimpleGraph (Fin n))`, `latticeSpinHamiltonian` differs from
`spinHamiltonian` only by a scalar multiple of `1`, so their commutators with any matrix
coincide whenever `D i i v = 0`. -/
theorem lie_latticeSpinHamiltonian_top_eq_spinHamiltonian {n : ℕ} (hbar J : ℝ)
    (D : Fin n → Fin n → Fin 3 → ℝ) (hD_diag : ∀ i v, D i i v = 0)
    (mu : ℝ) (B : Fin 3 → ℝ) (ρ : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    ⁅ρ, latticeSpinHamiltonian (⊤ : SimpleGraph (Fin n)) hbar J D mu B⁆ =
      ⁅ρ, spinHamiltonian hbar J D mu B⁆ := by
  let c : ℂ := ((2 * J / hbar ^ 2 : ℝ) : ℂ) * ((3 * (n : ℝ) * (hbar / 2) ^ 2 : ℝ) : ℂ)
  have h_diag_dot : ∀ i : Fin n,
      genSpinDot hbar i i =
        ((3 * (hbar / 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) := by
    intro i
    rw [genSpinDot, Fin.sum_univ_three, genSpinOp_mul_self, genSpinOp_mul_self,
      genSpinOp_mul_self, ← add_smul, ← add_smul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    congr 2
    ring
  have h_sum_eq :
      (∑ i : Fin n, ∑ j : Fin n, spinDot hbar i j) =
        (∑ i : Fin n, ∑ j : Fin n,
          if (⊤ : SimpleGraph (Fin n)).Adj i j then genSpinDot hbar i j else 0) +
          ((3 * (n : ℝ) * (hbar / 2) ^ 2 : ℝ) : ℂ) •
            (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) := by
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin n, spinDot hbar i j) =
          (∑ j : Fin n, if i ≠ j then genSpinDot hbar i j else 0) + genSpinDot hbar i i := by
      intro i
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hpart := Finset.add_sum_erase Finset.univ (fun j ↦ genSpinDot hbar i j)
        (Finset.mem_univ i)
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hfilt, add_comm]
      exact hpart.symm
    simp_rw [SimpleGraph.top_adj, hsplit, Finset.sum_add_distrib, h_diag_dot,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    congr 2
    push_cast
    ring
  have h_dmi_eq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ v : Fin 3, (D i j v : ℂ) • spinCross hbar i j v) =
        (∑ i : Fin n, ∑ j : Fin n,
          if (⊤ : SimpleGraph (Fin n)).Adj i j then
            ∑ v : Fin 3, (D i j v : ℂ) • genSpinCross hbar i j v
          else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [hD_diag]
    · simp [hij]
  have h_H :
      spinHamiltonian hbar J D mu B =
        latticeSpinHamiltonian (⊤ : SimpleGraph (Fin n)) hbar J D mu B + c • 1 := by
    rw [spinHamiltonian_def, latticeSpinHamiltonian_def, h_sum_eq, ← h_dmi_eq, smul_add,
      smul_smul]
    simp only [c]
    abel
  rw [h_H, Ring.lie_def, Ring.lie_def]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  abel

/-- Two-spin benchmark DMI array ($D_{10} = -D_{01} = (0, 0, |D|)$ in $0$-based indexing). -/
def twoSpinBenchmarkDMI (dMag : ℝ) (i j : Fin 2) (v : Fin 3) : ℝ :=
  if v = 2 then
    if i = 0 ∧ j = 1 then -dMag
    else if i = 1 ∧ j = 0 then dMag
    else 0
  else 0

/-- Definitional expansion of `twoSpinBenchmarkDMI`. -/
theorem twoSpinBenchmarkDMI_def (dMag : ℝ) (i j : Fin 2) (v : Fin 3) :
    twoSpinBenchmarkDMI dMag i j v =
      if v = 2 then
        if i = 0 ∧ j = 1 then -dMag
        else if i = 1 ∧ j = 0 then dMag
        else 0
      else 0  := by rfl

/-- Entrywise evaluation of `twoSpinBenchmarkDMI`. -/
@[simp, grind =]
theorem twoSpinBenchmarkDMI_apply (dMag : ℝ) (i j : Fin 2) (v : Fin 3) :
    twoSpinBenchmarkDMI dMag i j v =
      if v = 2 then
        if i = 0 ∧ j = 1 then -dMag
        else if i = 1 ∧ j = 0 then dMag
        else 0
      else 0  := by rfl

/-- Antisymmetry of `twoSpinBenchmarkDMI`. -/
theorem twoSpinBenchmarkDMI_antisymm (dMag : ℝ) (i j : Fin 2) (v : Fin 3) :
    twoSpinBenchmarkDMI dMag i j v = -twoSpinBenchmarkDMI dMag j i v := by
  fin_cases i <;> fin_cases j <;> fin_cases v <;> simp [twoSpinBenchmarkDMI]

/-- Two-spin benchmark magnetic field $B = |B|(1, 0, 0)$. -/
def twoSpinBenchmarkField (bMag : ℝ) (v : Fin 3) : ℝ :=
  if v = 0 then bMag else 0

/-- Definitional expansion of `twoSpinBenchmarkField`. -/
theorem twoSpinBenchmarkField_def (bMag : ℝ) :
    twoSpinBenchmarkField bMag = fun v ↦ if v = 0 then bMag else 0  := by rfl

/-- Evaluation of `twoSpinBenchmarkField`. -/
@[simp, grind =]
theorem twoSpinBenchmarkField_apply (bMag : ℝ) (v : Fin 3) :
    twoSpinBenchmarkField bMag v = if v = 0 then bMag else 0  := by rfl

/-- Two-spin benchmark Heisenberg–DMI–Zeeman Hamiltonian (`main_doc.tex:399-400`). -/
noncomputable def twoSpinBenchmarkHamiltonian (hbar J dMag mu bMag : ℝ) :
    Matrix (SpinConfig 2) (SpinConfig 2) ℂ :=
  spinHamiltonian hbar J (twoSpinBenchmarkDMI dMag) mu (twoSpinBenchmarkField bMag)

/-- Definitional expansion of `twoSpinBenchmarkHamiltonian`. -/
theorem twoSpinBenchmarkHamiltonian_def (hbar J dMag mu bMag : ℝ) :
    twoSpinBenchmarkHamiltonian hbar J dMag mu bMag =
      spinHamiltonian hbar J (twoSpinBenchmarkDMI dMag) mu (twoSpinBenchmarkField bMag)  := by rfl

/-- Hermiticity of the two-spin benchmark Hamiltonian. -/
theorem isHermitian_twoSpinBenchmarkHamiltonian (hbar J dMag mu bMag : ℝ) :
    (twoSpinBenchmarkHamiltonian hbar J dMag mu bMag).IsHermitian :=
  isHermitian_spinHamiltonian hbar J (twoSpinBenchmarkDMI dMag) mu (twoSpinBenchmarkField bMag)
    (twoSpinBenchmarkDMI_antisymm dMag)

/-! ### 16-Spin Periodic Triangular Lattice (Figure 1, `Lattices.png`) -/

private def triTorusSteps : Finset (Fin 4 × Fin 4) :=
  {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}

/-- Vertex type `Fin 4 × Fin 4` of the 4×4 periodic triangular lattice. -/
abbrev TriangularTorus16Site : Type := Fin 4 × Fin 4

/-- The 4×4 periodic triangular lattice graph on `Fin 4 × Fin 4` illustrated in Figure 1
(`Lattices.png`, `main_doc.tex:365-373`). Each vertex has 6 nearest neighbors given by the torus
displacements $\pm(1,0), \pm(0,1), \pm(1,1) \pmod{4}$. -/
def triangularTorus16 : SimpleGraph (Fin 4 × Fin 4) where
  Adj i j := (j.1 - i.1, j.2 - i.2) ∈ triTorusSteps
  symm := ⟨by
    intro i j h
    have hstep : ∀ a b : Fin 4, (a, b) ∈ triTorusSteps → (-a, -b) ∈ triTorusSteps := by
      decide
    simpa [neg_sub] using hstep (j.1 - i.1) (j.2 - i.2) h⟩
  loopless := ⟨by
    intro i h
    simp [triTorusSteps] at h⟩

/-- Adjacency criterion for `triangularTorus16`. -/
@[simp, grind =]
theorem triangularTorus16_adj_iff (i j : Fin 4 × Fin 4) :
    triangularTorus16.Adj i j ↔
      (j.1 - i.1, j.2 - i.2) ∈
        ({(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)} : Finset (Fin 4 × Fin 4)) :=
  Iff.rfl

instance : DecidableRel triangularTorus16.Adj :=
  fun i j ↦ decidable_of_iff' _ (triangularTorus16_adj_iff i j)

/-- The 4×4 periodic triangular lattice has exactly $16$ spin sites. -/
theorem card_triangularTorus16_vertices : Fintype.card TriangularTorus16Site = 16 := by
  decide

/-- The 4×4 periodic triangular lattice is 6-regular. -/
theorem triangularTorus16_isRegularOfDegree :
    triangularTorus16.IsRegularOfDegree 6 := by
  intro i
  fin_cases i <;> decide

/-- Quotient compatibility between `triangularTorus16` and `SimpleGraph.triangularLatticeGraph`
from `PaperLib.Combinatorics.Grid.TriangularLattice`. -/
theorem triangularTorus16_adj_iff_exists_triangularLatticeGraph (p q : Fin 4 × Fin 4) :
    triangularTorus16.Adj p q ↔
      ∃ p' q' : ℤ × ℤ,
        p'.1 % 4 = p.1.val ∧ p'.2 % 4 = p.2.val ∧
        q'.1 % 4 = q.1.val ∧ q'.2 % 4 = q.2.val ∧
        SimpleGraph.triangularLatticeGraph.Adj p' q' := by
  constructor
  · intro hpq
    have of_step (dx dy : ℤ)
        (hstep : (dx, dy) ∈
          ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)))
        (hq1 : ((p.1.val : ℤ) + dx) % 4 = q.1.val)
        (hq2 : ((p.2.val : ℤ) + dy) % 4 = q.2.val) :
        ∃ p' q' : ℤ × ℤ,
          p'.1 % 4 = p.1.val ∧ p'.2 % 4 = p.2.val ∧
          q'.1 % 4 = q.1.val ∧ q'.2 % 4 = q.2.val ∧
          SimpleGraph.triangularLatticeGraph.Adj p' q' := by
      refine ⟨((p.1.val : ℤ), (p.2.val : ℤ)),
        ((p.1.val : ℤ) + dx, (p.2.val : ℤ) + dy), ?_, ?_, hq1, hq2, ?_⟩
      · omega
      · omega
      · rw [← SimpleGraph.mem_triangularNeighbors, SimpleGraph.triangularNeighbors_def]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sub_eq_add_neg]
    rw [triangularTorus16_adj_iff] at hpq
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hq1 : q.1 = p.1 + 1 := eq_add_of_sub_eq' h1
      have hq2 : q.2 = p.2 := sub_eq_zero.mp h2
      refine of_step 1 0 (by simp) ?_ ?_
      · rw [hq1, Fin.val_add]; omega
      · rw [hq2]; omega
    · have hq1 : q.1 = p.1 + 3 := eq_add_of_sub_eq' h1
      have hq2 : q.2 = p.2 := sub_eq_zero.mp h2
      refine of_step (-1) 0 (by simp) ?_ ?_
      · rw [hq1, Fin.val_add]; omega
      · rw [hq2]; omega
    · have hq1 : q.1 = p.1 := sub_eq_zero.mp h1
      have hq2 : q.2 = p.2 + 1 := eq_add_of_sub_eq' h2
      refine of_step 0 1 (by simp) ?_ ?_
      · rw [hq1]; omega
      · rw [hq2, Fin.val_add]; omega
    · have hq1 : q.1 = p.1 := sub_eq_zero.mp h1
      have hq2 : q.2 = p.2 + 3 := eq_add_of_sub_eq' h2
      refine of_step 0 (-1) (by simp) ?_ ?_
      · rw [hq1]; omega
      · rw [hq2, Fin.val_add]; omega
    · have hq1 : q.1 = p.1 + 1 := eq_add_of_sub_eq' h1
      have hq2 : q.2 = p.2 + 1 := eq_add_of_sub_eq' h2
      refine of_step 1 1 (by simp) ?_ ?_
      · rw [hq1, Fin.val_add]; omega
      · rw [hq2, Fin.val_add]; omega
    · have hq1 : q.1 = p.1 + 3 := eq_add_of_sub_eq' h1
      have hq2 : q.2 = p.2 + 3 := eq_add_of_sub_eq' h2
      refine of_step (-1) (-1) (by simp) ?_ ?_
      · rw [hq1, Fin.val_add]; omega
      · rw [hq2, Fin.val_add]; omega
  · rintro ⟨⟨px, py⟩, ⟨qx, qy⟩, hp1, hp2, hq1, hq2, hadj⟩
    rw [triangularTorus16_adj_iff]
    rw [← SimpleGraph.mem_triangularNeighbors, SimpleGraph.triangularNeighbors_def] at hadj
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hadj
    have hstep1 : (q.1 - p.1).val = ((qx - px) % 4).toNat := by
      rw [Fin.val_sub]
      omega
    have hstep2 : (q.2 - p.2).val = ((qy - py) % 4).toNat := by
      rw [Fin.val_sub]
      omega
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : q.1 - p.1 = 1 := Fin.ext (by rw [hstep1, show qx - px = 1 by omega]; decide)
      have hb : q.2 - p.2 = 0 := Fin.ext (by rw [hstep2, show qy - py = 0 by omega]; decide)
      rw [ha, hb]; decide
    · have ha : q.1 - p.1 = 3 := Fin.ext (by rw [hstep1, show qx - px = -1 by omega]; decide)
      have hb : q.2 - p.2 = 0 := Fin.ext (by rw [hstep2, show qy - py = 0 by omega]; decide)
      rw [ha, hb]; decide
    · have ha : q.1 - p.1 = 0 := Fin.ext (by rw [hstep1, show qx - px = 0 by omega]; decide)
      have hb : q.2 - p.2 = 1 := Fin.ext (by rw [hstep2, show qy - py = 1 by omega]; decide)
      rw [ha, hb]; decide
    · have ha : q.1 - p.1 = 0 := Fin.ext (by rw [hstep1, show qx - px = 0 by omega]; decide)
      have hb : q.2 - p.2 = 3 := Fin.ext (by rw [hstep2, show qy - py = -1 by omega]; decide)
      rw [ha, hb]; decide
    · have ha : q.1 - p.1 = 1 := Fin.ext (by rw [hstep1, show qx - px = 1 by omega]; decide)
      have hb : q.2 - p.2 = 1 := Fin.ext (by rw [hstep2, show qy - py = 1 by omega]; decide)
      rw [ha, hb]; decide
    · have ha : q.1 - p.1 = 3 := Fin.ext (by rw [hstep1, show qx - px = -1 by omega]; decide)
      have hb : q.2 - p.2 = 3 := Fin.ext (by rw [hstep2, show qy - py = -1 by omega]; decide)
      rw [ha, hb]; decide

/-- Translation automorphisms of `triangularTorus16` (`main_doc.tex:442`). -/
def triangularTorus16TranslateIso (t : Fin 4 × Fin 4) :
    triangularTorus16 ≃g triangularTorus16 where
  toEquiv := Equiv.addRight t
  map_rel_iff' := by
    intro i j
    simp [triangularTorus16_adj_iff]

/-- Underlying equivalence of `triangularTorus16TranslateIso`. -/
theorem triangularTorus16TranslateIso_toEquiv (t : Fin 4 × Fin 4) :
    (triangularTorus16TranslateIso t).toEquiv = Equiv.addRight t  := by rfl

/-- Vertex action of `triangularTorus16TranslateIso`. -/
@[simp, grind =]
theorem triangularTorus16TranslateIso_apply (t i : Fin 4 × Fin 4) :
    triangularTorus16TranslateIso t i = i + t  := by rfl

private noncomputable def bondVecOfStep (d : Fin 4 × Fin 4) (v : Fin 3) : ℝ :=
  match d.1.val, d.2.val with
  | 1, 0 => if v = 0 then 1 else 0
  | 3, 0 => if v = 0 then -1 else 0
  | 0, 1 => if v = 0 then -(1 / 2 : ℝ) else if v = 1 then Real.sqrt 3 / 2 else 0
  | 0, 3 => if v = 0 then (1 / 2 : ℝ) else if v = 1 then -(Real.sqrt 3 / 2) else 0
  | 1, 1 => if v = 0 then (1 / 2 : ℝ) else if v = 1 then Real.sqrt 3 / 2 else 0
  | 3, 3 => if v = 0 then -(1 / 2 : ℝ) else if v = 1 then -(Real.sqrt 3 / 2) else 0
  | _, _ => 0

private theorem bondVecOfStep_neg (a b : Fin 4) (v : Fin 3) :
    bondVecOfStep (a, b) v = -bondVecOfStep (-a, -b) v := by
  have hneg : ∀ x : Fin 4, (-x).val = (4 - x.val) % 4 := by
    intro x; fin_cases x <;> decide
  fin_cases a <;> fin_cases b <;> fin_cases v <;>
    simp [bondVecOfStep, hneg]

/-- Euclidean bond unit vector in the $xy$-plane for nearest neighbors on `triangularTorus16`:
$(1, 0, 0)$ for horizontal bonds $(1,0)$, $(-1/2, \sqrt{3}/2, 0)$ for $(0,1)$, and
$(1/2, \sqrt{3}/2, 0)$ for $(1,1)$ (`Lattices.png`). -/
noncomputable def triangularTorus16BondVec (i j : Fin 4 × Fin 4) (v : Fin 3) : ℝ :=
  bondVecOfStep (j.1 - i.1, j.2 - i.2) v

/-- Definitional expansion of `triangularTorus16BondVec`. -/
theorem triangularTorus16BondVec_def (i j : Fin 4 × Fin 4) (v : Fin 3) :
    triangularTorus16BondVec i j v =
      match (j.1 - i.1).val, (j.2 - i.2).val with
      | 1, 0 => if v = 0 then 1 else 0
      | 3, 0 => if v = 0 then -1 else 0
      | 0, 1 => if v = 0 then -(1 / 2 : ℝ) else if v = 1 then Real.sqrt 3 / 2 else 0
      | 0, 3 => if v = 0 then (1 / 2 : ℝ) else if v = 1 then -(Real.sqrt 3 / 2) else 0
      | 1, 1 => if v = 0 then (1 / 2 : ℝ) else if v = 1 then Real.sqrt 3 / 2 else 0
      | 3, 3 => if v = 0 then -(1 / 2 : ℝ) else if v = 1 then -(Real.sqrt 3 / 2) else 0
      | _, _ => 0  := by rfl

/-- Reversing the bond negates `triangularTorus16BondVec`. -/
theorem triangularTorus16BondVec_antisymm (i j : Fin 4 × Fin 4) (v : Fin 3) :
    triangularTorus16BondVec i j v = -triangularTorus16BondVec j i v := by
  rw [triangularTorus16BondVec, triangularTorus16BondVec,
    show i.1 - j.1 = -(j.1 - i.1) from (neg_sub _ _).symm,
    show i.2 - j.2 = -(j.2 - i.2) from (neg_sub _ _).symm]
  exact bondVecOfStep_neg (j.1 - i.1) (j.2 - i.2) v

/-- In-plane perpendicular DMI vector `D_{ij}` on `triangularTorus16` (`Lattices.png`,
`main_doc.tex:371,442`), obtained by rotating `triangularTorus16BondVec i j` by $90^\circ$ in the
$xy$-plane and scaling by `dMag`. -/
noncomputable def triangularTorus16InPlaneDMI (dMag : ℝ) (i j : Fin 4 × Fin 4) (v : Fin 3) :
    ℝ :=
  match v with
  | ⟨0, _⟩ => -dMag * triangularTorus16BondVec i j 1
  | ⟨1, _⟩ => dMag * triangularTorus16BondVec i j 0
  | ⟨2, _⟩ => 0

/-- Definitional expansion of `triangularTorus16InPlaneDMI`. -/
theorem triangularTorus16InPlaneDMI_def (dMag : ℝ) (i j : Fin 4 × Fin 4) (v : Fin 3) :
    triangularTorus16InPlaneDMI dMag i j v =
      match v with
      | ⟨0, _⟩ => -dMag * triangularTorus16BondVec i j 1
      | ⟨1, _⟩ => dMag * triangularTorus16BondVec i j 0
      | ⟨2, _⟩ => 0  := by rfl

/-- Component $0$ ($x$) of `triangularTorus16InPlaneDMI`. -/
@[simp, grind =]
theorem triangularTorus16InPlaneDMI_zero (dMag : ℝ) (i j : Fin 4 × Fin 4) :
    triangularTorus16InPlaneDMI dMag i j 0 = -dMag * triangularTorus16BondVec i j 1  := by rfl

/-- Component $1$ ($y$) of `triangularTorus16InPlaneDMI`. -/
@[simp, grind =]
theorem triangularTorus16InPlaneDMI_one (dMag : ℝ) (i j : Fin 4 × Fin 4) :
    triangularTorus16InPlaneDMI dMag i j 1 = dMag * triangularTorus16BondVec i j 0  := by rfl

/-- Component $2$ ($z$) of `triangularTorus16InPlaneDMI`. -/
@[simp, grind =]
theorem triangularTorus16InPlaneDMI_two (dMag : ℝ) (i j : Fin 4 × Fin 4) :
    triangularTorus16InPlaneDMI dMag i j 2 = 0  := by rfl

/-- Antisymmetry $D_{ij} = -D_{ji}$ of `triangularTorus16InPlaneDMI`. -/
theorem triangularTorus16InPlaneDMI_antisymm (dMag : ℝ) (i j : Fin 4 × Fin 4) (v : Fin 3) :
    triangularTorus16InPlaneDMI dMag i j v = -triangularTorus16InPlaneDMI dMag j i v := by
  fin_cases v <;>
    simp [triangularTorus16InPlaneDMI, triangularTorus16BondVec_antisymm i j]

/-- `triangularTorus16InPlaneDMI` is strictly in-plane ($z$-component $0$). -/
theorem triangularTorus16InPlaneDMI_z_eq_zero (dMag : ℝ) (i j : Fin 4 × Fin 4) :
    triangularTorus16InPlaneDMI dMag i j 2 = 0  := by rfl

/-- `triangularTorus16InPlaneDMI` is perpendicular to the bond vector `triangularTorus16BondVec`.
-/
theorem triangularTorus16InPlaneDMI_dot_bondVec_eq_zero (dMag : ℝ) (i j : Fin 4 × Fin 4) :
    ∑ v : Fin 3, triangularTorus16InPlaneDMI dMag i j v * triangularTorus16BondVec i j v = 0 := by
  simp [Fin.sum_univ_three, triangularTorus16InPlaneDMI]
  ring

/-- Along every edge of `triangularTorus16`, `triangularTorus16InPlaneDMI` has squared Euclidean
norm `dMag ^ 2`. -/
theorem triangularTorus16InPlaneDMI_norm_sq_of_adj (dMag : ℝ) {i j : Fin 4 × Fin 4}
    (hadj : triangularTorus16.Adj i j) :
    ∑ v : Fin 3, (triangularTorus16InPlaneDMI dMag i j v) ^ 2 = dMag ^ 2 := by
  have hlhs : ∑ v : Fin 3, (triangularTorus16InPlaneDMI dMag i j v) ^ 2 =
      dMag ^ 2 * ((bondVecOfStep (j.1 - i.1, j.2 - i.2) 0) ^ 2 +
        (bondVecOfStep (j.1 - i.1, j.2 - i.2) 1) ^ 2) := by
    rw [Fin.sum_univ_three, triangularTorus16InPlaneDMI_z_eq_zero]
    simp only [triangularTorus16InPlaneDMI, triangularTorus16BondVec]
    ring
  rw [hlhs]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv0 : (0 : Fin 3) = 0 := rfl
  have hv10 : (1 : Fin 3) ≠ 0 := by decide
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [triangularTorus16_adj_iff] at hadj
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hadj
  have hunit : (bondVecOfStep (j.1 - i.1, j.2 - i.2) 0) ^ 2 +
      (bondVecOfStep (j.1 - i.1, j.2 - i.2) 1) ^ 2 = 1 := by
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; norm_num [bondVecOfStep, hv0, hv10]
    · rw [h1, h2]; norm_num [bondVecOfStep, hv0, hv10, h3]
    · rw [h1, h2]
      simp only [bondVecOfStep, Fin.val_zero, Fin.val_one, ↓reduceIte, hv10]
      ring_nf; rw [hsq3]; norm_num
    · rw [h1, h2]
      simp only [bondVecOfStep, Fin.val_zero, h3, ↓reduceIte, hv10]
      ring_nf; rw [hsq3]; norm_num
    · rw [h1, h2]
      simp only [bondVecOfStep, Fin.val_one, ↓reduceIte, hv10]
      ring_nf; rw [hsq3]; norm_num
    · rw [h1, h2]
      simp only [bondVecOfStep, h3, ↓reduceIte, hv10]
      ring_nf; rw [hsq3]; norm_num
  rw [hunit, mul_one]

/-- 16-spin periodic triangular-lattice Heisenberg–DMI–Zeeman Hamiltonian (`main_doc.tex:442`)
with nearest-neighbor exchange $J$, in-plane perpendicular DMI of magnitude $|dMag|$, and
$z$-aligned magnetic field $B = (0, 0, bMag)$. -/
noncomputable def triangularTorus16Hamiltonian (hbar J dMag mu bMag : ℝ) :
    Matrix (SiteSpinConfig (Fin 4 × Fin 4)) (SiteSpinConfig (Fin 4 × Fin 4)) ℂ :=
  latticeSpinHamiltonian triangularTorus16 hbar J (triangularTorus16InPlaneDMI dMag) mu
    (fun v ↦ if v = 2 then bMag else 0)

/-- Definitional expansion of `triangularTorus16Hamiltonian`. -/
theorem triangularTorus16Hamiltonian_def (hbar J dMag mu bMag : ℝ) :
    triangularTorus16Hamiltonian hbar J dMag mu bMag =
      latticeSpinHamiltonian triangularTorus16 hbar J (triangularTorus16InPlaneDMI dMag) mu
        (fun v ↦ if v = 2 then bMag else 0)  := by rfl

/-- The 16-spin periodic triangular-lattice Hamiltonian is Hermitian. -/
theorem isHermitian_triangularTorus16Hamiltonian (hbar J dMag mu bMag : ℝ) :
    (triangularTorus16Hamiltonian hbar J dMag mu bMag).IsHermitian :=
  isHermitian_latticeSpinHamiltonian triangularTorus16 hbar J
    (triangularTorus16InPlaneDMI dMag) mu (fun v ↦ if v = 2 then bMag else 0)

/-! ### Initial Quantum States via `QuantumInformation.ketbraMatrix` -/

section KetBraBridges

variable {M : Type*} [Fintype M]

/-- If $\sum_x |\psi(x)|^2 = 1$, then `QuantumInformation.ketbraMatrix ψ` has trace $1$. -/
theorem trace_ketbraMatrix_of_sum_normSq_eq_one {ψ : M → ℂ}
    (hψ : ∑ x : M, Complex.normSq (ψ x) = 1) :
    (QuantumInformation.ketbraMatrix ψ).trace = 1 := by
  rw [QuantumInformation.trace_ketbraMatrix]
  have hnorm : (∑ x : M, ‖ψ x‖ ^ 2) = 1 := by
    simpa [Complex.normSq_eq_norm_sq] using hψ
  rw [hnorm, Complex.ofReal_one]

/-- If $\sum_x |\psi(x)|^2 = 1$, then `QuantumInformation.ketbraMatrix ψ` is a canonical
`Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_ketbraMatrix_of_sum_normSq_eq_one {ψ : M → ℂ}
    (hψ : ∑ x : M, Complex.normSq (ψ x) = 1) :
    (QuantumInformation.ketbraMatrix ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨QuantumInformation.posSemidef_ketbraMatrix ψ,
      trace_ketbraMatrix_of_sum_normSq_eq_one hψ⟩

/-- Squaring `ketbraMatrix ψ` scales it by $\sum_x |\psi(x)|^2$. -/
theorem ketbraMatrix_mul_ketbraMatrix (ψ : M → ℂ) :
    QuantumInformation.ketbraMatrix ψ * QuantumInformation.ketbraMatrix ψ =
      (∑ x : M, (Complex.normSq (ψ x) : ℂ)) • QuantumInformation.ketbraMatrix ψ := by
  ext x y
  simp only [Matrix.mul_apply, QuantumInformation.ketbraMatrix_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz : star (ψ z) * ψ z = (Complex.normSq (ψ z) : ℂ) := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj]
  calc ψ x * star (ψ z) * (ψ z * star (ψ y))
    _ = (star (ψ z) * ψ z) * (ψ x * star (ψ y)) := by ring
    _ = (Complex.normSq (ψ z) : ℂ) * (ψ x * star (ψ y)) := by rw [hz]

/-- If $\sum_x |\psi(x)|^2 = 1$, then `ketbraMatrix ψ` is idempotent. -/
theorem ketbraMatrix_mul_self_of_sum_normSq_eq_one {ψ : M → ℂ}
    (hψ : ∑ x : M, Complex.normSq (ψ x) = 1) :
    QuantumInformation.ketbraMatrix ψ * QuantumInformation.ketbraMatrix ψ =
      QuantumInformation.ketbraMatrix ψ := by
  rw [ketbraMatrix_mul_ketbraMatrix, ← Complex.ofReal_sum, hψ, Complex.ofReal_one, one_smul]

/-- Rank-1 sandwich identity $\ket{\psi}\bra{\psi} A \ket{\psi}\bra{\psi} =
\mathrm{Tr}(A\ket{\psi}\bra{\psi})\ket{\psi}\bra{\psi}$. -/
theorem ketbraMatrix_mul_right_mul_self (ψ : M → ℂ) (A : Matrix M M ℂ) :
    QuantumInformation.ketbraMatrix ψ * A * QuantumInformation.ketbraMatrix ψ =
      (A * QuantumInformation.ketbraMatrix ψ).trace • QuantumInformation.ketbraMatrix ψ := by
  ext x y
  simp only [Matrix.mul_apply, QuantumInformation.ketbraMatrix_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  ring

end KetBraBridges

/-- Antiferromagnetic basis configuration $\mathrm{afConfig}(n, idx)(l) = (l + 1 + idx) \bmod 2$
(`main_doc.tex:381`). -/
def afConfig (n : ℕ) (idx : ℕ) (l : Fin n) : Fin 2 :=
  ⟨(l.val + 1 + idx) % 2, Nat.mod_lt _ (by decide)⟩

/-- Coordinate evaluation of `afConfig`. -/
@[simp, grind =]
theorem afConfig_apply (n : ℕ) (idx : ℕ) (l : Fin n) :
    (afConfig n idx l).val = (l.val + 1 + idx) % 2  := by rfl

/-- Antiferromagnetic state vector $\ket{\mathrm{AF}_i}$. -/
def afState (n : ℕ) (idx : ℕ) : SpinConfig n → ℂ :=
  fun x ↦ if x = afConfig n idx then 1 else 0

/-- Evaluation of `afState`. -/
@[simp, grind =]
theorem afState_apply (n : ℕ) (idx : ℕ) (x : SpinConfig n) :
    afState n idx x = if x = afConfig n idx then 1 else 0  := by rfl

/-- Antiferromagnetic pure density matrix $\ket{\mathrm{AF}_i}\bra{\mathrm{AF}_i}$. -/
def afDensityMatrix (n : ℕ) (idx : ℕ) : Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  QuantumInformation.ketbraMatrix (afState n idx)

/-- Definitional expansion of `afDensityMatrix`. -/
theorem afDensityMatrix_def (n : ℕ) (idx : ℕ) :
    afDensityMatrix n idx = QuantumInformation.ketbraMatrix (afState n idx)  := by rfl

/-- Entrywise evaluation of `afDensityMatrix`. -/
theorem afDensityMatrix_apply (n : ℕ) (idx : ℕ) (x y : SpinConfig n) :
    afDensityMatrix n idx x y = afState n idx x * star (afState n idx y)  := by rfl

/-- Normalization of `afState n idx`. -/
theorem sum_normSq_afState (n idx : ℕ) :
    ∑ x : SpinConfig n, Complex.normSq (afState n idx x) = 1 := by
  rw [Finset.sum_eq_single (afConfig n idx)]
  · simp [afState]
  · intro x _ hx; simp [afState, hx]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- `afDensityMatrix n idx` is a canonical `Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_afDensityMatrix (n idx : ℕ) :
    (afDensityMatrix n idx).IsDensityMatrix :=
  isDensityMatrix_ketbraMatrix_of_sum_normSq_eq_one (sum_normSq_afState n idx)

/-- `afDensityMatrix n idx` is Hermitian. -/
theorem isHermitian_afDensityMatrix (n idx : ℕ) :
    (afDensityMatrix n idx).IsHermitian :=
  (isDensityMatrix_afDensityMatrix n idx).isHermitian

/-- `afDensityMatrix n idx` is positive semidefinite. -/
theorem posSemidef_afDensityMatrix (n idx : ℕ) :
    (afDensityMatrix n idx).PosSemidef :=
  (isDensityMatrix_afDensityMatrix n idx).posSemidef

/-- `afDensityMatrix n idx` has trace $1$. -/
theorem trace_afDensityMatrix (n idx : ℕ) :
    (afDensityMatrix n idx).trace = 1 :=
  (isDensityMatrix_afDensityMatrix n idx).trace

/-- `afDensityMatrix n idx` is idempotent. -/
theorem afDensityMatrix_mul_self (n idx : ℕ) :
    afDensityMatrix n idx * afDensityMatrix n idx = afDensityMatrix n idx :=
  ketbraMatrix_mul_self_of_sum_normSq_eq_one (sum_normSq_afState n idx)

/-- All-zero spin configuration $\ket{0}^{\otimes n}$. -/
def allZeroConfig (n : ℕ) : SpinConfig n := fun _ ↦ 0

/-- Evaluation of `allZeroConfig`. -/
@[simp, grind =]
theorem allZeroConfig_apply (n : ℕ) (l : Fin n) : allZeroConfig n l = 0  := by rfl

/-- All-one spin configuration $\ket{1}^{\otimes n}$. -/
def allOneConfig (n : ℕ) : SpinConfig n := fun _ ↦ 1

/-- Evaluation of `allOneConfig`. -/
@[simp, grind =]
theorem allOneConfig_apply (n : ℕ) (l : Fin n) : allOneConfig n l = 1  := by rfl

/-- For $n > 0$, `allZeroConfig n ≠ allOneConfig n`. -/
theorem allZeroConfig_ne_allOneConfig {n : ℕ} (hn : 0 < n) :
    allZeroConfig n ≠ allOneConfig n := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp at h0

/-- Generalized GHZ state $\ket{\mathrm{GHZ}} = \frac{1}{\sqrt{2}}(\ket{0}^{\otimes n} +
\ket{1}^{\otimes n})$ (`main_doc.tex:385`). -/
noncomputable def ghzState (n : ℕ) : SpinConfig n → ℂ :=
  fun x ↦
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((if x = allZeroConfig n then 1 else 0) + (if x = allOneConfig n then 1 else 0))

/-- Definitional expansion of `ghzState`. -/
theorem ghzState_def (n : ℕ) :
    ghzState n =
      fun x ↦
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((if x = allZeroConfig n then 1 else 0) + (if x = allOneConfig n then 1 else 0)) :=
  by rfl

/-- Evaluation of `ghzState`. -/
@[simp, grind =]
theorem ghzState_apply (n : ℕ) (x : SpinConfig n) :
    ghzState n x =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if x = allZeroConfig n then 1 else 0) + (if x = allOneConfig n then 1 else 0))  := by rfl

/-- Generalized GHZ density matrix $\ket{\mathrm{GHZ}}\bra{\mathrm{GHZ}}$. -/
noncomputable def ghzDensityMatrix (n : ℕ) : Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  QuantumInformation.ketbraMatrix (ghzState n)

/-- Definitional expansion of `ghzDensityMatrix`. -/
theorem ghzDensityMatrix_def (n : ℕ) :
    ghzDensityMatrix n = QuantumInformation.ketbraMatrix (ghzState n)  := by rfl

/-- Entrywise evaluation of `ghzDensityMatrix`. -/
theorem ghzDensityMatrix_apply (n : ℕ) (x y : SpinConfig n) :
    ghzDensityMatrix n x y = ghzState n x * star (ghzState n y)  := by rfl

/-- Normalization of `ghzState n` for $n > 0$. -/
theorem sum_normSq_ghzState {n : ℕ} (hn : 0 < n) :
    ∑ x : SpinConfig n, Complex.normSq (ghzState n x) = 1 := by
  have hne : allZeroConfig n ≠ allOneConfig n := allZeroConfig_ne_allOneConfig hn
  have hterm : ∀ x : SpinConfig n,
      Complex.normSq (ghzState n x) =
        (1 / 2 : ℝ) *
          ((if x = allZeroConfig n then 1 else 0) + (if x = allOneConfig n then 1 else 0)) := by
    intro x
    by_cases h0 : x = allZeroConfig n
    · subst h0; simp [hne, Complex.normSq_ofReal]
    · by_cases h1 : x = allOneConfig n
      · subst h1; simp [Ne.symm hne, Complex.normSq_ofReal]
      · simp [h0, h1]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  norm_num

/-- `ghzDensityMatrix n` is a canonical `Matrix.IsDensityMatrix` for $n > 0$. -/
theorem isDensityMatrix_ghzDensityMatrix {n : ℕ} (hn : 0 < n) :
    (ghzDensityMatrix n).IsDensityMatrix :=
  isDensityMatrix_ketbraMatrix_of_sum_normSq_eq_one (sum_normSq_ghzState hn)

/-- `ghzDensityMatrix n` is Hermitian. -/
theorem isHermitian_ghzDensityMatrix (n : ℕ) : (ghzDensityMatrix n).IsHermitian :=
  QuantumInformation.isHermitian_ketbraMatrix (ghzState n)

/-- `ghzDensityMatrix n` is positive semidefinite. -/
theorem posSemidef_ghzDensityMatrix (n : ℕ) : (ghzDensityMatrix n).PosSemidef :=
  QuantumInformation.posSemidef_ketbraMatrix (ghzState n)

/-- `ghzDensityMatrix n` has trace $1$ for $n > 0$. -/
theorem trace_ghzDensityMatrix {n : ℕ} (hn : 0 < n) : (ghzDensityMatrix n).trace = 1 :=
  (isDensityMatrix_ghzDensityMatrix hn).trace

/-- `ghzDensityMatrix n` is idempotent for $n > 0$. -/
theorem ghzDensityMatrix_mul_self {n : ℕ} (hn : 0 < n) :
    ghzDensityMatrix n * ghzDensityMatrix n = ghzDensityMatrix n :=
  ketbraMatrix_mul_self_of_sum_normSq_eq_one (sum_normSq_ghzState hn)

/-- Collective spin-flip operator $X = \frac{2}{\hbar\sqrt{n}}\sum_{i=1}^n S_i^x$
(`main_doc.tex:389`). -/
noncomputable def wFlipOperator (n : ℕ) (hbar : ℝ) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  ((2 / (hbar * Real.sqrt n) : ℝ) : ℂ) • ∑ i : Fin n, spinOp hbar i 0

/-- Definitional expansion of `wFlipOperator`. -/
theorem wFlipOperator_def (n : ℕ) (hbar : ℝ) :
    wFlipOperator n hbar =
      ((2 / (hbar * Real.sqrt n) : ℝ) : ℂ) • ∑ i : Fin n, spinOp hbar i 0 :=
  by rfl

/-- Generalized $W$ state vector $\ket{W} = X\ket{0}^{\otimes n}$ (`main_doc.tex:385`). -/
noncomputable def wState (n : ℕ) (hbar : ℝ) : SpinConfig n → ℂ :=
  (wFlipOperator n hbar).mulVec (fun x ↦ if x = allZeroConfig n then 1 else 0)

/-- Definitional expansion of `wState`. -/
theorem wState_def (n : ℕ) (hbar : ℝ) :
    wState n hbar =
      (wFlipOperator n hbar).mulVec (fun x ↦ if x = allZeroConfig n then 1 else 0) :=
  by rfl

/-- Generalized $W$ density matrix $\ket{W}\bra{W}$. -/
noncomputable def wDensityMatrix (n : ℕ) (hbar : ℝ) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  QuantumInformation.ketbraMatrix (wState n hbar)

/-- Definitional expansion of `wDensityMatrix`. -/
theorem wDensityMatrix_def (n : ℕ) (hbar : ℝ) :
    wDensityMatrix n hbar = QuantumInformation.ketbraMatrix (wState n hbar) :=
  by rfl

/-- Entrywise evaluation of `wDensityMatrix`. -/
theorem wDensityMatrix_apply (n : ℕ) (hbar : ℝ) (x y : SpinConfig n) :
    wDensityMatrix n hbar x y = wState n hbar x * star (wState n hbar y) :=
  by rfl

/-- For $\hbar \neq 0$, `wFlipOperator n hbar` simplifies to
$\frac{1}{\sqrt{n}}\sum_i \sigma_x^{(i)}$. -/
theorem wFlipOperator_eq_smul_sum_sitePauliMatrix (n : ℕ) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    wFlipOperator n hbar = ((1 / Real.sqrt n : ℝ) : ℂ) • ∑ i : Fin n, sitePauliMatrix i 0 := by
  simp only [wFlipOperator, genSpinOp_def, ← Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
  congr 2
  field_simp [hhbar]

/-- Single-excitation spin configurations `Function.update (allZeroConfig n) i 1` are pairwise
distinct. -/
theorem update_allZeroConfig_one_injective (n : ℕ) :
    Function.Injective (fun i : Fin n ↦ Function.update (allZeroConfig n) i 1) := by
  intro i j hij
  have h := congrFun hij i
  simp only [Function.update_self, Function.update_apply, allZeroConfig_apply] at h
  by_cases heq : i = j
  · exact heq
  · simp [heq] at h

private theorem sitePauliMatrix_zero_apply_allZeroConfig {n : ℕ} (i : Fin n)
    (x : SpinConfig n) :
    sitePauliMatrix i 0 x (allZeroConfig n) =
      if x = Function.update (allZeroConfig n) i 1 then 1 else 0 := by
  dsimp only [sitePauliMatrix]
  rw [genSitePauliMatrix_apply,
    ← prod_ite_site_eq x (Function.update (allZeroConfig n) i 1)]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  by_cases hli : l = i
  · subst hli
    generalize x l = a
    fin_cases a <;> simp
  · simp [hli, Matrix.one_apply]

/-- Explicit expansion of `wState n hbar` when $\hbar \neq 0$ over single-excitation
configurations `Function.update (allZeroConfig n) i 1`. -/
theorem wState_eq_of_ne_zero (n : ℕ) {hbar : ℝ} (hhbar : hbar ≠ 0) (x : SpinConfig n) :
    wState n hbar x =
      ((1 / Real.sqrt n : ℝ) : ℂ) *
        ∑ i : Fin n, if x = Function.update (allZeroConfig n) i 1 then 1 else 0 := by
  rw [wState_def, wFlipOperator_eq_smul_sum_sitePauliMatrix n hhbar]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sitePauliMatrix_zero_apply_allZeroConfig]

/-- Normalization of `wState n hbar` for $n > 0$ and $\hbar \neq 0$. -/
theorem sum_normSq_wState {n : ℕ} (hn : 0 < n) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    ∑ x : SpinConfig n, Complex.normSq (wState n hbar x) = 1 := by
  have hw := fun x ↦ wState_eq_of_ne_zero n hhbar x
  have hnorm : ∀ x : SpinConfig n,
      Complex.normSq (wState n hbar x) =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          if x = Function.update (allZeroConfig n) i 1 then (1 : ℝ) else 0 := by
    intro x
    rw [hw x, map_mul, Complex.normSq_ofReal]
    have hsq : (1 / Real.sqrt n) * (1 / Real.sqrt n) = 1 / (n : ℝ) := by
      have hpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hpos]
    rw [hsq]
    congr 1
    by_cases hex : ∃ i : Fin n, x = Function.update (allZeroConfig n) i 1
    · rcases hex with ⟨i₀, rfl⟩
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [(update_allZeroConfig_one_injective n).ne hj.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro j _ hj; simp [(update_allZeroConfig_one_injective n).ne hj.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · push Not at hex
      simp [hex]
  simp_rw [hnorm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : (∑ i : Fin n, ∑ x : SpinConfig n,
      if x = Function.update (allZeroConfig n) i 1 then (1 : ℝ) else 0) = (n : ℝ) := by
    simp
  rw [hsum, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')]

/-- `wDensityMatrix n hbar` is a canonical `Matrix.IsDensityMatrix` for $n > 0$ and
$\hbar \neq 0$. -/
theorem isDensityMatrix_wDensityMatrix {n : ℕ} (hn : 0 < n) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    (wDensityMatrix n hbar).IsDensityMatrix :=
  isDensityMatrix_ketbraMatrix_of_sum_normSq_eq_one (sum_normSq_wState hn hhbar)

/-- `wDensityMatrix n hbar` is Hermitian. -/
theorem isHermitian_wDensityMatrix (n : ℕ) (hbar : ℝ) :
    (wDensityMatrix n hbar).IsHermitian :=
  QuantumInformation.isHermitian_ketbraMatrix (wState n hbar)

/-- `wDensityMatrix n hbar` is positive semidefinite. -/
theorem posSemidef_wDensityMatrix (n : ℕ) (hbar : ℝ) :
    (wDensityMatrix n hbar).PosSemidef :=
  QuantumInformation.posSemidef_ketbraMatrix (wState n hbar)

/-- `wDensityMatrix n hbar` has trace $1$ for $n > 0$ and $\hbar \neq 0$. -/
theorem trace_wDensityMatrix {n : ℕ} (hn : 0 < n) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    (wDensityMatrix n hbar).trace = 1 :=
  (isDensityMatrix_wDensityMatrix hn hhbar).trace

/-- `wDensityMatrix n hbar` is idempotent for $n > 0$ and $\hbar \neq 0$. -/
theorem wDensityMatrix_mul_self {n : ℕ} (hn : 0 < n) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    wDensityMatrix n hbar * wDensityMatrix n hbar = wDensityMatrix n hbar :=
  ketbraMatrix_mul_self_of_sum_normSq_eq_one (sum_normSq_wState hn hhbar)

/-- Five-component initial mixed density matrix (`main_doc.tex:377`):
$\rho(0) = \frac{p_0}{2^n} I + p_1 \ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1} +
p_2 \ket{\mathrm{AF}_2}\bra{\mathrm{AF}_2} + p_3 \ket{\mathrm{GHZ}}\bra{\mathrm{GHZ}} +
p_4 \ket{W}\bra{W}$. -/
noncomputable def initialSpinDensity (n : ℕ) (hbar : ℝ) (p : Fin 5 → ℝ) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  ((p 0 / (2 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) +
    (p 1 : ℂ) • afDensityMatrix n 1 +
    (p 2 : ℂ) • afDensityMatrix n 2 +
    (p 3 : ℂ) • ghzDensityMatrix n +
    (p 4 : ℂ) • wDensityMatrix n hbar

/-- Definitional expansion of `initialSpinDensity`. -/
theorem initialSpinDensity_def (n : ℕ) (hbar : ℝ) (p : Fin 5 → ℝ) :
    initialSpinDensity n hbar p =
      ((p 0 / (2 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) +
        (p 1 : ℂ) • afDensityMatrix n 1 +
        (p 2 : ℂ) • afDensityMatrix n 2 +
        (p 3 : ℂ) • ghzDensityMatrix n +
        (p 4 : ℂ) • wDensityMatrix n hbar :=
  by rfl

/-- Entrywise evaluation of `initialSpinDensity`. -/
theorem initialSpinDensity_apply (n : ℕ) (hbar : ℝ) (p : Fin 5 → ℝ) (x y : SpinConfig n) :
    initialSpinDensity n hbar p x y =
      ((p 0 / (2 ^ n : ℝ) : ℝ) : ℂ) * (if x = y then 1 else 0) +
        (p 1 : ℂ) * afDensityMatrix n 1 x y +
        (p 2 : ℂ) * afDensityMatrix n 2 x y +
        (p 3 : ℂ) * ghzDensityMatrix n x y +
        (p 4 : ℂ) * wDensityMatrix n hbar x y := by
  simp [initialSpinDensity_def, Matrix.one_apply]

/-- `initialSpinDensity` is Hermitian for all real weights $p$. -/
theorem isHermitian_initialSpinDensity (n : ℕ) (hbar : ℝ) (p : Fin 5 → ℝ) :
    (initialSpinDensity n hbar p).IsHermitian :=
  ((((isHermitian_ofReal_smul (p 0 / (2 ^ n : ℝ)) Matrix.isHermitian_one).add
    (isHermitian_ofReal_smul (p 1) (isHermitian_afDensityMatrix n 1))).add
    (isHermitian_ofReal_smul (p 2) (isHermitian_afDensityMatrix n 2))).add
    (isHermitian_ofReal_smul (p 3) (isHermitian_ghzDensityMatrix n))).add
    (isHermitian_ofReal_smul (p 4) (isHermitian_wDensityMatrix n hbar))

private theorem posSemidef_ofReal_smul {M : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix M M ℂ} (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  rw [Complex.coe_smul]
  exact hA.smul hc

/-- If $p_i \ge 0$, `initialSpinDensity` is positive semidefinite. -/
theorem posSemidef_initialSpinDensity (n : ℕ) (hbar : ℝ) {p : Fin 5 → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) :
    (initialSpinDensity n hbar p).PosSemidef := by
  have hp0 : 0 ≤ p 0 / (2 ^ n : ℝ) := div_nonneg (hp_nonneg 0) (by positivity)
  exact ((((posSemidef_ofReal_smul hp0 Matrix.PosSemidef.one).add
    (posSemidef_ofReal_smul (hp_nonneg 1) (posSemidef_afDensityMatrix n 1))).add
    (posSemidef_ofReal_smul (hp_nonneg 2) (posSemidef_afDensityMatrix n 2))).add
    (posSemidef_ofReal_smul (hp_nonneg 3) (posSemidef_ghzDensityMatrix n))).add
    (posSemidef_ofReal_smul (hp_nonneg 4) (posSemidef_wDensityMatrix n hbar))

/-- For $n > 0$, $\hbar \neq 0$, and $\sum_i p_i = 1$, `initialSpinDensity` has trace $1$. -/
theorem trace_initialSpinDensity {n : ℕ} (hn : 0 < n) {hbar : ℝ} (hhbar : hbar ≠ 0)
    {p : Fin 5 → ℝ} (hp_sum : ∑ i : Fin 5, p i = 1) :
    (initialSpinDensity n hbar p).trace = 1 := by
  rw [initialSpinDensity]
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, card_spinConfig,
    trace_afDensityMatrix, trace_ghzDensityMatrix hn, trace_wDensityMatrix hn hhbar,
    smul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hdiv : ((p 0 / (2 ^ n : ℝ) : ℝ) : ℂ) * (2 : ℂ) ^ n = (p 0 : ℂ) := by
    push_cast
    exact div_mul_cancel₀ (p 0 : ℂ) h2n
  rw [hdiv]
  have hsum5 : p 0 + p 1 + p 2 + p 3 + p 4 = 1 := by
    simpa [Fin.sum_univ_five, add_assoc] using hp_sum
  exact_mod_cast hsum5

/-- For $n > 0$, $\hbar \neq 0$, $p_i \ge 0$, and $\sum_i p_i = 1$, `initialSpinDensity` is a
canonical `Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_initialSpinDensity {n : ℕ} (hn : 0 < n) {hbar : ℝ} (hhbar : hbar ≠ 0)
    {p : Fin 5 → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 5, p i = 1) :
    (initialSpinDensity n hbar p).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_initialSpinDensity n hbar hp_nonneg, trace_initialSpinDensity hn hhbar hp_sum⟩

/-! ### Computational-Basis Indexing and 16-Spin Dimension Errata (`main_doc.tex:422-423,496`) -/

/-- Big-endian computational-basis $0$-based integer index
$\sum_{l=0}^{n-1} x_l 2^{n - 1 - l} \in \{0, \dots, 2^n - 1\}$. -/
def spinConfigToNat {n : ℕ} (x : SpinConfig n) : ℕ :=
  ∑ l : Fin n, (x l).val * 2 ^ (n - 1 - l.val)

/-- Definitional expansion of `spinConfigToNat`. -/
theorem spinConfigToNat_def {n : ℕ} (x : SpinConfig n) :
    spinConfigToNat x = ∑ l : Fin n, (x l).val * 2 ^ (n - 1 - l.val) :=
  by rfl

/-- $1$-based MATLAB/kronecker computational-basis index `spinConfigToNat x + 1`. -/
def oneBasedIndex {n : ℕ} (x : SpinConfig n) : ℕ :=
  spinConfigToNat x + 1

/-- Definitional expansion of `oneBasedIndex`. -/
theorem oneBasedIndex_def {n : ℕ} (x : SpinConfig n) :
    oneBasedIndex x = spinConfigToNat x + 1 :=
  by rfl

/-- Evaluation of `oneBasedIndex`. -/
@[simp, grind =]
theorem oneBasedIndex_apply {n : ℕ} (x : SpinConfig n) :
    oneBasedIndex x = spinConfigToNat x + 1 :=
  by rfl

/-- For $n = 9$, the antiferromagnetic state $\ket{\mathrm{AF}_1}$ has $0$-based computational
index $170$ (so $1$-based index $171$, matching `main_doc.tex:422-423`). -/
theorem spinConfigToNat_afConfig_nine_one :
    spinConfigToNat (afConfig 9 1) = 170 := by
  decide

/-- For $n = 9$, the antiferromagnetic state $\ket{\mathrm{AF}_1}$ has $1$-based computational
index $171$ (`main_doc.tex:423`). -/
theorem oneBasedIndex_afConfig_nine_one :
    oneBasedIndex (afConfig 9 1) = 171 := by
  decide

/-- For $n = 16$, the antiferromagnetic state $\ket{\mathrm{AF}_1}$ has $0$-based computational
index $21845$ ($1$-based index $21846$). -/
theorem spinConfigToNat_afConfig_sixteen_one :
    spinConfigToNat (afConfig 16 1) = 21845 := by
  decide

/-- Errata check for `main_doc.tex:422-423,496`: the $16$-spin Hilbert space has dimension
$2^{16} = 65536 \neq 512 = 2^9$, so a $16$-spin density matrix is $2^{16} \times 2^{16}$ rather
than $2^9 \times 2^9$. -/
theorem card_spinConfig_sixteen_ne_nine :
    Fintype.card (SpinConfig 16) ≠ Fintype.card (SpinConfig 9) := by
  rw [card_spinConfig, card_spinConfig]
  norm_num

end Papers.arxiv_2506_19594
