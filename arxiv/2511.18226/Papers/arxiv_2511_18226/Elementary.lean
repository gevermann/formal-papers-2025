module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buji Xu, Xiaoming Sun, "Utilizing Circulant
   Structure to Optimize the Implementations of Linear Layers", arXiv:2511.18226,
   https://arxiv.org/abs/2511.18226. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Swap
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FinCases

/-!
# Preliminaries: Elementary Matrices, CNOT Circuits, and Exchange-Equivalence

This module formalizes Section 2 (`main.tex:93-145`) and the gate-commutation properties of
Section 3 (`main.tex:195-198`) of Buji Xu and Xiaoming Sun, *Utilizing Circulant Structure to
Optimize the Implementations of Linear Layers* (`arXiv:2511.18226`).

## Main definitions

* `ElemRowOp F n`: the three types of elementary row operations over a field `F` (row swap,
  nonzero row scaling, and unit row addition).
* `CNOTGate n`: a CNOT gate `CNOT(control, target)` on `n` qubits with `control ≠ target`,
  equipped with its $\mathbb{F}_2$ matrix `CNOTGate.toMatrix`
  ($E(\mathrm{target} + \mathrm{control})$) and its quantum gate placement `CNOTGate.toPlacedGate`
  via `Cslib.Quantum.Gate.cnot`.
* `CNOTGate.circuitMatrix`, `CNOTGate.toQuantumCircuit`: the $\mathbb{F}_2$ matrix and
  `Cslib.Quantum.Circuit` realized by a sequence of CNOT gates applied first to last.

## Main results

* `exists_elemRowOp_list_mul_eq_one`: Theorem 1 (`main.tex:99-107`) — every invertible matrix in
  `GL n F` can be transformed into `1` by elementary row operations of types 1–3.
* `rowScale_zmod2_eq_one`: Remark (`main.tex:109`) — the only type-2 elementary matrix over
  $\mathbb{F}_2$ is `1`.
* `swap_eq_mul_transvection_zmod2`: Swap decomposition (`main.tex:111`) —
  `E(i ↔ j) = E(i + j) * E(j + i) * E(i + j)` over $\mathbb{F}_2$.
* `transvection_mul_swap`, `swap_mul_transvection`: Equations (1)–(3) (`main.tex:115-126`) —
  commutation of type-3 and type-1 elementary matrices via `Equiv.swap`.
* `gl_zmod2_decomp`, `gl_zmod2_reduce_to_perm`: Theorem 2 and Equations (4)–(5)
  (`main.tex:128-139`) — decomposition of every `A : GL n (ZMod 2)` as `E_L * P * E_R`.
* `toQuantumCircuit_run_ket`: bridge between `CNOTGate.circuitMatrix` and
  `Cslib.Quantum.Circuit.run` on computational basis states.
* `commute_toMatrix_iff`, `commute_toMatrix_of_moveEquiv`: Section 3 (`main.tex:195-198`) —
  exchange-equivalence and move-equivalence of CNOT gates.
-/

public section

namespace Papers.arxiv_2511_18226

open Matrix

/-! ### Elementary row operations and Theorem 1 -/

section ElementaryOps

/-- An elementary row operation on matrices indexed by `n` over a field `F`, corresponding to the
three operation types in Theorem 1 (`main.tex:101-105`):
1. `swap i j`: exchange rows `i` and `j` ($E(i \leftrightarrow j)$);
2. `scale i c`: multiply row `i` by a nonzero scalar `c : Fˣ`;
3. `addRow i j hij`: add row `j` to row `i` with `i ≠ j` ($E(i + j)$). -/
inductive ElemRowOp (F : Type*) [Field F] (n : Type*) where
  /-- Type-1 elementary operation: exchange rows `i` and `j`. -/
  | swap (i j : n) : ElemRowOp F n
  /-- Type-2 elementary operation: multiply row `i` by a nonzero scalar `c`. -/
  | scale (i : n) (c : Fˣ) : ElemRowOp F n
  /-- Type-3 elementary operation: add row `j` to row `i` (`i ≠ j`). -/
  | addRow (i j : n) (hij : i ≠ j) : ElemRowOp F n

/-- The elementary matrix obtained by performing an `ElemRowOp` on the identity matrix
(`main.tex:106`). -/
@[expose]
def ElemRowOp.toMatrix {F n : Type*} [Field F] [DecidableEq n] :
    ElemRowOp F n → Matrix n n F
  | .swap i j => Matrix.swap F i j
  | .scale i c => Matrix.rowScale i (c : F)
  | .addRow i j _ => Matrix.transvection i j 1

/-- A list of elementary row operations whose product is the inverse of `op.toMatrix`. -/
def ElemRowOp.invList {F n : Type*} [Field F] : ElemRowOp F n → List (ElemRowOp F n)
  | .swap i j => [.swap i j]
  | .scale i c => [.scale i c⁻¹]
  | .addRow i j hij =>
      [.scale i (-1 : Fˣ), .addRow i j hij, .scale i (-1 : Fˣ)]

@[simp]
theorem ElemRowOp.toMatrix_swap {F n : Type*} [Field F] [DecidableEq n] (i j : n) :
    (ElemRowOp.swap (F := F) i j).toMatrix = Matrix.swap F i j :=
  rfl

@[simp]
theorem ElemRowOp.toMatrix_scale {F n : Type*} [Field F] [DecidableEq n] (i : n) (c : Fˣ) :
    (ElemRowOp.scale (F := F) i c).toMatrix = Matrix.rowScale i (c : F) :=
  rfl

@[simp]
theorem ElemRowOp.toMatrix_addRow {F n : Type*} [Field F] [DecidableEq n]
    (i j : n) (hij : i ≠ j) :
    (ElemRowOp.addRow (F := F) i j hij).toMatrix = Matrix.transvection i j 1 :=
  rfl

/-- Conjugating unit row addition `E(i + j)` by row scaling produces the scaled transvection
`transvection i j c` for any nonzero scalar `c : Fˣ`. -/
theorem rowScale_mul_transvection_one_mul_rowScale_inv {F n : Type*} [Field F]
    [DecidableEq n] [Fintype n] {i j : n} (hij : i ≠ j) (c : Fˣ) :
    Matrix.rowScale i (c : F) * Matrix.transvection i j 1 * Matrix.rowScale i ((c⁻¹ : Fˣ) : F) =
      Matrix.transvection i j (c : F) := by
  ext a b
  simp only [Matrix.rowScale, Matrix.transvection, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply]
  rcases eq_or_ne a i with rfl | ha
  · rcases eq_or_ne b a with rfl | hb
    · simp [hij.symm]
    · rcases eq_or_ne b j with rfl | hbj
      · simp [hij, hij.symm]
      · simp [hb.symm, hbj.symm]
  · rcases eq_or_ne a b with rfl | hab
    · simp [ha, ha.symm]
    · simp [ha, ha.symm, hab]

/-- Over a field `F`, any transvection `transvection i j c` with `i ≠ j` is a product of
elementary row operations of types 2 and 3. -/
theorem exists_elemRowOp_list_eq_transvection {F n : Type*} [Field F]
    [DecidableEq n] [Fintype n] {i j : n} (hij : i ≠ j) (c : F) :
    ∃ L : List (ElemRowOp F n), (L.map ElemRowOp.toMatrix).prod = Matrix.transvection i j c := by
  by_cases hc : c = 0
  · subst hc
    exact ⟨[], by simp⟩
  · let u : Fˣ := Units.mk0 c hc
    refine ⟨[.scale i u, .addRow i j hij, .scale i u⁻¹], ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      ElemRowOp.toMatrix_scale, ElemRowOp.toMatrix_addRow, ← Matrix.mul_assoc]
    simpa [u] using rowScale_mul_transvection_one_mul_rowScale_inv hij u

/-- Every `ElemRowOp.invList` is a left inverse to `op.toMatrix`. -/
theorem ElemRowOp.invList_mul_toMatrix {F n : Type*} [Field F] [DecidableEq n] [Fintype n]
    (op : ElemRowOp F n) :
    (op.invList.map ElemRowOp.toMatrix).prod * op.toMatrix = 1 := by
  cases op with
  | swap i j =>
    simp [ElemRowOp.invList, Matrix.swap_mul_self]
  | scale i c =>
    simp [ElemRowOp.invList]
  | addRow i j hij =>
    have hneg : Matrix.rowScale i ((-1 : Fˣ) : F) * Matrix.transvection i j 1 *
        Matrix.rowScale i (((-1 : Fˣ)⁻¹ : Fˣ) : F) = Matrix.transvection i j ((-1 : Fˣ) : F) :=
      rowScale_mul_transvection_one_mul_rowScale_inv hij (-1 : Fˣ)
    have hinv : ((-1 : Fˣ)⁻¹ : Fˣ) = (-1 : Fˣ) := by ext; simp
    rw [hinv] at hneg
    simp only [ElemRowOp.invList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one, ElemRowOp.toMatrix_scale, ElemRowOp.toMatrix_addRow, ← Matrix.mul_assoc]
    rw [hneg, Matrix.transvection_mul_transvection_same i j hij ((-1 : Fˣ) : F) 1]
    simp

/-- An invertible diagonal matrix over a field `F` is a product of type-2 row-scaling matrices. -/
theorem exists_scale_list_eq_diagonal {F n : Type*} [Field F] [DecidableEq n] [Fintype n]
    (D : n → F) (hD : ∀ i, D i ≠ 0) :
    ∃ L : List (ElemRowOp F n), (L.map ElemRowOp.toMatrix).prod = Matrix.diagonal D := by
  classical
  have hprod : ∀ s : Finset n, ∃ L : List (ElemRowOp F n),
      (L.map ElemRowOp.toMatrix).prod =
        Matrix.diagonal (fun i => if i ∈ s then D i else 1) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨[], ?_⟩
      simp [Matrix.diagonal_one]
    | @insert a s has ih =>
      rcases ih with ⟨L, hL⟩
      refine ⟨.scale a (Units.mk0 (D a) (hD a)) :: L, ?_⟩
      simp only [List.map_cons, List.prod_cons, ElemRowOp.toMatrix_scale, hL,
        Matrix.rowScale, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = a
      · subst hi
        simp [has]
      · simp [hi]
  rcases hprod Finset.univ with ⟨L, hL⟩
  refine ⟨L, ?_⟩
  simpa using hL

/-- Over a field `F`, any product of `TransvectionStruct`s equals a product of `ElemRowOp`s. -/
private theorem exists_elemRowOp_list_eq_transvection_prod {F n : Type*} [Field F]
    [DecidableEq n] [Fintype n] (L : List (Matrix.TransvectionStruct n F)) :
    ∃ E : List (ElemRowOp F n), (E.map ElemRowOp.toMatrix).prod = (L.map (·.toMatrix)).prod := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons t L ih =>
    rcases exists_elemRowOp_list_eq_transvection t.hij t.c with ⟨E₁, hE₁⟩
    rcases ih with ⟨E₂, hE₂⟩
    refine ⟨E₁ ++ E₂, ?_⟩
    simp [List.map_append, List.prod_append, hE₁, hE₂, Matrix.TransvectionStruct.toMatrix]

/-- Every invertible matrix `A : GL n F` over a field `F` is a product of elementary row matrices
of types 1–3 (`main.tex:99-107`). -/
theorem exists_elemRowOp_list_eq_gl {F n : Type*} [Field F] [DecidableEq n] [Fintype n]
    (A : GL n F) :
    ∃ L : List (ElemRowOp F n), (L.map ElemRowOp.toMatrix).prod = (A : Matrix n n F) := by
  rcases Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (A : Matrix n n F) with
    ⟨L₁, L₂, D, hA⟩
  have hdetA : (A : Matrix n n F).det ≠ 0 := A.det_ne_zero
  have hdetD : (Matrix.diagonal D).det ≠ 0 := by
    rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.TransvectionStruct.det_toMatrix_prod,
      Matrix.TransvectionStruct.det_toMatrix_prod, one_mul, mul_one] at hdetA
    exact hdetA
  have hD : ∀ i, D i ≠ 0 := by
    rw [Matrix.det_diagonal] at hdetD
    exact fun i hi => hdetD (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  rcases exists_elemRowOp_list_eq_transvection_prod L₁ with ⟨E₁, hE₁⟩
  rcases exists_scale_list_eq_diagonal D hD with ⟨E_D, hED⟩
  rcases exists_elemRowOp_list_eq_transvection_prod L₂ with ⟨E₂, hE₂⟩
  refine ⟨E₁ ++ E_D ++ E₂, ?_⟩
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, hE₁, hED, hE₂, hA]

/-- **Theorem 1 (`main.tex:99-107`)**: For any field `F`, every invertible matrix `A` in `GL n F`
can be transformed into the identity matrix using elementary row operations (row swap, nonzero row
scaling, and row addition). -/
theorem exists_elemRowOp_list_mul_eq_one {F n : Type*} [Field F] [DecidableEq n] [Fintype n]
    (A : GL n F) :
    ∃ L : List (ElemRowOp F n), (L.map ElemRowOp.toMatrix).prod * (A : Matrix n n F) = 1 := by
  rcases exists_elemRowOp_list_eq_gl A⁻¹ with ⟨L, hL⟩
  refine ⟨L, ?_⟩
  rw [hL]
  exact A.inv_val

/-- Remark (`main.tex:109`): The only type-2 elementary matrix in `GL n (ZMod 2)` is the identity
matrix. -/
@[simp]
theorem rowScale_zmod2_eq_one {n : Type*} [DecidableEq n] (i : n) (c : (ZMod 2)ˣ) :
    Matrix.rowScale i (c : ZMod 2) = 1 := by
  have hval : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  rw [hval (c : ZMod 2) c.ne_zero, Matrix.rowScale_one]

/-! ### Commutation identities (Equations 1–3) and Swap Decomposition -/

/-- Type-3 elementary matrix `E(i + j)` over `ZMod 2` is an involution (`main.tex:140`). -/
@[simp]
theorem transvection_zmod2_mul_self {n : Type*} [DecidableEq n] [Fintype n]
    {i j : n} (hij : i ≠ j) :
    Matrix.transvection (R := ZMod 2) i j 1 * Matrix.transvection i j 1 = 1 := by
  rw [Matrix.transvection_mul_transvection_same i j hij 1 1]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2, Matrix.transvection_zero]

/-- Swap decomposition (`main.tex:111`): Over $\mathbb{F}_2$, every row-exchange matrix decomposes
into three type-3 elementary matrices: `E(i ↔ j) = E(i + j) * E(j + i) * E(i + j)`. -/
theorem swap_eq_mul_transvection_zmod2 {n : Type*} [DecidableEq n] [Fintype n]
    {i j : n} (hij : i ≠ j) :
    Matrix.swap (ZMod 2) i j =
      Matrix.transvection i j 1 * Matrix.transvection j i 1 * Matrix.transvection i j 1 := by
  ext a b
  rw [Matrix.mul_assoc]
  rcases eq_or_ne a i with rfl | hai
  · rw [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne (ha := hij),
      Matrix.transvection_mul_apply_same]
    simp only [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Equiv.swap_apply_left, Option.mem_def, Option.some.injEq, Matrix.transvection,
      Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply, one_mul]
    rcases eq_or_ne b a with rfl | hba
    · simp [hij.symm, CharTwo.add_self_eq_zero]
    · rcases eq_or_ne b j with rfl | hbj
      · simp [hij, CharTwo.add_self_eq_zero]
      · simp [Ne.symm hba, Ne.symm hbj]
  · rcases eq_or_ne a j with rfl | haj
    · rw [Matrix.transvection_mul_apply_of_ne (ha := hij.symm),
        Matrix.transvection_mul_apply_same]
      simp only [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Equiv.swap_apply_right, Option.mem_def, Option.some.injEq, Matrix.transvection,
        Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply, one_mul]
      rcases eq_or_ne b i with rfl | hbi
      · simp [hij, hij.symm, CharTwo.add_self_eq_zero]
      · rcases eq_or_ne b a with rfl | hba
        · simp [hij, CharTwo.add_self_eq_zero]
        · simp [Ne.symm hbi, Ne.symm hba]
    · rw [Matrix.transvection_mul_apply_of_ne (ha := hai),
        Matrix.transvection_mul_apply_of_ne (ha := haj)]
      simp only [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Equiv.swap_apply_of_ne_of_ne hai haj, Option.mem_def, Option.some.injEq,
        Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply]
      have hia : i ≠ a := Ne.symm hai
      simp [hia]

/-- Entrywise formula for left-multiplying by a permutation matrix `σ.permMatrix R`. -/
private theorem permMatrix_mul_apply {R n m : Type*} [Semiring R] [DecidableEq n] [Fintype n]
    (σ : Equiv.Perm n) (M : Matrix n m R) (a : n) (b : m) :
    (σ.permMatrix R * M) a b = M (σ a) b := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]

/-- Entrywise formula for right-multiplying by a permutation matrix `σ.permMatrix R`. -/
theorem mul_permMatrix_apply {R n m : Type*} [Semiring R] [DecidableEq n] [Fintype n]
    (M : Matrix m n R) (σ : Equiv.Perm n) (a : m) (b : n) :
    (M * σ.permMatrix R) a b = M a (σ⁻¹ b) := by
  have h := PEquiv.mul_toMatrix_toPEquiv (α := R) M σ
  have h' := congrFun (congrFun h a) b
  simpa [Equiv.Perm.permMatrix, Equiv.Perm.inv_def] using h'

/-- Conjugating a transvection by a permutation matrix permutes its indices by `σ⁻¹`. -/
theorem permMatrix_mul_transvection {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]
    (σ : Equiv.Perm n) (i j : n) (c : R) :
    σ.permMatrix R * Matrix.transvection i j c =
      Matrix.transvection (σ⁻¹ i) (σ⁻¹ j) c * σ.permMatrix R := by
  ext a b
  rw [permMatrix_mul_apply, mul_permMatrix_apply]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single,
    Matrix.of_apply]
  have h1 : (σ a = b) ↔ (a = σ⁻¹ b) := by
    simpa [Equiv.Perm.inv_def] using (Equiv.eq_symm_apply σ (x := b) (y := a)).symm
  have h2 : (i = σ a) ↔ (σ⁻¹ i = a) := by
    simpa [Equiv.Perm.inv_def, eq_comm] using (Equiv.eq_symm_apply σ (x := i) (y := a)).symm
  have h3 : (j = b) ↔ (σ⁻¹ j = σ⁻¹ b) := (σ⁻¹).injective.eq_iff.symm
  simp only [h1, h2, h3]

/-- Conjugating a transvection by `σ.permMatrix R` explicitly as `P * E * P⁻¹`. -/
theorem permMatrix_mul_transvection_mul_inv {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]
    (σ : Equiv.Perm n) (i j : n) (c : R) :
    σ.permMatrix R * Matrix.transvection i j c * (σ⁻¹).permMatrix R =
      Matrix.transvection (σ⁻¹ i) (σ⁻¹ j) c := by
  rw [permMatrix_mul_transvection, Matrix.mul_assoc, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one, Matrix.mul_one]

/-- **Equation (2) (`main.tex:117, 120-126`)**: Moving a type-1 swap matrix `E(k ↔ l)` past a
type-3 elementary matrix `E(i + j)` relabels `i, j` by `Equiv.swap k l` (`f_{k,l}`). -/
theorem swap_mul_transvection {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]
    (k l i j : n) (c : R) :
    Matrix.swap R k l * Matrix.transvection i j c =
      Matrix.transvection (Equiv.swap k l i) (Equiv.swap k l j) c * Matrix.swap R k l := by
  simpa [Matrix.swap, Equiv.swap_inv] using
    permMatrix_mul_transvection (R := R) (Equiv.swap k l) i j c

/-- **Equation (1) (`main.tex:116, 120-126`)**: Moving a type-3 elementary matrix `E(i + j)` past
a type-1 swap matrix `E(k ↔ l)` relabels `i, j` by `Equiv.swap k l` (`f_{k,l}`). -/
theorem transvection_mul_swap {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]
    (i j k l : n) (c : R) :
    Matrix.transvection i j c * Matrix.swap R k l =
      Matrix.swap R k l * Matrix.transvection (Equiv.swap k l i) (Equiv.swap k l j) c := by
  have h := swap_mul_transvection (R := R) k l (Equiv.swap k l i) (Equiv.swap k l j) c
  simp only [Equiv.swap_apply_self] at h
  exact h.symm

/-! ### CNOT gates, circuits, quantum semantics, and Theorem 2 -/

/-- A CNOT gate `CNOT(control, target)` on `n` qubits/bits (`main.tex:111`), corresponding to the
type-3 elementary matrix `E(target + control)` over $\mathbb{F}_2$. -/
@[ext]
structure CNOTGate (n : ℕ) where
  /-- Index of the control qubit/bit. -/
  control : Fin n
  /-- Index of the target qubit/bit. -/
  target : Fin n
  /-- The control and target indices are distinct. -/
  ne : control ≠ target
  deriving DecidableEq

namespace CNOTGate

/-- The $\mathbb{F}_2$ matrix `E(target + control)` of `CNOT(control, target)` (`main.tex:111`). -/
@[expose]
def toMatrix {n : ℕ} (g : CNOTGate n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.transvection g.target g.control 1

/-- Exchange the control and target qubits of a CNOT gate (`transpose` in Algorithm 2,
`main.tex:484-485`). -/
@[expose, simps control target]
def transpose {n : ℕ} (g : CNOTGate n) : CNOTGate n where
  control := g.target
  target := g.control
  ne := g.ne.symm

/-- Relabel both qubits of a CNOT gate by a permutation `σ` (`main.tex:487`). -/
@[expose, simps control target]
def perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : CNOTGate n) : CNOTGate n where
  control := σ g.control
  target := σ g.target
  ne := fun h => g.ne (σ.injective h)

/-- Matrix transpose of a CNOT gate equals the matrix of its transposed CNOT gate. -/
theorem toMatrix_transpose {n : ℕ} (g : CNOTGate n) :
    g.transpose.toMatrix = g.toMatrixᵀ := by
  ext a b
  simp only [toMatrix, transpose, Matrix.transpose_apply, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply, Matrix.single, Matrix.of_apply, eq_comm]
  by_cases hab : a = b
  · subst hab
    simp [and_comm]
  · simp [hab, and_comm]

/-- A CNOT gate matrix over $\mathbb{F}_2$ is an involution (`main.tex:140`). -/
@[simp]
theorem toMatrix_mul_self {n : ℕ} (g : CNOTGate n) :
    g.toMatrix * g.toMatrix = 1 :=
  transvection_zmod2_mul_self g.ne.symm

/-- The determinant of a CNOT gate matrix is `1`. -/
@[simp]
theorem det_toMatrix {n : ℕ} (g : CNOTGate n) :
    g.toMatrix.det = 1 :=
  Matrix.det_transvection_of_ne g.target g.control g.ne.symm 1

/-- A CNOT gate matrix is invertible in `Matrix (Fin n) (Fin n) (ZMod 2)`. -/
theorem isUnit_toMatrix {n : ℕ} (g : CNOTGate n) :
    IsUnit g.toMatrix :=
  IsUnit.of_mul_eq_one g.toMatrix g.toMatrix_mul_self

/-- Left-multiplying `M` by `g.toMatrix` adds the `control`-th row to the `target`-th row
(`main.tex:141`). -/
theorem toMatrix_mul_apply_target {n m : ℕ} (g : CNOTGate n)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Fin m) :
    (g.toMatrix * M) g.target b = M g.target b + M g.control b := by
  simp [toMatrix]

/-- Left-multiplying `M` by `g.toMatrix` leaves all rows other than `target` unchanged. -/
theorem toMatrix_mul_apply_of_ne {n m : ℕ} (g : CNOTGate n)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) {a : Fin n} (ha : a ≠ g.target) (b : Fin m) :
    (g.toMatrix * M) a b = M a b := by
  simp [toMatrix, ha]

/-- Right-multiplying `M` by `g.toMatrix` adds the `target`-th column to the `control`-th column
(`main.tex:142`). -/
theorem mul_toMatrix_apply_control {n m : ℕ} (g : CNOTGate n)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (a : Fin m) :
    (M * g.toMatrix) a g.control = M a g.control + M a g.target := by
  simp [toMatrix]

/-- Right-multiplying `M` by `g.toMatrix` leaves all columns other than `control` unchanged. -/
theorem mul_toMatrix_apply_of_ne {n m : ℕ} (g : CNOTGate n)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (a : Fin m) {b : Fin n} (hb : b ≠ g.control) :
    (M * g.toMatrix) a b = M a b := by
  simp [toMatrix, hb]

/-- Entrywise formula for the matrix of a CNOT gate. -/
theorem toMatrix_apply {n : ℕ} (g : CNOTGate n) (a b : Fin n) :
    g.toMatrix a b = (if a = b then (1 : ZMod 2) else 0) +
      if a = g.target ∧ b = g.control then 1 else 0 := by
  simp [toMatrix, Matrix.transvection, Matrix.one_apply, Matrix.single, eq_comm]

/-- Matrix-vector action of `g.toMatrix` on the `target` coordinate (`main.tex:141`). -/
theorem toMatrix_mulVec_target {n : ℕ} (g : CNOTGate n) (v : Fin n → ZMod 2) :
    (g.toMatrix *ᵥ v) g.target = v g.target + v g.control := by
  have h := toMatrix_mul_apply_target g (Matrix.of fun i (_ : Fin 1) => v i) 0
  simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using h

/-- Matrix-vector action of `g.toMatrix` on any coordinate other than `target`. -/
theorem toMatrix_mulVec_of_ne {n : ℕ} (g : CNOTGate n) (v : Fin n → ZMod 2)
    {a : Fin n} (ha : a ≠ g.target) :
    (g.toMatrix *ᵥ v) a = v a := by
  have h := toMatrix_mul_apply_of_ne g (Matrix.of fun i (_ : Fin 1) => v i) ha 0
  simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using h

/-- Conjugating a CNOT gate matrix by a permutation matrix `σ.permMatrix (ZMod 2)`. -/
theorem permMatrix_mul_toMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : CNOTGate n) :
    σ.permMatrix (ZMod 2) * g.toMatrix =
      (g.perm σ⁻¹).toMatrix * σ.permMatrix (ZMod 2) :=
  permMatrix_mul_transvection σ g.target g.control 1

/-- The $\mathbb{F}_2$ matrix implemented by a CNOT circuit `C` executed first gate to last gate:
for `C = [g₁, ..., g_m]`, `circuitMatrix C = g_m.toMatrix * ... * g₁.toMatrix`, matching the
execution convention of `Cslib.Quantum.Circuit.matrix`. -/
@[expose]
def circuitMatrix {n : ℕ} : List (CNOTGate n) → Matrix (Fin n) (Fin n) (ZMod 2)
  | [] => 1
  | g :: C => circuitMatrix C * g.toMatrix

@[simp]
theorem circuitMatrix_nil {n : ℕ} :
    circuitMatrix ([] : List (CNOTGate n)) = 1 :=
  rfl

@[simp]
theorem circuitMatrix_cons {n : ℕ} (g : CNOTGate n) (C : List (CNOTGate n)) :
    circuitMatrix (g :: C) = circuitMatrix C * g.toMatrix :=
  rfl

/-- Matrix of a single-gate CNOT circuit. -/
theorem circuitMatrix_singleton {n : ℕ} (g : CNOTGate n) :
    circuitMatrix [g] = g.toMatrix := by
  simp

/-- Running `C` followed by `D` multiplies `D`'s matrix on the left of `C`'s matrix. -/
@[simp]
theorem circuitMatrix_append {n : ℕ} (C D : List (CNOTGate n)) :
    circuitMatrix (C ++ D) = circuitMatrix D * circuitMatrix C := by
  induction C with
  | nil => simp
  | cons g C ih => simp [ih, Matrix.mul_assoc]

/-- Reversing a CNOT circuit inverts its matrix over $\mathbb{F}_2$. -/
@[simp]
theorem circuitMatrix_reverse_mul {n : ℕ} (C : List (CNOTGate n)) :
    circuitMatrix C.reverse * circuitMatrix C = 1 := by
  induction C with
  | nil => simp
  | cons g C ih =>
    rw [List.reverse_cons, circuitMatrix_append, circuitMatrix_singleton, circuitMatrix_cons,
      Matrix.mul_assoc, ← Matrix.mul_assoc (circuitMatrix C.reverse), ih, Matrix.one_mul,
      toMatrix_mul_self]

/-- Reversing a CNOT circuit is also a right inverse to `circuitMatrix C`. -/
@[simp]
theorem circuitMatrix_mul_reverse {n : ℕ} (C : List (CNOTGate n)) :
    circuitMatrix C * circuitMatrix C.reverse = 1 := by
  simpa using circuitMatrix_reverse_mul C.reverse

/-- Every CNOT circuit matrix is invertible. -/
theorem isUnit_circuitMatrix {n : ℕ} (C : List (CNOTGate n)) :
    IsUnit (circuitMatrix C) :=
  IsUnit.of_mul_eq_one (circuitMatrix C.reverse) (circuitMatrix_mul_reverse C)

/-- `circuitMatrix` equals the product of the reversed list of gate matrices. -/
theorem circuitMatrix_eq_reverse_prod {n : ℕ} (C : List (CNOTGate n)) :
    circuitMatrix C = (C.reverse.map toMatrix).prod := by
  induction C with
  | nil => simp
  | cons g C ih => simp [ih]

/-- Conjugating a CNOT circuit matrix by a permutation matrix `σ.permMatrix (ZMod 2)`. -/
theorem permMatrix_mul_circuitMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : List (CNOTGate n)) :
    σ.permMatrix (ZMod 2) * circuitMatrix C =
      circuitMatrix (C.map (perm σ⁻¹)) * σ.permMatrix (ZMod 2) := by
  induction C with
  | nil => simp
  | cons g C ih =>
    simp only [circuitMatrix_cons, List.map_cons, ← Matrix.mul_assoc, ih]
    rw [Matrix.mul_assoc, permMatrix_mul_toMatrix, ← Matrix.mul_assoc]

/-- Conjugating a CNOT circuit matrix explicitly as `P_σ * M_C * P_σ⁻¹`. -/
theorem permMatrix_mul_circuitMatrix_mul_inv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : List (CNOTGate n)) :
    σ.permMatrix (ZMod 2) * circuitMatrix C * (σ⁻¹).permMatrix (ZMod 2) =
      circuitMatrix (C.map (perm σ⁻¹)) := by
  rw [permMatrix_mul_circuitMatrix, Matrix.mul_assoc, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one, Matrix.mul_one]

/-- Transposing every gate and reversing a CNOT circuit transposes its matrix. -/
theorem circuitMatrix_map_transpose_reverse {n : ℕ} (C : List (CNOTGate n)) :
    circuitMatrix (C.reverse.map transpose) = (circuitMatrix C)ᵀ := by
  induction C with
  | nil => simp
  | cons g C ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, circuitMatrix_append,
      circuitMatrix_singleton, ih, circuitMatrix_cons, Matrix.transpose_mul, toMatrix_transpose]

/-- Canonical bijection between `Bool` and `ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := z != 0
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- `boolEquivZMod2` translates Boolean XOR (`^^`) to addition in `ZMod 2`. -/
theorem boolEquivZMod2_xor (a b : Bool) :
    boolEquivZMod2 (a ^^ b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- Placement of `g : CNOTGate n` as a 2-qubit quantum gate `Cslib.Quantum.Gate.cnot` on qubits
`(g.control, g.target)` (`main.tex:111`). -/
noncomputable def toPlacedGate {n : ℕ} (g : CNOTGate n) : Cslib.Quantum.PlacedGate n where
  arity := 2
  gate := Cslib.Quantum.Gate.cnot
  wires :=
    ⟨fun i => if i = 0 then g.control else g.target, by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab g.ne
      · exact absurd hab.symm g.ne
      · rfl⟩

/-- The `Cslib.Quantum.Circuit` obtained by placing each CNOT gate in `C` (`main.tex:112`). -/
noncomputable def toQuantumCircuit {n : ℕ} (C : List (CNOTGate n)) : Cslib.Quantum.Circuit n :=
  C.map toPlacedGate

/-- Every gate in `toQuantumCircuit C` belongs to the singleton `{CNOT}` gate set. -/
theorem toQuantumCircuit_isOver_cnot {n : ℕ} (C : List (CNOTGate n)) :
    (toQuantumCircuit C).IsOver {⟨2, Cslib.Quantum.Gate.cnot⟩} := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨g, _, rfl⟩
  rfl

/-- Applying `g.toPlacedGate` to a computational basis state `|x⟩` XORs bit `g.control` into bit
`g.target` (`main.tex:111`). -/
theorem toPlacedGate_eval_ket {n : ℕ} (g : CNOTGate n) (x : Fin n → Bool) :
    g.toPlacedGate.eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x g.target (x g.target ^^ x g.control)) := by
  let f : (Fin 2 → Bool) → (Fin 2 → Bool) := fun v => Function.update v 1 (v 1 ^^ v 0)
  have hf : Function.Involutive f := fun v => by
    funext i; fin_cases i <;> simp [f, Function.update]
  let A : Fin 2 ↪ Fin n :=
    ⟨fun i => if i = 0 then g.control else g.target, by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab g.ne
      · exact absurd hab.symm g.ne
      · rfl⟩
  have hgate : g.toPlacedGate =
      Cslib.Quantum.PlacedGate.mk 2 (Cslib.Quantum.Gate.ofPerm (hf.toPerm f)) A := rfl
  rw [hgate, Cslib.Quantum.PlacedGate.eval_ofPerm_ket]
  congr 1
  apply (Cslib.Quantum.splitEquiv A).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    fin_cases i
    · have h0 : A 0 = g.control := rfl
      simp [f, Cslib.Quantum.splitEquiv_apply_fst, Function.comp_apply, h0, g.ne,
        Function.update_of_ne]
    · have h0 : A 0 = g.control := rfl
      have h1 : A 1 = g.target := rfl
      simp [f, Cslib.Quantum.splitEquiv_apply_fst, Function.comp_apply, h0, h1,
        Function.update_self]
  · funext ⟨j, hj⟩
    have hjt : j ≠ g.target := fun h => hj ⟨1, h.symm⟩
    simp [Cslib.Quantum.splitEquiv_apply_snd, hjt, Function.update_of_ne]

/-- The matrix action `g.toMatrix *ᵥ` matches the Boolean CNOT update on bit strings. -/
theorem toMatrix_mulVec_boolEquivZMod2 {n : ℕ} (g : CNOTGate n) (x : Fin n → Bool) :
    g.toMatrix *ᵥ (boolEquivZMod2 ∘ x) =
      boolEquivZMod2 ∘ Function.update x g.target (x g.target ^^ x g.control) := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i = g.target
  · subst hi
    simp only [toMatrix, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single,
      Matrix.of_apply, Function.comp_apply, Function.update_self, boolEquivZMod2_xor]
    rw [Finset.sum_congr rfl (g := fun j =>
      (if g.target = j then (1 : ZMod 2) else 0) * boolEquivZMod2 (x j) +
      (if g.control = j then (1 : ZMod 2) else 0) * boolEquivZMod2 (x j))]
    · rw [Finset.sum_add_distrib]
      simp [eq_comm]
    · intro j _
      rw [add_mul]
      by_cases hcj : g.control = j
      · subst hcj; simp
      · simp [hcj]
  · simp only [toMatrix, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single,
      Matrix.of_apply, Ne.symm hi, false_and, ↓reduceIte, add_zero, Function.comp_apply,
      Function.update_of_ne hi]
    simp

/-- Running `toQuantumCircuit C` on basis state `|x⟩` maps it to `|M_C x⟩` under `boolEquivZMod2`
(`main.tex:111-112`). -/
theorem toQuantumCircuit_run_ket {n : ℕ} (C : List (CNOTGate n)) (x : Fin n → Bool) :
    (toQuantumCircuit C).run x =
      Cslib.Quantum.ket (boolEquivZMod2.symm ∘ (circuitMatrix C *ᵥ (boolEquivZMod2 ∘ x))) := by
  induction C generalizing x with
  | nil =>
    simp only [toQuantumCircuit, List.map_nil, Cslib.Quantum.Circuit.run,
      Cslib.Quantum.Circuit.eval_nil, circuitMatrix_nil, Matrix.one_mulVec]
    congr 1
    funext i
    simp
  | cons g C ih =>
    simp only [toQuantumCircuit, List.map_cons, Cslib.Quantum.Circuit.run,
      Cslib.Quantum.Circuit.eval_cons]
    rw [toPlacedGate_eval_ket]
    change (toQuantumCircuit C).run _ = _
    rw [ih]
    congr 1
    funext i
    simp only [Function.comp_apply, circuitMatrix_cons]
    rw [← toMatrix_mulVec_boolEquivZMod2, Matrix.mulVec_mulVec]

/-! ### Section 3: Exchange-Equivalence and Move-Equivalence (`main.tex:195-198`) -/

/-- Two CNOT gates are *move-equivalent* (`main.tex:195-196`) when their qubit sets are disjoint. -/
def MoveEquiv {n : ℕ} (g₁ g₂ : CNOTGate n) : Prop :=
  g₁.control ≠ g₂.control ∧ g₁.control ≠ g₂.target ∧
    g₁.target ≠ g₂.control ∧ g₁.target ≠ g₂.target

/-- Two CNOT gates are *exchange-equivalent* (`main.tex:197-198`) when neither gate's control is the
other gate's target. -/
def ExchangeEquiv {n : ℕ} (g₁ g₂ : CNOTGate n) : Prop :=
  g₁.control ≠ g₂.target ∧ g₂.control ≠ g₁.target

/-- Characterization of `ExchangeEquiv`. -/
theorem exchangeEquiv_iff {n : ℕ} (g₁ g₂ : CNOTGate n) :
    ExchangeEquiv g₁ g₂ ↔ g₁.control ≠ g₂.target ∧ g₂.control ≠ g₁.target :=
  Iff.rfl

/-- Move-equivalence strictly implies exchange-equivalence (`main.tex:196-198`). -/
theorem MoveEquiv.exchangeEquiv {n : ℕ} {g₁ g₂ : CNOTGate n} (h : MoveEquiv g₁ g₂) :
    ExchangeEquiv g₁ g₂ :=
  ⟨h.2.1, h.2.2.1.symm⟩

private theorem single_mul_single_zero {n : ℕ} {a b c d : Fin n} (h : b ≠ c) :
    Matrix.single a b (1 : ZMod 2) * Matrix.single c d 1 = 0 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkb : b = k
  · subst hkb
    simp [h.symm]
  · simp [hkb]

/-- **Exchange-equivalence characterization (`main.tex:197-198`)**: Two CNOT gate matrices commute
if and only if `g₁.control ≠ g₂.target` and `g₂.control ≠ g₁.target`. -/
theorem commute_toMatrix_iff {n : ℕ} (g₁ g₂ : CNOTGate n) :
    Commute g₁.toMatrix g₂.toMatrix ↔ ExchangeEquiv g₁ g₂ := by
  have h12 : g₁.toMatrix * g₂.toMatrix =
      1 + Matrix.single g₁.target g₁.control (1 : ZMod 2) +
        Matrix.single g₂.target g₂.control 1 +
        Matrix.single g₁.target g₁.control 1 * Matrix.single g₂.target g₂.control 1 := by
    simp [toMatrix, Matrix.transvection, Matrix.add_mul, Matrix.mul_add, add_assoc]
  have h21 : g₂.toMatrix * g₁.toMatrix =
      1 + Matrix.single g₁.target g₁.control (1 : ZMod 2) +
        Matrix.single g₂.target g₂.control 1 +
        Matrix.single g₂.target g₂.control 1 * Matrix.single g₁.target g₁.control 1 := by
    simp only [toMatrix, Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    abel
  constructor
  · intro hcomm
    have hmul : Matrix.single g₁.target g₁.control (1 : ZMod 2) *
        Matrix.single g₂.target g₂.control 1 =
        Matrix.single g₂.target g₂.control 1 *
        Matrix.single g₁.target g₁.control 1 := by
      have heq := hcomm.eq
      rw [h12, h21] at heq
      exact add_left_cancel heq
    constructor
    · intro hct
      by_cases htc : g₂.control = g₁.target
      · have hne : g₂.target ≠ g₁.target := by rw [← htc]; exact g₂.ne.symm
        rw [hct, htc, Matrix.single_mul_single_same, Matrix.single_mul_single_same] at hmul
        have hval := congrFun (congrFun hmul g₁.target) g₁.target
        simp [hne] at hval
      · rw [hct, Matrix.single_mul_single_same, single_mul_single_zero htc] at hmul
        have hval := congrFun (congrFun hmul g₁.target) g₂.control
        simp at hval
    · intro htc
      by_cases hct : g₁.control = g₂.target
      · have hne : g₂.target ≠ g₁.target := by rw [← htc]; exact g₂.ne.symm
        rw [hct, htc, Matrix.single_mul_single_same, Matrix.single_mul_single_same] at hmul
        have hval := congrFun (congrFun hmul g₁.target) g₁.target
        simp [hne] at hval
      · rw [htc, single_mul_single_zero hct, Matrix.single_mul_single_same] at hmul
        have hval := congrFun (congrFun hmul g₂.target) g₁.control
        simp at hval
  · rintro ⟨h1, h2⟩
    rw [Commute, SemiconjBy, h12, h21, single_mul_single_zero h1, single_mul_single_zero h2]

/-- Exchange-equivalent CNOT gates commute as quantum gates in `Cslib.Quantum.Circuit`. -/
theorem toQuantumCircuit_comm_of_exchangeEquiv {n : ℕ} {g₁ g₂ : CNOTGate n}
    (h : ExchangeEquiv g₁ g₂) :
    (toQuantumCircuit [g₁, g₂]).matrix = (toQuantumCircuit [g₂, g₁]).matrix := by
  apply Subtype.ext
  ext y x
  have hket : ∀ z : Fin n → Bool,
      (toQuantumCircuit [g₁, g₂]).run z = (toQuantumCircuit [g₂, g₁]).run z := by
    intro z
    rw [toQuantumCircuit_run_ket, toQuantumCircuit_run_ket]
    have hcomm : circuitMatrix [g₁, g₂] = circuitMatrix [g₂, g₁] := by
      simp [(commute_toMatrix_iff g₁ g₂).mpr h |>.eq]
    rw [hcomm]
  have hcol := congrArg (fun ψ : Cslib.Quantum.Qubits n => ψ.ofLp y) (hket x)
  simpa [Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval,
    Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply] using hcol

/-- Disjoint (move-equivalent) CNOT gates commute as $\mathbb{F}_2$ matrices. -/
theorem commute_toMatrix_of_moveEquiv {n : ℕ} {g₁ g₂ : CNOTGate n} (h : MoveEquiv g₁ g₂) :
    Commute g₁.toMatrix g₂.toMatrix :=
  (commute_toMatrix_iff g₁ g₂).mpr h.exchangeEquiv

end CNOTGate

/-! ### Theorem 2: Decomposition of `GL n (ZMod 2)` (`main.tex:128-139`) -/

/-- Helper: every product of `ElemRowOp (ZMod 2) (Fin n)` factors as `(circuitMatrix L) * P_σ`. -/
private theorem elemRowOp_list_zmod2_decomp {n : ℕ}
    (ops : List (ElemRowOp (ZMod 2) (Fin n))) :
    ∃ (L : List (CNOTGate n)) (σ : Equiv.Perm (Fin n)),
      (ops.map ElemRowOp.toMatrix).prod = CNOTGate.circuitMatrix L * σ.permMatrix (ZMod 2) := by
  induction ops with
  | nil =>
    exact ⟨[], 1, by simp⟩
  | cons op ops ih =>
    rcases ih with ⟨L, σ, hL⟩
    cases op with
    | scale i c =>
      refine ⟨L, σ, ?_⟩
      simp [hL]
    | addRow i j hij =>
      refine ⟨L ++ [⟨j, i, hij.symm⟩], σ, ?_⟩
      simp [hL, CNOTGate.toMatrix, Matrix.mul_assoc]
    | swap i j =>
      refine ⟨L.map (CNOTGate.perm (Equiv.swap i j)), σ * Equiv.swap i j, ?_⟩
      simp only [List.map_cons, List.prod_cons, ElemRowOp.toMatrix_swap, hL,
        Matrix.swap, ← Matrix.mul_assoc]
      rw [CNOTGate.permMatrix_mul_circuitMatrix, Equiv.swap_inv, Matrix.mul_assoc,
        ← Matrix.permMatrix_mul]

/-- **Theorem 2 (`main.tex:128-134`, Equation 4)**: Any invertible matrix `A : GL (Fin n) (ZMod 2)`
can be decomposed as `A = E_L * P * E_R`, where `E_L` and `E_R` are products of type-3 elementary
matrices (`CNOTGate.toMatrix`) and `P = σ.permMatrix (ZMod 2)` is a permutation matrix. -/
theorem gl_zmod2_decomp {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    ∃ (L₁ L₂ : List (CNOTGate n)) (σ : Equiv.Perm (Fin n)),
      (A : Matrix (Fin n) (Fin n) (ZMod 2)) =
        CNOTGate.circuitMatrix L₁ * σ.permMatrix (ZMod 2) * CNOTGate.circuitMatrix L₂ := by
  rcases exists_elemRowOp_list_eq_gl A with ⟨ops, hops⟩
  rcases elemRowOp_list_zmod2_decomp ops with ⟨L₁, σ, hdecomp⟩
  refine ⟨L₁, [], σ, ?_⟩
  rw [← hops, hdecomp]
  simp

/-- **Equation (5) (`main.tex:136-139`)**: Equivalently, any `A : GL (Fin n) (ZMod 2)` can be
reduced to a permutation matrix `P` by left- and right-multiplying by sequences of type-3
elementary matrices. -/
theorem gl_zmod2_reduce_to_perm {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    ∃ (L₁ L₂ : List (CNOTGate n)) (σ : Equiv.Perm (Fin n)),
      CNOTGate.circuitMatrix L₁ * (A : Matrix (Fin n) (Fin n) (ZMod 2)) *
        CNOTGate.circuitMatrix L₂ = σ.permMatrix (ZMod 2) := by
  rcases gl_zmod2_decomp A with ⟨L₁, L₂, σ, hA⟩
  refine ⟨L₁.reverse, L₂.reverse, σ, ?_⟩
  rw [hA]
  simp only [Matrix.mul_assoc]
  rw [CNOTGate.circuitMatrix_mul_reverse, Matrix.mul_one, ← Matrix.mul_assoc,
    CNOTGate.circuitMatrix_reverse_mul, Matrix.one_mul]

/-- Every `A : GL (Fin n) (ZMod 2)` can be implemented purely as a CNOT circuit (with no output
permutation) by decomposing the permutation matrix into swaps and each swap into 3 CNOT gates
(`main.tex:111-112`). -/
theorem exists_cnot_circuit_eq_gl {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    ∃ C : List (CNOTGate n), CNOTGate.circuitMatrix C = (A : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  have hswap : ∀ i j : Fin n, ∃ C : List (CNOTGate n),
      CNOTGate.circuitMatrix C = Matrix.swap (ZMod 2) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine ⟨[], ?_⟩
      simp [Matrix.swap]
    · refine ⟨[⟨j, i, Ne.symm hij⟩, ⟨i, j, hij⟩, ⟨j, i, Ne.symm hij⟩], ?_⟩
      simp [CNOTGate.toMatrix, swap_eq_mul_transvection_zmod2 hij, Matrix.mul_assoc]
  have hperm : ∀ σ : Equiv.Perm (Fin n), ∃ C : List (CNOTGate n),
      CNOTGate.circuitMatrix C = σ.permMatrix (ZMod 2) := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
      exact ⟨[], by simp⟩
    | swap_mul σ i j hij ih =>
      rcases ih with ⟨C, hC⟩
      rcases hswap i j with ⟨S, hS⟩
      refine ⟨S ++ C, ?_⟩
      rw [CNOTGate.circuitMatrix_append, hC, hS, Matrix.swap, ← Matrix.permMatrix_mul]
  rcases gl_zmod2_decomp A with ⟨L₁, L₂, σ, hA⟩
  rcases hperm σ with ⟨Cσ, hCσ⟩
  refine ⟨L₂ ++ Cσ ++ L₁, ?_⟩
  rw [CNOTGate.circuitMatrix_append, CNOTGate.circuitMatrix_append, hCσ, hA, Matrix.mul_assoc]

/-! ### Non-vacuity witness for Section 2 -/

/-- Non-degenerate 3×3 witness over `ZMod 2` demonstrating invertibility, non-triviality, and
non-commutativity of CNOT gates. -/
theorem section2_nonvacuity_witness :
    let g₁ : CNOTGate 3 := ⟨0, 1, by decide⟩
    let g₂ : CNOTGate 3 := ⟨1, 2, by decide⟩
    let g₃ : CNOTGate 3 := ⟨2, 0, by decide⟩
    let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := CNOTGate.circuitMatrix [g₁, g₂, g₃]
    IsUnit M ∧ M ≠ 1 ∧ ¬ CNOTGate.ExchangeEquiv g₁ g₂ := by
  refine ⟨CNOTGate.isUnit_circuitMatrix _, ?_, ?_⟩
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    simp only [CNOTGate.circuitMatrix_cons, CNOTGate.circuitMatrix_nil, Matrix.one_mul,
      Matrix.mul_assoc] at h10
    rw [CNOTGate.toMatrix_mul_apply_of_ne (ha := by decide),
      CNOTGate.toMatrix_mul_apply_of_ne (ha := by decide)] at h10
    simp only [CNOTGate.toMatrix, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single, Matrix.of_apply] at h10
    revert h10
    decide
  · intro h
    exact h.2 rfl

end ElementaryOps

end Papers.arxiv_2511_18226
