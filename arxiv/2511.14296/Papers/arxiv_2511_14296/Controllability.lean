module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Papers.arxiv_2511_14296.XYMixer

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Lie-Algebraic Controllability of Block-XY Mixers and Diagonal Hamiltonians on $\mathcal{H}_1$

This module formalizes Steps 1–5 of the dynamical Lie algebra proof in `arXiv:2511.14296v1` under
standard Lean axioms: the encoded representation of two-local XY couplings and diagonal
Hamiltonians on `oneHotSubspace n`, the Lie-bracket closure generating $\mathfrak{su}(n)$ for any
non-scalar diagonal spectrum $d$, the exact trace dichotomy ($\mathfrak{su}(n)$ iff $\sum_k d_k = 0$
and $\mathfrak{u}(n)$ otherwise), and the $n = 3$ single-qubit $Z_0$ counterexample. Constructive
$\mathrm{SU}(n)$ pulse synthesis (Step 6) lives in `Papers.arxiv_2511_14296.Synthesis`.
-/

@[expose] public section

namespace Papers.arxiv_2511_14296

open QuantumInformation
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixGroups

attribute [scoped instance 100] LieRing.ofAssociativeRing

/-! ### 1. Unitary and special unitary real Lie subalgebras -/

section UnitaryLieAlgebras

private lemma conjTranspose_real_smul {n : ℕ} (r : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    (r • X)ᴴ = r • Xᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]

/-- Real Lie subalgebra $\mathfrak{u}(n) = \{X \in M_n(\mathbb{C}) \mid X^\dagger = -X\}$ of
skew-Hermitian matrices. -/
def unitaryLieAlgebra (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ = -X}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᴴ = -(X + Y); rw [Matrix.conjTranspose_add, hX, hY, neg_add]
  zero_mem' := by change (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ = -0; simp
  smul_mem' r {X} hX := by change (r • X)ᴴ = -(r • X); rw [conjTranspose_real_smul, hX, smul_neg]
  lie_mem' {X Y} hX hY := by
    change ⁅X, Y⁆ᴴ = -⁅X, Y⁆
    rw [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hX, hY, neg_mul_neg, neg_mul_neg, neg_sub]

@[simp] lemma mem_unitaryLieAlgebra {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ unitaryLieAlgebra n ↔ Xᴴ = -X := Iff.rfl

/-- Real Lie subalgebra $\mathfrak{su}(n) = \{X \in \mathfrak{u}(n) \mid \mathrm{tr}(X) = 0\}$ of
traceless skew-Hermitian matrices. -/
def specialUnitaryLieAlgebra (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  add_mem' {X Y} hX hY := ⟨(unitaryLieAlgebra n).add_mem hX.1 hY.1,
    by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨(unitaryLieAlgebra n).zero_mem, Matrix.trace_zero _ _⟩
  smul_mem' r {X} hX := ⟨(unitaryLieAlgebra n).smul_mem r hX.1,
    by rw [Matrix.trace_smul, hX.2, smul_zero]⟩
  lie_mem' {X Y} hX hY := ⟨(unitaryLieAlgebra n).lie_mem hX.1 hY.1,
    by rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]⟩

@[simp] lemma mem_specialUnitaryLieAlgebra {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ specialUnitaryLieAlgebra n ↔ Xᴴ = -X ∧ X.trace = 0 := Iff.rfl

theorem specialUnitaryLieAlgebra_le_unitaryLieAlgebra (n : ℕ) :
    specialUnitaryLieAlgebra n ≤ unitaryLieAlgebra n := fun _ h ↦ h.1

end UnitaryLieAlgebras

/-! ### 2. Encoded basis matrices, Step 1 representation on $\mathcal{H}_1$, and Lie span -/

section EncodedBasisAndStepOne

lemma single_one_apply {n : ℕ} (i j a b : Fin n) :
    Matrix.single i j (1 : ℂ) a b = if a = i ∧ b = j then 1 else 0 := by
  rw [Matrix.single_apply]
  by_cases hai : a = i
  · subst hai; by_cases hbj : b = j
    · subst hbj; simp
    · simp [hbj, Ne.symm hbj]
  · simp [hai, Ne.symm hai]

/-- Symmetric off-diagonal matrix unit $S_{ij} = E_{ij} + E_{ji}$. -/
def xySymMatrix {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single i j 1 + Matrix.single j i 1
lemma xySymMatrix_def {n : ℕ} (i j : Fin n) :
    xySymMatrix i j = Matrix.single i j 1 + Matrix.single j i 1 := rfl

lemma trace_xySymMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (xySymMatrix i j).trace = 0 :=
  Finset.sum_eq_zero fun x _ ↦ by
    have h1 : ¬ (x = i ∧ x = j) := fun ⟨rfl, h⟩ ↦ hij h
    have h2 : ¬ (x = j ∧ x = i) := fun ⟨rfl, h⟩ ↦ hij h.symm
    simp [xySymMatrix_def, Matrix.diag, single_one_apply, h1, h2]

/-- Skew-symmetric off-diagonal matrix unit $A_{ij} = E_{ij} - E_{ji}$. -/
def xySkewMatrix {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single i j 1 - Matrix.single j i 1
lemma xySkewMatrix_def {n : ℕ} (i j : Fin n) :
    xySkewMatrix i j = Matrix.single i j 1 - Matrix.single j i 1 := rfl

/-- Traceless diagonal difference $\Delta_{ij} = E_{ii} - E_{jj}$. -/
def diagDiffMatrix {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single i i 1 - Matrix.single j j 1
lemma diagDiffMatrix_def {n : ℕ} (i j : Fin n) :
    diagDiffMatrix i j = Matrix.single i i 1 - Matrix.single j j 1 := rfl

/-- Real diagonal matrix $D = \mathrm{diag}(d_0, \dots, d_{n-1})$ in $M_n(\mathbb{C})$. -/
def diagRealMatrix {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun k ↦ (d k : ℂ)
lemma diagRealMatrix_def {n : ℕ} (d : Fin n → ℝ) :
    diagRealMatrix d = Matrix.diagonal fun k ↦ (d k : ℂ) := rfl

theorem xySymMatrix_comm {n : ℕ} (i j : Fin n) : xySymMatrix i j = xySymMatrix j i := add_comm _ _

theorem xySkewMatrix_swap {n : ℕ} (i j : Fin n) : xySkewMatrix j i = -xySkewMatrix i j := by
  rw [xySkewMatrix_def, xySkewMatrix_def, neg_sub]

theorem diagDiffMatrix_swap {n : ℕ} (i j : Fin n) : diagDiffMatrix j i = -diagDiffMatrix i j := by
  rw [diagDiffMatrix_def, diagDiffMatrix_def, neg_sub]

theorem isHermitian_xySymMatrix {n : ℕ} (i j : Fin n) : (xySymMatrix i j).IsHermitian := by
  rw [Matrix.IsHermitian, xySymMatrix_def, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
    Matrix.conjTranspose_single, star_one, add_comm]

theorem isHermitian_diagRealMatrix {n : ℕ} (d : Fin n → ℝ) : (diagRealMatrix d).IsHermitian := by
  ext a b; by_cases hab : a = b
  · subst hab; simp [diagRealMatrix_def, Matrix.conjTranspose_apply]
  · simp [diagRealMatrix_def, Matrix.conjTranspose_apply, hab, Ne.symm hab]

private lemma toEuclideanLin_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (Matrix.toEuclideanLin M ψ).ofLp i = (M *ᵥ ψ.ofLp) i := by rw [Matrix.toLpLin_apply]

private lemma ofLp_sum {ι α : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℂ α) (x : α) :
    (∑ a ∈ s, f a).ofLp x = ∑ a ∈ s, (f a).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

lemma quditEncodingIsometry_adjoint_cancel {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ oneHotSubspace n) :
    quditEncodingIsometry n ((quditEncodingIsometry n).toLinearMap.adjoint ψ) = ψ := by
  simpa [Submodule.starProjection_eq_self_iff.mpr hψ] using
    DFunLike.congr_fun (quditEncodingIsometry_comp_adjoint n) ψ

/-- **Step 1a**: for $i \ne j$, `xyPairOp i j` restricts via `quditEncodingIsometry n` to
$2(E_{ij} + E_{ji})$. -/
theorem quditEncodingIsometry_conj_xyPairOp {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (quditEncodingIsometry n).toLinearMap.adjoint ∘ₗ xyPairOp i j ∘ₗ
      (quditEncodingIsometry n).toLinearMap =
      (2 : ℂ) • Matrix.toEuclideanLin (xySymMatrix i j) := by
  ext φ r; have hexp : φ = ∑ k : Fin n, φ.ofLp k • quditKet k := by ext s; simp [quditKet_apply]
  conv_lhs => rw [hexp]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_sum, map_sum, map_sum]
  simp only [LinearIsometry.coe_toLinearMap, map_smul, quditEncodingIsometry_quditKet]
  rw [ofLp_sum, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_ofLp,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, xySymMatrix_def, Matrix.add_apply, single_one_apply,
    single_one_apply]
  rcases eq_or_ne k i with rfl | hki
  · rw [xyPairOp_oneHotKet_left, map_smul, quditEncodingIsometry_adjoint_oneHotKet,
      PiLp.smul_apply, quditKet_apply, smul_eq_mul]
    by_cases hrj : r = j
    · subst hrj; simp [hij.symm]; ring
    · simp [hrj, hij]
  · rcases eq_or_ne k j with rfl | hkj
    · rw [xyPairOp_oneHotKet_right, map_smul, quditEncodingIsometry_adjoint_oneHotKet,
        PiLp.smul_apply, quditKet_apply, smul_eq_mul]
      by_cases hri : r = i
      · subst hri; simp [hij]; ring
      · simp [hri, hij.symm]
    · rw [xyPairOp_oneHotKet_of_ne hij hki hkj, map_zero, PiLp.zero_apply, mul_zero]
      simp [hki, hkj]

/-- `xyPairOp i j` preserves `oneHotSubspace n` for all $i, j$. -/
theorem xyPairOp_mem_oneHotSubspace {n : ℕ} (i j : Fin n) {ψ : QubitSpace n}
    (hψ : ψ ∈ oneHotSubspace n) : xyPairOp i j ψ ∈ oneHotSubspace n := by
  rw [eq_sum_oneHotKet_of_mem_oneHotSubspace hψ, map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [map_smul]; rcases eq_or_ne i j with rfl | hij
  · rw [xyPairOp_def, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      pauliXOp_apply_pauliXOp, pauliYOp_apply_pauliYOp, ← two_smul ℂ]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (oneHotKet_mem_oneHotSubspace k))
  · rcases eq_or_ne k i with rfl | hki
    · rw [xyPairOp_oneHotKet_left]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (oneHotKet_mem_oneHotSubspace j))
    · rcases eq_or_ne k j with rfl | hkj
      · rw [xyPairOp_oneHotKet_right]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (oneHotKet_mem_oneHotSubspace i))
      · rw [xyPairOp_oneHotKet_of_ne hij hki hkj, smul_zero]; exact Submodule.zero_mem _

/-- Intertwining identity `xyPairOp i j (V φ) = V (2 • S_{ij} φ)` for $i \ne j$. -/
theorem xyPairOp_quditEncodingIsometry {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (φ : EuclideanSpace ℂ (Fin n)) :
    xyPairOp i j (quditEncodingIsometry n φ) =
      quditEncodingIsometry n ((2 : ℂ) • Matrix.toEuclideanLin (xySymMatrix i j) φ) := by
  have hmem : xyPairOp i j (quditEncodingIsometry n φ) ∈ oneHotSubspace n :=
    xyPairOp_mem_oneHotSubspace i j (by rw [← range_quditEncodingIsometry]; exact ⟨φ, rfl⟩)
  rw [← quditEncodingIsometry_adjoint_cancel hmem]; congr 1
  simpa [LinearMap.comp_apply] using DFunLike.congr_fun (quditEncodingIsometry_conj_xyPairOp hij) φ

/-- Every computational-basis diagonal operator `diagBasisOp f` preserves `oneHotSubspace n`. -/
theorem diagBasisOp_mem_oneHotSubspace {n : ℕ} (f : (Fin n → Bool) → ℝ) {ψ : QubitSpace n}
    (hψ : ψ ∈ oneHotSubspace n) : diagBasisOp f ψ ∈ oneHotSubspace n := by
  rw [mem_oneHotSubspace_iff] at hψ ⊢
  intro x hx; rw [diagBasisOp_apply, hψ x hx, mul_zero]

/-- **Step 1b**: `diagBasisOp f` restricts via `quditEncodingIsometry n` to
`diagRealMatrix (fun k ↦ f (oneHotBitstring k))`. -/
theorem quditEncodingIsometry_conj_diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (quditEncodingIsometry n).toLinearMap.adjoint ∘ₗ diagBasisOp f ∘ₗ
      (quditEncodingIsometry n).toLinearMap =
      Matrix.toEuclideanLin (diagRealMatrix fun k ↦ f (oneHotBitstring k)) := by
  ext φ k; simp [quditEncodingIsometry_adjoint_apply, diagBasisOp_apply, toEuclideanLin_ofLp,
    diagRealMatrix_def, Matrix.mulVec_diagonal]

theorem diagBasisOp_quditEncodingIsometry {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (φ : EuclideanSpace ℂ (Fin n)) :
    diagBasisOp f (quditEncodingIsometry n φ) = quditEncodingIsometry n
      (Matrix.toEuclideanLin (diagRealMatrix fun k ↦ f (oneHotBitstring k)) φ) := by
  have hmem : diagBasisOp f (quditEncodingIsometry n φ) ∈ oneHotSubspace n :=
    diagBasisOp_mem_oneHotSubspace f (by rw [← range_quditEncodingIsometry]; exact ⟨φ, rfl⟩)
  rw [← quditEncodingIsometry_adjoint_cancel hmem]; congr 1
  simpa [LinearMap.comp_apply] using DFunLike.congr_fun (quditEncodingIsometry_conj_diagBasisOp f) φ

/-- Encoded skew-Hermitian generator set $\{-i S_{ij} \mid i < j\} \cup \{-i D\}$. -/
def blockGeneratorSet {n : ℕ} (d : Fin n → ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | ∃ i j : Fin n, i < j ∧ X = -Complex.I • xySymMatrix i j} ∪ {-Complex.I • diagRealMatrix d}

/-- Dynamical Lie algebra $\mathfrak{L}_d \subseteq \mathfrak{u}(n)$ generated over $\mathbb{R}$ by
`blockGeneratorSet d`. -/
noncomputable def blockDynamicalLieAlgebra {n : ℕ} (d : Fin n → ℝ) :
    LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin n) (Fin n) ℂ) (blockGeneratorSet d)

lemma I_diagRealMatrix_mem_blockDynamicalLieAlgebra {n : ℕ} (d : Fin n → ℝ) :
    Complex.I • diagRealMatrix d ∈ blockDynamicalLieAlgebra d := by
  have hmem : -Complex.I • diagRealMatrix d ∈ blockDynamicalLieAlgebra d :=
    LieSubalgebra.subset_lieSpan (Or.inr rfl)
  simpa [neg_smul] using (blockDynamicalLieAlgebra d).neg_mem hmem

lemma I_xySymMatrix_mem_blockDynamicalLieAlgebra {n : ℕ} (d : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) : Complex.I • xySymMatrix i j ∈ blockDynamicalLieAlgebra d := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hmem : -Complex.I • xySymMatrix i j ∈ blockDynamicalLieAlgebra d :=
      LieSubalgebra.subset_lieSpan (Or.inl ⟨i, j, hlt, rfl⟩)
    simpa [neg_smul] using (blockDynamicalLieAlgebra d).neg_mem hmem
  · rw [xySymMatrix_comm]
    have hmem : -Complex.I • xySymMatrix j i ∈ blockDynamicalLieAlgebra d :=
      LieSubalgebra.subset_lieSpan (Or.inl ⟨j, i, hgt, rfl⟩)
    simpa [neg_smul] using (blockDynamicalLieAlgebra d).neg_mem hmem

end EncodedBasisAndStepOne

/-! ### 3. Steps 2–5: Dynamical Lie algebra identification and trace dichotomy -/

section DynamicalLieAlgebra

private lemma single_mul_single_one {n : ℕ} (a b c d : Fin n) :
    Matrix.single a b (1 : ℂ) * Matrix.single c d 1 =
      if b = c then Matrix.single a d 1 else 0 := by
  by_cases h : b = c
  · subst h; simp [Matrix.single_mul_single_same]
  · ext x y; rw [Matrix.mul_apply]; simp only [h, ↓reduceIte, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hkb : k = b
      · subst hkb; simp [single_one_apply, h]
      · simp [single_one_apply, hkb]

/-- **Step 2 bracket**: $[D, S_{ij}] = (d_i - d_j) A_{ij}$. -/
theorem lie_diagRealMatrix_xySymMatrix {n : ℕ} (d : Fin n → ℝ) (i j : Fin n) :
    ⁅diagRealMatrix d, xySymMatrix i j⁆ = ((d i - d j : ℝ) : ℂ) • xySkewMatrix i j := by
  ext a b
  simp only [Ring.lie_def, diagRealMatrix_def, xySymMatrix_def, xySkewMatrix_def, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    single_one_apply, smul_eq_mul]
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;> simp_all; ring

/-- Skew-Hermitian Step 2 bracket $[i D, i S_{ij}] = -(d_i - d_j) A_{ij}$. -/
theorem lie_I_diagRealMatrix_I_xySymMatrix {n : ℕ} (d : Fin n → ℝ) (i j : Fin n) :
    ⁅Complex.I • diagRealMatrix d, Complex.I • xySymMatrix i j⁆ =
      -((d i - d j) • xySkewMatrix i j) := by
  have h := lie_diagRealMatrix_xySymMatrix d i j; rw [Ring.lie_def] at h ⊢; ext a b
  have hab := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) h
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_mul_assoc, mul_smul_comm, smul_eq_mul,
    Matrix.neg_apply, Complex.real_smul, Complex.ofReal_sub] at hab ⊢
  linear_combination Complex.I ^ 2 * hab + (d i - d j) * xySkewMatrix i j a b * Complex.I_sq

/-- **Step 2**: whenever $i \ne j$ and $d_i \ne d_j$, $A_{ij} \in \mathfrak{L}_d$. -/
theorem xySkewMatrix_mem_blockDynamicalLieAlgebra_of_ne {n : ℕ} {d : Fin n → ℝ} {i j : Fin n}
    (hij : i ≠ j) (hd : d i ≠ d j) : xySkewMatrix i j ∈ blockDynamicalLieAlgebra d := by
  have hlie := (blockDynamicalLieAlgebra d).lie_mem
    (I_diagRealMatrix_mem_blockDynamicalLieAlgebra d)
    (I_xySymMatrix_mem_blockDynamicalLieAlgebra d hij)
  rw [lie_I_diagRealMatrix_I_xySymMatrix] at hlie
  have hsmul := (blockDynamicalLieAlgebra d).smul_mem (-(d i - d j)⁻¹) hlie
  simpa [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hd)] using hsmul

/-- **Step 3 bracket**: for $i \ne j$, $[S_{ij}, A_{ij}] = -2 \Delta_{ij}$. -/
theorem lie_xySymMatrix_xySkewMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ⁅xySymMatrix i j, xySkewMatrix i j⁆ = -(2 : ℂ) • diagDiffMatrix i j := by
  rw [Ring.lie_def, xySymMatrix_def, xySkewMatrix_def, diagDiffMatrix_def]
  simp only [add_mul, mul_add, mul_sub, sub_mul, single_mul_single_one, hij, hij.symm, ↓reduceIte]
  ext a b; simp; ring

/-- Skew-Hermitian Step 3 bracket $[i S_{ij}, A_{ij}] = -2 (i \Delta_{ij})$ for $i \ne j$. -/
theorem lie_I_xySymMatrix_xySkewMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ⁅Complex.I • xySymMatrix i j, xySkewMatrix i j⁆ =
      -((2 : ℝ) • (Complex.I • diagDiffMatrix i j)) := by
  have h := lie_xySymMatrix_xySkewMatrix hij; rw [Ring.lie_def] at h ⊢; ext a b
  have hab := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) h
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_mul_assoc, mul_smul_comm, smul_eq_mul,
    Matrix.neg_apply, Complex.real_smul, Complex.ofReal_ofNat] at hab ⊢
  linear_combination Complex.I * hab

private lemma lie_I_diagDiff_I_xySym_third {n : ℕ} {r s k : Fin n} (hrs : r ≠ s) (hkr : k ≠ r)
    (hks : k ≠ s) :
    ⁅Complex.I • diagDiffMatrix r s, Complex.I • xySymMatrix r k⁆ = -xySkewMatrix r k := by
  rw [Ring.lie_def, diagDiffMatrix_def, xySymMatrix_def, xySkewMatrix_def]; ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    mul_add, add_mul, single_mul_single_one, hrs, hrs.symm, hkr, hkr.symm, hks, hks.symm,
    ↓reduceIte, Matrix.add_apply, Matrix.zero_apply, Matrix.neg_apply, smul_eq_mul]
  linear_combination (Matrix.single r k (1 : ℂ) a b - Matrix.single k r 1 a b) * Complex.I_sq

private lemma lie_I_diagDiff_I_xySym_same {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    ⁅Complex.I • diagDiffMatrix k l, Complex.I • xySymMatrix k l⁆ =
      -((2 : ℝ) • xySkewMatrix k l) := by
  rw [Ring.lie_def, diagDiffMatrix_def, xySymMatrix_def, xySkewMatrix_def]; ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    mul_add, add_mul, single_mul_single_one, hkl, hkl.symm, ↓reduceIte, Matrix.add_apply,
    Matrix.zero_apply, Matrix.neg_apply, Complex.real_smul, Complex.ofReal_ofNat, smul_eq_mul]
  linear_combination 2 * (Matrix.single k l (1 : ℂ) a b - Matrix.single l k 1 a b) * Complex.I_sq

lemma exists_ne_of_not_const {n : ℕ} {d : Fin n → ℝ} (hd : ¬ ∃ c : ℝ, d = fun _ ↦ c) :
    ∃ r s : Fin n, r ≠ s ∧ d r ≠ d s := by
  by_contra h; push Not at h; apply hd
  by_cases hn : n = 0
  · subst hn; exact ⟨0, funext fun i ↦ Fin.elim0 i⟩
  · let r₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    exact ⟨d r₀, funext fun s ↦ if hrs : s = r₀ then hrs ▸ rfl else h s r₀ hrs⟩

private lemma i_diagDiff_mem_of_skew_mem {n : ℕ} {d : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    (hA : xySkewMatrix i j ∈ blockDynamicalLieAlgebra d) :
    Complex.I • diagDiffMatrix i j ∈ blockDynamicalLieAlgebra d := by
  have hlie := (blockDynamicalLieAlgebra d).lie_mem
    (I_xySymMatrix_mem_blockDynamicalLieAlgebra d hij) hA
  rw [lie_I_xySymMatrix_xySkewMatrix hij] at hlie
  simpa [smul_neg, neg_smul, neg_neg, smul_smul] using
    (blockDynamicalLieAlgebra d).smul_mem (-(2 : ℝ)⁻¹) hlie

/-- **Step 3**: for any non-scalar $d$, $i(E_{kk} - E_{\ell\ell}) \in \mathfrak{L}_d$ for all
$k, \ell$. -/
theorem I_diagDiffMatrix_mem_blockDynamicalLieAlgebra {n : ℕ} {d : Fin n → ℝ}
    (hd : ¬ ∃ c : ℝ, d = fun _ ↦ c) (k l : Fin n) :
    Complex.I • diagDiffMatrix k l ∈ blockDynamicalLieAlgebra d := by
  rcases eq_or_ne k l with rfl | hkl
  · rw [diagDiffMatrix_def, sub_self, smul_zero]; exact (blockDynamicalLieAlgebra d).zero_mem
  obtain ⟨r, s, hrs, hdrs⟩ := exists_ne_of_not_const hd
  have hΔrs : Complex.I • diagDiffMatrix r s ∈ blockDynamicalLieAlgebra d :=
    i_diagDiff_mem_of_skew_mem hrs (xySkewMatrix_mem_blockDynamicalLieAlgebra_of_ne hrs hdrs)
  have hΔr : ∀ m : Fin n, m ≠ r → Complex.I • diagDiffMatrix r m ∈ blockDynamicalLieAlgebra d := by
    intro m hmr; rcases eq_or_ne m s with rfl | hms
    · exact hΔrs
    · have hlie := (blockDynamicalLieAlgebra d).lie_mem hΔrs
        (I_xySymMatrix_mem_blockDynamicalLieAlgebra d hmr.symm)
      rw [lie_I_diagDiff_I_xySym_third hrs hmr hms] at hlie
      have hA := (blockDynamicalLieAlgebra d).neg_mem hlie
      rw [neg_neg] at hA; exact i_diagDiff_mem_of_skew_mem hmr.symm hA
  rcases eq_or_ne k r with rfl | hkr
  · exact hΔr l hkl.symm
  · rcases eq_or_ne r l with rfl | hrl
    · rw [diagDiffMatrix_swap r k, smul_neg]
      exact (blockDynamicalLieAlgebra d).neg_mem (hΔr k hkr)
    · have hsub := (blockDynamicalLieAlgebra d).sub_mem (hΔr l hrl.symm) (hΔr k hkr)
      have heq : Complex.I • diagDiffMatrix r l - Complex.I • diagDiffMatrix r k =
          Complex.I • diagDiffMatrix k l := by ext a b; simp [diagDiffMatrix_def]; ring
      rwa [heq] at hsub

/-- **Step 4**: for any non-scalar $d$ and $k \ne \ell$, $A_{k\ell} \in \mathfrak{L}_d$. -/
theorem xySkewMatrix_mem_blockDynamicalLieAlgebra {n : ℕ} {d : Fin n → ℝ}
    (hd : ¬ ∃ c : ℝ, d = fun _ ↦ c) {k l : Fin n} (hkl : k ≠ l) :
    xySkewMatrix k l ∈ blockDynamicalLieAlgebra d := by
  have hlie := (blockDynamicalLieAlgebra d).lie_mem
    (I_diagDiffMatrix_mem_blockDynamicalLieAlgebra hd k l)
    (I_xySymMatrix_mem_blockDynamicalLieAlgebra d hkl)
  rw [lie_I_diagDiff_I_xySym_same hkl] at hlie
  simpa [smul_neg, neg_smul, neg_neg, smul_smul] using
    (blockDynamicalLieAlgebra d).smul_mem (-(2 : ℝ)⁻¹) hlie

theorem blockDynamicalLieAlgebra_le_unitaryLieAlgebra {n : ℕ} (d : Fin n → ℝ) :
    blockDynamicalLieAlgebra d ≤ unitaryLieAlgebra n := by
  rw [blockDynamicalLieAlgebra, LieSubalgebra.lieSpan_le]
  rintro X (⟨i, j, _, rfl⟩ | rfl)
  · simp [mem_unitaryLieAlgebra, Matrix.conjTranspose_smul, (isHermitian_xySymMatrix i j).eq]
  · simp [mem_unitaryLieAlgebra, Matrix.conjTranspose_smul, (isHermitian_diagRealMatrix d).eq]

private lemma eq_sum_su_generators {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin n) ℂ}
    (hskew : Xᴴ = -X) (htr : X.trace = 0) :
    X = (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ((X p.1 p.2).re • xySkewMatrix p.1 p.2 +
            (X p.1 p.2).im • (Complex.I • xySymMatrix p.1 p.2))) +
        ∑ k ∈ Finset.univ.erase ⟨0, hn⟩,
          (-(X k k).im) • (Complex.I • diagDiffMatrix ⟨0, hn⟩ k) := by
  set z0 : Fin n := ⟨0, hn⟩
  have hentry : ∀ a b : Fin n, star (X b a) = -X a b := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hskew a) b
  have hdiag_re : ∀ a : Fin n, (X a a).re = 0 := fun a ↦ by
    have h := congrArg Complex.re (hentry a a); simp at h; linarith
  have hdiag_eq : ∀ a : Fin n, X a a = Complex.I * (X a a).im := fun a ↦ by
    conv_lhs => rw [← Complex.re_add_im (X a a), hdiag_re a]
    simp [mul_comm]
  ext a b
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, xySkewMatrix_def,
    xySymMatrix_def, diagDiffMatrix_def, Matrix.sub_apply, single_one_apply, Complex.real_smul,
    Complex.ofReal_neg, smul_eq_mul]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hoff_diag : ∑ k ∈ Finset.univ.erase z0,
        -((X k k).im : ℂ) * (Complex.I * ((if a = z0 ∧ b = z0 then 1 else 0) -
          if a = k ∧ b = k then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have h1 : ¬ (a = z0 ∧ b = z0) := fun ⟨h1, h2⟩ ↦ hab.ne (h1.trans h2.symm)
        have h2 : ¬ (a = k ∧ b = k) := fun ⟨h1, h2⟩ ↦ hab.ne (h1.trans h2.symm)
        simp [h1, h2]
    rw [hoff_diag, add_zero, Finset.sum_eq_single (a, b)]
    · have h2 : ¬ (a = b ∧ b = a) := fun h ↦ hab.ne h.1
      simp only [and_self, ↓reduceIte, h2, sub_zero, add_zero, mul_one]
      exact (Complex.re_add_im (X a b)).symm.trans (by ring)
    · rintro ⟨u, v⟩ hp hne
      have huv : u < v := (Finset.mem_filter.mp hp).2
      have h1 : ¬ (a = u ∧ b = v) := fun ⟨rfl, rfl⟩ ↦ hne rfl
      have h2 : ¬ (a = v ∧ b = u) := fun ⟨rfl, rfl⟩ ↦ lt_asymm hab huv
      simp [h1, h2]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)).elim
  · have hoff_zero : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (((X p.1 p.2).re : ℂ) * ((if a = p.1 ∧ a = p.2 then 1 else 0) -
            if a = p.2 ∧ a = p.1 then 1 else 0) +
          ((X p.1 p.2).im : ℂ) * (Complex.I * ((if a = p.1 ∧ a = p.2 then 1 else 0) +
            if a = p.2 ∧ a = p.1 then 1 else 0))) = 0 :=
      Finset.sum_eq_zero fun ⟨u, v⟩ hp ↦ by
        have huv : u ≠ v := (Finset.mem_filter.mp hp).2.ne
        have h1 : ¬ (a = u ∧ a = v) := fun ⟨rfl, h⟩ ↦ huv h
        have h2 : ¬ (a = v ∧ a = u) := fun ⟨rfl, h⟩ ↦ huv h.symm
        simp [h1, h2]
    rw [hoff_zero, zero_add]
    by_cases ha0 : a = z0
    · subst ha0
      have hsum_z0 : ∑ k ∈ Finset.univ.erase z0,
          -((X k k).im : ℂ) * (Complex.I * ((if z0 = z0 ∧ z0 = z0 then 1 else 0) -
            if z0 = k ∧ z0 = k then 1 else 0)) = -∑ k ∈ Finset.univ.erase z0, X k k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkz : z0 ≠ k := (Finset.mem_erase.mp hk).1.symm
        simp only [and_self, ↓reduceIte, hkz, sub_zero, mul_one]
        rw [show -((X k k).im : ℂ) * Complex.I = -(Complex.I * (X k k).im) by ring, ← hdiag_eq k]
      rw [hsum_z0]
      have htr' : X z0 z0 + ∑ k ∈ Finset.univ.erase z0, X k k = 0 := by
        have hadd := Finset.add_sum_erase Finset.univ (fun k ↦ X k k) (Finset.mem_univ z0)
        exact hadd.trans htr
      exact eq_neg_of_add_eq_zero_left htr'
    · rw [Finset.sum_eq_single a]
      · simp only [ha0, and_self, ↓reduceIte, zero_sub, mul_neg, mul_one]
        rw [show -(-((X a a).im : ℂ) * Complex.I) = Complex.I * (X a a).im by ring, ← hdiag_eq a]
      · intro k _ hka; simp [ha0, Ne.symm hka]
      · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩)).elim
  · have hoff_diag : ∑ k ∈ Finset.univ.erase z0,
        -((X k k).im : ℂ) * (Complex.I * ((if a = z0 ∧ b = z0 then 1 else 0) -
          if a = k ∧ b = k then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have h1 : ¬ (a = z0 ∧ b = z0) := fun ⟨h1, h2⟩ ↦ hba.ne' (h1.trans h2.symm)
        have h2 : ¬ (a = k ∧ b = k) := fun ⟨h1, h2⟩ ↦ hba.ne' (h1.trans h2.symm)
        simp [h1, h2]
    rw [hoff_diag, add_zero, Finset.sum_eq_single (b, a)]
    · have hba_ne : ¬ (a = b ∧ b = a) := fun h ↦ hba.ne' h.1
      simp only [hba_ne, and_self, ↓reduceIte, zero_sub, zero_add, mul_neg, mul_one]
      have hba_eq : X a b = -star (X b a) := by rw [hentry a b, neg_neg]
      conv_lhs => rw [hba_eq, ← Complex.re_add_im (X b a)]
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    · rintro ⟨u, v⟩ hp hne
      have huv : u < v := (Finset.mem_filter.mp hp).2
      have h1 : ¬ (a = u ∧ b = v) := fun ⟨rfl, rfl⟩ ↦ lt_asymm hba huv
      have h2 : ¬ (a = v ∧ b = u) := fun ⟨rfl, rfl⟩ ↦ hne rfl
      simp [h1, h2]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩)).elim

/-- **Step 5a**: for every non-scalar $d$, $\mathfrak{su}(n) \le \mathfrak{L}_d$. -/
theorem specialUnitaryLieAlgebra_le_blockDynamicalLieAlgebra {n : ℕ} {d : Fin n → ℝ}
    (hd : ¬ ∃ c : ℝ, d = fun _ ↦ c) :
    specialUnitaryLieAlgebra n ≤ blockDynamicalLieAlgebra d := by
  intro X ⟨hskew, htr⟩
  obtain ⟨r, _, _, _⟩ := exists_ne_of_not_const hd
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 r
  rw [eq_sum_su_generators hn hskew htr]
  refine (blockDynamicalLieAlgebra d).add_mem
    ((blockDynamicalLieAlgebra d).toSubmodule.sum_mem fun p hp ↦ ?_)
    ((blockDynamicalLieAlgebra d).toSubmodule.sum_mem fun k _ ↦ ?_)
  · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact (blockDynamicalLieAlgebra d).add_mem
      ((blockDynamicalLieAlgebra d).smul_mem _
        (xySkewMatrix_mem_blockDynamicalLieAlgebra hd hlt.ne))
      ((blockDynamicalLieAlgebra d).smul_mem _
        (I_xySymMatrix_mem_blockDynamicalLieAlgebra d hlt.ne))
  · exact (blockDynamicalLieAlgebra d).smul_mem _
      (I_diagDiffMatrix_mem_blockDynamicalLieAlgebra hd ⟨0, hn⟩ k)

/-- For $n \le 1$, $\mathfrak{su}(n) = 0$, so $\mathfrak{su}(n) \le \mathfrak{L}_d$ unconditionally.
-/
theorem specialUnitaryLieAlgebra_le_blockDynamicalLieAlgebra_of_le_one {n : ℕ} (hn : n ≤ 1)
    (d : Fin n → ℝ) : specialUnitaryLieAlgebra n ≤ blockDynamicalLieAlgebra d := by
  intro X ⟨_, htr⟩
  have hX0 : X = 0 := by
    match n, hn with
    | 0, _ => ext i; exact Fin.elim0 i
    | 1, _ => ext i j; fin_cases i; fin_cases j; simpa [Matrix.trace, Matrix.diag] using htr
  rw [hX0]; exact (blockDynamicalLieAlgebra d).zero_mem

/-- **Step 5b**: for non-scalar $d$, $\mathfrak{L}_d = \mathfrak{su}(n) \iff \sum_k d_k = 0$. -/
theorem blockDynamicalLieAlgebra_eq_specialUnitaryLieAlgebra_iff {n : ℕ} {d : Fin n → ℝ}
    (hd : ¬ ∃ c : ℝ, d = fun _ ↦ c) :
    blockDynamicalLieAlgebra d = specialUnitaryLieAlgebra n ↔ ∑ k : Fin n, d k = 0 := by
  have htr_D : (-Complex.I • diagRealMatrix d).trace =
      -Complex.I * ((∑ k : Fin n, d k : ℝ) : ℂ) := by
    simp [diagRealMatrix_def, Matrix.trace, Matrix.diag, Finset.mul_sum]
  refine ⟨fun heq ↦ ?_, fun hsum ↦ le_antisymm ?_
    (specialUnitaryLieAlgebra_le_blockDynamicalLieAlgebra hd)⟩
  · have hmem : -Complex.I • diagRealMatrix d ∈ specialUnitaryLieAlgebra n := by
      rw [← heq]; exact LieSubalgebra.subset_lieSpan (Or.inr rfl)
    have h0 := hmem.2; rw [htr_D] at h0
    rcases mul_eq_zero.mp h0 with hI | hs
    · exact absurd (neg_eq_zero.mp hI) Complex.I_ne_zero
    · exact Complex.ofReal_eq_zero.mp hs
  · rw [blockDynamicalLieAlgebra, LieSubalgebra.lieSpan_le]
    rintro X (⟨i, j, hij, rfl⟩ | rfl)
    · exact ⟨by simp [Matrix.conjTranspose_smul, (isHermitian_xySymMatrix i j).eq],
        by rw [Matrix.trace_smul, trace_xySymMatrix hij.ne, smul_zero]⟩
    · exact ⟨by simp [Matrix.conjTranspose_smul, (isHermitian_diagRealMatrix d).eq],
        by rw [htr_D, hsum]; simp⟩

/-- **Step 5c**: for non-scalar $d$ with $\sum_k d_k \ne 0$, $\mathfrak{L}_d = \mathfrak{u}(n)$. -/
theorem blockDynamicalLieAlgebra_eq_unitaryLieAlgebra_of_sum_ne_zero {n : ℕ} {d : Fin n → ℝ}
    (hd : ¬ ∃ c : ℝ, d = fun _ ↦ c) (hsum : ∑ k : Fin n, d k ≠ 0) :
    blockDynamicalLieAlgebra d = unitaryLieAlgebra n := by
  refine le_antisymm (blockDynamicalLieAlgebra_le_unitaryLieAlgebra d) fun Y hY ↦ ?_
  have hskew : Yᴴ = -Y := hY
  have hre : ∀ k : Fin n, (Y k k).re = 0 := fun k ↦ by
    have h := congrArg Complex.re (congrFun (congrFun hskew k) k)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have htr_Y : Y.trace = Complex.I * ((∑ k : Fin n, (Y k k).im : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [← Complex.re_add_im (Y k k), hre k]
    simp [mul_comm]
  set α : ℝ := (∑ k : Fin n, (Y k k).im) / (∑ k : Fin n, d k)
  let Y₀ : Matrix (Fin n) (Fin n) ℂ := Y - α • (Complex.I • diagRealMatrix d)
  have hY₀_su : Y₀ ∈ specialUnitaryLieAlgebra n := by
    refine ⟨(unitaryLieAlgebra n).sub_mem hY ((unitaryLieAlgebra n).smul_mem α
      (by simp [mem_unitaryLieAlgebra, Matrix.conjTranspose_smul,
        (isHermitian_diagRealMatrix d).eq])), ?_⟩
    simp only [Y₀, Matrix.trace_sub, Matrix.trace_smul, diagRealMatrix_def, Matrix.trace_diagonal,
      htr_Y, Complex.real_smul, smul_eq_mul, α, Complex.ofReal_div, ← Complex.ofReal_sum]
    have hsumC : ((∑ k : Fin n, d k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum
    field_simp; ring
  have hY₀_mem := specialUnitaryLieAlgebra_le_blockDynamicalLieAlgebra hd hY₀_su
  simpa [Y₀] using (blockDynamicalLieAlgebra d).add_mem hY₀_mem
    ((blockDynamicalLieAlgebra d).smul_mem α (I_diagRealMatrix_mem_blockDynamicalLieAlgebra d))

/-- Counterexample on $n = 3$: `pauliZOp 0` commutes with `excitationNumberOp 3`, preserves
`oneHotSubspace 3`, and restricts to `diagRealMatrix ![-1, 1, 1]` with $\sum_k d_k = 1 \ne 0$, so
its dynamical Lie algebra equals $\mathfrak{u}(3) \ne \mathfrak{su}(3)$. -/
theorem pauliZOp_zero_conj_quditEncodingIsometry_three :
    commutatorOp (pauliZOp (0 : Fin 3)) (excitationNumberOp 3) = 0 ∧
    (∀ ψ ∈ oneHotSubspace 3, pauliZOp (0 : Fin 3) ψ ∈ oneHotSubspace 3) ∧
    (quditEncodingIsometry 3).toLinearMap.adjoint ∘ₗ pauliZOp (0 : Fin 3) ∘ₗ
        (quditEncodingIsometry 3).toLinearMap =
      Matrix.toEuclideanLin (diagRealMatrix ![-1, 1, 1]) ∧
    (¬ ∃ c : ℝ, (![-1, 1, 1] : Fin 3 → ℝ) = fun _ ↦ c) ∧
    blockDynamicalLieAlgebra (![-1, 1, 1] : Fin 3 → ℝ) = unitaryLieAlgebra 3 ∧
    blockDynamicalLieAlgebra (![-1, 1, 1] : Fin 3 → ℝ) ≠ specialUnitaryLieAlgebra 3 := by
  have hd_eq : (fun k : Fin 3 ↦ bitSpin (oneHotBitstring k 0)) = ![-1, 1, 1] := by
    ext k; fin_cases k <;> simp [oneHotBitstring_apply, bitSpin_true, bitSpin_false]
  have hnot_const : ¬ ∃ c : ℝ, (![-1, 1, 1] : Fin 3 → ℝ) = fun _ ↦ c := by
    rintro ⟨c, hc⟩; have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp at h0 h1; linarith
  have hsum : ∑ k : Fin 3, (![-1, 1, 1] : Fin 3 → ℝ) k ≠ 0 := by rw [Fin.sum_univ_three]; norm_num
  refine ⟨?_, fun ψ hψ ↦ ?_, ?_, hnot_const,
    blockDynamicalLieAlgebra_eq_unitaryLieAlgebra_of_sum_ne_zero hnot_const hsum,
    fun heq ↦ hsum ((blockDynamicalLieAlgebra_eq_specialUnitaryLieAlgebra_iff hnot_const).mp heq)⟩
  · rw [pauliZOp_eq_diagBasisOp, excitationNumberOp_eq_diagBasisOp, commutatorOp_diagBasisOp]
  · rw [pauliZOp_eq_diagBasisOp]; exact diagBasisOp_mem_oneHotSubspace _ hψ
  · rw [pauliZOp_eq_diagBasisOp, quditEncodingIsometry_conj_diagBasisOp, hd_eq]

/-- `xySkewMatrix 0 1 ∈ specialUnitaryLieAlgebra 2` whereas
`Complex.I • xySkewMatrix 0 1 ∉ specialUnitaryLieAlgebra 2`. -/
theorem I_xySkewMatrix_not_mem_specialUnitaryLieAlgebra :
    xySkewMatrix (0 : Fin 2) 1 ∈ specialUnitaryLieAlgebra 2 ∧
    Complex.I • xySkewMatrix (0 : Fin 2) 1 ∉ specialUnitaryLieAlgebra 2 := by
  refine ⟨⟨?_, ?_⟩, fun h ↦ ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [xySkewMatrix_def, Matrix.conjTranspose_apply]
  · rw [Matrix.trace, Fin.sum_univ_two]; simp [xySkewMatrix_def]
  · have h01 := congrArg Complex.im (congrFun (congrFun h.1 0) 1)
    simp [xySkewMatrix_def, Matrix.conjTranspose_apply] at h01; norm_num at h01

end DynamicalLieAlgebra

end Papers.arxiv_2511_14296

