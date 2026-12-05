module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2509_16777.Discretization
public import Papers.arxiv_2509_16777.Mottonen
public import Papers.arxiv_2509_16777.QSP
public import Papers.arxiv_2509_16777.QSVT
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ancillary State Preparation `|r_h⟩` via LCU and QSVT (Section 4.1)

Formalization of Section 4.1 of Seonggeun Park, *Explicit Quantum Circuits for Simulating Linear
Differential Equations via Dilation* (`arXiv:2509.16777`, `main.tex:763-889`).

## Main definitions

* `Papers.arxiv_2509_16777.ancillaBlock`, `IsBlockEncoding`: exact `(α_s, a0, ε)` block-encoding
  in the `L²` operator norm (`main.tex:1074-1085`).
* `Papers.arxiv_2509_16777.pauliZOn`, `opHInit`, `initWeights`: single-qubit Pauli-`Z`
  operators `Z_k`, initial diagonal Hamiltonian `Ĥ_init = ∑_i (i / M) |i⟩⟨i|`, and LCU weights
  `{ω_j}` (`eq:H_init`).
* `Papers.arxiv_2509_16777.prepInitCircuit`, `prepInit`, `selectInit`, `uInit`: LCU
  `(1, a, 0)` block-encoding of `Ĥ_init` (`fig:lcu-hinit`), using `mottonenPrep` from
  `Mottonen.lean`.
* `Papers.arxiv_2509_16777.ketPlus`, `prepRhInitState`, `prepRhPostselectVec`: uniform
  superposition `|+⟩^{⊗m}` and Algorithm 1 (`alg:prep-rh`) initial and postselected states.

## Main results

* `Papers.arxiv_2509_16777.opHInit_pauli_decomp`: Pauli-`Z` decomposition (`eq:H_init`).
* `Papers.arxiv_2509_16777.prepInitCircuit_ryCount`, `prepInitCircuit_cnotCount`: exact
  `2^a - 1` `R_Y` and `2^a - 2` CNOT counts (`fig:prep-mottonen`).
* `Papers.arxiv_2509_16777.uInit_isBlockEncoding`, `uInit_isHermitian`, `uInit_blockDiag`:
  exact Hermitian block-diagonal `(1, a, 0)` block-encoding of `Ĥ_init` (`fig:lcu-hinit`).
* `Papers.arxiv_2509_16777.alg_prep_rh_correct` and `exists_statePrep_witness`: end-to-end
  correctness of Algorithm 1 (`alg:prep-rh`, `main.tex:859-889`), preparing `|r_h⟩` with
  postselection success probability `P_succ = (1 / (M + 1)) ∑ (i / M)^{2β} ≥ (M / (M + 1)) /
  (2β + 1)`.
-/

public section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_16777

section BlockEncoding

/-- The `(a0, a0)`-ancilla block `(⟨a0| ⊗ I) U (|a0⟩ ⊗ I)` of a matrix `U` on `α × ι`. -/
def ancillaBlock {α ι : Type*} (a0 : α) (U : Matrix (α × ι) (α × ι) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ U (a0, i) (a0, j)

/-- Entrywise formula for `ancillaBlock`. -/
theorem ancillaBlock_apply {α ι : Type*} (a0 : α) (U : Matrix (α × ι) (α × ι) ℂ) (i j : ι) :
    ancillaBlock a0 U i j = U (a0, i) (a0, j) := by
  unfold ancillaBlock; rfl

/-- `U` is an `(α_s, a0, ε)` block-encoding of `A` (`main.tex:1074-1085`): `U` is unitary on
`α × ι`, `α_s > 0`, `ε ≥ 0`, and `‖ancillaBlock a0 U - α_s⁻¹ • A‖ ≤ ε` in the `L²` operator
norm (`Matrix.Norms.L2Operator`). -/
def IsBlockEncoding {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (a0 : α) (U : Matrix (α × ι) (α × ι) ℂ) (A : Matrix ι ι ℂ) (α_s ε : ℝ) : Prop :=
  U ∈ Matrix.unitaryGroup (α × ι) ℂ ∧ 0 < α_s ∧ 0 ≤ ε ∧
    ‖ancillaBlock a0 U - ((α_s⁻¹ : ℝ) : ℂ) • A‖ ≤ ε

/-- Explicit characterization of `IsBlockEncoding`. -/
theorem isBlockEncoding_iff {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (a0 : α) (U : Matrix (α × ι) (α × ι) ℂ) (A : Matrix ι ι ℂ) (α_s ε : ℝ) :
    IsBlockEncoding a0 U A α_s ε ↔
      U ∈ Matrix.unitaryGroup (α × ι) ℂ ∧ 0 < α_s ∧ 0 ≤ ε ∧
        ‖ancillaBlock a0 U - ((α_s⁻¹ : ℝ) : ℂ) • A‖ ≤ ε := by
  unfold IsBlockEncoding; rfl

/-- Characterization of exact (`ε = 0`) block-encodings. -/
theorem isBlockEncoding_zero_iff {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (a0 : α) (U : Matrix (α × ι) (α × ι) ℂ) (A : Matrix ι ι ℂ) (α_s : ℝ) :
    IsBlockEncoding a0 U A α_s 0 ↔
      U ∈ Matrix.unitaryGroup (α × ι) ℂ ∧ 0 < α_s ∧
        ancillaBlock a0 U = ((α_s⁻¹ : ℝ) : ℂ) • A := by
  unfold IsBlockEncoding
  constructor
  · rintro ⟨hU, hα, _, hle⟩
    exact ⟨hU, hα, sub_eq_zero.mp (norm_le_zero_iff.mp hle)⟩
  · rintro ⟨hU, hα, heq⟩
    exact ⟨hU, hα, le_rfl, by rw [heq, sub_self, norm_zero]⟩

/-- Any ancilla block of a unitary matrix has `L²` operator norm at most `1`. -/
theorem norm_ancillaBlock_le_one {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (a0 : α) {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × ι) ℂ) :
    ‖ancillaBlock a0 U‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let y : EuclideanSpace ℂ (α × ι) :=
    WithLp.toLp 2 fun p : α × ι ↦ if p.1 = a0 then x.ofLp p.2 else 0
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a0]
      · simp [y]
      · intro a _ ha; simp [y, ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hUy : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U y‖ = ‖y‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU y
  have hcoord : ∀ i : ι, (Matrix.toEuclideanCLM (𝕜 := ℂ) (ancillaBlock a0 U) x).ofLp i =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U y).ofLp (a0, i) := by
    intro i
    change (ancillaBlock a0 U *ᵥ x.ofLp) i = (U *ᵥ y.ofLp) (a0, i)
    simp only [Matrix.mulVec, dotProduct, ancillaBlock_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a0]
    · simp [y]
    · intro a _ ha; simp [y, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (ancillaBlock a0 U) x‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [hcoord]
    exact Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun i _ ↦
        sq_nonneg ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) U y).ofLp (a, i)‖)
      (Finset.mem_univ a0)
  rw [hUy, hy_norm] at hsq
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (ancillaBlock a0 U) x), norm_nonneg x]

/-- Reindexing a unitary matrix by an equivalence preserves unitarity. -/
theorem reindex_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b₁ b₂
  rw [Matrix.mul_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.star_apply]
  rw [Equiv.sum_comp e.symm (fun a ↦ U (e.symm b₁) a * star (U (e.symm b₂) a))]
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) (e.symm b₁)) (e.symm b₂)
  simp only [Matrix.mul_apply, Matrix.star_apply] at h
  by_cases hb : b₁ = b₂
  · subst hb; simpa using h
  · have hne : e.symm b₁ ≠ e.symm b₂ := fun heq ↦ hb (e.symm.injective heq)
    simp only [Matrix.one_apply_ne hne] at h
    simpa [Matrix.one_apply_ne hb] using h

/-- A block-diagonal matrix over `κ` with unitary blocks `U k` on `ι` is unitary on `κ × ι`. -/
theorem blockDiag_mem_unitaryGroup {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] (U : κ → Matrix ι ι ℂ)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup ι ℂ) :
    Matrix.of (fun (p q : κ × ι) ↦ if p.1 = q.1 then U p.1 p.2 q.2 else 0) ∈
      Matrix.unitaryGroup (κ × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Matrix.star_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁]
    · simp only [↓reduceIte]
      have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (hU k₁)) i₁) i₂
      simp only [Matrix.mul_apply, Matrix.star_apply] at h
      by_cases hi : i₁ = i₂
      · subst hi; simpa using h
      · simp only [Matrix.one_apply_ne hi] at h
        simpa [Matrix.one_apply_ne (show (k₁, i₁) ≠ (k₁, i₂) by simp [hi])] using h
    · intro k _ hkk; refine Finset.sum_eq_zero fun i _ ↦ ?_; simp [Ne.symm hkk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Matrix.one_apply_ne (show (k₁, i₁) ≠ (k₂, i₂) by simp [hk])]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : k₁ = k
    · subst h1; simp [Ne.symm hk]
    · simp [h1]

/-- Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hV : V ∈ Matrix.unitaryGroup β ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff.mp hV,
    Matrix.one_kronecker_one]

end BlockEncoding

section PauliZAndHInit

/-- Single-qubit Pauli-`Z` operator `Z_k` acting on bit `k` of an `m`-qubit register
(`main.tex:780`): `Z_k |i⟩ = (-1)^{b_k} |i⟩`. -/
def pauliZOn (m : ℕ) (k : Fin m) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.diagonal fun i ↦ if i.val.testBit k.val then (-1 : ℂ) else 1

/-- Entrywise formula for `pauliZOn`. -/
theorem pauliZOn_apply (m : ℕ) (k : Fin m) (i j : Fin (2 ^ m)) :
    pauliZOn m k i j =
      if i = j then (if i.val.testBit k.val then (-1 : ℂ) else 1) else 0 := by
  by_cases hij : i = j
  · subst hij; simp [pauliZOn]
  · simp [pauliZOn, hij]

/-- `Z_k` is Hermitian. -/
theorem pauliZOn_isHermitian (m : ℕ) (k : Fin m) : (pauliZOn m k).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    cases h : i.val.testBit k.val <;> simp [pauliZOn_apply, Matrix.conjTranspose_apply, h]
  · simp [pauliZOn_apply, Matrix.conjTranspose_apply, hij, Ne.symm hij]

/-- `Z_k` squares to the identity: `Z_k * Z_k = 1`. -/
theorem pauliZOn_mul_self (m : ℕ) (k : Fin m) : pauliZOn m k * pauliZOn m k = 1 := by
  ext i j
  rw [pauliZOn, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    cases h : i.val.testBit k.val <;> simp [h]
  · simp [hij]

/-- `Z_k` is unitary. -/
theorem pauliZOn_mem_unitaryGroup (m : ℕ) (k : Fin m) :
    pauliZOn m k ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauliZOn_isHermitian m k).eq]
  exact pauliZOn_mul_self m k

/-- Binary expansion of a natural number `i < 2^m`: `i = ∑_{k=0}^{m-1} b_k 2^k`. -/
theorem nat_eq_sum_testBit : ∀ {m i : ℕ}, i < 2 ^ m →
    i = ∑ k : Fin m, if i.testBit k.val then 2 ^ k.val else 0
  | 0, i, hi => by
    have : i = 0 := by omega
    simp [this]
  | m + 1, i, hi => by
    rw [Fin.sum_univ_succ]
    have hdiv : i / 2 < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have ih := nat_eq_sum_testBit hdiv
    have htail :
        (∑ k : Fin m, if i.testBit k.succ.val then 2 ^ k.succ.val else 0) =
        2 * ∑ k : Fin m, if (i / 2).testBit k.val then 2 ^ k.val else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have htb : i.testBit (k.val + 1) = (i / 2).testBit k.val := by
        rw [Nat.testBit_succ]
      simp only [Fin.val_succ, htb, pow_succ]
      split_ifs <;> ring
    rw [htail, ← ih]
    have h0 : (if i.testBit 0 then 2 ^ 0 else 0) = i % 2 := by
      rw [Nat.testBit_zero]
      have hlt : i % 2 < 2 := Nat.mod_lt i (by omega)
      interval_cases (i % 2) <;> simp
    have hfz : (0 : Fin (m + 1)).val = 0 := rfl
    rw [hfz, h0]
    omega

/-- Geometric sum `∑_{k=0}^{m-1} 2^k = 2^m - 1`. -/
theorem sum_two_pow_fin (m : ℕ) : (∑ k : Fin m, 2 ^ k.val) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- Initial diagonal Hamiltonian `Ĥ_init = ∑_{i=0}^M (i / M) |i⟩⟨i|` with `M = 2^m - 1`
(`main.tex:776`). -/
noncomputable def opHInit (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.diagonal fun i ↦ (((i.val : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) : ℂ)

/-- Entrywise formula for `opHInit`. -/
theorem opHInit_apply (m : ℕ) (i j : Fin (2 ^ m)) :
    opHInit m i j =
      if i = j then (((i.val : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp [opHInit]
  · simp [opHInit, hij]

/-- **Equation (15)** (`eq:H_init`, `main.tex:782`): Pauli-`Z` decomposition
`Ĥ_init = (1 / 2) I - ∑_{k=0}^{m-1} (2^k / (2 M)) Z_k` for `M = 2^m - 1` (`m ≥ 1`). -/
theorem opHInit_pauli_decomp {m : ℕ} (hm : 1 ≤ m) :
    opHInit m = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) -
      ∑ k : Fin m,
        (((2 ^ k.val : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ))) : ℂ) • pauliZOn m k := by
  have hMpos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have hMne : ((2 ^ m - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    opHInit_apply, Matrix.one_apply, pauliZOn_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have hbin_nat := nat_eq_sum_testBit i.isLt
    have hbin : (i.val : ℂ) = ∑ k : Fin m, if i.val.testBit k.val then (2 ^ k.val : ℂ) else 0 := by
      have hc := congrArg (fun n : ℕ ↦ (n : ℂ)) hbin_nat
      simpa [Nat.cast_sum, apply_ite] using hc
    have hgeom : ((2 ^ m - 1 : ℕ) : ℂ) = ∑ k : Fin m, (2 ^ k.val : ℂ) := by
      have hc := congrArg (fun n : ℕ ↦ (n : ℂ)) (sum_two_pow_fin m)
      simpa [Nat.cast_sum] using hc.symm
    have hZsum :
        (∑ k : Fin m, (2 ^ k.val : ℂ) * (if i.val.testBit k.val then (-1 : ℂ) else 1)) =
        ((2 ^ m - 1 : ℕ) : ℂ) - 2 * (i.val : ℂ) := by
      rw [hgeom, hbin, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases i.val.testBit k.val <;> simp; ring
    have hfactor :
        (∑ k : Fin m, (((2 ^ k.val : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ))) : ℂ) *
          (if i.val.testBit k.val then (-1 : ℂ) else 1)) =
        (2 * ((2 ^ m - 1 : ℕ) : ℂ))⁻¹ *
          ∑ k : Fin m, (2 ^ k.val : ℂ) * (if i.val.testBit k.val then (-1 : ℂ) else 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hfactor, hZsum]
    push_cast
    field_simp [hMne]
    ring
  · simp [hij]

/-- Nonnegative LCU weights `{ω_j}` for `Ĥ_init` (`main.tex:785`), padded with zeros for
`m < j < 2^a`. -/
noncomputable def initWeights (m a : ℕ) (j : Fin (2 ^ a)) : ℝ :=
  if j.val = 0 then 1 / 2
  else if j.val ≤ m then (2 ^ (j.val - 1) : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ))
  else 0

/-- Every LCU weight `initWeights m a j` is nonnegative. -/
theorem initWeights_nonneg (m a : ℕ) (j : Fin (2 ^ a)) : 0 ≤ initWeights m a j := by
  unfold initWeights
  split_ifs <;> positivity

/-- The LCU weights `initWeights m a` sum to `1` whenever `1 ≤ m` and `m + 1 ≤ 2 ^ a`
(`main.tex:785`). -/
theorem sum_initWeights_eq_one {m a : ℕ} (hm : 1 ≤ m) (ha : m + 1 ≤ 2 ^ a) :
    ∑ j : Fin (2 ^ a), initWeights m a j = 1 := by
  have hMpos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have hMne : ((2 ^ m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
  unfold initWeights
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j = 0 then (1 / 2 : ℝ)
    else if j ≤ m then (2 ^ (j - 1) : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ)) else 0)]
  have hsplit :
      (∑ j ∈ Finset.range (2 ^ a), if j = 0 then (1 / 2 : ℝ)
        else if j ≤ m then (2 ^ (j - 1) : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ)) else 0) =
      ∑ j ∈ Finset.range (m + 1), if j = 0 then (1 / 2 : ℝ)
        else if j ≤ m then (2 ^ (j - 1) : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ)) else 0 := by
    refine (Finset.sum_subset (Finset.range_mono ha) fun j hj hjm ↦ ?_).symm
    have hgt : m < j := by
      have := Finset.mem_range.mp hj
      have := mt Finset.mem_range.mpr hjm
      omega
    simp [show j ≠ 0 by omega, show ¬(j ≤ m) by omega]
  rw [hsplit, Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  have htail :
      (∑ k ∈ Finset.range m, if k + 1 ≤ m then
        (2 ^ k : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ)) else 0) = 1 / 2 := by
    have h1 : (∑ k ∈ Finset.range m, if k + 1 ≤ m then
        (2 ^ k : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ)) else 0) =
        (∑ k : Fin m, (2 ^ k.val : ℝ)) / (2 * ((2 ^ m - 1 : ℕ) : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (2 ^ k : ℝ)) m, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      simp [hkm]
    rw [h1]
    have hgeom : (∑ k : Fin m, (2 ^ k.val : ℝ)) = ((2 ^ m - 1 : ℕ) : ℝ) := by
      have hc := congrArg (fun n : ℕ ↦ (n : ℝ)) (sum_two_pow_fin m)
      simpa [Nat.cast_sum] using hc
    rw [hgeom]
    field_simp [hMne]
  rw [htail]
  norm_num

end PauliZAndHInit

section LCUAndPrepRh

/-- Möttönen preparation circuit `Prep_init` for the LCU block-encoding of `Ĥ_init`
(`fig:lcu-hinit`, `main.tex:786-797`). -/
noncomputable def prepInitCircuit (m a : ℕ) : List (MottonenGate a) :=
  mottonenPrep fun j ↦ Real.sqrt (initWeights m a j)

/-- Unitary `Prep_init` matrix (`fig:lcu-hinit`). -/
noncomputable def prepInit (m a : ℕ) : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ :=
  mottonenCircuitMatrix (prepInitCircuit m a)

/-- `Prep_init` uses exactly `2^a - 1` `R_Y` rotations (`fig:prep-mottonen`). -/
theorem prepInitCircuit_ryCount (m a : ℕ) : ryCount (prepInitCircuit m a) = 2 ^ a - 1 :=
  mottonenPrep_ryCount _

/-- `Prep_init` uses exactly `2^a - 2` CNOT gates for `a ≥ 1` (`fig:prep-mottonen`). -/
theorem prepInitCircuit_cnotCount (m : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    cnotCount (prepInitCircuit m a) = 2 ^ a - 2 :=
  mottonenPrep_cnotCount ha _

/-- `Prep_init` is unitary. -/
theorem prepInit_mem_unitaryGroup (m a : ℕ) :
    prepInit m a ∈ Matrix.unitaryGroup (Fin (2 ^ a)) ℂ :=
  mottonenPrep_mem_unitaryGroup _

/-- `Prep_init |0⟩^{⊗a} = ∑_j √ω_j |j⟩` (`main.tex:787`). -/
theorem prepInit_apply_zero {m a : ℕ} (hm : 1 ≤ m) (ha : m + 1 ≤ 2 ^ a) (j : Fin (2 ^ a)) :
    prepInit m a j 0 = ((Real.sqrt (initWeights m a j) : ℝ) : ℂ) := by
  have hprep := mottonenPrep_prepares (fun j ↦ Real.sqrt (initWeights m a j))
    (fun j ↦ Real.sqrt_nonneg _) (by
      simp_rw [Real.sq_sqrt (initWeights_nonneg m a _)]
      exact sum_initWeights_eq_one hm ha)
  have hj := congrFun hprep j
  simpa [prepInit, prepInitCircuit, Matrix.mulVec, dotProduct, Pi.single_apply] using hj

/-- Branch unitaries `U_0 = I`, `U_{k+1} = -Z_k` (`0 ≤ k < m`), padded with `I` for `j > m`
(`main.tex:792`). -/
def selectInitUnitary (m a : ℕ) (j : Fin (2 ^ a)) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  if j.val = 0 then 1
  else if h : j.val - 1 < m then -pauliZOn m ⟨j.val - 1, h⟩
  else 1

/-- Selector unitary `Select_init = ∑_j |j⟩⟨j| ⊗ U_j` (`fig:lcu-hinit`, `main.tex:791`). -/
def selectInit (m a : ℕ) :
    Matrix (Fin (2 ^ a) × Fin (2 ^ m)) (Fin (2 ^ a) × Fin (2 ^ m)) ℂ :=
  Matrix.of fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ ↦ if j₁ = j₂ then selectInitUnitary m a j₁ i₁ i₂ else 0

/-- Entrywise formula for `selectInit`. -/
theorem selectInit_apply (m a : ℕ) (j₁ j₂ : Fin (2 ^ a)) (i₁ i₂ : Fin (2 ^ m)) :
    selectInit m a (j₁, i₁) (j₂, i₂) =
      if j₁ = j₂ then selectInitUnitary m a j₁ i₁ i₂ else 0 := by
  unfold selectInit; rfl

/-- Branch `0` of `selectInitUnitary` is the identity. -/
theorem selectInitUnitary_zero (m a : ℕ) (h0 : 0 < 2 ^ a) :
    selectInitUnitary m a ⟨0, h0⟩ = 1 := by
  simp [selectInitUnitary]

/-- Branch `k + 1` (`k < m`) of `selectInitUnitary` is `-Z_k`. -/
theorem selectInitUnitary_succ (m a : ℕ) {k : ℕ} (hk : k < m) (hka : k + 1 < 2 ^ a) :
    selectInitUnitary m a ⟨k + 1, hka⟩ = -pauliZOn m ⟨k, hk⟩ := by
  simp [selectInitUnitary, hk]

/-- `Select_init` is Hermitian. -/
theorem selectInit_isHermitian (m a : ℕ) : (selectInit m a).IsHermitian := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [Matrix.conjTranspose_apply, selectInit, Matrix.of_apply, ↓reduceIte]
    unfold selectInitUnitary
    split_ifs with h0 hk
    · by_cases hi : i₁ = i₂
      · subst hi; simp
      · simp [Matrix.one_apply_ne hi, Matrix.one_apply_ne (Ne.symm hi)]
    · have hh := congrFun (congrFun (pauliZOn_isHermitian m ⟨j₁.val - 1, hk⟩).eq i₁) i₂
      simpa [Matrix.conjTranspose_apply] using congrArg Neg.neg hh
    · by_cases hi : i₁ = i₂
      · subst hi; simp
      · simp [Matrix.one_apply_ne hi, Matrix.one_apply_ne (Ne.symm hi)]
  · simp [Matrix.conjTranspose_apply, selectInit, hj, Ne.symm hj]

/-- `Select_init` is unitary. -/
theorem selectInit_mem_unitaryGroup (m a : ℕ) :
    selectInit m a ∈ Matrix.unitaryGroup (Fin (2 ^ a) × Fin (2 ^ m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (selectInit_isHermitian m a).eq]
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Finset.sum_eq_single j₁]
    · simp only [selectInit, Matrix.of_apply, ↓reduceIte]
      have hsq : selectInitUnitary m a j₁ * selectInitUnitary m a j₁ = 1 := by
        unfold selectInitUnitary
        split_ifs with h0 hk
        · simp
        · rw [neg_mul_neg, pauliZOn_mul_self]
        · simp
      have h := congrFun (congrFun hsq i₁) i₂
      by_cases hi : i₁ = i₂
      · subst hi; simpa [Matrix.mul_apply] using h
      · simp only [Matrix.one_apply_ne hi] at h
        simpa [Matrix.mul_apply, Matrix.one_apply_ne (show (j₁, i₁) ≠ (j₁, i₂) by simp [hi])]
          using h
    · intro j _ hjj; refine Finset.sum_eq_zero fun i _ ↦ ?_; simp [selectInit, Ne.symm hjj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.one_apply_ne (show (j₁, i₁) ≠ (j₂, i₂) by simp [hj])]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : j₁ = j
    · subst h1; simp [selectInit, hj]
    · simp [selectInit, h1]

/-- LCU block-encoding unitary `U_init = (Prep_initᴴ ⊗ I) Select_init (Prep_init ⊗ I)`
(`fig:lcu-hinit`, `main.tex:795`). -/
noncomputable def uInit (m a : ℕ) :
    Matrix (Fin (2 ^ a) × Fin (2 ^ m)) (Fin (2 ^ a) × Fin (2 ^ m)) ℂ :=
  ((prepInit m a)ᴴ ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) *
    selectInit m a *
    (prepInit m a ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ))

/-- `U_init` is unitary. -/
theorem uInit_mem_unitaryGroup (m a : ℕ) :
    uInit m a ∈ Matrix.unitaryGroup (Fin (2 ^ a) × Fin (2 ^ m)) ℂ := by
  have hp : prepInit m a ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) ∈
      Matrix.unitaryGroup (Fin (2 ^ a) × Fin (2 ^ m)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hpu := Matrix.mem_unitaryGroup_iff.mp (prepInit_mem_unitaryGroup m a)
    rw [← Matrix.star_eq_conjTranspose, hpu, Matrix.one_kronecker_one]
  have hpH : (prepInit m a)ᴴ ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) ∈
      Matrix.unitaryGroup (Fin (2 ^ a) × Fin (2 ^ m)) ℂ := by
    have : (prepInit m a)ᴴ ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) =
        star (prepInit m a ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [this]
    exact Unitary.star_mem hp
  exact mul_mem (mul_mem hpH (selectInit_mem_unitaryGroup m a)) hp

/-- `U_init` is Hermitian. -/
theorem uInit_isHermitian (m a : ℕ) : (uInit m a).IsHermitian := by
  unfold uInit
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, (selectInit_isHermitian m a).eq, Matrix.mul_assoc]

/-- `U_init` is block-diagonal in the data register `Fin (2^m)`. -/
theorem uInit_blockDiag (m a : ℕ) (j₁ j₂ : Fin (2 ^ a)) (i₁ i₂ : Fin (2 ^ m)) (hi : i₁ ≠ i₂) :
    uInit m a (j₁, i₁) (j₂, i₂) = 0 := by
  unfold uInit
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi2 : i = i₂
  · subst hi2
    have hleft :
        (((prepInit m a)ᴴ ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) * selectInit m a)
          (j₁, i₁) (j, i) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
      by_cases hi1 : i₁ = i'
      · subst hi1
        have hsu : selectInitUnitary m a j' i₁ i = 0 := by
          unfold selectInitUnitary
          split_ifs with h0 hk
          · exact Matrix.one_apply_ne hi
          · simp [pauliZOn_apply, hi]
          · exact Matrix.one_apply_ne hi
        simp [selectInit, hsu]
      · simp [Matrix.one_apply_ne hi1]
    rw [hleft, zero_mul]
  · simp [Matrix.one_apply_ne hi2]

/-- Entrywise formula for the `(0, 0)`-ancilla block of `U_init`:
`U_init (0, i) (0, j) = opHInit m i j` (`fig:lcu-hinit`, `main.tex:795-797`). -/
theorem uInit_ancillaBlock {m a : ℕ} (hm : 1 ≤ m) (ha : m + 1 ≤ 2 ^ a) :
    ancillaBlock (0 : Fin (2 ^ a)) (uInit m a) = opHInit m := by
  rw [opHInit_pauli_decomp hm]
  ext i₁ i₂
  rw [ancillaBlock_apply, uInit, Matrix.mul_apply, Fintype.sum_prod_type]
  have hcol : ∀ j : Fin (2 ^ a),
      (∑ i : Fin (2 ^ m),
        (((prepInit m a)ᴴ ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) * selectInit m a)
          (0, i₁) (j, i) *
        (prepInit m a ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) (j, i) (0, i₂)) =
      star (prepInit m a j 0) * selectInitUnitary m a j i₁ i₂ * prepInit m a j 0 := by
    intro j
    rw [Finset.sum_eq_single i₂]
    · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
      congr 1
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i₁]
        · simp [selectInit, Matrix.conjTranspose_apply]
        · intro i _ hi; simp [Matrix.one_apply_ne (Ne.symm hi)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j' _ hjj; refine Finset.sum_eq_zero fun i _ ↦ ?_; simp [selectInit, hjj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; simp [Matrix.one_apply_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcol, prepInit_apply_zero hm ha]
  have hsq_w : ∀ j : Fin (2 ^ a),
      star ((Real.sqrt (initWeights m a j) : ℝ) : ℂ) * selectInitUnitary m a j i₁ i₂ *
        ((Real.sqrt (initWeights m a j) : ℝ) : ℂ) =
      ((initWeights m a j : ℝ) : ℂ) * selectInitUnitary m a j i₁ i₂ := by
    intro j
    have hmul : star ((Real.sqrt (initWeights m a j) : ℝ) : ℂ) *
        ((Real.sqrt (initWeights m a j) : ℝ) : ℂ) = ((initWeights m a j : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (initWeights_nonneg m a j)]
    linear_combination selectInitUnitary m a j i₁ i₂ * hmul
  simp_rw [hsq_w]
  have hrange :
      (∑ j : Fin (2 ^ a), ((initWeights m a j : ℝ) : ℂ) * selectInitUnitary m a j i₁ i₂) =
      ∑ j ∈ Finset.range (2 ^ a), if hj : j < 2 ^ a then
        ((initWeights m a ⟨j, hj⟩ : ℝ) : ℂ) * selectInitUnitary m a ⟨j, hj⟩ i₁ i₂ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < 2 ^ a then
      ((initWeights m a ⟨j, hj⟩ : ℝ) : ℂ) * selectInitUnitary m a ⟨j, hj⟩ i₁ i₂ else 0)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hrange]
  have htrunc :
      (∑ j ∈ Finset.range (2 ^ a), if hj : j < 2 ^ a then
        ((initWeights m a ⟨j, hj⟩ : ℝ) : ℂ) * selectInitUnitary m a ⟨j, hj⟩ i₁ i₂ else 0) =
      ∑ j ∈ Finset.range (m + 1), if hj : j < 2 ^ a then
        ((initWeights m a ⟨j, hj⟩ : ℝ) : ℂ) * selectInitUnitary m a ⟨j, hj⟩ i₁ i₂ else 0 := by
    refine (Finset.sum_subset (Finset.range_mono ha) fun j hj hjm ↦ ?_).symm
    have hlt := Finset.mem_range.mp hj
    have hgt : m < j := by
      have := mt Finset.mem_range.mpr hjm
      omega
    simp [hlt, initWeights, show j ≠ 0 by omega, show ¬(j ≤ m) by omega]
  rw [htrunc, Finset.sum_range_succ']
  have h0lt : 0 < 2 ^ a := by omega
  simp only [h0lt, ↓reduceDIte, initWeights, ↓reduceIte, selectInitUnitary,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  have hrk :
      (∑ k : Fin m, -((((2 ^ k.val : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ))) : ℂ) *
        pauliZOn m k i₁ i₂)) =
      ∑ k ∈ Finset.range m, if hk : k < m then
        -((((2 ^ k : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ))) : ℂ) *
          pauliZOn m ⟨k, hk⟩ i₁ i₂) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < m then
      -((((2 ^ k : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ))) : ℂ) *
        pauliZOn m ⟨k, hk⟩ i₁ i₂) else 0)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
  rw [hrk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.mp hk
  have hklt : k + 1 < 2 ^ a := by omega
  simp [hklt, hkm, show k + 1 ≤ m by omega]

/-- `U_init` is a `(1, a, 0)` block-encoding of `Ĥ_init` (`fig:lcu-hinit`). -/
theorem uInit_isBlockEncoding {m a : ℕ} (hm : 1 ≤ m) (ha : m + 1 ≤ 2 ^ a) :
    IsBlockEncoding (0 : Fin (2 ^ a)) (uInit m a) (opHInit m) 1 0 := by
  rw [isBlockEncoding_zero_iff]
  refine ⟨uInit_mem_unitaryGroup m a, zero_lt_one, ?_⟩
  simp [uInit_ancillaBlock hm ha]

/-- Uniform superposition `|+⟩^{⊗m} = (1 / √(2^m)) ∑_i |i⟩` (`main.tex:859`). -/
noncomputable def ketPlus (m : ℕ) : EuclideanSpace ℂ (Fin (2 ^ m)) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ)

/-- `|+⟩^{⊗m}` is a unit vector. -/
theorem norm_ketPlus (m : ℕ) : ‖ketPlus m‖ = 1 := by
  have hsq : ‖ketPlus m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    simp only [ketPlus, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (ketPlus m)]

/-- Initial product state `|0⟩_{sig} ⊗ |0⟩^{⊗a} ⊗ |+⟩^{⊗m}` for Algorithm 1 (`alg:prep-rh`). -/
noncomputable def prepRhInitState (m a : ℕ) : (Bool × (Fin (2 ^ a) × Fin (2 ^ m))) → ℂ :=
  fun ⟨b, j, i⟩ ↦ if b = false ∧ j = 0 then (ketPlus m).ofLp i else 0

/-- Unnormalized data-register state obtained after applying `qsvtCircuit 0 (uInit m a) Φ` to
`prepRhInitState m a` and projecting all `a + 1` ancillas onto `|0⟩` (`main.tex:861-863`). -/
noncomputable def prepRhPostselectVec (m a : ℕ) {β : ℕ} (Φ : Fin β → ℝ) :
    Fin (2 ^ m) → ℂ :=
  fun i ↦ (qsvtCircuit (0 : Fin (2 ^ a)) (uInit m a) Φ *ᵥ prepRhInitState m a) (false, 0, i)

/-- **Algorithm 1 (`alg:prep-rh`, `main.tex:859-889`) — End-to-End State Preparation & Success
Probability**:
For any `m ≥ 1`, `a` with `m + 1 ≤ 2^a`, and integer exponent `β ≥ 1`, there exist `β` QSVT phase
angles `Φ : Fin β → ℝ` such that `qsvtCircuit 0 (uInit m a) Φ` is unitary and, acting on
`|0⟩_{sig} ⊗ |0⟩^{⊗a} ⊗ |+⟩^{⊗m}` and postselecting all `a + 1` ancillas in `|0⟩`:
1. The unnormalized postselected amplitude at `|i⟩` is `(2^m)^{-1/2} (i / M)^β` (`M = 2^m - 1`).
2. The Born postselection success probability is
   `P_succ = (1 / (M + 1)) ∑_{i=0}^M (i / M)^{2β} = C_{M,θ}^2 / (M + 1)`,
   satisfying `P_succ ≥ (M / (M + 1)) · (1 / (2β + 1))` (`main.tex:866-868`).
3. Rescaling the postselected state by `P_succ^{-1/2}` yields `ketRh (2^m - 1) (β : ℝ)`
   exactly (under the canonical `Fin (2^m) ≃ Fin ((2^m - 1) + 1)` identification). -/
theorem alg_prep_rh_correct {m a β : ℕ} (hm : 1 ≤ m) (ha : m + 1 ≤ 2 ^ a) (hβ : 1 ≤ β) :
    ∃ Φ : Fin β → ℝ,
      qsvtCircuit (0 : Fin (2 ^ a)) (uInit m a) Φ ∈
        Matrix.unitaryGroup (Bool × (Fin (2 ^ a) × Fin (2 ^ m))) ℂ ∧
      (∀ i : Fin (2 ^ m),
        prepRhPostselectVec m a Φ i =
          ((((Real.sqrt (2 ^ m : ℝ))⁻¹ *
            ((i.val : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) ^ β : ℝ) : ℂ))) ∧
      (let pSucc : ℝ := ∑ i : Fin (2 ^ m), ‖prepRhPostselectVec m a Φ i‖ ^ 2;
        pSucc = normConstSq (2 ^ m - 1) (β : ℝ) / (2 ^ m : ℝ) ∧
        ((2 ^ m - 1 : ℕ) : ℝ) / (2 ^ m : ℝ) * (1 / (2 * (β : ℝ) + 1)) ≤ pSucc ∧
        ∀ i : Fin (2 ^ m),
          (((Real.sqrt pSucc)⁻¹ : ℝ) : ℂ) * prepRhPostselectVec m a Φ i =
            (ketRh (2 ^ m - 1) (β : ℝ)).ofLp
              (i.cast (Nat.sub_add_cancel Nat.one_le_two_pow).symm)) := by
  have hMpos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  let lam : Fin (2 ^ m) → ℝ := fun i ↦ (i.val : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)
  have hlam : ∀ i : Fin (2 ^ m), lam i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    refine ⟨by linarith [show (0 : ℝ) ≤ lam i by dsimp only [lam]; positivity], ?_⟩
    dsimp only [lam]
    rw [div_le_one (by exact_mod_cast hMpos)]
    exact_mod_cast (show i.val ≤ 2 ^ m - 1 by omega)
  have hU_entry : ∀ i : Fin (2 ^ m), uInit m a (0, i) (0, i) = (lam i : ℂ) := by
    intro i
    have h := congrFun (congrFun (uInit_ancillaBlock hm ha) i) i
    simpa [ancillaBlock_apply, opHInit_apply, lam] using h
  obtain ⟨Φ, hΦ_u, hΦ_blk⟩ := qsvt_monomial_block_encoding (0 : Fin (2 ^ a))
    (uInit_mem_unitaryGroup m a) (uInit_isHermitian m a) (uInit_blockDiag m a)
    lam hlam hU_entry hβ
  have hvec : ∀ i : Fin (2 ^ m),
      prepRhPostselectVec m a Φ i =
        (((Real.sqrt (2 ^ m : ℝ))⁻¹ * ((i.val : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) ^ β : ℝ) : ℂ) := by
    intro i
    rw [prepRhPostselectVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single false]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (2 ^ a))]
      · rw [Finset.sum_eq_single i]
        · rw [hΦ_blk i i]
          simp only [↓reduceIte, prepRhInitState, and_self, ketPlus, WithLp.ofLp_toLp, lam]
          push_cast; ring
        · intro k _ hki
          rw [hΦ_blk i k]
          simp [Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [prepRhInitState, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; refine Finset.sum_eq_zero fun p _ ↦ ?_; simp [prepRhInitState, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Φ, hΦ_u, hvec, ?_⟩
  dsimp only
  set pSucc : ℝ := ∑ i : Fin (2 ^ m), ‖prepRhPostselectVec m a Φ i‖ ^ 2
  have hcast : 2 ^ m = (2 ^ m - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have hpSucc_eq : pSucc = normConstSq (2 ^ m - 1) (β : ℝ) / (2 ^ m : ℝ) := by
    have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hterm : ∀ i : Fin (2 ^ m),
        ‖prepRhPostselectVec m a Φ i‖ ^ 2 =
          gridNode (2 ^ m - 1) (i.cast hcast) ^ (2 * (β : ℝ)) / (2 ^ m : ℝ) := by
      intro i
      rw [hvec i, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt hpow_pos.le, gridNode_eq, Fin.val_cast]
      have hrp : ((i.val : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) ^ (2 * (β : ℝ)) =
          (((i.val : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) ^ β) ^ 2 := by
        rw [show (2 * (β : ℝ)) = ((2 * β : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
          mul_comm, pow_mul]
      rw [hrp, inv_mul_eq_div]
    dsimp only [pSucc]
    simp_rw [hterm, ← Finset.sum_div]
    congr 1
    rw [normConstSq_eq]
    exact Fintype.sum_equiv (finCongr hcast) _ _ fun i ↦ rfl
  have hpSucc_ge :
      ((2 ^ m - 1 : ℕ) : ℝ) / (2 ^ m : ℝ) * (1 / (2 * (β : ℝ) + 1)) ≤ pSucc := by
    rw [hpSucc_eq]
    have hlow := (normConstSq_bounds hMpos (Nat.cast_nonneg β)).1
    have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    calc
      ((2 ^ m - 1 : ℕ) : ℝ) / (2 ^ m : ℝ) * (1 / (2 * (β : ℝ) + 1))
        = (((2 ^ m - 1 : ℕ) : ℝ) / (2 * (β : ℝ) + 1)) / (2 ^ m : ℝ) := by ring
      _ ≤ normConstSq (2 ^ m - 1) (β : ℝ) / (2 ^ m : ℝ) :=
          div_le_div_of_nonneg_right hlow hpow_pos.le
  refine ⟨hpSucc_eq, hpSucc_ge, fun i ↦ ?_⟩
  rw [hvec i, ketRh_apply, discreteProfileVec_apply, gridNode_eq, Fin.val_cast, hpSucc_eq,
    Real.sqrt_div (normConstSq_pos hMpos (β : ℝ)).le, inv_div, ← normConst_eq]
  have hsqrt_ne : Real.sqrt (2 ^ m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [Real.rpow_natCast]
  push_cast
  have hmul : (Real.sqrt (2 ^ m : ℝ) : ℂ) * ((Real.sqrt (2 ^ m : ℝ) : ℂ))⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast hsqrt_ne)
  calc
    (Real.sqrt (2 ^ m : ℝ) : ℂ) / (normConst (2 ^ m - 1) (β : ℝ) : ℂ) *
        (((Real.sqrt (2 ^ m : ℝ) : ℂ))⁻¹ * (((i.val : ℂ) / ((2 ^ m - 1 : ℕ) : ℂ)) ^ β))
      = ((Real.sqrt (2 ^ m : ℝ) : ℂ) * ((Real.sqrt (2 ^ m : ℝ) : ℂ))⁻¹) *
          (((normConst (2 ^ m - 1) (β : ℝ) : ℂ))⁻¹ *
            (((i.val : ℂ) / ((2 ^ m - 1 : ℕ) : ℂ)) ^ β)) := by ring
    _ = ((normConst (2 ^ m - 1) (β : ℝ) : ℂ))⁻¹ *
          (((i.val : ℂ) / ((2 ^ m - 1 : ℕ) : ℂ)) ^ β) := by rw [hmul, one_mul]

/-- Non-degenerate concrete witness for Section 4.1 (`m = 2`, `M = 3`, `a = 2`, `β = 3`):
`Prep_init` uses `3` `R_Y` rotations and `2` CNOTs, `U_init` is a `(1, 2, 0)` block-encoding of
`Ĥ_init`, and Algorithm 1 prepares `|r_h⟩` with `P_succ ≥ 3 / 28`. -/
theorem exists_statePrep_witness :
    ryCount (prepInitCircuit 2 2) = 3 ∧
    cnotCount (prepInitCircuit 2 2) = 2 ∧
    IsBlockEncoding (0 : Fin (2 ^ 2)) (uInit 2 2) (opHInit 2) 1 0 ∧
    ∃ Φ : Fin 3 → ℝ,
      qsvtCircuit (0 : Fin (2 ^ 2)) (uInit 2 2) Φ ∈
        Matrix.unitaryGroup (Bool × (Fin (2 ^ 2) × Fin (2 ^ 2))) ℂ ∧
      (3 : ℝ) / 28 ≤ ∑ i : Fin (2 ^ 2), ‖prepRhPostselectVec 2 2 Φ i‖ ^ 2 := by
  have h1 : (1 : ℕ) ≤ 2 := by omega
  have h2 : 2 + 1 ≤ 2 ^ 2 := by norm_num
  have h3 : (1 : ℕ) ≤ 3 := by omega
  obtain ⟨Φ, hΦ_u, _, _, hprob, _⟩ := alg_prep_rh_correct (m := 2) (a := 2) (β := 3) h1 h2 h3
  refine ⟨by norm_num [prepInitCircuit_ryCount], by norm_num [prepInitCircuit_cnotCount 2 h1],
    uInit_isBlockEncoding h1 h2, Φ, hΦ_u, ?_⟩
  norm_num at hprob
  exact hprob

end LCUAndPrepRh

end Papers.arxiv_2509_16777
