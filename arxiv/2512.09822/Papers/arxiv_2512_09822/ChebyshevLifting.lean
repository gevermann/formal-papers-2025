module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Linh Nguyen, Tuan K. Do,
   Tzu-Chieh Wei, Trung V. Phan, "Quantum Algorithm for Estimating Ollivier-Ricci Curvature",
   arXiv:2512.09822, https://arxiv.org/abs/2512.09822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2512_09822.BlockEncoding

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density Matrix Block Encoding, Hadamard Test, and Chebyshev Lifting

This module builds on `Papers.arxiv_2512_09822.BlockEncoding` to formalize Lemma 3.5
(`lemma: improveddme`, `main.tex:516-519`), the Hadamard test overlap probability formula
(`main.tex:320`), diagonal and Halmos dilations, the Powers–Størmer operator square-root bound,
and the exact Chebyshev block-encoding theorem with non-commuting operator-norm robustness.

## Main definitions

* `densityMatrixBlockEncoding`: explicit unitary `(Uᴴ ⊗ I) · SWAP · (U ⊗ I)` block encoding
  `ρ = Tr_A |Φ⟩⟨Φ|` using `U` and `Uᴴ` once each (Lemma 3.5).
* `hadamardTestUnitary`: 1-ancilla Hadamard test unitary on `Bool × σ`.
* `diagBlockEncoding`: unconditional exact unitary block encoding of any real diagonal contraction.
* `halmosDilation`: Halmos unitary dilation of any Hermitian contraction.
* `chebyshevStep` and `chebyshevPolyBlockEncoding`: alternating reflection/unitary circuit
  block-encoding Chebyshev polynomials `T_k(A)` and their linear combinations.

## Main results

* `isExactBlockEncoding_densityMatrix`: **Lemma 3.5** (`lemma: improveddme`, `main.tex:516-519`).
* `measureProb_hadamardTest`: Hadamard test measurement probability equals
  `(1 + Re ⟨ψ| U |ψ⟩) / 2`.
* `isExactBlockEncoding_diagBlockEncoding` and `isExactBlockEncoding_halmosDilation`: exact
  dilations for diagonal and general Hermitian contractions.
* `l2_opNorm_sub_le_sqrt_sq_sub_sq`: Powers–Størmer bound `‖Sx - Sy‖ ≤ √‖Sx² - Sy²‖` for PSD
  matrices.
* `topLeftBlock_chebyshevStep` and `l2_opNorm_aeval_chebyshev_sub_le`: exact Chebyshev polynomial
  block encoding and operator-norm robustness `‖T_k(B) - T_k(A)‖ ≤ 3 k √‖B - A‖`.
-/

public section

namespace Papers.arxiv_2512_09822

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
open Cslib.Quantum

/-! ### Lemma 3.5: Exact block encoding of a purified density matrix (`main.tex:516-519`) -/

private def swapSysPerm (α β : Type*) : Equiv.Perm ((α × β) × β) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Explicit unitary block encoding `(Uᴴ ⊗ I_β) · (I_α ⊗ SWAP_{β,β}) · (U ⊗ I_β)` of
`ρ = Tr_A |Φ⟩⟨Φ|` using `U` and `Uᴴ` once each (Lemma 3.5, `lemma: improveddme`). -/
def densityMatrixBlockEncoding {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (U : Matrix (α × β) (α × β) ℂ) :
    Matrix ((α × β) × β) ((α × β) × β) ℂ :=
  (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * Equiv.Perm.permMatrix ℂ (swapSysPerm α β) *
    (U ⊗ₖ (1 : Matrix β β ℂ))

/-- **Lemma 3.5 (`lemma: improveddme`, `main.tex:516-519`)**: Given a unitary `U` preparing
`|Φ⟩ = U (|a₀⟩ ⊗ |b₀⟩)` and `ρ = Tr_A |Φ⟩⟨Φ|` (`Cslib.Quantum.partialTraceLeft (pureState Φ)`),
`densityMatrixBlockEncoding U` is an exact unitary block encoding of `ρ` using `U` and `Uᴴ` once
each. -/
theorem isExactBlockEncoding_densityMatrix {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a₀ : α) (b₀ : β)
    {U : Matrix (α × β) (α × β) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × β) ℂ) :
    IsExactBlockEncoding (a₀, b₀) (densityMatrixBlockEncoding U)
      (partialTraceLeft (pureState (matCLM U (ket (a₀, b₀))))) where
  unitary := by
    have hU' : Uᴴ ∈ Matrix.unitaryGroup (α × β) ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (kronecker_mem_unitaryGroup hU' (one_mem _))
        (permMatrix_mem_unitaryGroup (swapSysPerm α β)))
      (kronecker_mem_unitaryGroup hU (one_mem _))
  block_eq := by
    ext k k'
    simp only [topLeftBlock_apply, densityMatrixBlockEncoding, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, swapSysPerm, Equiv.coe_fn_mk, Fintype.sum_prod_type,
      partialTraceLeft_apply, pureState_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, ket_apply]
    have hphi : ∀ a c, ∑ a' : α, ∑ b' : β,
        U (a, c) (a', b') * (if (a', b') = (a₀, b₀) then (1 : ℂ) else 0) =
        U (a, c) (a₀, b₀) := fun a c ↦ by
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single b₀]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ b₀) h
      · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha']
      · intro h; exact absurd (Finset.mem_univ a₀) h
    simp_rw [hphi]
    have hinner : ∀ a b c,
        (∑ a₁ : α, ∑ b₁ : β, ∑ c₁ : β,
          (star (U (a₁, b₁) (a₀, b₀)) * if k = c₁ then (1 : ℂ) else 0) *
            if ((a₁, c₁), b₁) = ((a, b), c) then (1 : ℂ) else 0) =
        if b = k then star (U (a, c) (a₀, b₀)) else 0 := by
      intro a b c
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single b]
          · by_cases hbk : b = k
            · subst hbk; simp
            · simp [hbk, Ne.symm hbk]
          · intro c₁ _ hc₁
            have hne : ((a, c₁), c) ≠ ((a, b), c) := fun h ↦ hc₁ (congrArg (fun p ↦ p.1.2) h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro b₁ _ hb₁
          refine Finset.sum_eq_zero fun c₁ _ ↦ ?_
          have hne : ((a, c₁), b₁) ≠ ((a, b), c) := fun h ↦ hb₁ (congrArg Prod.snd h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro a₁ _ ha₁
        refine Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun c₁ _ ↦ ?_
        have hne : ((a₁, c₁), b₁) ≠ ((a, b), c) := fun h ↦ ha₁ (congrArg (fun p ↦ p.1.1) h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k']
      · simp [mul_comm]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ k') h
    · intro b _ hb; refine Finset.sum_eq_zero fun c _ ↦ by simp [hb]
    · intro h; exact absurd (Finset.mem_univ k) h

/-! ### Hadamard test overlap identity (`main.tex:320`) -/

/-- Single-qubit Hadamard matrix `H = (1 / √2) [[1, 1], [1, -1]]` on `Bool`. -/
noncomputable def hadamardMatrix : Matrix Bool Bool ℂ :=
  Matrix.of fun b₁ b₂ ↦
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if b₁ && b₂ then (-1 : ℂ) else 1)

theorem hadamardMatrix_mem_unitaryGroup : hadamardMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext b₁ b₂
  cases b₁ <;> cases b₂ <;>
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      hadamardMatrix, Matrix.of_apply, Fintype.sum_bool, Matrix.one_apply, Bool.and_false,
      Bool.false_and, Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_one, mul_neg, Complex.star_def, map_mul, Complex.conj_ofReal, map_neg, map_one,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
  · norm_cast; linarith
  · push_cast; ring
  · push_cast; ring
  · norm_cast; linarith

/-- Controlled unitary `|false⟩⟨false| ⊗ I + |true⟩⟨true| ⊗ U` on `Bool × σ`. -/
def ctrlUnitary {σ : Type*} [DecidableEq σ] (U : Matrix σ σ ℂ) :
    Matrix (Bool × σ) (Bool × σ) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      if p.1 then U p.2 q.2 else (if p.2 = q.2 then 1 else 0)
    else 0

theorem ctrlUnitary_mem_unitaryGroup {σ : Type*} [Fintype σ] [DecidableEq σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ) :
    ctrlUnitary U ∈ Matrix.unitaryGroup (Bool × σ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    ctrlUnitary, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b₁ <;> cases b₂
  · simp [Finset.sum_ite_eq]
  · simp
  · simp
  · have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i₁) i₂
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hu

/-- Hadamard test unitary `(H ⊗ I) · ctrl(U) · (H ⊗ I)` on `Bool × σ`. -/
noncomputable def hadamardTestUnitary {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) : Matrix (Bool × σ) (Bool × σ) ℂ :=
  (hadamardMatrix ⊗ₖ (1 : Matrix σ σ ℂ)) * ctrlUnitary U *
    (hadamardMatrix ⊗ₖ (1 : Matrix σ σ ℂ))

theorem hadamardTestUnitary_mem_unitaryGroup {σ : Type*} [Fintype σ] [DecidableEq σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ) :
    hadamardTestUnitary U ∈ Matrix.unitaryGroup (Bool × σ) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (kronecker_mem_unitaryGroup hadamardMatrix_mem_unitaryGroup (one_mem _))
      (ctrlUnitary_mem_unitaryGroup hU))
    (kronecker_mem_unitaryGroup hadamardMatrix_mem_unitaryGroup (one_mem _))

/-- **Hadamard test probability identity (`main.tex:320`)**: For any unitary `U` and unit vector
`ψ`, measuring the ancilla qubit of `hadamardTestUnitary U (|0⟩ ⊗ |ψ⟩)` yields `0` (`false`) with
probability `(1 + Re ⟨ψ| U |ψ⟩) / 2`. -/
theorem measureProb_hadamardTest {σ : Type*} [Fintype σ] [DecidableEq σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ)
    {ψ : EuclideanSpace ℂ σ} (hψ : ‖ψ‖ = 1) :
    measureProb (matCLM (hadamardTestUnitary U) (tensorState (ket false) ψ))
      (Finset.univ.filter fun p : Bool × σ ↦ p.1 = false) =
      (1 + Complex.re (inner ℂ ψ (matCLM U ψ))) / 2 := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hH_ctrl : ∀ b x i,
      ((hadamardMatrix ⊗ₖ (1 : Matrix σ σ ℂ)) * ctrlUnitary U) (false, i) (b, x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if b then U i x else if i = x then 1 else 0) := by
    intro b x i
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.kroneckerMap_apply, hadamardMatrix, ctrlUnitary, Matrix.of_apply, Matrix.one_apply,
      Bool.false_and, ↓reduceIte]
    cases b
    · simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · by_cases hix : i = x <;> simp [hix]
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hHT_false : ∀ i x, hadamardTestUnitary U (false, i) (false, x) =
      (2 : ℂ)⁻¹ * ((if i = x then 1 else 0) + U i x) := by
    intro i x
    rw [hadamardTestUnitary, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [hH_ctrl]
    simp only [Matrix.kroneckerMap_apply, hadamardMatrix, Matrix.of_apply,
      Matrix.one_apply, Bool.and_false, ↓reduceIte]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * U i x * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if i = x then 1 else 0) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((if i = x then 1 else 0) + U i x) := by ring
        _ = (2 : ℂ)⁻¹ * ((if i = x then 1 else 0) + U i x) := by rw [h2]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ x) h
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hamp : ∀ i : σ,
      (matCLM (hadamardTestUnitary U) (tensorState (ket false) ψ)).ofLp (false, i) =
      (2 : ℂ)⁻¹ * (ψ.ofLp i + (matCLM U ψ).ofLp i) := by
    intro i
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_bool, tensorState_ofLp, ket_apply, ↓reduceIte, Bool.true_eq_false, one_mul,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add, hHT_false]
    have hsplit : ∑ x : σ, (2 : ℂ)⁻¹ * ((if i = x then 1 else 0) + U i x) * ψ.ofLp x =
        (2 : ℂ)⁻¹ * ((∑ x : σ, (if i = x then (1 : ℂ) else 0) * ψ.ofLp x) +
          ∑ x : σ, U i x * ψ.ofLp x) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsplit]
    have hdiag : ∑ x : σ, (if i = x then (1 : ℂ) else 0) * ψ.ofLp x = ψ.ofLp i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdiag]
  have hprob :
      measureProb (matCLM (hadamardTestUnitary U) (tensorState (ket false) ψ))
        (Finset.univ.filter fun p : Bool × σ ↦ p.1 = false) =
      (1 / 4 : ℝ) * ‖ψ + matCLM U ψ‖ ^ 2 := by
    rw [measureProb]
    let emb : σ ↪ Bool × σ := ⟨fun i ↦ (false, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hfilt : (Finset.univ.filter fun p : Bool × σ ↦ p.1 = false) = Finset.univ.map emb := by
      ext ⟨b, i⟩
      cases b
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ trivial⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.true_eq_false,
          Finset.mem_map, false_iff, not_exists]
        intro x h; exact Bool.noConfusion (congrArg Prod.fst h)
    rw [hfilt, Finset.sum_map]
    have hterm : ∀ i : σ,
        ‖(matCLM (hadamardTestUnitary U) (tensorState (ket false) ψ)).ofLp (emb i)‖ ^ 2 =
        (1 / 4 : ℝ) * ‖(ψ + matCLM U ψ).ofLp i‖ ^ 2 := fun i ↦ by
      change ‖(matCLM (hadamardTestUnitary U) (tensorState (ket false) ψ)).ofLp (false, i)‖ ^ 2 = _
      rw [hamp i, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
      norm_num
    simp_rw [hterm, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  rw [hprob]
  have hUψ : ‖matCLM U ψ‖ = 1 := (norm_matCLM_of_unitary hU ψ).trans hψ
  have hpar := norm_add_sq (𝕜 := ℂ) ψ (matCLM U ψ)
  rw [hψ, hUψ] at hpar
  have hre_eq : RCLike.re (inner ℂ ψ (matCLM U ψ)) = Complex.re (inner ℂ ψ (matCLM U ψ)) := rfl
  linarith

/-! ### Unconditional diagonal dilation and Halmos dilation + Powers–Størmer bound -/

/-- Exact unitary block encoding on `Fin 2 × σ` of any real diagonal contraction `diag(f)`. -/
noncomputable def diagBlockEncoding {σ : Type*} [DecidableEq σ] (f : σ → ℝ) :
    Matrix (Fin 2 × σ) (Fin 2 × σ) ℂ :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      match p.1, q.1 with
      | 0, 0 => ((f p.2 : ℝ) : ℂ)
      | 0, 1 => ((-Real.sqrt (1 - (f p.2) ^ 2) : ℝ) : ℂ)
      | 1, 0 => ((Real.sqrt (1 - (f p.2) ^ 2) : ℝ) : ℂ)
      | 1, 1 => ((f p.2 : ℝ) : ℂ)
    else 0

theorem isExactBlockEncoding_diagBlockEncoding {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    IsExactBlockEncoding (0 : Fin 2) (diagBlockEncoding f)
      (Matrix.diagonal fun i ↦ (f i : ℂ)) where
  unitary := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      diagBlockEncoding, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hi : i₁ = i₂
    · subst hi
      have hsq : Real.sqrt (1 - (f i₁) ^ 2) ^ 2 = 1 - (f i₁) ^ 2 := by
        refine Real.sq_sqrt ?_
        have hle := abs_le.mp (hf i₁)
        nlinarith
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, and_true,
          Fin.reduceEq, ↓reduceIte]
      · rw [Finset.sum_eq_single i₁, Finset.sum_eq_single i₁]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← Complex.ofReal_add]
          norm_cast; nlinarith [hsq]
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i₁) h
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · rw [Finset.sum_eq_single i₁, Finset.sum_eq_single i₁]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← Complex.ofReal_add]
          norm_cast; ring
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i₁) h
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · rw [Finset.sum_eq_single i₁, Finset.sum_eq_single i₁]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← Complex.ofReal_add]
          norm_cast; ring
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i₁) h
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · rw [Finset.sum_eq_single i₁, Finset.sum_eq_single i₁]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← Complex.ofReal_add]
          norm_cast; nlinarith [hsq]
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i₁) h
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i₁) h
    · simp only [show (a₁, i₁) ≠ (a₂, i₂) from fun h ↦ hi (congrArg Prod.snd h), ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : i₁ = j
      · subst h1; simp [Ne.symm hi]
      · simp [h1]
  block_eq := by
    ext i j
    by_cases h : i = j
    · subst h; simp [diagBlockEncoding]
    · simp [diagBlockEncoding, h]

/-- Spectral norm of `hA.cfc f` is bounded by any uniform bound `C ≥ 0` on `|f (λ_i)|`. -/
theorem l2_opNorm_cfc_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, |f (hA.eigenvalues i)| ≤ C) :
    ‖hA.cfc f‖ ≤ C := by
  have hU : (hA.eigenvectorUnitary : Matrix σ σ ℂ) ∈ Matrix.unitaryGroup σ ℂ :=
    hA.eigenvectorUnitary.2
  have hU' : (star hA.eigenvectorUnitary : Matrix σ σ ℂ) ∈ Matrix.unitaryGroup σ ℂ :=
    (star hA.eigenvectorUnitary).2
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    l2_opNorm_mul_unitary _ hU', l2_opNorm_unitary_mul hU, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg hC]
  intro i
  simpa [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hf i

/-- Every eigenvalue of a Hermitian matrix `A` satisfies `|λ_i| ≤ ‖A‖`. -/
theorem abs_eigenvalues_le_l2_opNorm {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (i : σ) :
    |hA.eigenvalues i| ≤ ‖A‖ := by
  have hU : (hA.eigenvectorUnitary : Matrix σ σ ℂ) ∈ Matrix.unitaryGroup σ ℂ :=
    hA.eigenvectorUnitary.2
  have hU' : (star hA.eigenvectorUnitary : Matrix σ σ ℂ) ∈ Matrix.unitaryGroup σ ℂ :=
    (star hA.eigenvectorUnitary).2
  have hdiag : ‖A‖ = ‖(RCLike.ofReal ∘ hA.eigenvalues : σ → ℂ)‖ := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [l2_opNorm_mul_unitary _ hU', l2_opNorm_unitary_mul hU, Matrix.l2_opNorm_diagonal]
  rw [hdiag]
  simpa [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
    norm_le_pi_norm (RCLike.ofReal ∘ hA.eigenvalues : σ → ℂ) i

theorem cfc_mul_cfc {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x ↦ f x * g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1; ext i j; by_cases h : i = j <;> simp [h]

theorem cfc_add_cfc {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f + hA.cfc g = hA.cfc (fun x ↦ f x + g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_add, Matrix.diagonal_add]
  congr 1; ext i j; by_cases h : i = j <;> simp [h]

theorem cfc_sub_cfc {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f - hA.cfc g = hA.cfc (fun x ↦ f x - g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_sub, Matrix.diagonal_sub]
  congr 1; ext i j; by_cases h : i = j <;> simp [h]

theorem cfc_id_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) : hA.cfc id = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl

theorem cfc_const_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) : hA.cfc (fun _ ↦ 1) = 1 := by
  rw [Matrix.IsHermitian.cfc]
  have h1 : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ ↦ (1 : ℝ)) ∘ hA.eigenvalues : σ → ℂ) =
      (1 : Matrix σ σ ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [h1, map_one]

theorem cfc_isHermitian {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) : (hA.cfc f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian.cfc, ← Matrix.star_eq_conjTranspose, ← map_star,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1; ext i j; by_cases h : i = j <;> simp [h]

theorem cfc_posSemidef {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    (hA.cfc f).PosSemidef := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues : σ → ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨by simpa using hf i, by simp⟩
  simpa [Matrix.star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix σ σ ℂ)

/-- Halmos unitary dilation of a Hermitian contraction `A` (`‖A‖ ≤ 1`). -/
noncomputable def halmosDilation {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) : Matrix (Fin 2 × σ) (Fin 2 × σ) ℂ :=
  let S : Matrix σ σ ℂ := hA.cfc (fun x ↦ Real.sqrt (1 - x ^ 2))
  Matrix.of fun p q ↦
    match p.1, q.1 with
    | 0, 0 => A p.2 q.2
    | 0, 1 => S p.2 q.2
    | 1, 0 => S p.2 q.2
    | 1, 1 => -A p.2 q.2

/-- Halmos dilation is an exact unitary block encoding of any Hermitian contraction `A`. -/
theorem isExactBlockEncoding_halmosDilation {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (hnorm : ‖A‖ ≤ 1) :
    IsExactBlockEncoding (0 : Fin 2) (halmosDilation hA) A where
  unitary := by
    set S := hA.cfc (fun x ↦ Real.sqrt (1 - x ^ 2))
    have hS_herm : S.IsHermitian := cfc_isHermitian hA _
    have hAS : A * S = S * A := by
      conv_lhs => rw [← cfc_id_eq hA]
      conv_rhs => rw [← cfc_id_eq hA]
      rw [cfc_mul_cfc, cfc_mul_cfc]
      congr 1; ext x; ring
    have hA2S2 : A * A + S * S = 1 := by
      have h1 : A * A = hA.cfc (fun x ↦ x ^ 2) := by
        conv_lhs => rw [← cfc_id_eq hA]
        rw [cfc_mul_cfc]; congr 1; ext x; simp [sq]
      have h2 : S * S = hA.cfc (fun x ↦ 1 - x ^ 2) := by
        rw [cfc_mul_cfc]
        simp only [Matrix.IsHermitian.cfc]
        congr 1; ext i j
        by_cases hij : i = j
        · subst hij
          have hle := abs_le.mp ((abs_eigenvalues_le_l2_opNorm hA i).trans hnorm)
          simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
          exact congrArg Complex.ofReal (Real.mul_self_sqrt (by nlinarith))
        · simp [hij]
      rw [h1, h2, cfc_add_cfc]
      simpa using cfc_const_one hA
    have hA_conj : ∀ x y, (starRingEnd ℂ) (A y x) = A x y := fun x y ↦ by
      have := congrFun (congrFun hA.eq x) y
      simpa [Matrix.conjTranspose_apply] using this
    have hS_conj : ∀ x y,
        (starRingEnd ℂ) ((hA.cfc (fun t ↦ Real.sqrt (1 - t ^ 2))) y x) =
          (hA.cfc (fun t ↦ Real.sqrt (1 - t ^ 2))) x y := fun x y ↦ by
      have := congrFun (congrFun hS_herm.eq x) y
      simpa [Matrix.conjTranspose_apply, S] using this
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, halmosDilation, Matrix.of_apply,
      Complex.star_def]
    fin_cases a₁ <;> fin_cases a₂
    · have h := congrFun (congrFun hA2S2 i₁) i₂
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, S] at h
      simpa [hA_conj, hS_conj] using h
    · have h := congrFun (congrFun hAS i₁) i₂
      simp only [Matrix.mul_apply, S] at h
      simp [hA_conj, hS_conj, h]
    · have h := congrFun (congrFun hAS i₁) i₂
      simp only [Matrix.mul_apply, S] at h
      simp [hA_conj, hS_conj, h]
    · have h := congrFun (congrFun hA2S2 i₁) i₂
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, S] at h
      simpa [hA_conj, hS_conj, add_comm] using h
  block_eq := by ext i j; simp [halmosDilation]

/-- Powers–Størmer operator square-root inequality for PSD matrices:
`‖Sx - Sy‖ ≤ √‖Sx * Sx - Sy * Sy‖`. -/
theorem l2_opNorm_sub_le_sqrt_sq_sub_sq {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Sx Sy : Matrix σ σ ℂ} (hSx_psd : Sx.PosSemidef) (hSy_psd : Sy.PosSemidef) :
    ‖Sx - Sy‖ ≤ Real.sqrt ‖Sx * Sx - Sy * Sy‖ := by
  set D := Sx - Sy
  have hD : D.IsHermitian := hSx_psd.isHermitian.sub hSy_psd.isHermitian
  have hD_sq_le : ∀ i : σ, (hD.eigenvalues i) ^ 2 ≤ ‖Sx * Sx - Sy * Sy‖ := by
    intro i
    let v : EuclideanSpace ℂ σ := hD.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hD.eigenvectorBasis.orthonormal.1 i
    have hDv : matCLM D v = (hD.eigenvalues i : ℂ) • v := by
      ext j
      simpa [Matrix.ofLp_toEuclideanCLM, v] using congrFun (hD.mulVec_eigenvectorBasis i) j
    have hXY : Sx * Sx - Sy * Sy = Sx * D + D * Sy := by simp only [D]; noncomm_ring
    have hinner_eq : inner ℂ v (matCLM (Sx * Sx - Sy * Sy) v) =
        (hD.eigenvalues i : ℂ) *
          (inner ℂ v (matCLM Sx v) + inner ℂ v (matCLM Sy v)) := by
      rw [hXY]
      change inner ℂ v ((Matrix.toEuclideanCLM (𝕜 := ℂ) (Sx * D + D * Sy)) v) = _
      rw [map_add, add_apply, inner_add_right]
      have hmul1 : matCLM (Sx * D) v = matCLM Sx (matCLM D v) := by
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (Sx * D) v = _; rw [map_mul]; rfl
      have hmul2 : matCLM (D * Sy) v = matCLM D (matCLM Sy v) := by
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (D * Sy) v = _; rw [map_mul]; rfl
      rw [hmul1, hmul2, hDv, map_smul, inner_smul_right]
      have h2 : inner ℂ v (matCLM D (matCLM Sy v)) =
          (hD.eigenvalues i : ℂ) * inner ℂ v (matCLM Sy v) := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        have hadj : ContinuousLinearMap.adjoint (matCLM D) = matCLM D := by
          change ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) D) =
            Matrix.toEuclideanCLM (𝕜 := ℂ) D
          rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) D,
            Matrix.star_eq_conjTranspose, hD.eq]
        rw [hadj, hDv, inner_smul_left]
        simp
      rw [h2]; ring
    have hre_sx : 0 ≤ Complex.re (inner ℂ v (matCLM Sx v)) := by
      have h := hSx_psd.dotProduct_mulVec_nonneg v.ofLp
      have heq : inner ℂ v (matCLM Sx v) = star v.ofLp ⬝ᵥ Sx *ᵥ v.ofLp := by
        simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
      rw [heq]
      exact (Complex.nonneg_iff.mp h).1
    have hre_sy : 0 ≤ Complex.re (inner ℂ v (matCLM Sy v)) := by
      have h := hSy_psd.dotProduct_mulVec_nonneg v.ofLp
      have heq : inner ℂ v (matCLM Sy v) = star v.ofLp ⬝ᵥ Sy *ᵥ v.ofLp := by
        simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
      rw [heq]
      exact (Complex.nonneg_iff.mp h).1
    have hdiff : Complex.re (inner ℂ v (matCLM Sx v)) -
        Complex.re (inner ℂ v (matCLM Sy v)) = hD.eigenvalues i := by
      have h1 : inner ℂ v (matCLM Sx v) - inner ℂ v (matCLM Sy v) = (hD.eigenvalues i : ℂ) := by
        rw [← inner_sub_right, ← sub_apply, ← map_sub]
        change inner ℂ v (matCLM D v) = _
        rw [hDv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
        simp
      have hre := congrArg Complex.re h1
      simpa using hre
    have habs_le : |hD.eigenvalues i| ≤
        Complex.re (inner ℂ v (matCLM Sx v)) + Complex.re (inner ℂ v (matCLM Sy v)) := by
      rw [abs_le]; constructor <;> linarith
    have hre_prod :
        |Complex.re (inner ℂ v (matCLM (Sx * Sx - Sy * Sy) v))| =
          |hD.eigenvalues i| *
            (Complex.re (inner ℂ v (matCLM Sx v)) + Complex.re (inner ℂ v (matCLM Sy v))) := by
      rw [hinner_eq, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
      rw [abs_mul, abs_of_nonneg (add_nonneg hre_sx hre_sy)]
    have hnorm_inner : |Complex.re (inner ℂ v (matCLM (Sx * Sx - Sy * Sy) v))| ≤
        ‖Sx * Sx - Sy * Sy‖ := by
      calc |Complex.re (inner ℂ v (matCLM (Sx * Sx - Sy * Sy) v))|
          ≤ ‖inner ℂ v (matCLM (Sx * Sx - Sy * Sy) v)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖v‖ * ‖matCLM (Sx * Sx - Sy * Sy) v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖matCLM (Sx * Sx - Sy * Sy)‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖Sx * Sx - Sy * Sy‖ := by rw [hv_norm, Matrix.l2_opNorm_toEuclideanCLM]; ring
    calc (hD.eigenvalues i) ^ 2 = |hD.eigenvalues i| * |hD.eigenvalues i| := by
          rw [← sq_abs, sq]
      _ ≤ |hD.eigenvalues i| *
            (Complex.re (inner ℂ v (matCLM Sx v)) + Complex.re (inner ℂ v (matCLM Sy v))) :=
          mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
      _ = |Complex.re (inner ℂ v (matCLM (Sx * Sx - Sy * Sy) v))| := hre_prod.symm
      _ ≤ ‖Sx * Sx - Sy * Sy‖ := hnorm_inner
  rw [← cfc_id_eq hD]
  refine l2_opNorm_cfc_le hD id (Real.sqrt_nonneg _) fun i ↦ ?_
  exact Real.abs_le_sqrt (hD_sq_le i)

/-! ### Chebyshev Block-Encoding Theorem and Operator-Norm Robustness -/

/-- Orthogonal projector `Π = |a₀⟩⟨a₀| ⊗ I` onto the `a₀`-ancilla subspace. -/
def ancillaProj {α σ : Type*} [DecidableEq α] [DecidableEq σ] (a₀ : α) :
    Matrix (α × σ) (α × σ) ℂ :=
  Matrix.of fun p q ↦ if p.1 = a₀ ∧ q.1 = a₀ ∧ p.2 = q.2 then 1 else 0

/-- Reflection unitary `R = 2 Π - I` about the `a₀`-ancilla subspace. -/
def ancillaRefl {α σ : Type*} [DecidableEq α] [DecidableEq σ] (a₀ : α) :
    Matrix (α × σ) (α × σ) ℂ :=
  (2 : ℂ) • ancillaProj a₀ - 1

theorem ancillaRefl_mem_unitaryGroup {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) :
    ancillaRefl a₀ ∈ Matrix.unitaryGroup (α × σ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    ancillaRefl, ancillaProj, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hdiag : ∀ a b : α, ∀ i j : σ,
      (2 * (if a = a₀ ∧ b = a₀ ∧ i = j then (1 : ℂ) else 0) -
        if (a, i) = (b, j) then 1 else 0) =
      if (a, i) = (b, j) then (if a = a₀ then (1 : ℂ) else -1) else 0 := by
    intro a b i j
    by_cases heq : (a, i) = (b, j)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      by_cases ha : a = a₀ <;> simp [ha]; norm_num
    · have hnot : ¬(a = a₀ ∧ b = a₀ ∧ i = j) := by
        rintro ⟨rfl, hb, rfl⟩; exact heq (Prod.ext hb.symm rfl)
      simp [heq, hnot]
  simp_rw [hdiag]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single i₁]
    · by_cases heq : (a₂, i₂) = (a₁, i₁)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        by_cases ha : a₂ = a₀ <;> simp [ha]
      · simp [heq, Ne.symm heq]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  · intro b _ hb; refine Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ a₁) h

/-- Alternating Chebyshev block-encoding unitary `A_k` built from `k` applications of `U` / `Uᴴ`
and `k - 1` reflections `ancillaRefl a₀`. -/
def chebyshevStep {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (a₀ : α) (U : Matrix (α × σ) (α × σ) ℂ) : ℕ → Matrix (α × σ) (α × σ) ℂ
  | 0 => 1
  | 1 => U
  | k + 2 => (if k % 2 = 0 then Uᴴ else U) * ancillaRefl a₀ * chebyshevStep a₀ U (k + 1)

theorem chebyshevStep_mem_unitaryGroup {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) {U : Matrix (α × σ) (α × σ) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    ∀ k, chebyshevStep a₀ U k ∈ Matrix.unitaryGroup (α × σ) ℂ
  | 0 => one_mem _
  | 1 => hU
  | k + 2 => by
    have hU' : Uᴴ ∈ Matrix.unitaryGroup (α × σ) ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
    have hstep : (if k % 2 = 0 then Uᴴ else U) ∈ Matrix.unitaryGroup (α × σ) ℂ := by
      split_ifs <;> assumption
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ hstep (ancillaRefl_mem_unitaryGroup a₀))
      (chebyshevStep_mem_unitaryGroup a₀ hU (k + 1))

private lemma topLeftBlock_mul_ancillaProj_mul {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) (X Y : Matrix (α × σ) (α × σ) ℂ) :
    topLeftBlock a₀ (X * ancillaProj a₀ * Y) = topLeftBlock a₀ X * topLeftBlock a₀ Y := by
  ext i j
  simp only [topLeftBlock_apply, Matrix.mul_apply, ancillaProj, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₀]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro b _ hb; refine Finset.sum_eq_zero fun l _ ↦ by simp [hb]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun k _ ↦ by simp [hb]
  · intro h; exact absurd (Finset.mem_univ a₀) h

private lemma topLeftBlock_ancillaRefl_mul {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) (X : Matrix (α × σ) (α × σ) ℂ) :
    topLeftBlock a₀ (ancillaRefl a₀ * X) = topLeftBlock a₀ X := by
  ext i j
  simp only [topLeftBlock_apply, ancillaRefl, ancillaProj, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single i]
    · simp; ring
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro b _ hb; refine Finset.sum_eq_zero fun k _ ↦ by simp [hb, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ a₀) h

/-- **Exact Chebyshev Block-Encoding Theorem**: For any unitary `U` whose top-left block `B` is
Hermitian, `chebyshevStep a₀ U k` is an exact unitary block encoding of `T_k(B)` using `k`
applications of `U` / `Uᴴ`. -/
theorem topLeftBlock_chebyshevStep {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α)
    {U : Matrix (α × σ) (α × σ) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    (hB : (topLeftBlock a₀ U).IsHermitian) :
    ∀ k : ℕ,
      topLeftBlock a₀ (chebyshevStep a₀ U k) =
        Polynomial.aeval (topLeftBlock a₀ U) (Polynomial.Chebyshev.T ℂ (k : ℤ)) := by
  have hUU' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hU'U : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [chebyshevStep, Polynomial.Chebyshev.T_zero]
    | 1 => simp [chebyshevStep, Polynomial.Chebyshev.T_one]
    | m + 2 =>
      set V : Matrix (α × σ) (α × σ) ℂ := if m % 2 = 0 then Uᴴ else U
      have hV_blk : topLeftBlock a₀ V = topLeftBlock a₀ U := by
        by_cases hm : m % 2 = 0
        · simp [V, hm, topLeftBlock_conjTranspose, hB.eq]
        · simp [V, hm]
      have hV_cancel : V * chebyshevStep a₀ U (m + 1) =
          if m = 0 then 1 else ancillaRefl a₀ * chebyshevStep a₀ U m := by
        cases m with
        | zero => simp [V, chebyshevStep, hU'U]
        | succ r =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, chebyshevStep]
          by_cases hr : r % 2 = 0
          · have h1 : (r + 1) % 2 ≠ 0 := by omega
            simp only [V, h1, hr, ↓reduceIte, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
          · have h1 : (r + 1) % 2 = 0 := by omega
            simp only [V, h1, hr, ↓reduceIte, ← Matrix.mul_assoc, hU'U, Matrix.one_mul]
      have hrec : topLeftBlock a₀ (chebyshevStep a₀ U (m + 2)) =
          2 * topLeftBlock a₀ U * topLeftBlock a₀ (chebyshevStep a₀ U (m + 1)) -
            topLeftBlock a₀ (chebyshevStep a₀ U m) := by
        have hstep : chebyshevStep a₀ U (m + 2) =
            (2 : ℂ) • (V * ancillaProj a₀ * chebyshevStep a₀ U (m + 1)) -
              V * chebyshevStep a₀ U (m + 1) := by
          simp only [chebyshevStep, V, ancillaRefl, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        have htl : topLeftBlock a₀ (chebyshevStep a₀ U (m + 2)) =
            (2 : ℂ) • (topLeftBlock a₀ V * topLeftBlock a₀ (chebyshevStep a₀ U (m + 1))) -
              topLeftBlock a₀ (V * chebyshevStep a₀ U (m + 1)) := by
          rw [hstep]
          have hlin : ∀ X Y : Matrix (α × σ) (α × σ) ℂ,
              topLeftBlock a₀ ((2 : ℂ) • X - Y) =
                (2 : ℂ) • topLeftBlock a₀ X - topLeftBlock a₀ Y := fun X Y ↦ by
            ext i j; simp [topLeftBlock_apply]
          rw [hlin, topLeftBlock_mul_ancillaProj_mul]
        rw [htl, hV_blk, hV_cancel]
        have htail : topLeftBlock a₀ (if m = 0 then (1 : Matrix (α × σ) (α × σ) ℂ)
            else ancillaRefl a₀ * chebyshevStep a₀ U m) =
            topLeftBlock a₀ (chebyshevStep a₀ U m) := by
          cases m with
          | zero => simp [chebyshevStep]
          | succ r => simp [topLeftBlock_ancillaRefl_mul]
        rw [htail]
        have htwo : (2 : Matrix σ σ ℂ) = (2 : ℂ) • (1 : Matrix σ σ ℂ) := by
          ext i j; by_cases h : i = j <;> simp [h, Matrix.ofNat_apply]
        rw [htwo, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
      rw [hrec, ih (m + 1) (by omega), ih m (by omega)]
      have hT : Polynomial.Chebyshev.T ℂ ((m + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℂ (m : ℤ) := by
        push_cast
        exact Polynomial.Chebyshev.T_add_two ℂ (m : ℤ)
      rw [hT, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X]

/-- Linear combination of Chebyshev blocks `∑_{k=0}^d c_k T_k(B) / L`, using at most `d`
controlled applications of `U` / `Uᴴ` via `weightedLcuBlockEncoding`. -/
noncomputable def chebyshevPolyBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) (d : ℕ)
    (c : Fin (d + 1) → ℂ) (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin (d + 1) × α) × σ) ((Fin (d + 1) × α) × σ) ℂ :=
  weightedLcuBlockEncoding c (fun k ↦ chebyshevStep a₀ U k.1)

theorem chebyshevPolyBlockEncoding_mem_unitaryGroup {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) (d : ℕ) (c : Fin (d + 1) → ℂ)
    {U : Matrix (α × σ) (α × σ) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    chebyshevPolyBlockEncoding a₀ d c U ∈ Matrix.unitaryGroup ((Fin (d + 1) × α) × σ) ℂ :=
  weightedLcuBlockEncoding_mem_unitaryGroup c _ fun k ↦
    chebyshevStep_mem_unitaryGroup a₀ hU k.1

theorem topLeftBlock_chebyshevPolyBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) (d : ℕ) (c : Fin (d + 1) → ℂ)
    (hL : 0 < ∑ k : Fin (d + 1), ‖c k‖)
    {U : Matrix (α × σ) (α × σ) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    (hB : (topLeftBlock a₀ U).IsHermitian) :
    topLeftBlock ((0 : Fin (d + 1)), a₀) (chebyshevPolyBlockEncoding a₀ d c U) =
      ((∑ k : Fin (d + 1), ‖c k‖ : ℝ) : ℂ)⁻¹ •
        ∑ k : Fin (d + 1),
          c k • Polynomial.aeval (topLeftBlock a₀ U) (Polynomial.Chebyshev.T ℂ (k.1 : ℤ)) := by
  rw [chebyshevPolyBlockEncoding, topLeftBlock_weightedLcuBlockEncoding a₀ c hL]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [topLeftBlock_chebyshevStep a₀ hU hB k.1]

/-- **Operator-norm robustness of Chebyshev polynomials on Hermitian contractions**:
`‖T_k(B) - T_k(A)‖ ≤ 3 * k * √‖B - A‖` for arbitrary (possibly non-commuting) Hermitian matrices
`A, B` with `‖A‖ ≤ 1` and `‖B‖ ≤ 1`, proved via Halmos dilation and Powers–Størmer. -/
theorem l2_opNorm_aeval_chebyshev_sub_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A B : Matrix σ σ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAn : ‖A‖ ≤ 1) (hBn : ‖B‖ ≤ 1) (k : ℕ) :
    ‖Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (k : ℤ)) -
      Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (k : ℤ))‖ ≤
      3 * (k : ℝ) * Real.sqrt ‖B - A‖ := by
  let UA := halmosDilation hA
  let UB := halmosDilation hB
  have hUA := isExactBlockEncoding_halmosDilation hA hAn
  have hUB := isExactBlockEncoding_halmosDilation hB hBn
  have hblk_diff :
      Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (k : ℤ)) -
        Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (k : ℤ)) =
      topLeftBlock (0 : Fin 2)
        (chebyshevStep (0 : Fin 2) UB k - chebyshevStep (0 : Fin 2) UA k) := by
    have h1 := topLeftBlock_chebyshevStep (0 : Fin 2) hUB.unitary
      (by simpa [hUB.block_eq] using hB) k
    have h2 := topLeftBlock_chebyshevStep (0 : Fin 2) hUA.unitary
      (by simpa [hUA.block_eq] using hA) k
    rw [hUB.block_eq] at h1
    rw [hUA.block_eq] at h2
    rw [← h1, ← h2]
    ext i j; simp [topLeftBlock_apply, UA, UB]
  have hstep_diff : ∀ m : ℕ,
      ‖chebyshevStep (0 : Fin 2) UB m - chebyshevStep (0 : Fin 2) UA m‖ ≤
        (m : ℝ) * ‖UB - UA‖ := by
    intro m
    induction m with
    | zero => simp [chebyshevStep]
    | succ r ih =>
      cases r with
      | zero => simp [chebyshevStep]
      | succ s =>
        set VA := if s % 2 = 0 then UAᴴ else UA
        set VB := if s % 2 = 0 then UBᴴ else UB
        have hV_diff : ‖VB - VA‖ = ‖UB - UA‖ := by
          by_cases hs : s % 2 = 0
          · simp [VB, VA, hs, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
          · simp [VB, VA, hs]
        have hVB_u : VB ∈ Matrix.unitaryGroup (Fin 2 × σ) ℂ := by
          by_cases hs : s % 2 = 0
          · simp only [VB, hs, ↓reduceIte, ← Matrix.star_eq_conjTranspose]
            exact Unitary.star_mem hUB.unitary
          · simpa [VB, hs] using hUB.unitary
        have hR_u := ancillaRefl_mem_unitaryGroup (σ := σ) (0 : Fin 2)
        have hprev_u := chebyshevStep_mem_unitaryGroup (0 : Fin 2) hUA.unitary (s + 1)
        have hsplit : chebyshevStep (0 : Fin 2) UB (s + 2) - chebyshevStep (0 : Fin 2) UA (s + 2) =
            VB * ancillaRefl (0 : Fin 2) *
              (chebyshevStep (0 : Fin 2) UB (s + 1) - chebyshevStep (0 : Fin 2) UA (s + 1)) +
            (VB - VA) * (ancillaRefl (0 : Fin 2) * chebyshevStep (0 : Fin 2) UA (s + 1)) := by
          simp only [chebyshevStep, VB, VA]; noncomm_ring
        rw [hsplit]
        calc ‖VB * ancillaRefl (0 : Fin 2) *
                (chebyshevStep (0 : Fin 2) UB (s + 1) - chebyshevStep (0 : Fin 2) UA (s + 1)) +
              (VB - VA) * (ancillaRefl (0 : Fin 2) * chebyshevStep (0 : Fin 2) UA (s + 1))‖
            ≤ ‖VB * ancillaRefl (0 : Fin 2) *
                (chebyshevStep (0 : Fin 2) UB (s + 1) - chebyshevStep (0 : Fin 2) UA (s + 1))‖ +
              ‖(VB - VA) * (ancillaRefl (0 : Fin 2) * chebyshevStep (0 : Fin 2) UA (s + 1))‖ :=
              norm_add_le _ _
          _ = ‖chebyshevStep (0 : Fin 2) UB (s + 1) - chebyshevStep (0 : Fin 2) UA (s + 1)‖ +
              ‖VB - VA‖ := by
              rw [l2_opNorm_unitary_mul (Submonoid.mul_mem _ hVB_u hR_u),
                l2_opNorm_mul_unitary _ (Submonoid.mul_mem _ hR_u hprev_u)]
          _ ≤ ((s + 1 : ℕ) : ℝ) * ‖UB - UA‖ + ‖UB - UA‖ := by rw [hV_diff]; linarith
          _ = ((s + 2 : ℕ) : ℝ) * ‖UB - UA‖ := by push_cast; ring
  have hUB_UA : ‖UB - UA‖ ≤ 3 * Real.sqrt ‖B - A‖ := by
    set SB := hB.cfc (fun x ↦ Real.sqrt (1 - x ^ 2))
    set SA := hA.cfc (fun x ↦ Real.sqrt (1 - x ^ 2))
    have hSB_psd : SB.PosSemidef := cfc_posSemidef hB fun _ ↦ Real.sqrt_nonneg _
    have hSA_psd : SA.PosSemidef := cfc_posSemidef hA fun _ ↦ Real.sqrt_nonneg _
    have hSB2 : SB * SB = 1 - B * B := by
      have h1 : 1 - B * B = hB.cfc (fun x ↦ 1 - x ^ 2) := by
        rw [← cfc_const_one hB]
        have hBB : B * B = hB.cfc (fun x ↦ x ^ 2) := by
          conv_lhs => rw [← cfc_id_eq hB]
          rw [cfc_mul_cfc]; congr 1; ext x; simp [sq]
        rw [hBB, cfc_sub_cfc]
      rw [cfc_mul_cfc, h1]
      simp only [Matrix.IsHermitian.cfc]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij
        have hle := abs_le.mp ((abs_eigenvalues_le_l2_opNorm hB i).trans hBn)
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
        exact congrArg Complex.ofReal (Real.mul_self_sqrt (by nlinarith))
      · simp [hij]
    have hSA2 : SA * SA = 1 - A * A := by
      have h1 : 1 - A * A = hA.cfc (fun x ↦ 1 - x ^ 2) := by
        rw [← cfc_const_one hA]
        have hAA : A * A = hA.cfc (fun x ↦ x ^ 2) := by
          conv_lhs => rw [← cfc_id_eq hA]
          rw [cfc_mul_cfc]; congr 1; ext x; simp [sq]
        rw [hAA, cfc_sub_cfc]
      rw [cfc_mul_cfc, h1]
      simp only [Matrix.IsHermitian.cfc]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij
        have hle := abs_le.mp ((abs_eigenvalues_le_l2_opNorm hA i).trans hAn)
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
        exact congrArg Complex.ofReal (Real.mul_self_sqrt (by nlinarith))
      · simp [hij]
    have hS_diff : ‖SB - SA‖ ≤ Real.sqrt (2 * ‖B - A‖) := by
      refine (l2_opNorm_sub_le_sqrt_sq_sub_sq hSB_psd hSA_psd).trans (Real.sqrt_le_sqrt ?_)
      rw [hSB2, hSA2]
      have hsub : (1 - B * B) - (1 - A * A) = (A - B) * A + B * (A - B) := by noncomm_ring
      rw [hsub]
      calc ‖(A - B) * A + B * (A - B)‖
          ≤ ‖(A - B) * A‖ + ‖B * (A - B)‖ := norm_add_le _ _
        _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ :=
            add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
        _ ≤ ‖A - B‖ * 1 + 1 * ‖A - B‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hAn (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hBn (norm_nonneg _))
        _ = 2 * ‖B - A‖ := by rw [norm_sub_rev]; ring
    let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
    have hZ_u : Z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
    have hdecomp : UB - UA =
        Z ⊗ₖ (B - A) +
          (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0) ⊗ₖ (SB - SA) := by
      ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
      fin_cases a₁ <;> fin_cases a₂ <;> simp [UB, UA, halmosDilation, Z, SB, SA]; ring
    have hkron_bound : ∀ (P : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix σ σ ℂ),
        P ∈ Matrix.unitaryGroup (Fin 2) ℂ → ‖P ⊗ₖ M‖ ≤ ‖M‖ := by
      intro P M hP
      have h1 : P ⊗ₖ M = (P ⊗ₖ (1 : Matrix σ σ ℂ)) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [h1, l2_opNorm_unitary_mul (kronecker_mem_unitaryGroup hP (one_mem _)),
        ← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
      have hsq : ‖matCLM ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        let slice : EuclideanSpace ℂ σ := WithLp.toLp 2 fun i ↦ x.ofLp (a, i)
        have hslice : ∑ i : σ, ‖(matCLM
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) x).ofLp (a, i)‖ ^ 2 =
            ‖matCLM M slice‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 2
          simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
            Matrix.kroneckerMap_apply, Matrix.one_apply, slice]
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [hslice]
        have hle := ContinuousLinearMap.le_opNorm (matCLM M) slice
        rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
        simpa [mul_pow, EuclideanSpace.norm_sq_eq, slice] using
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      have h1 : 0 ≤ ‖matCLM ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) x‖ := norm_nonneg _
      have h2 : 0 ≤ ‖M‖ * ‖x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    have hX_u : (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0) ∈
        Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hBA_le_2 : ‖B - A‖ ≤ 2 := by
      calc ‖B - A‖ ≤ ‖B‖ + ‖A‖ := norm_sub_le B A
        _ ≤ 1 + 1 := add_le_add hBn hAn
        _ = 2 := by norm_num
    have hBA_le_sqrt : ‖B - A‖ ≤ Real.sqrt 2 * Real.sqrt ‖B - A‖ := by
      have h1 : ‖B - A‖ = Real.sqrt ‖B - A‖ * Real.sqrt ‖B - A‖ :=
        (Real.mul_self_sqrt (norm_nonneg _)).symm
      conv_lhs => rw [h1]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hBA_le_2) (Real.sqrt_nonneg _)
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      have : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
      calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    rw [hdecomp]
    calc ‖Z ⊗ₖ (B - A) +
            (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0) ⊗ₖ (SB - SA)‖
        ≤ ‖Z ⊗ₖ (B - A)‖ +
          ‖(Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0) ⊗ₖ (SB - SA)‖ :=
          norm_add_le _ _
      _ ≤ ‖B - A‖ + ‖SB - SA‖ :=
          add_le_add (hkron_bound _ _ hZ_u) (hkron_bound _ _ hX_u)
      _ ≤ Real.sqrt 2 * Real.sqrt ‖B - A‖ + Real.sqrt (2 * ‖B - A‖) :=
          add_le_add hBA_le_sqrt hS_diff
      _ = 2 * Real.sqrt 2 * Real.sqrt ‖B - A‖ := by
          rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 3 * Real.sqrt ‖B - A‖ := by nlinarith [hsqrt2, Real.sqrt_nonneg ‖B - A‖]
  rw [hblk_diff]
  calc ‖topLeftBlock (0 : Fin 2)
        (chebyshevStep (0 : Fin 2) UB k - chebyshevStep (0 : Fin 2) UA k)‖
      ≤ ‖chebyshevStep (0 : Fin 2) UB k - chebyshevStep (0 : Fin 2) UA k‖ :=
        l2_opNorm_topLeftBlock_le _ _
    _ ≤ (k : ℝ) * ‖UB - UA‖ := hstep_diff k
    _ ≤ (k : ℝ) * (3 * Real.sqrt ‖B - A‖) := mul_le_mul_of_nonneg_left hUB_UA (Nat.cast_nonneg k)
    _ = 3 * (k : ℝ) * Real.sqrt ‖B - A‖ := by ring

end Papers.arxiv_2512_09822
