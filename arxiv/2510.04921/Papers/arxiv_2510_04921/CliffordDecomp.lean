module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.LinearCircuits
public import Papers.arxiv_2510_04921.CliffordSymplectic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Bravyi–Maslov Clifford Decomposition and Depth-16 Clifford Circuits

This module formalizes Section 4.2 of Cleve–Ding–Schaeffer (`arXiv:2510.04921`):
- `thm_decompose_clifford` (`thm:decompose_clifford`, Bravyi–Maslov Lemma 8): every `n`-qubit
  Clifford unitary decomposes (up to global phase) into the 6-layer sequence
  `𝒮 - CNOT - CZ - 𝒮 - CZ - 𝒮`.
- `cor_main_clifford` (`cor:main_clifford`): every `(2m)`-qubit Clifford unitary is implemented
  (up to global phase) by an in-place layered circuit over `cliffordGateSet` of commutative depth
  `16` and zero ancillas.
- `CliffordQuot` and `cliffordQuotEquiv`: the projective Clifford group quotiented by global phase
  is in bijection with `Sp(2n, 𝔽₂) × (Fin n → Bool) × (Fin n → Bool)`, needed for the counting
  lower bounds in `LowerBounds`.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Group closure of `IsCliffordUnitary` and phase-invariance of conjugation -/

private theorem unitary_mul_conjTranspose' {α : Type*} [Fintype α] [DecidableEq α]
    (U : unitaryGroup α ℂ) :
    (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

private theorem unitary_conjTranspose_mul' {α : Type*} [Fintype α] [DecidableEq α]
    (U : unitaryGroup α ℂ) :
    (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

private theorem boolVec_add_self' {n : ℕ} (a : Fin n → Bool) : a + a = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]; cases a i <;> rfl

private theorem unitary_coe_inv {α : Type*} [Fintype α] [DecidableEq α]
    (U : unitaryGroup α ℂ) :
    ((U⁻¹ : unitaryGroup α ℂ) : Matrix α α ℂ) = (U : Matrix α α ℂ)ᴴ := by
  have h1 : ((U⁻¹ : unitaryGroup α ℂ) : Matrix α α ℂ) * (U : Matrix α α ℂ) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  calc ((U⁻¹ : unitaryGroup α ℂ) : Matrix α α ℂ)
      = ((U⁻¹ : unitaryGroup α ℂ) : Matrix α α ℂ) *
          ((U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ) := by
        rw [unitary_mul_conjTranspose' U, Matrix.mul_one]
    _ = (((U⁻¹ : unitaryGroup α ℂ) : Matrix α α ℂ) * (U : Matrix α α ℂ)) *
          (U : Matrix α α ℂ)ᴴ := by rw [Matrix.mul_assoc]
    _ = (U : Matrix α α ℂ)ᴴ := by rw [h1, Matrix.one_mul]

private theorem applyBinMat_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    applyBinMat M 0 = 0 := by
  funext i; apply boolToZMod2.injective
  rw [applyBinMat_apply]
  have hz : vecToZMod2 n (0 : Fin n → Bool) = 0 := by
    funext j; rw [vecToZMod2_apply, Pi.zero_apply, Pi.zero_apply]; exact boolToZMod2_zero
  rw [hz, Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply]
  exact boolToZMod2_zero.symm

private theorem applyBinMat_zero_mat {n : ℕ} (x : Fin n → Bool) :
    applyBinMat (0 : Matrix (Fin n) (Fin n) (ZMod 2)) x = 0 := by
  funext i; apply boolToZMod2.injective
  rw [applyBinMat_apply, Matrix.zero_mulVec, Pi.zero_apply, Pi.zero_apply]
  exact boolToZMod2_zero.symm

private theorem eq_fromBlocksFin' {m : ℕ} (M : Matrix (Fin (m + m)) (Fin (m + m)) (ZMod 2)) :
    M = fromBlocksFin
      (fun i j => M (Fin.castAdd m i) (Fin.castAdd m j))
      (fun i j => M (Fin.castAdd m i) (Fin.natAdd m j))
      (fun i j => M (Fin.natAdd m i) (Fin.castAdd m j))
      (fun i j => M (Fin.natAdd m i) (Fin.natAdd m j)) := by
  ext i j
  have hf := fromBlocksFin_apply
    (fun i j => M (Fin.castAdd m i) (Fin.castAdd m j))
    (fun i j => M (Fin.castAdd m i) (Fin.natAdd m j))
    (fun i j => M (Fin.natAdd m i) (Fin.castAdd m j))
    (fun i j => M (Fin.natAdd m i) (Fin.natAdd m j)) i j
  rw [hf]
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    have hia : i = Fin.castAdd m a := by
      rw [← finSumFinEquiv_apply_left, ← hi, Equiv.apply_symm_apply]
    cases hj : finSumFinEquiv.symm j with
    | inl b =>
      have hjb : j = Fin.castAdd m b := by
        rw [← finSumFinEquiv_apply_left, ← hj, Equiv.apply_symm_apply]
      rw [hia, hjb]; rfl
    | inr b =>
      have hjb : j = Fin.natAdd m b := by
        rw [← finSumFinEquiv_apply_right, ← hj, Equiv.apply_symm_apply]
      rw [hia, hjb]; rfl
  | inr a =>
    have hia : i = Fin.natAdd m a := by
      rw [← finSumFinEquiv_apply_right, ← hi, Equiv.apply_symm_apply]
    cases hj : finSumFinEquiv.symm j with
    | inl b =>
      have hjb : j = Fin.castAdd m b := by
        rw [← finSumFinEquiv_apply_left, ← hj, Equiv.apply_symm_apply]
      rw [hia, hjb]; rfl
    | inr b =>
      have hjb : j = Fin.natAdd m b := by
        rw [← finSumFinEquiv_apply_right, ← hj, Equiv.apply_symm_apply]
      rw [hia, hjb]; rfl

/-- Conjugation by `U` is invariant under multiplying `U` by a global phase. -/
theorem UpToPhase.conj_eq {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ} (h : UpToPhase U V)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (U : Matrix _ _ ℂ) * M * (U : Matrix _ _ ℂ)ᴴ =
      (V : Matrix _ _ ℂ) * M * (V : Matrix _ _ ℂ)ᴴ := by
  rcases upToPhase_iff.mp h with ⟨c, hc, hUV⟩
  have hcc : c * star c = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hc]
    norm_num
  rw [hUV, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm (star c), hcc, one_smul]

theorem IsCliffordUnitary.one (n : ℕ) :
    IsCliffordUnitary (1 : unitaryGroup (Fin n → Bool) ℂ) := by
  rw [isCliffordUnitary_iff]
  intro a b
  exact ⟨1, a, b, by norm_num, by simp⟩

theorem IsCliffordUnitary.mul {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    IsCliffordUnitary (U * V) := by
  rw [isCliffordUnitary_iff] at hU hV ⊢
  intro a b
  rcases hV a b with ⟨ζ₁, a₁, b₁, hζ₁, h1⟩
  rcases hU a₁ b₁ with ⟨ζ₂, a₂, b₂, hζ₂, h2⟩
  refine ⟨ζ₁ * ζ₂, a₂, b₂, by rw [mul_pow, hζ₁, hζ₂, one_mul], ?_⟩
  simp only [Submonoid.coe_mul, conjTranspose_mul]
  calc (U : Matrix _ _ ℂ) * (V : Matrix _ _ ℂ) * pauliString a b *
        ((V : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)ᴴ)
      = (U : Matrix _ _ ℂ) * ((V : Matrix _ _ ℂ) * pauliString a b * (V : Matrix _ _ ℂ)ᴴ) *
          (U : Matrix _ _ ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = ζ₁ • ((U : Matrix _ _ ℂ) * pauliString a₁ b₁ * (U : Matrix _ _ ℂ)ᴴ) := by
        rw [h1, Matrix.mul_smul, Matrix.smul_mul]
    _ = (ζ₁ * ζ₂) • pauliString a₂ b₂ := by rw [h2, smul_smul]

theorem IsCliffordUnitary.inv {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordUnitary U) : IsCliffordUnitary U⁻¹ := by
  have hU' := isCliffordUnitary_iff.mp hU
  choose ζ a' b' hζ hconj using hU'
  let f : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) :=
    fun p => (a' p.1 p.2, b' p.1 p.2)
  have hinj : Function.Injective f := by
    intro p₁ p₂ hf
    have ha : a' p₁.1 p₁.2 = a' p₂.1 p₂.2 := congrArg Prod.fst hf
    have hb : b' p₁.1 p₁.2 = b' p₂.1 p₂.2 := congrArg Prod.snd hf
    have h1 := hconj p₁.1 p₁.2
    have h2 := hconj p₂.1 p₂.2
    rw [ha, hb] at h1
    have hζ1 : ζ p₁.1 p₁.2 ≠ 0 := by
      intro h0; have := hζ p₁.1 p₁.2; rw [h0, zero_pow (by decide)] at this; exact zero_ne_one this
    have hζ2 : ζ p₂.1 p₂.2 ≠ 0 := by
      intro h0; have := hζ p₂.1 p₂.2; rw [h0, zero_pow (by decide)] at this; exact zero_ne_one this
    have heq : (U : Matrix _ _ ℂ) * pauliString p₁.1 p₁.2 * (U : Matrix _ _ ℂ)ᴴ =
        (ζ p₁.1 p₁.2 * (ζ p₂.1 p₂.2)⁻¹) •
          ((U : Matrix _ _ ℂ) * pauliString p₂.1 p₂.2 * (U : Matrix _ _ ℂ)ᴴ) := by
      rw [h1, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hζ2, mul_one]
    have hP : (1 : ℂ) • pauliString p₁.1 p₁.2 =
        (ζ p₁.1 p₁.2 * (ζ p₂.1 p₂.2)⁻¹) • pauliString p₂.1 p₂.2 := by
      rw [one_smul]
      calc pauliString p₁.1 p₁.2
          = (U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * pauliString p₁.1 p₁.2 *
              (U : Matrix _ _ ℂ)ᴴ) * (U : Matrix _ _ ℂ) := by
            simp only [Matrix.mul_assoc, unitary_conjTranspose_mul' U, Matrix.mul_one]
            rw [← Matrix.mul_assoc, unitary_conjTranspose_mul' U, Matrix.one_mul]
        _ = (ζ p₁.1 p₁.2 * (ζ p₂.1 p₂.2)⁻¹) •
              ((U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * pauliString p₂.1 p₂.2 *
                (U : Matrix _ _ ℂ)ᴴ) * (U : Matrix _ _ ℂ)) := by
            rw [heq, Matrix.mul_smul, Matrix.smul_mul]
        _ = (ζ p₁.1 p₁.2 * (ζ p₂.1 p₂.2)⁻¹) • pauliString p₂.1 p₂.2 := by
            congr 1
            simp only [Matrix.mul_assoc, unitary_conjTranspose_mul' U, Matrix.mul_one]
            rw [← Matrix.mul_assoc, unitary_conjTranspose_mul' U, Matrix.one_mul]
    rcases pauliString_smul_eq_iff one_ne_zero hP with ⟨h1, h2, _⟩
    exact Prod.ext h1 h2
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  rw [isCliffordUnitary_iff]
  intro a b
  rcases hsurj (a, b) with ⟨⟨a₀, b₀⟩, hfab⟩
  have ha : a' a₀ b₀ = a := congrArg Prod.fst hfab
  have hb : b' a₀ b₀ = b := congrArg Prod.snd hfab
  have hζ0 : ζ a₀ b₀ ≠ 0 := by
    intro h0; have := hζ a₀ b₀; rw [h0, zero_pow (by decide)] at this; exact zero_ne_one this
  refine ⟨(ζ a₀ b₀)⁻¹, a₀, b₀, by rw [inv_pow, hζ a₀ b₀, inv_one], ?_⟩
  have hUinv : ((U⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ :=
    unitary_coe_inv U
  rw [hUinv, conjTranspose_conjTranspose]
  have hc := hconj a₀ b₀
  rw [ha, hb] at hc
  calc (U : Matrix _ _ ℂ)ᴴ * pauliString a b * (U : Matrix _ _ ℂ)
      = (ζ a₀ b₀)⁻¹ • ((U : Matrix _ _ ℂ)ᴴ * (ζ a₀ b₀ • pauliString a b) *
          (U : Matrix _ _ ℂ)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hζ0, one_smul]
    _ = (ζ a₀ b₀)⁻¹ • ((U : Matrix _ _ ℂ)ᴴ *
          ((U : Matrix _ _ ℂ) * pauliString a₀ b₀ * (U : Matrix _ _ ℂ)ᴴ) *
          (U : Matrix _ _ ℂ)) := by rw [← hc]
    _ = (ζ a₀ b₀)⁻¹ • pauliString a₀ b₀ := by
        congr 1
        simp only [Matrix.mul_assoc, unitary_conjTranspose_mul' U, Matrix.mul_one]
        rw [← Matrix.mul_assoc, unitary_conjTranspose_mul' U, Matrix.one_mul]

/-! ### Partial Hadamard symplectic matrices and symplectic factorization -/

/-- Diagonal `(n × n)` binary indicator matrix of a subset `S : Finset (Fin n)`. -/
def diagBool {n : ℕ} (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.diagonal fun i => if i ∈ S then 1 else 0

private theorem diagBool_transpose {n : ℕ} (S : Finset (Fin n)) :
    (diagBool S)ᵀ = diagBool S := by
  simp [diagBool]

private theorem diagBool_mul_self {n : ℕ} (S : Finset (Fin n)) :
    diagBool S * diagBool S = diagBool S := by
  rw [diagBool, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; by_cases hi : i ∈ S <;> simp [hi]

private theorem diagBool_mul_compl {n : ℕ} (S : Finset (Fin n)) :
    diagBool S * diagBool Sᶜ = 0 := by
  rw [diagBool, diagBool, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [hi]
  · simp [hij]

private theorem diagBool_compl_mul {n : ℕ} (S : Finset (Fin n)) :
    diagBool Sᶜ * diagBool S = 0 := by
  rw [diagBool, diagBool, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [hi]
  · simp [hij]

private theorem diagBool_add_compl {n : ℕ} (S : Finset (Fin n)) :
    diagBool S + diagBool Sᶜ = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [diagBool, hi]
  · simp [diagBool, hij]

/-- Symplectic matrix of applying Hadamard on the qubits in `T : Finset (Fin n)`. -/
def partialHadamardSymp {n : ℕ} (T : Finset (Fin n)) :
    Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) :=
  fromBlocksFin (diagBool Tᶜ) (diagBool T) (diagBool T) (diagBool Tᶜ)

theorem partialHadamardSymp_mul_self {n : ℕ} (T : Finset (Fin n)) :
    partialHadamardSymp T * partialHadamardSymp T = 1 := by
  rw [partialHadamardSymp, fromBlocksFin_mul, diagBool_mul_self, diagBool_mul_self,
    diagBool_mul_compl, diagBool_compl_mul, add_zero, add_comm (diagBool Tᶜ), diagBool_add_compl,
    fromBlocksFin_one]

theorem isSymplectic_partialHadamardSymp {n : ℕ} (T : Finset (Fin n)) :
    IsSymplectic (partialHadamardSymp T) := by
  rw [partialHadamardSymp, isSymplectic_fromBlocksFin_iff, diagBool_transpose, diagBool_transpose,
    diagBool_mul_compl, diagBool_compl_mul, diagBool_mul_self, diagBool_mul_self,
    add_comm (diagBool Tᶜ), diagBool_add_compl]
  exact ⟨rfl, rfl, rfl⟩

/-- For any symplectic block matrix `[[A, B], [C, D]] ∈ Sp(2n, 𝔽₂)`, there exists a subset of
qubits `T` such that right-multiplying by `partialHadamardSymp T` makes the top-right block
`A * diagBool T + B * diagBool Tᶜ` invertible. -/
theorem exists_partialHadamard_topRight_invertible {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hM : IsSymplectic (fromBlocksFin A B C D)) :
    ∃ T : Finset (Fin n), IsUnit (A * diagBool T + B * diagBool Tᶜ).det := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let P : Finset (Fin n) → Prop := fun S =>
    LinearIndependent (ZMod 2) (fun j : S => fun i : Fin n => A i j.val)
  let valid : Finset (Finset (Fin n)) := Finset.univ.filter P
  have hne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact linearIndependent_empty_type
  rcases Finset.exists_max_image valid Finset.card hne with ⟨T, hTmem, hTmax⟩
  have hPT : P T := (Finset.mem_filter.mp hTmem).2
  refine ⟨T, ?_⟩
  let K : Matrix (Fin n) (Fin n) (ZMod 2) := A * diagBool T + B * diagBool Tᶜ
  have hinj : Function.Injective Kᵀ.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    change Kᵀ *ᵥ v = 0 at hv
    have hv' : diagBool T *ᵥ (Aᵀ *ᵥ v) + diagBool Tᶜ *ᵥ (Bᵀ *ᵥ v) = 0 := by
      have hkT : Kᵀ = diagBool T * Aᵀ + diagBool Tᶜ * Bᵀ := by
        dsimp only [K]
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          diagBool_transpose, diagBool_transpose]
      rw [hkT, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
      exact hv
    have hK_T : ∀ j : Fin n, j ∈ T → (Aᵀ *ᵥ v) j = 0 := by
      intro j hj
      have hj0 := congrFun hv' j
      simp only [Pi.add_apply, Pi.zero_apply, diagBool, Matrix.mulVec_diagonal] at hj0
      simpa [hj] using hj0
    have hK_Tc : ∀ j : Fin n, j ∉ T → (Bᵀ *ᵥ v) j = 0 := by
      intro j hj
      have hj0 := congrFun hv' j
      simp only [Pi.add_apply, Pi.zero_apply, diagBool, Matrix.mulVec_diagonal] at hj0
      simpa [hj] using hj0
    -- Step 1: `Aᵀ *ᵥ v = 0` everywhere by maximality of `T`.
    have hAv : Aᵀ *ᵥ v = 0 := by
      funext j
      by_cases hj : j ∈ T
      · exact hK_T j hj
      · have hnotP : ¬ P (insert j T) := by
          intro hPin
          have hcard := hTmax (insert j T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPin⟩)
          rw [Finset.card_insert_of_notMem hj] at hcard
          omega
        rcases Fintype.not_linearIndependent_iff.mp hnotP with ⟨f, hsum, ⟨x, hfx⟩⟩
        have hfj : f ⟨j, Finset.mem_insert_self j T⟩ ≠ 0 := by
          intro hf0
          have hsumT : ∑ k : T, f ⟨k.val, Finset.mem_insert_of_mem k.2⟩ •
              (fun i : Fin n => A i k.val) = 0 := by
            rw [← hsum]
            symm
            let e : Option T ≃ ↑(insert j T) :=
              { toFun := fun o => match o with
                  | none => ⟨j, Finset.mem_insert_self j T⟩
                  | some k => ⟨k.val, Finset.mem_insert_of_mem k.2⟩
                invFun := fun y =>
                  if hy : y.val = j then none
                  else some ⟨y.val, (Finset.mem_insert.mp y.2).resolve_left hy⟩
                left_inv := fun o => by
                  cases o with
                  | none => simp
                  | some k =>
                    have hkj : k.val ≠ j := fun h => hj (h ▸ k.2)
                    simp [hkj]
                right_inv := fun y => by
                  by_cases hy : y.val = j
                  · ext; simp [hy]
                  · ext; simp [hy] }
            rw [← Equiv.sum_comp e, Fintype.sum_option]
            simp [e, hf0]
          have hzero := Fintype.linearIndependent_iff.mp hPT _ hsumT
          by_cases hxj : x.val = j
          · have hx_eq : x = ⟨j, Finset.mem_insert_self j T⟩ := Subtype.ext hxj
            rw [hx_eq] at hfx; exact hfx hf0
          · have hxT : x.val ∈ T := (Finset.mem_insert.mp x.2).resolve_left hxj
            exact hfx (hzero ⟨x.val, hxT⟩)
        have hfj1 : f ⟨j, Finset.mem_insert_self j T⟩ = 1 := by
          rcases zmod2_eq_zero_or_one (f ⟨j, Finset.mem_insert_self j T⟩) with h0 | h1
          · exact absurd h0 hfj
          · exact h1
        have hcol : (fun i : Fin n => A i j) =
            ∑ k : T, f ⟨k.val, Finset.mem_insert_of_mem k.2⟩ • (fun i : Fin n => A i k.val) := by
          let e : Option T ≃ ↑(insert j T) :=
            { toFun := fun o => match o with
                | none => ⟨j, Finset.mem_insert_self j T⟩
                | some k => ⟨k.val, Finset.mem_insert_of_mem k.2⟩
              invFun := fun y =>
                if hy : y.val = j then none
                else some ⟨y.val, (Finset.mem_insert.mp y.2).resolve_left hy⟩
              left_inv := fun o => by
                cases o with
                | none => simp
                | some k =>
                  have hkj : k.val ≠ j := fun h => hj (h ▸ k.2)
                  simp [hkj]
              right_inv := fun y => by
                by_cases hy : y.val = j
                · ext; simp [hy]
                · ext; simp [hy] }
          rw [← Equiv.sum_comp e, Fintype.sum_option] at hsum
          simp only [e, Equiv.coe_fn_mk, hfj1, one_smul] at hsum
          funext i
          have hi := congrFun hsum i
          simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul] at hi ⊢
          let s := ∑ k : T, f ⟨k.val, Finset.mem_insert_of_mem k.2⟩ * A i k.val
          change A i j = s
          calc A i j = A i j + s + s := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = s := by rw [hi, zero_add]
        change ∑ i : Fin n, A i j * v i = 0
        have hcol' : ∀ i, A i j =
            ∑ k : T, f ⟨k.val, Finset.mem_insert_of_mem k.2⟩ * A i k.val := fun i => by
          simpa [Finset.sum_apply] using congrFun hcol i
        simp_rw [hcol', Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro k _
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hk0 : ∑ i : Fin n, A i k.val * v i = 0 := hK_T k.val k.2
        rw [hk0, mul_zero]
    -- Step 2: `w := Bᵀ *ᵥ v` is supported on `T` and satisfies `A *ᵥ w = 0`, so `w = 0`.
    have hBv : Bᵀ *ᵥ v = 0 := by
      let w : Fin n → ZMod 2 := Bᵀ *ᵥ v
      have hAw : A *ᵥ w = 0 := by
        change A *ᵥ (Bᵀ *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, hM.right_block_rels.1, ← Matrix.mulVec_mulVec, hAv,
          Matrix.mulVec_zero]
      have hlin : ∑ k : T, w k.val • (fun i : Fin n => A i k.val) = 0 := by
        funext i
        have hi := congrFun hAw i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        rw [Finset.sum_apply, Pi.zero_apply, ← hi]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_coe_sort T (fun j => w j * A i j)]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        · intro k _ hk; simp [w, hK_Tc k hk]
      have hwT := Fintype.linearIndependent_iff.mp hPT _ hlin
      funext j
      by_cases hj : j ∈ T
      · exact hwT ⟨j, hj⟩
      · exact hK_Tc j hj
    -- Step 3: `D * Aᵀ + C * Bᵀ = 1` gives `v = 0`.
    have hrel : D * Aᵀ + C * Bᵀ = 1 := by
      have ht := congrArg Matrix.transpose hM.right_block_rels.2.2
      simpa [Matrix.transpose_add, Matrix.transpose_mul] using ht
    calc v = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (D * Aᵀ + C * Bᵀ) *ᵥ v := by rw [hrel]
      _ = D *ᵥ (Aᵀ *ᵥ v) + C *ᵥ (Bᵀ *ᵥ v) := by
          rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hAv, hBv, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hsurj : Function.Surjective Kᵀ.mulVecLin := Finite.injective_iff_surjective.mp hinj
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := LinearEquiv.ofBijective Kᵀ.mulVecLin
    ⟨hinj, hsurj⟩
  have hmul : Kᵀ * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => e.apply_symm_apply v
  have hdet : Kᵀ.det * (LinearMap.toMatrix' e.symm.toLinearMap).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  rw [Matrix.det_transpose] at hdet
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

/-- Every symplectic matrix `M ∈ Sp(2n, 𝔽₂)` factors as
`M = diag(L, L⁻ᵀ) * [[I, 0], [Γ₁, I]] * Ω * [[I, 0], [Γ₂, I]] * H_T`
with `L ∈ GL(n, 𝔽₂)`, symmetric `Γ₁, Γ₂`, and partial Hadamard `H_T`. -/
theorem symplectic_factorization {n : ℕ} {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)}
    (hM : IsSymplectic M) :
    ∃ (L : GL (Fin n) (ZMod 2)) (Γ₁ Γ₂ : Matrix (Fin n) (Fin n) (ZMod 2)) (T : Finset (Fin n)),
      Γ₁ᵀ = Γ₁ ∧ Γ₂ᵀ = Γ₂ ∧
      M = fromBlocksFin L.val 0 0 L.invᵀ *
            fromBlocksFin 1 0 Γ₁ 1 *
            (swapBlocksGL n).val *
            fromBlocksFin 1 0 Γ₂ 1 *
            partialHadamardSymp T := by
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => M (Fin.castAdd n i) (Fin.castAdd n j)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => M (Fin.castAdd n i) (Fin.natAdd n j)
  let C : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => M (Fin.natAdd n i) (Fin.castAdd n j)
  let D : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => M (Fin.natAdd n i) (Fin.natAdd n j)
  have hM_eq : M = fromBlocksFin A B C D := eq_fromBlocksFin' M
  have hM_symp : IsSymplectic (fromBlocksFin A B C D) := hM_eq ▸ hM
  rcases exists_partialHadamard_topRight_invertible hM_symp with ⟨T, hB'_unit⟩
  let A' := A * diagBool Tᶜ + B * diagBool T
  let B' := A * diagBool T + B * diagBool Tᶜ
  let C' := C * diagBool Tᶜ + D * diagBool T
  let D' := C * diagBool T + D * diagBool Tᶜ
  have hM'_eq : M * partialHadamardSymp T = fromBlocksFin A' B' C' D' := by
    rw [hM_eq, partialHadamardSymp, fromBlocksFin_mul]
  have hM'_symp : IsSymplectic (fromBlocksFin A' B' C' D') := by
    rw [← hM'_eq]; exact hM.mul (isSymplectic_partialHadamardSymp T)
  let L : GL (Fin n) (ZMod 2) := ((Matrix.isUnit_iff_isUnit_det B').mpr hB'_unit).unit
  have hLval : L.val = B' := rfl
  let Γ₁ : Matrix (Fin n) (Fin n) (ZMod 2) := L.valᵀ * D'
  let Γ₂ : Matrix (Fin n) (Fin n) (ZMod 2) := L.inv * A'
  have hrelL := isSymplectic_fromBlocksFin_iff A' B' C' D' |>.mp hM'_symp
  have hrelR := hM'_symp.right_block_rels
  have hΓ₁_sym : Γ₁ᵀ = Γ₁ := by
    dsimp only [Γ₁, hLval]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact hrelL.2.1.symm
  have hΓ₂_sym : Γ₂ᵀ = Γ₂ := by
    dsimp only [Γ₂]
    have h1 : B' * A'ᵀ = A' * B'ᵀ := hrelR.1.symm
    calc (L.inv * A')ᵀ = A'ᵀ * L.invᵀ := Matrix.transpose_mul _ _
      _ = (L.inv * B') * A'ᵀ * L.invᵀ := by rw [← hLval, L.inv_val, Matrix.one_mul]
      _ = L.inv * (B' * A'ᵀ) * L.invᵀ := by simp only [Matrix.mul_assoc]
      _ = L.inv * (A' * B'ᵀ) * L.invᵀ := by rw [h1]
      _ = L.inv * A' * (L.valᵀ * L.invᵀ) := by simp only [hLval, Matrix.mul_assoc]
      _ = L.inv * A' := by
          have ht : L.valᵀ * L.invᵀ = 1 := by
            rw [← Matrix.transpose_mul, L.inv_val, Matrix.transpose_one]
          rw [ht, Matrix.mul_one]
  have hC'_eq : L.invᵀ * Γ₁ * Γ₂ + L.invᵀ = C' := by
    have ht1 : L.invᵀ * L.valᵀ = 1 := by
      rw [← Matrix.transpose_mul, L.val_inv, Matrix.transpose_one]
    have hB'T_C' : B'ᵀ * C' = D'ᵀ * A' + 1 := by
      have h := congrArg Matrix.transpose hrelL.2.2
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one,
        Matrix.transpose_transpose] at h
      have hself : D'ᵀ * A' + D'ᵀ * A' = 0 := by ext i j; exact zmod2_add_self _
      calc B'ᵀ * C' = (D'ᵀ * A' + B'ᵀ * C') + D'ᵀ * A' := by
            rw [add_comm (D'ᵀ * A'), add_assoc, hself, add_zero]
        _ = 1 + D'ᵀ * A' := by rw [h]
        _ = D'ᵀ * A' + 1 := add_comm _ _
    have hL_C' : L.valᵀ * (L.invᵀ * Γ₁ * Γ₂ + L.invᵀ) = L.valᵀ * C' := by
      have ht2 : L.valᵀ * L.invᵀ = 1 := by
        rw [← Matrix.transpose_mul, L.inv_val, Matrix.transpose_one]
      rw [Matrix.mul_add, ht2, ← Matrix.mul_assoc L.valᵀ (L.invᵀ * Γ₁) Γ₂,
        ← Matrix.mul_assoc L.valᵀ L.invᵀ Γ₁, ht2, Matrix.one_mul]
      dsimp only [Γ₁, Γ₂]
      rw [hLval, hrelL.2.1, Matrix.mul_assoc D'ᵀ B' (L.inv * A'),
        ← Matrix.mul_assoc B' L.inv A', ← hLval, L.val_inv, Matrix.one_mul, hLval, hB'T_C']
    calc L.invᵀ * Γ₁ * Γ₂ + L.invᵀ
        = (L.invᵀ * L.valᵀ) * (L.invᵀ * Γ₁ * Γ₂ + L.invᵀ) := by rw [ht1, Matrix.one_mul]
      _ = L.invᵀ * (L.valᵀ * (L.invᵀ * Γ₁ * Γ₂ + L.invᵀ)) := by simp only [Matrix.mul_assoc]
      _ = L.invᵀ * (L.valᵀ * C') := by rw [hL_C']
      _ = C' := by rw [← Matrix.mul_assoc, ht1, Matrix.one_mul]
  have hM'_fac : fromBlocksFin A' B' C' D' =
      fromBlocksFin L.val 0 0 L.invᵀ *
        fromBlocksFin 1 0 Γ₁ 1 *
        (swapBlocksGL n).val *
        fromBlocksFin 1 0 Γ₂ 1 := by
    rw [swapBlocksGL_val, fromBlocksFin_mul, fromBlocksFin_mul, fromBlocksFin_mul]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h1 : L.val * Γ₂ = A' := by
      dsimp only [Γ₂]; rw [← Matrix.mul_assoc, L.val_inv, Matrix.one_mul]
    have h2 : L.invᵀ * Γ₁ = D' := by
      dsimp only [Γ₁]
      have ht : L.invᵀ * L.valᵀ = 1 := by
        rw [← Matrix.transpose_mul, L.val_inv, Matrix.transpose_one]
      rw [← Matrix.mul_assoc, ht, Matrix.one_mul]
    rw [h1, h2, hLval, add_comm (L.invᵀ : Matrix _ _ _), ← h2, hC'_eq]
  refine ⟨L, Γ₁, Γ₂, T, hΓ₁_sym, hΓ₂_sym, ?_⟩
  calc M = (M * partialHadamardSymp T) * partialHadamardSymp T := by
        rw [Matrix.mul_assoc, partialHadamardSymp_mul_self, Matrix.mul_one]
    _ = fromBlocksFin A' B' C' D' * partialHadamardSymp T := by rw [hM'_eq]
    _ = _ := by rw [hM'_fac]

/-! ### Symplectic action predicate `HasSymplecticAction` and elementary layers -/

/-- Pack `(a, b)` into a `2n`-bit `ZMod 2` column vector `[a; b]`. -/
def joinVec {n : ℕ} (a b : Fin n → Bool) : Fin (n + n) → ZMod 2 :=
  fun k => match finSumFinEquiv.symm k with
    | Sum.inl i => boolToZMod2 (a i)
    | Sum.inr i => boolToZMod2 (b i)

theorem joinVec_apply {n : ℕ} (a b : Fin n → Bool) (k : Fin (n + n)) :
    joinVec a b k = match finSumFinEquiv.symm k with
      | Sum.inl i => boolToZMod2 (a i)
      | Sum.inr i => boolToZMod2 (b i) := by rfl

/-- Left half of a `2n`-bit `ZMod 2` vector, decoded to `Fin n → Bool`. -/
def leftVec {n : ℕ} (v : Fin (n + n) → ZMod 2) : Fin n → Bool :=
  fun i => boolToZMod2.symm (v (finSumFinEquiv (Sum.inl i)))

/-- Right half of a `2n`-bit `ZMod 2` vector, decoded to `Fin n → Bool`. -/
def rightVec {n : ℕ} (v : Fin (n + n) → ZMod 2) : Fin n → Bool :=
  fun i => boolToZMod2.symm (v (finSumFinEquiv (Sum.inr i)))

theorem joinVec_leftVec_rightVec {n : ℕ} (v : Fin (n + n) → ZMod 2) :
    joinVec (leftVec v) (rightVec v) = v := by
  funext k
  simp only [joinVec, leftVec, rightVec]
  cases hk : finSumFinEquiv.symm k with
  | inl i =>
    have h : finSumFinEquiv (Sum.inl i) = k := (Equiv.symm_apply_eq finSumFinEquiv).mp hk |>.symm
    simp [h]
  | inr i =>
    have h : finSumFinEquiv (Sum.inr i) = k := (Equiv.symm_apply_eq finSumFinEquiv).mp hk |>.symm
    simp [h]

private theorem joinVec_add {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → Bool) :
    joinVec (a₁ + a₂) (b₁ + b₂) = joinVec a₁ b₁ + joinVec a₂ b₂ := by
  funext k
  simp only [joinVec, Pi.add_apply]
  cases finSumFinEquiv.symm k <;> simp [map_add]

private theorem joinVec_zero (n : ℕ) : joinVec (0 : Fin n → Bool) 0 = 0 := by
  funext k; simp only [joinVec, Pi.zero_apply]
  cases finSumFinEquiv.symm k <;> exact boolToZMod2_zero

theorem leftVec_fromBlocksFin_mulVec {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) (ZMod 2)) (a b : Fin n → Bool) :
    leftVec (fromBlocksFin A B C D *ᵥ joinVec a b) = applyBinMat A a + applyBinMat B b := by
  funext i; apply boolToZMod2.injective
  simp only [leftVec, boolToZMod2.apply_symm_apply, Pi.add_apply, map_add, applyBinMat_apply,
    Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [fromBlocksFin_apply, joinVec, vecToZMod2_apply, Equiv.symm_apply_apply]; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [fromBlocksFin_apply, joinVec, vecToZMod2_apply, Equiv.symm_apply_apply]; rfl

theorem rightVec_fromBlocksFin_mulVec {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) (ZMod 2)) (a b : Fin n → Bool) :
    rightVec (fromBlocksFin A B C D *ᵥ joinVec a b) = applyBinMat C a + applyBinMat D b := by
  funext i; apply boolToZMod2.injective
  simp only [rightVec, boolToZMod2.apply_symm_apply, Pi.add_apply, map_add, applyBinMat_apply,
    Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [fromBlocksFin_apply, joinVec, vecToZMod2_apply, Equiv.symm_apply_apply]; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [fromBlocksFin_apply, joinVec, vecToZMod2_apply, Equiv.symm_apply_apply]; rfl

/-- Unitary `U` has symplectic action `M` on Hermitian Pauli strings. -/
def HasSymplecticAction {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)) : Prop :=
  ∀ a b : Fin n → Bool,
    ∃ s : Bool,
      (U : Matrix _ _ ℂ) * hermPauli a b * (U : Matrix _ _ ℂ)ᴴ =
        (signVal s : ℂ) •
          hermPauli (leftVec (M *ᵥ joinVec a b)) (rightVec (M *ᵥ joinVec a b))

theorem HasSymplecticAction.isCliffordUnitary {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ}
    {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)} (h : HasSymplecticAction U M) :
    IsCliffordUnitary U := by
  rw [isCliffordUnitary_iff]
  intro a b
  rcases h a b with ⟨s, hs⟩
  let α : ℂ := if a ⬝ᵥ b then Complex.I else 1
  let a' := leftVec (M *ᵥ joinVec a b)
  let b' := rightVec (M *ᵥ joinVec a b)
  let β : ℂ := if a' ⬝ᵥ b' then Complex.I else 1
  have hα4 : α ^ 4 = 1 := by dsimp only [α]; split_ifs <;> norm_num [Complex.I_sq]
  have hβ4 : β ^ 4 = 1 := by dsimp only [β]; split_ifs <;> norm_num [Complex.I_sq]
  have hs4 : ((signVal s : ℂ)) ^ 4 = 1 := by cases s <;> norm_num
  have hαne : α ≠ 0 := by dsimp only [α]; split_ifs <;> simp
  refine ⟨α⁻¹ * (signVal s : ℂ) * β, a', b', ?_, ?_⟩
  · rw [mul_pow, mul_pow, inv_pow, hα4, inv_one, hs4, hβ4, one_mul, one_mul]
  · have hP : pauliString a b = α⁻¹ • hermPauli a b := by
      rw [hermPauli_eq_smul_pauliString, smul_smul, inv_mul_cancel₀ hαne, one_smul]
    rw [hP, Matrix.mul_smul, Matrix.smul_mul, hs, hermPauli_eq_smul_pauliString, smul_smul,
      smul_smul, mul_assoc]

theorem HasSymplecticAction.mul {n : ℕ} {U₁ U₂ : unitaryGroup (Fin n → Bool) ℂ}
    {M₁ M₂ : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)}
    (h₁ : HasSymplecticAction U₁ M₁) (h₂ : HasSymplecticAction U₂ M₂) :
    HasSymplecticAction (U₁ * U₂) (M₁ * M₂) := by
  intro a b
  rcases h₂ a b with ⟨s₂, hs₂⟩
  rcases h₁ (leftVec (M₂ *ᵥ joinVec a b)) (rightVec (M₂ *ᵥ joinVec a b)) with ⟨s₁, hs₁⟩
  refine ⟨s₂ + s₁, ?_⟩
  simp only [Submonoid.coe_mul, conjTranspose_mul]
  have hmul : (U₁ : Matrix _ _ ℂ) * (U₂ : Matrix _ _ ℂ) * hermPauli a b *
      ((U₂ : Matrix _ _ ℂ)ᴴ * (U₁ : Matrix _ _ ℂ)ᴴ) =
      (signVal s₂ : ℂ) • ((U₁ : Matrix _ _ ℂ) *
        hermPauli (leftVec (M₂ *ᵥ joinVec a b)) (rightVec (M₂ *ᵥ joinVec a b)) *
        (U₁ : Matrix _ _ ℂ)ᴴ) := by
    calc _ = (U₁ : Matrix _ _ ℂ) * ((U₂ : Matrix _ _ ℂ) * hermPauli a b * (U₂ : Matrix _ _ ℂ)ᴴ) *
              (U₁ : Matrix _ _ ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hs₂, Matrix.mul_smul, Matrix.smul_mul]
  rw [hmul, hs₁, smul_smul, joinVec_leftVec_rightVec, Matrix.mulVec_mulVec]
  congr 1
  change (signVal s₂ : ℂ) * signVal s₁ = signVal (s₂ ^^ s₁)
  exact_mod_cast (signVal_xor s₂ s₁).symm

/-- Checking `HasSymplecticAction` on all single-qubit generators `X_j` and `Z_j` suffices. -/
theorem hasSymplecticAction_of_generators {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2))
    (hX : ∀ j : Fin n, ∃ s : Bool,
      (U : Matrix _ _ ℂ) * pauliXBasis n j * (U : Matrix _ _ ℂ)ᴴ =
        (signVal s : ℂ) •
          hermPauli (leftVec (M *ᵥ joinVec (Pi.single j true) 0))
            (rightVec (M *ᵥ joinVec (Pi.single j true) 0)))
    (hZ : ∀ j : Fin n, ∃ s : Bool,
      (U : Matrix _ _ ℂ) * pauliZBasis n j * (U : Matrix _ _ ℂ)ᴴ =
        (signVal s : ℂ) •
          hermPauli (leftVec (M *ᵥ joinVec 0 (Pi.single j true)))
            (rightVec (M *ᵥ joinVec 0 (Pi.single j true)))) :
    HasSymplecticAction U M := by
  -- First show `U * pauliString a b * Uᴴ = c • pauliString a' b'` for some nonzero `c : ℂ`.
  have hmul_step : ∀ (a₁ b₁ a₂ b₂ : Fin n → Bool),
      (∃ c₁ : ℂ, c₁ ≠ 0 ∧ (U : Matrix _ _ ℂ) * pauliString a₁ b₁ * (U : Matrix _ _ ℂ)ᴴ =
        c₁ • pauliString (leftVec (M *ᵥ joinVec a₁ b₁)) (rightVec (M *ᵥ joinVec a₁ b₁))) →
      (∃ c₂ : ℂ, c₂ ≠ 0 ∧ (U : Matrix _ _ ℂ) * pauliString a₂ b₂ * (U : Matrix _ _ ℂ)ᴴ =
        c₂ • pauliString (leftVec (M *ᵥ joinVec a₂ b₂)) (rightVec (M *ᵥ joinVec a₂ b₂))) →
      ∃ c : ℂ, c ≠ 0 ∧ (U : Matrix _ _ ℂ) * pauliString (a₁ + a₂) (b₁ + b₂) * (U : Matrix _ _ ℂ)ᴴ =
        c • pauliString (leftVec (M *ᵥ joinVec (a₁ + a₂) (b₁ + b₂)))
          (rightVec (M *ᵥ joinVec (a₁ + a₂) (b₁ + b₂))) := by
    rintro a₁ b₁ a₂ b₂ ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
    let s1 : ℂ := signVal (b₁ ⬝ᵥ a₂)
    have hs1 : s1 ≠ 0 := by dsimp only [s1]; cases b₁ ⬝ᵥ a₂ <;> simp
    let a₁' := leftVec (M *ᵥ joinVec a₁ b₁)
    let b₁' := rightVec (M *ᵥ joinVec a₁ b₁)
    let a₂' := leftVec (M *ᵥ joinVec a₂ b₂)
    let b₂' := rightVec (M *ᵥ joinVec a₂ b₂)
    let s2 : ℂ := signVal (b₁' ⬝ᵥ a₂')
    have hs2 : s2 ≠ 0 := by dsimp only [s2]; cases b₁' ⬝ᵥ a₂' <;> simp
    have hL : leftVec (M *ᵥ joinVec (a₁ + a₂) (b₁ + b₂)) = a₁' + a₂' := by
      funext i; apply boolToZMod2.injective
      simp [a₁', a₂', leftVec, joinVec_add, Matrix.mulVec_add, Pi.add_apply, map_add]
    have hR : rightVec (M *ᵥ joinVec (a₁ + a₂) (b₁ + b₂)) = b₁' + b₂' := by
      funext i; apply boolToZMod2.injective
      simp [b₁', b₂', rightVec, joinVec_add, Matrix.mulVec_add, Pi.add_apply, map_add]
    refine ⟨s1⁻¹ * (c₁ * c₂) * s2,
      mul_ne_zero (mul_ne_zero (inv_ne_zero hs1) (mul_ne_zero hc₁ hc₂)) hs2, ?_⟩
    have hprod : pauliString (a₁ + a₂) (b₁ + b₂) =
        s1⁻¹ • (pauliString a₁ b₁ * pauliString a₂ b₂) := by
      rw [pauliString_mul, smul_smul, inv_mul_cancel₀ hs1, one_smul]
    rw [hprod, Matrix.mul_smul, Matrix.smul_mul, hL, hR]
    calc s1⁻¹ • ((U : Matrix _ _ ℂ) * (pauliString a₁ b₁ * pauliString a₂ b₂) * (U : Matrix _ _ ℂ)ᴴ)
        = s1⁻¹ • (((U : Matrix _ _ ℂ) * pauliString a₁ b₁ * (U : Matrix _ _ ℂ)ᴴ) *
            ((U : Matrix _ _ ℂ) * pauliString a₂ b₂ * (U : Matrix _ _ ℂ)ᴴ)) := by
          congr 1
          simp only [Matrix.mul_assoc]
          have hUU : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
              (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := unitary_conjTranspose_mul' U
          rw [← Matrix.mul_assoc ((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ)
            (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), hUU, Matrix.one_mul]
      _ = s1⁻¹ • ((c₁ • pauliString a₁' b₁') * (c₂ • pauliString a₂' b₂')) := by rw [h1, h2]
      _ = (s1⁻¹ * (c₁ * c₂) * s2) • pauliString (a₁' + a₂') (b₁' + b₂') := by
          rw [Matrix.smul_mul, Matrix.mul_smul, pauliString_mul, smul_smul, smul_smul, smul_smul]
          congr 1; ring
  have h0 : ∃ c : ℂ, c ≠ 0 ∧ (U : Matrix _ _ ℂ) * pauliString (0 : Fin n → Bool) 0 *
      (U : Matrix _ _ ℂ)ᴴ =
      c • pauliString (leftVec (M *ᵥ joinVec 0 0)) (rightVec (M *ᵥ joinVec 0 0)) := by
    refine ⟨1, one_ne_zero, ?_⟩
    have hL : leftVec (M *ᵥ joinVec (0 : Fin n → Bool) 0) = 0 := by
      funext i; simp [leftVec, joinVec_zero]; rfl
    have hR : rightVec (M *ᵥ joinVec (0 : Fin n → Bool) 0) = 0 := by
      funext i; simp [rightVec, joinVec_zero]; rfl
    rw [hL, hR, pauliString_zero, one_smul, Matrix.mul_one, unitary_mul_conjTranspose' U]
  have hXall : ∀ a : Fin n → Bool, ∃ c : ℂ, c ≠ 0 ∧
      (U : Matrix _ _ ℂ) * pauliString a 0 * (U : Matrix _ _ ℂ)ᴴ =
        c • pauliString (leftVec (M *ᵥ joinVec a 0)) (rightVec (M *ᵥ joinVec a 0)) := by
    intro a
    have haux : ∀ S : Finset (Fin n), ∃ c : ℂ, c ≠ 0 ∧
        (U : Matrix _ _ ℂ) * pauliString (fun j => decide (j ∈ S)) 0 * (U : Matrix _ _ ℂ)ᴴ =
          c • pauliString (leftVec (M *ᵥ joinVec (fun j => decide (j ∈ S)) 0))
            (rightVec (M *ᵥ joinVec (fun j => decide (j ∈ S)) 0)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0' : (fun j : Fin n => decide (j ∈ (∅ : Finset (Fin n)))) = 0 := by
          funext _; simp; rfl
        rw [h0']; exact h0
      | insert j S hj ih =>
        have hadd : (fun k : Fin n => decide (k ∈ insert j S)) =
            Pi.single j true + fun k => decide (k ∈ S) := by
          funext k; by_cases hkj : k = j
          · subst hkj; simp only [Finset.mem_insert_self, decide_true, Pi.add_apply,
              Pi.single_eq_same, hj, decide_false]; rfl
          · simp [hkj]
        rw [hadd, show (0 : Fin n → Bool) = 0 + 0 from (add_zero 0).symm]
        refine hmul_step _ _ _ _ ?_ ih
        rcases hX j with ⟨s, hs⟩
        rw [pauliXBasis_eq_pauliString, hermPauli_eq_smul_pauliString, smul_smul] at hs
        refine ⟨_, mul_ne_zero (by cases s <;> simp) (by split_ifs <;> simp), hs⟩
    have ha : a = fun j => decide (j ∈ Finset.univ.filter fun k => a k = true) := by
      funext j; cases ha_j : a j <;> simp [ha_j]
    rw [ha]; exact haux _
  have hZall : ∀ b : Fin n → Bool, ∃ c : ℂ, c ≠ 0 ∧
      (U : Matrix _ _ ℂ) * pauliString 0 b * (U : Matrix _ _ ℂ)ᴴ =
        c • pauliString (leftVec (M *ᵥ joinVec 0 b)) (rightVec (M *ᵥ joinVec 0 b)) := by
    intro b
    have haux : ∀ S : Finset (Fin n), ∃ c : ℂ, c ≠ 0 ∧
        (U : Matrix _ _ ℂ) * pauliString 0 (fun j => decide (j ∈ S)) * (U : Matrix _ _ ℂ)ᴴ =
          c • pauliString (leftVec (M *ᵥ joinVec 0 (fun j => decide (j ∈ S))))
            (rightVec (M *ᵥ joinVec 0 (fun j => decide (j ∈ S)))) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0' : (fun j : Fin n => decide (j ∈ (∅ : Finset (Fin n)))) = 0 := by
          funext _; simp; rfl
        rw [h0']; exact h0
      | insert j S hj ih =>
        have hadd : (fun k : Fin n => decide (k ∈ insert j S)) =
            Pi.single j true + fun k => decide (k ∈ S) := by
          funext k; by_cases hkj : k = j
          · subst hkj; simp only [Finset.mem_insert_self, decide_true, Pi.add_apply,
              Pi.single_eq_same, hj, decide_false]; rfl
          · simp [hkj]
        rw [hadd, show (0 : Fin n → Bool) = 0 + 0 from (add_zero 0).symm]
        refine hmul_step _ _ _ _ ?_ ih
        rcases hZ j with ⟨s, hs⟩
        rw [pauliZBasis_eq_pauliString, hermPauli_eq_smul_pauliString, smul_smul] at hs
        refine ⟨_, mul_ne_zero (by cases s <;> simp) (by split_ifs <;> simp), hs⟩
    have hb : b = fun j => decide (j ∈ Finset.univ.filter fun k => b k = true) := by
      funext j; cases hb_j : b j <;> simp [hb_j]
    rw [hb]; exact haux _
  intro a b
  have hstep := hmul_step a 0 0 b (hXall a) (hZall b)
  rw [add_zero, zero_add] at hstep
  rcases hstep with ⟨c, _, hc⟩
  let α : ℂ := if a ⬝ᵥ b then Complex.I else 1
  let a' := leftVec (M *ᵥ joinVec a b)
  let b' := rightVec (M *ᵥ joinVec a b)
  let β : ℂ := if a' ⬝ᵥ b' then Complex.I else 1
  have hβne : β ≠ 0 := by dsimp only [β]; split_ifs <;> simp
  let γ : ℂ := α * c / β
  have h1 : (U : Matrix _ _ ℂ) * hermPauli a b * (U : Matrix _ _ ℂ)ᴴ = γ • hermPauli a' b' := by
    rw [hermPauli_eq_smul_pauliString, hermPauli_eq_smul_pauliString, Matrix.mul_smul,
      Matrix.smul_mul, hc, smul_smul, smul_smul]
    congr 1
    change α * c = γ * β
    dsimp only [γ]; rw [div_mul_cancel₀ _ hβne]
  have hsq : γ * γ = 1 := by
    let Um : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U
    have hmul : (Um * hermPauli a b * Umᴴ) * (Um * hermPauli a b * Umᴴ) = 1 := by
      calc Um * hermPauli a b * Umᴴ * (Um * hermPauli a b * Umᴴ)
          = Um * hermPauli a b * (Umᴴ * Um) * hermPauli a b * Umᴴ := by simp only [Matrix.mul_assoc]
        _ = Um * (hermPauli a b * hermPauli a b) * Umᴴ := by
            rw [unitary_conjTranspose_mul' U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hermPauli_mul_self, Matrix.mul_one, unitary_mul_conjTranspose' U]
    change Um * hermPauli a b * Umᴴ = γ • hermPauli a' b' at h1
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauli_mul_self] at hmul
    simpa using congrFun (congrFun hmul 0) 0
  have hγ : γ = 1 ∨ γ = -1 := by
    have hfac : (γ - 1) * (γ + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases hγ with hγ1 | hγm1
  · exact ⟨false, by simpa [hγ1] using h1⟩
  · exact ⟨true, by simpa [hγm1] using h1⟩

/-! ### Elementary Clifford layers and their symplectic actions -/

/-- Phase-gate layer applying `phaseS` on qubits with `d q = true`. -/
noncomputable def phaseLayer {n : ℕ} (d : Fin n → Bool) : Circuit n :=
  singleQubitLayer fun q => if d q then phaseS else 1

theorem isCommutingLayer_phaseLayer {n : ℕ} (d : Fin n → Bool) :
    IsCommutingLayer cliffordGateSet (phaseLayer d) :=
  isCommutingLayer_singleQubitLayer _ fun q => by
    by_cases h : d q <;> simp [h, phaseS_mem_singleQubitCliffordGroup]

/-- Partial Hadamard layer applying `Gate.hadamard` on qubits in `T`. -/
noncomputable def partialHadamardLayer {n : ℕ} (T : Finset (Fin n)) : Circuit n :=
  singleQubitLayer fun q => if q ∈ T then Gate.hadamard else 1

theorem isCommutingLayer_partialHadamardLayer {n : ℕ} (T : Finset (Fin n)) :
    IsCommutingLayer cliffordGateSet (partialHadamardLayer T) :=
  isCommutingLayer_singleQubitLayer _ fun q => by
    by_cases h : q ∈ T <;> simp [h, hadamard_mem_singleQubitCliffordGroup]

/-- Single-qubit Pauli layer applying `X^{u q} Z^{v q}` on each qubit `q`. -/
noncomputable def pauliLayer {n : ℕ} (u v : Fin n → Bool) : Circuit n :=
  singleQubitLayer fun q => (if u q then Gate.not else 1) * (if v q then Gate.pauliZ else 1)

theorem isCommutingLayer_pauliLayer {n : ℕ} (u v : Fin n → Bool) :
    IsCommutingLayer cliffordGateSet (pauliLayer u v) :=
  isCommutingLayer_singleQubitLayer _ fun q => by
    refine mul_mem ?_ ?_
    · by_cases h : u q <;> simp [h, not_mem_singleQubitCliffordGroup]
    · by_cases h : v q <;> simp [h, pauliZ_mem_singleQubitCliffordGroup]

theorem hasSymplecticAction_linearPermUnitary {n : ℕ} (L : GL (Fin n) (ZMod 2)) :
    HasSymplecticAction (linearPermUnitary L) (fromBlocksFin L.val 0 0 L.invᵀ) := by
  apply hasSymplecticAction_of_generators
  · intro j
    refine ⟨false, ?_⟩
    simp only [leftVec_fromBlocksFin_mulVec, rightVec_fromBlocksFin_mulVec, applyBinMat_zero,
      applyBinMat_zero_mat, add_zero]
    have hdot : applyBinMat L.val (Pi.single j true) ⬝ᵥ (0 : Fin n → Bool) = false := by
      rw [dotProduct_zero]; rfl
    rw [signVal_false, Complex.ofReal_one, one_smul, hermPauli_eq_pauliString_of_dot_false hdot]
    have hX : pauliXBasis n j = pauliXPow (Pi.single j true) := by
      simp [pauliXBasis_eq_pauliString, pauliString, pauliZPow_zero]
    have hX' : pauliString (applyBinMat L.val (Pi.single j true)) 0 =
        pauliXPow (applyBinMat L.val (Pi.single j true)) := by
      simp [pauliString, pauliZPow_zero]
    rw [hX, hX', linearPermUnitary_conj_pauliXPow]
  · intro j
    refine ⟨false, ?_⟩
    simp only [leftVec_fromBlocksFin_mulVec, rightVec_fromBlocksFin_mulVec, applyBinMat_zero,
      applyBinMat_zero_mat, add_zero, zero_add]
    have hdot : (0 : Fin n → Bool) ⬝ᵥ applyBinMat L.invᵀ (Pi.single j true) = false := by
      rw [zero_dotProduct]; rfl
    rw [signVal_false, Complex.ofReal_one, one_smul, hermPauli_eq_pauliString_of_dot_false hdot]
    have hZ : pauliZBasis n j = pauliZPow (Pi.single j true) := by
      simp [pauliZBasis_eq_pauliString, pauliString, pauliXPow_zero]
    have hZ' : pauliString 0 (applyBinMat L.invᵀ (Pi.single j true)) =
        pauliZPow (applyBinMat L.invᵀ (Pi.single j true)) := by
      simp [pauliString, pauliXPow_zero]
    rw [hZ, hZ', linearPermUnitary_conj_pauliZPow]

theorem hasSymplecticAction_czGraphLayer {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : Gᵀ = G) (hdiag : ∀ i, G i i = 0) :
    HasSymplecticAction (czGraphLayer G).matrix (fromBlocksFin 1 0 G 1) := by
  apply hasSymplecticAction_of_generators
  · intro j
    refine ⟨false, ?_⟩
    simp only [leftVec_fromBlocksFin_mulVec, rightVec_fromBlocksFin_mulVec, applyBinMat_one,
      applyBinMat_zero, add_zero]
    have hGj : applyBinMat G (Pi.single j true) = fun k => boolToZMod2.symm (G j k) := by
      funext k; apply boolToZMod2.injective
      rw [applyBinMat_apply, boolToZMod2.apply_symm_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · have hsym' : G k j = G j k := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsym j) k
        simp [vecToZMod2_apply, hsym']
      · intro r _ hr; simp [vecToZMod2_apply, Pi.single_eq_of_ne hr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hGj]
    have hdot : Pi.single j true ⬝ᵥ (fun k => boolToZMod2.symm (G j k)) = false := by
      rw [dotProduct, Finset.sum_eq_single j]
      · simp [Pi.single_eq_same, hdiag j]; rfl
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [signVal_false, Complex.ofReal_one, one_smul, hermPauli_eq_pauliString_of_dot_false hdot]
    exact czGraphLayer_conj_pauliXBasis G hsym hdiag j
  · intro j
    refine ⟨false, ?_⟩
    simp only [leftVec_fromBlocksFin_mulVec, rightVec_fromBlocksFin_mulVec, applyBinMat_one,
      applyBinMat_zero, applyBinMat_zero_mat, add_zero, zero_add]
    have hdot : (0 : Fin n → Bool) ⬝ᵥ Pi.single j true = false := by rw [zero_dotProduct]; rfl
    rw [signVal_false, Complex.ofReal_one, one_smul, hermPauli_eq_pauliString_of_dot_false hdot,
      ← pauliZBasis_eq_pauliString]
    exact czGraphLayer_conj_pauliZBasis G j

theorem hasSymplecticAction_phaseLayer {n : ℕ} (d : Fin n → Bool) :
    HasSymplecticAction (phaseLayer d).matrix
      (fromBlocksFin 1 0 (Matrix.diagonal fun i => boolToZMod2 (d i)) 1) := by
  apply hasSymplecticAction_of_generators
  · intro j
    refine ⟨false, ?_⟩
    simp only [leftVec_fromBlocksFin_mulVec, rightVec_fromBlocksFin_mulVec, applyBinMat_one,
      applyBinMat_zero, add_zero, signVal_false, Complex.ofReal_one, one_smul]
    have hD : applyBinMat (Matrix.diagonal fun i => boolToZMod2 (d i)) (Pi.single j true) =
        if d j then Pi.single j true else 0 := by
      funext k; apply boolToZMod2.injective
      rw [applyBinMat_apply, Matrix.mulVec_diagonal]
      by_cases hkj : k = j
      · subst hkj; cases d k <;> simp [vecToZMod2_apply]
      · cases d j <;> simp [vecToZMod2_apply, Pi.single_eq_of_ne hkj]
    rw [hD, phaseLayer, pauliXBasis_eq_placeOne, singleQubitLayer_conj_placeOne]
    by_cases hdj : d j
    · simp only [hdj, ↓reduceIte, phaseS_conj_not]
      have hdot : Pi.single j true ⬝ᵥ Pi.single j true = true := by
        rw [dotProduct, Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same]; rfl
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hermPauli_eq_smul_pauliString, hdot, ite_eq_left rfl]
      have hpm : pauliString (Pi.single j true) (Pi.single j true) =
          ((placeOne (Gate.not * Gate.pauliZ) j).matrix : Matrix _ _ ℂ) := by
        have hmul : (placeOne (Gate.not * Gate.pauliZ) j).matrix =
            (placeOne Gate.not j).matrix * (placeOne Gate.pauliZ j).matrix :=
          (placeOne_matrix_mul Gate.not Gate.pauliZ j).symm
        rw [hmul, Submonoid.coe_mul, ← pauliXBasis_eq_placeOne, ← pauliZBasis_eq_placeOne,
          pauliXBasis_eq_pauliString, pauliZBasis_eq_pauliString, pauliString_mul, zero_dotProduct,
          add_zero, zero_add]
        have hs0 : signVal (0 : Bool) = 1 := signVal_false
        simp [hs0]
      rw [hpm]
      ext y x
      simp only [placeOne_matrix_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    · simp only [hdj, Bool.false_eq_true, ↓reduceIte, inv_one, one_mul, mul_one]
      have hdot : Pi.single j true ⬝ᵥ (0 : Fin n → Bool) = false := by rw [dotProduct_zero]; rfl
      rw [hermPauli_eq_pauliString_of_dot_false hdot, ← pauliXBasis_eq_pauliString,
        pauliXBasis_eq_placeOne]
  · intro j
    refine ⟨false, ?_⟩
    simp only [leftVec_fromBlocksFin_mulVec, rightVec_fromBlocksFin_mulVec, applyBinMat_one,
      applyBinMat_zero, applyBinMat_zero_mat, add_zero, zero_add, signVal_false, Complex.ofReal_one,
      one_smul]
    have hdot : (0 : Fin n → Bool) ⬝ᵥ Pi.single j true = false := by rw [zero_dotProduct]; rfl
    rw [hermPauli_eq_pauliString_of_dot_false hdot, ← pauliZBasis_eq_pauliString, phaseLayer,
      pauliZBasis_eq_placeOne, singleQubitLayer_conj_placeOne]
    by_cases hdj : d j
    · simp [hdj, phaseS_conj_pauliZ]
    · simp [hdj]

theorem hasSymplecticAction_partialHadamardLayer {n : ℕ} (T : Finset (Fin n)) :
    HasSymplecticAction (partialHadamardLayer T).matrix (partialHadamardSymp T) := by
  apply hasSymplecticAction_of_generators
  · intro j
    refine ⟨false, ?_⟩
    rw [partialHadamardSymp, leftVec_fromBlocksFin_mulVec, rightVec_fromBlocksFin_mulVec,
      applyBinMat_zero, applyBinMat_zero, add_zero, add_zero, signVal_false, Complex.ofReal_one,
      one_smul, partialHadamardLayer, pauliXBasis_eq_placeOne, singleQubitLayer_conj_placeOne]
    have hTc : applyBinMat (diagBool Tᶜ) (Pi.single j true) =
        if j ∈ T then 0 else Pi.single j true := by
      funext k; apply boolToZMod2.injective
      rw [applyBinMat_apply, diagBool, Matrix.mulVec_diagonal]
      by_cases hkj : k = j
      · subst hkj; by_cases hj : k ∈ T <;> simp [vecToZMod2_apply, hj]
      · by_cases hj : j ∈ T <;> simp [vecToZMod2_apply, Pi.single_eq_of_ne hkj, hj]
    have hT : applyBinMat (diagBool T) (Pi.single j true) =
        if j ∈ T then Pi.single j true else 0 := by
      funext k; apply boolToZMod2.injective
      rw [applyBinMat_apply, diagBool, Matrix.mulVec_diagonal]
      by_cases hkj : k = j
      · subst hkj; by_cases hj : k ∈ T <;> simp [vecToZMod2_apply, hj]
      · by_cases hj : j ∈ T <;> simp [vecToZMod2_apply, Pi.single_eq_of_ne hkj, hj]
    rw [hTc, hT]
    by_cases hj : j ∈ T
    · simp only [hj, ↓reduceIte, hadamard_conj_not]
      have hdot : (0 : Fin n → Bool) ⬝ᵥ Pi.single j true = false := by rw [zero_dotProduct]; rfl
      rw [hermPauli_eq_pauliString_of_dot_false hdot, ← pauliZBasis_eq_pauliString,
        pauliZBasis_eq_placeOne]
    · simp only [hj, ↓reduceIte, inv_one, one_mul, mul_one]
      have hdot : Pi.single j true ⬝ᵥ (0 : Fin n → Bool) = false := by rw [dotProduct_zero]; rfl
      rw [hermPauli_eq_pauliString_of_dot_false hdot, ← pauliXBasis_eq_pauliString,
        pauliXBasis_eq_placeOne]
  · intro j
    refine ⟨false, ?_⟩
    rw [partialHadamardSymp, leftVec_fromBlocksFin_mulVec, rightVec_fromBlocksFin_mulVec,
      applyBinMat_zero, applyBinMat_zero, zero_add, zero_add, signVal_false, Complex.ofReal_one,
      one_smul, partialHadamardLayer, pauliZBasis_eq_placeOne, singleQubitLayer_conj_placeOne]
    have hTc : applyBinMat (diagBool Tᶜ) (Pi.single j true) =
        if j ∈ T then 0 else Pi.single j true := by
      funext k; apply boolToZMod2.injective
      rw [applyBinMat_apply, diagBool, Matrix.mulVec_diagonal]
      by_cases hkj : k = j
      · subst hkj; by_cases hj : k ∈ T <;> simp [vecToZMod2_apply, hj]
      · by_cases hj : j ∈ T <;> simp [vecToZMod2_apply, Pi.single_eq_of_ne hkj, hj]
    have hT : applyBinMat (diagBool T) (Pi.single j true) =
        if j ∈ T then Pi.single j true else 0 := by
      funext k; apply boolToZMod2.injective
      rw [applyBinMat_apply, diagBool, Matrix.mulVec_diagonal]
      by_cases hkj : k = j
      · subst hkj; by_cases hj : k ∈ T <;> simp [vecToZMod2_apply, hj]
      · by_cases hj : j ∈ T <;> simp [vecToZMod2_apply, Pi.single_eq_of_ne hkj, hj]
    rw [hTc, hT]
    by_cases hj : j ∈ T
    · simp only [hj, ↓reduceIte, hadamard_conj_pauliZ]
      have hdot : Pi.single j true ⬝ᵥ (0 : Fin n → Bool) = false := by rw [dotProduct_zero]; rfl
      rw [hermPauli_eq_pauliString_of_dot_false hdot, ← pauliXBasis_eq_pauliString,
        pauliXBasis_eq_placeOne]
    · simp only [hj, ↓reduceIte, inv_one, one_mul, mul_one]
      have hdot : (0 : Fin n → Bool) ⬝ᵥ Pi.single j true = false := by rw [zero_dotProduct]; rfl
      rw [hermPauli_eq_pauliString_of_dot_false hdot, ← pauliZBasis_eq_pauliString,
        pauliZBasis_eq_placeOne]

private theorem gate_not_inv_eq : (Gate.not : Gate 1)⁻¹ = Gate.not := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext; ext y x
  have hsum : ∀ g : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, g z) = g (fun _ => false) + g (fun _ => true) := by
    intro g; rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    congr 1
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply,
    Gate.not_apply, hsum]
  have hyx : ∀ p q : Fin 1 → Bool, (p = q) ↔ p 0 = q 0 := by
    intro p q; constructor
    · intro h; subst h; rfl
    · intro h; funext i; fin_cases i; exact h
  simp only [hyx]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

private theorem gate_pauliZ_inv_eq : (Gate.pauliZ : Gate 1)⁻¹ = Gate.pauliZ := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext; ext y x
  have hsum : ∀ g : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, g z) = g (fun _ => false) + g (fun _ => true) := by
    intro g; rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    congr 1
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply,
    Gate.pauliZ_apply, hsum]
  have hyx : ∀ p q : Fin 1 → Bool, (p = q) ↔ p 0 = q 0 := by
    intro p q; constructor
    · intro h; subst h; rfl
    · intro h; funext i; fin_cases i; exact h
  simp only [hyx]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

private theorem pauliLayer_conj_pauliXBasis {n : ℕ} (u v : Fin n → Bool) (j : Fin n) :
    ((pauliLayer u v).matrix : Matrix _ _ ℂ) * pauliXBasis n j *
      ((pauliLayer u v).matrix : Matrix _ _ ℂ)ᴴ =
      (signVal (v j) : ℂ) • pauliXBasis n j := by
  rw [pauliLayer, pauliXBasis_eq_placeOne, singleQubitLayer_conj_placeOne]
  have h1q : ∀ (a b : Bool),
      (((if a then Gate.not else 1) * (if b then Gate.pauliZ else 1) * Gate.not *
        ((if a then Gate.not else 1) * (if b then Gate.pauliZ else 1))⁻¹ : Gate 1) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (signVal b : ℂ) • (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    intro a b
    have hsum : ∀ g : (Fin 1 → Bool) → ℂ,
        (∑ z : Fin 1 → Bool, g z) = g (fun _ => false) + g (fun _ => true) := by
      intro g; rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
      congr 1
    have hyx : ∀ p q : Fin 1 → Bool, (p = fun _ => !q 0) ↔ p 0 = !q 0 := by
      intro p q; constructor
      · intro h; subst h; rfl
      · intro h; funext i; fin_cases i; exact h
    ext y x
    cases a <;> cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, inv_one, _root_.mul_inv_rev,
        gate_not_inv_eq, gate_pauliZ_inv_eq, Submonoid.coe_mul, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, Gate.not_apply, Gate.pauliZ_apply, hsum, hyx] <;>
      cases hy : y 0 <;> cases hx : x 0 <;> simp
  ext y x
  simp only [placeOne_matrix_apply, Matrix.smul_apply, smul_eq_mul, h1q (u j) (v j)]
  split_ifs <;> simp

private theorem pauliLayer_conj_pauliZBasis {n : ℕ} (u v : Fin n → Bool) (j : Fin n) :
    ((pauliLayer u v).matrix : Matrix _ _ ℂ) * pauliZBasis n j *
      ((pauliLayer u v).matrix : Matrix _ _ ℂ)ᴴ =
      (signVal (u j) : ℂ) • pauliZBasis n j := by
  rw [pauliLayer, pauliZBasis_eq_placeOne, singleQubitLayer_conj_placeOne]
  have h1q : ∀ (a b : Bool),
      (((if a then Gate.not else 1) * (if b then Gate.pauliZ else 1) * Gate.pauliZ *
        ((if a then Gate.not else 1) * (if b then Gate.pauliZ else 1))⁻¹ : Gate 1) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (signVal a : ℂ) • (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    intro a b
    have hsum : ∀ g : (Fin 1 → Bool) → ℂ,
        (∑ z : Fin 1 → Bool, g z) = g (fun _ => false) + g (fun _ => true) := by
      intro g; rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
      congr 1
    have hyx : ∀ p q : Fin 1 → Bool, (p = fun _ => !q 0) ↔ p 0 = !q 0 := by
      intro p q; constructor
      · intro h; subst h; rfl
      · intro h; funext i; fin_cases i; exact h
    ext y x
    cases a <;> cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, inv_one, _root_.mul_inv_rev,
        gate_not_inv_eq, gate_pauliZ_inv_eq, Submonoid.coe_mul, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, Gate.not_apply, Gate.pauliZ_apply, hsum, hyx] <;>
      cases hy : y 0 <;> cases hx : x 0 <;> simp
  ext y x
  simp only [placeOne_matrix_apply, Matrix.smul_apply, smul_eq_mul, h1q (u j) (v j)]
  split_ifs <;> simp

theorem hasSymplecticAction_pauliLayer {n : ℕ} (u v : Fin n → Bool) :
    HasSymplecticAction (pauliLayer u v).matrix 1 := by
  apply hasSymplecticAction_of_generators
  · intro j
    refine ⟨v j, ?_⟩
    have hL : leftVec ((1 : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)) *ᵥ
        joinVec (Pi.single j true) 0) = Pi.single j true := by
      rw [Matrix.one_mulVec]; funext k
      simp only [leftVec, joinVec, Equiv.symm_apply_apply, boolToZMod2.symm_apply_apply]
    have hR : rightVec ((1 : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)) *ᵥ
        joinVec (Pi.single j true) 0) = 0 := by
      rw [Matrix.one_mulVec]; funext k
      simp only [rightVec, joinVec, Equiv.symm_apply_apply, Pi.zero_apply]
      exact boolToZMod2.symm_apply_apply _
    have hdot : Pi.single j true ⬝ᵥ (0 : Fin n → Bool) = false := by rw [dotProduct_zero]; rfl
    rw [hL, hR, hermPauli_eq_pauliString_of_dot_false hdot, ← pauliXBasis_eq_pauliString]
    exact pauliLayer_conj_pauliXBasis u v j
  · intro j
    refine ⟨u j, ?_⟩
    have hL : leftVec ((1 : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)) *ᵥ
        joinVec 0 (Pi.single j true)) = 0 := by
      rw [Matrix.one_mulVec]; funext k
      simp only [leftVec, joinVec, Equiv.symm_apply_apply, Pi.zero_apply]
      exact boolToZMod2.symm_apply_apply _
    have hR : rightVec ((1 : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)) *ᵥ
        joinVec 0 (Pi.single j true)) = Pi.single j true := by
      rw [Matrix.one_mulVec]; funext k
      simp only [rightVec, joinVec, Equiv.symm_apply_apply, boolToZMod2.symm_apply_apply]
    have hdot : (0 : Fin n → Bool) ⬝ᵥ Pi.single j true = false := by rw [zero_dotProduct]; rfl
    rw [hL, hR, hermPauli_eq_pauliString_of_dot_false hdot, ← pauliZBasis_eq_pauliString]
    exact pauliLayer_conj_pauliZBasis u v j

/-! ### Realizing any `(M, r, s)` as a `CNOT - CZ - 𝒮 - CZ - 𝒮` Clifford unitary -/

/-- Given any symplectic matrix `M ∈ Sp(2n, 𝔽₂)` and sign vectors `r, s : Fin n → Bool`, there
exist `L ∈ GL(n, 𝔽₂)`, symmetric zero-diagonal `G₁, G₂`, and single-qubit Clifford layers
`S_mid, S_right` such that `W = CNOT(L) * CZ(G₁) * S_mid * CZ(G₂) * S_right` is Clifford and
matches the exact Pauli conjugation action specified by `(M, r, s)`. -/
theorem exists_clifford_of_symplectic {n : ℕ}
    {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)} (hM : IsSymplectic M)
    (r s : Fin n → Bool) :
    ∃ (L : GL (Fin n) (ZMod 2)) (G₁ G₂ : Matrix (Fin n) (Fin n) (ZMod 2))
      (Smid Sright : Fin n → Gate 1),
      G₁ᵀ = G₁ ∧ (∀ i, G₁ i i = 0) ∧
      G₂ᵀ = G₂ ∧ (∀ i, G₂ i i = 0) ∧
      (∀ q, Smid q ∈ singleQubitCliffordGroup) ∧
      (∀ q, Sright q ∈ singleQubitCliffordGroup) ∧
      let W : unitaryGroup (Fin n → Bool) ℂ :=
        linearPermUnitary L * (czGraphLayer G₁).matrix * (singleQubitLayer Smid).matrix *
          (czGraphLayer G₂).matrix * (singleQubitLayer Sright).matrix
      IsCliffordUnitary W ∧
      (∀ j : Fin n,
        (W : Matrix _ _ ℂ) * pauliXBasis n j * (W : Matrix _ _ ℂ)ᴴ =
          (signVal (r j) : ℂ) •
            hermPauli (leftVec (M *ᵥ joinVec (Pi.single j true) 0))
              (rightVec (M *ᵥ joinVec (Pi.single j true) 0))) ∧
      (∀ j : Fin n,
        (W : Matrix _ _ ℂ) * pauliZBasis n j * (W : Matrix _ _ ℂ)ᴴ =
          (signVal (s j) : ℂ) •
            hermPauli (leftVec (M *ᵥ joinVec 0 (Pi.single j true)))
              (rightVec (M *ᵥ joinVec 0 (Pi.single j true)))) := by
  rcases symplectic_factorization hM with ⟨L, Γ₁, Γ₂, T, hΓ₁, hΓ₂, hM_fac⟩
  let G₁ : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => if i = j then 0 else Γ₁ i j
  let G₂ : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => if i = j then 0 else Γ₂ i j
  let d₁ : Fin n → Bool := fun i => boolToZMod2.symm (Γ₁ i i)
  let d₂ : Fin n → Bool := fun i => boolToZMod2.symm (Γ₂ i i)
  have hG₁_sym : G₁ᵀ = G₁ := by
    ext i j
    change G₁ j i = G₁ i j
    dsimp only [G₁]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hΓ₁ i) j
  have hG₂_sym : G₂ᵀ = G₂ := by
    ext i j
    change G₂ j i = G₂ i j
    dsimp only [G₂]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hΓ₂ i) j
  have hG₁_diag : ∀ i, G₁ i i = 0 := fun i => by simp [G₁]
  have hG₂_diag : ∀ i, G₂ i i = 0 := fun i => by simp [G₂]
  have hΓ₁_split : G₁ + Matrix.diagonal (fun i => boolToZMod2 (d₁ i)) = Γ₁ := by
    ext i j; rw [Matrix.add_apply]; by_cases hij : i = j
    · subst hij; simp [G₁, d₁]
    · simp [G₁, hij]
  have hΓ₂_split : Matrix.diagonal (fun i => boolToZMod2 (d₂ i)) + G₂ = Γ₂ := by
    ext i j; rw [Matrix.add_apply]; by_cases hij : i = j
    · subst hij; simp [G₂, d₂]
    · simp [G₂, hij]
  have hH_all_symp : partialHadamardSymp (Finset.univ : Finset (Fin n)) = (swapBlocksGL n).val := by
    rw [partialHadamardSymp, swapBlocksGL_val]
    have h0 : diagBool (Finset.univ : Finset (Fin n))ᶜ = 0 := by
      ext i j; simp [diagBool]
    have h1 : diagBool (Finset.univ : Finset (Fin n)) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [diagBool, hij, Matrix.one_apply]
    rw [h0, h1]
  let Smid : Fin n → Gate 1 := fun q =>
    (if d₁ q then phaseS else 1) * Gate.hadamard * (if d₂ q then phaseS else 1)
  have hSmid_mem : ∀ q, Smid q ∈ singleQubitCliffordGroup := fun q => by
    refine mul_mem (mul_mem ?_ hadamard_mem_singleQubitCliffordGroup) ?_
    · by_cases h : d₁ q <;> simp [h, phaseS_mem_singleQubitCliffordGroup]
    · by_cases h : d₂ q <;> simp [h, phaseS_mem_singleQubitCliffordGroup]
  have hSmid_mat : (singleQubitLayer Smid).matrix =
      (phaseLayer d₁).matrix * (partialHadamardLayer Finset.univ).matrix *
        (phaseLayer d₂).matrix := by
    simp only [phaseLayer, partialHadamardLayer, Finset.mem_univ, ↓reduceIte,
      singleQubitLayer_matrix_mul]
    rfl
  let W₀ : unitaryGroup (Fin n → Bool) ℂ :=
    linearPermUnitary L * (czGraphLayer G₁).matrix * (singleQubitLayer Smid).matrix *
      (czGraphLayer G₂).matrix * (partialHadamardLayer T).matrix
  have hW₀_act : HasSymplecticAction W₀ M := by
    have h1 := hasSymplecticAction_linearPermUnitary L
    have h2 := hasSymplecticAction_czGraphLayer G₁ hG₁_sym hG₁_diag
    have h3 := hasSymplecticAction_phaseLayer d₁
    have h4 := hasSymplecticAction_partialHadamardLayer (Finset.univ : Finset (Fin n))
    rw [hH_all_symp] at h4
    have h5 := hasSymplecticAction_phaseLayer d₂
    have h6 := hasSymplecticAction_czGraphLayer G₂ hG₂_sym hG₂_diag
    have h7 := hasSymplecticAction_partialHadamardLayer T
    have hcomb := (((((h1.mul h2).mul h3).mul h4).mul h5).mul h6).mul h7
    have hM_comb :
        fromBlocksFin L.val 0 0 L.invᵀ * fromBlocksFin 1 0 G₁ 1 *
            fromBlocksFin 1 0 (Matrix.diagonal fun i => boolToZMod2 (d₁ i)) 1 *
            (swapBlocksGL n).val *
            fromBlocksFin 1 0 (Matrix.diagonal fun i => boolToZMod2 (d₂ i)) 1 *
            fromBlocksFin 1 0 G₂ 1 *
            partialHadamardSymp T = M := by
      rw [hM_fac]
      have hG1D : fromBlocksFin 1 0 G₁ 1 *
          fromBlocksFin 1 0 (Matrix.diagonal fun i => boolToZMod2 (d₁ i)) 1 =
          fromBlocksFin 1 0 Γ₁ 1 := by
        rw [fromBlocksFin_mul]
        simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
          zero_add]
        rw [hΓ₁_split]
      have hD2G : fromBlocksFin 1 0 (Matrix.diagonal fun i => boolToZMod2 (d₂ i)) 1 *
          fromBlocksFin 1 0 G₂ 1 =
          fromBlocksFin 1 0 Γ₂ 1 := by
        rw [fromBlocksFin_mul]
        simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
          zero_add]
        rw [hΓ₂_split]
      calc _ = fromBlocksFin L.val 0 0 L.invᵀ *
              (fromBlocksFin 1 0 G₁ 1 *
                fromBlocksFin 1 0 (Matrix.diagonal fun i => boolToZMod2 (d₁ i)) 1) *
              (swapBlocksGL n).val *
              (fromBlocksFin 1 0 (Matrix.diagonal fun i => boolToZMod2 (d₂ i)) 1 *
                fromBlocksFin 1 0 G₂ 1) *
              partialHadamardSymp T := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hG1D, hD2G]
    rw [hM_comb] at hcomb
    have hW₀_eq : W₀ = linearPermUnitary L * (czGraphLayer G₁).matrix * (phaseLayer d₁).matrix *
        (partialHadamardLayer Finset.univ).matrix * (phaseLayer d₂).matrix *
        (czGraphLayer G₂).matrix * (partialHadamardLayer T).matrix := by
      dsimp only [W₀]; rw [hSmid_mat]; simp only [mul_assoc]
    rw [hW₀_eq]; exact hcomb
  -- Extract current generator signs of `W₀` and fix them with a right-multiplied `pauliLayer u v`.
  have hW₀X : ∀ j : Fin n, ∃ r₀ : Bool,
      (W₀ : Matrix _ _ ℂ) * pauliXBasis n j * (W₀ : Matrix _ _ ℂ)ᴴ =
        (signVal r₀ : ℂ) •
          hermPauli (leftVec (M *ᵥ joinVec (Pi.single j true) 0))
            (rightVec (M *ᵥ joinVec (Pi.single j true) 0)) := by
    intro j
    have hdot : Pi.single j true ⬝ᵥ (0 : Fin n → Bool) = false := by rw [dotProduct_zero]; rfl
    simpa [pauliXBasis_eq_pauliString, hermPauli_eq_pauliString_of_dot_false hdot] using
      hW₀_act (Pi.single j true) 0
  have hW₀Z : ∀ j : Fin n, ∃ s₀ : Bool,
      (W₀ : Matrix _ _ ℂ) * pauliZBasis n j * (W₀ : Matrix _ _ ℂ)ᴴ =
        (signVal s₀ : ℂ) •
          hermPauli (leftVec (M *ᵥ joinVec 0 (Pi.single j true)))
            (rightVec (M *ᵥ joinVec 0 (Pi.single j true))) := by
    intro j
    have hdot : (0 : Fin n → Bool) ⬝ᵥ Pi.single j true = false := by rw [zero_dotProduct]; rfl
    simpa [pauliZBasis_eq_pauliString, hermPauli_eq_pauliString_of_dot_false hdot] using
      hW₀_act 0 (Pi.single j true)
  choose r₀ hr₀ using hW₀X
  choose s₀ hs₀ using hW₀Z
  let u : Fin n → Bool := fun j => s₀ j ^^ s j
  let v : Fin n → Bool := fun j => r₀ j ^^ r j
  let Sright : Fin n → Gate 1 := fun q =>
    (if q ∈ T then Gate.hadamard else 1) *
      ((if u q then Gate.not else 1) * (if v q then Gate.pauliZ else 1))
  have hSright_mem : ∀ q, Sright q ∈ singleQubitCliffordGroup := fun q => by
    refine mul_mem ?_ (mul_mem ?_ ?_)
    · by_cases h : q ∈ T <;> simp [h, hadamard_mem_singleQubitCliffordGroup]
    · by_cases h : u q <;> simp [h, not_mem_singleQubitCliffordGroup]
    · by_cases h : v q <;> simp [h, pauliZ_mem_singleQubitCliffordGroup]
  have hW_eq : linearPermUnitary L * (czGraphLayer G₁).matrix * (singleQubitLayer Smid).matrix *
      (czGraphLayer G₂).matrix * (singleQubitLayer Sright).matrix =
      W₀ * (pauliLayer u v).matrix := by
    have hSr : (singleQubitLayer Sright).matrix =
        (partialHadamardLayer T).matrix * (pauliLayer u v).matrix := by
      simp only [partialHadamardLayer, pauliLayer, singleQubitLayer_matrix_mul]; rfl
    rw [hSr]; simp only [W₀, mul_assoc]
  refine ⟨L, G₁, G₂, Smid, Sright, hG₁_sym, hG₁_diag, hG₂_sym, hG₂_diag, hSmid_mem, hSright_mem,
    ?_, ?_, ?_⟩
  · rw [hW_eq]
    exact (hW₀_act.mul (hasSymplecticAction_pauliLayer u v)).isCliffordUnitary
  · intro j
    rw [hW_eq, Submonoid.coe_mul, conjTranspose_mul]
    calc (W₀ : Matrix _ _ ℂ) * ((pauliLayer u v).matrix : Matrix _ _ ℂ) * pauliXBasis n j *
          (((pauliLayer u v).matrix : Matrix _ _ ℂ)ᴴ * (W₀ : Matrix _ _ ℂ)ᴴ)
        = (W₀ : Matrix _ _ ℂ) * (((pauliLayer u v).matrix : Matrix _ _ ℂ) * pauliXBasis n j *
            ((pauliLayer u v).matrix : Matrix _ _ ℂ)ᴴ) * (W₀ : Matrix _ _ ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (signVal (v j) : ℂ) • ((W₀ : Matrix _ _ ℂ) * pauliXBasis n j * (W₀ : Matrix _ _ ℂ)ᴴ) := by
          rw [pauliLayer_conj_pauliXBasis, Matrix.mul_smul, Matrix.smul_mul]
      _ = ((signVal (v j) : ℂ) * signVal (r₀ j)) •
            hermPauli (leftVec (M *ᵥ joinVec (Pi.single j true) 0))
              (rightVec (M *ᵥ joinVec (Pi.single j true) 0)) := by
          rw [hr₀ j, smul_smul]
      _ = (signVal (r j) : ℂ) •
            hermPauli (leftVec (M *ᵥ joinVec (Pi.single j true) 0))
              (rightVec (M *ᵥ joinVec (Pi.single j true) 0)) := by
          congr 1
          dsimp only [v]
          cases r₀ j <;> cases r j <;> norm_num [signVal]
  · intro j
    rw [hW_eq, Submonoid.coe_mul, conjTranspose_mul]
    calc (W₀ : Matrix _ _ ℂ) * ((pauliLayer u v).matrix : Matrix _ _ ℂ) * pauliZBasis n j *
          (((pauliLayer u v).matrix : Matrix _ _ ℂ)ᴴ * (W₀ : Matrix _ _ ℂ)ᴴ)
        = (W₀ : Matrix _ _ ℂ) * (((pauliLayer u v).matrix : Matrix _ _ ℂ) * pauliZBasis n j *
            ((pauliLayer u v).matrix : Matrix _ _ ℂ)ᴴ) * (W₀ : Matrix _ _ ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (signVal (u j) : ℂ) • ((W₀ : Matrix _ _ ℂ) * pauliZBasis n j * (W₀ : Matrix _ _ ℂ)ᴴ) := by
          rw [pauliLayer_conj_pauliZBasis, Matrix.mul_smul, Matrix.smul_mul]
      _ = ((signVal (u j) : ℂ) * signVal (s₀ j)) •
            hermPauli (leftVec (M *ᵥ joinVec 0 (Pi.single j true)))
              (rightVec (M *ᵥ joinVec 0 (Pi.single j true))) := by
          rw [hs₀ j, smul_smul]
      _ = (signVal (s j) : ℂ) •
            hermPauli (leftVec (M *ᵥ joinVec 0 (Pi.single j true)))
              (rightVec (M *ᵥ joinVec 0 (Pi.single j true))) := by
          congr 1
          dsimp only [u]
          cases s₀ j <;> cases s j <;> norm_num [signVal]

/-! ### Theorem (`thm:decompose_clifford`) and Corollary (`cor:main_clifford`) -/

private theorem singleQubitLayer_inv {n : ℕ} (f : Fin n → Gate 1) :
    (singleQubitLayer f).matrix⁻¹ = (singleQubitLayer fun q => (f q)⁻¹).matrix := by
  apply inv_eq_of_mul_eq_one_right
  rw [singleQubitLayer_matrix_mul]
  simpa using singleQubitLayer_one n

/-- **Theorem (`thm:decompose_clifford`, Bravyi–Maslov Lemma 8)**: any `n`-qubit Clifford
operation `U` decomposes (up to global phase) into 6 layers in circuit order
`𝒮 - CNOT - CZ - 𝒮 - CZ - 𝒮`, i.e., matrix product
`S₃ * CZ₂ * S₂ * CZ₁ * CNOT(L) * S₁`. -/
theorem thm_decompose_clifford {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (hU : IsCliffordUnitary U) :
    ∃ (S₁ S₂ S₃ : Fin n → Gate 1) (L : GL (Fin n) (ZMod 2))
      (G₁ G₂ : Matrix (Fin n) (Fin n) (ZMod 2)),
      (∀ q, S₁ q ∈ singleQubitCliffordGroup) ∧
      (∀ q, S₂ q ∈ singleQubitCliffordGroup) ∧
      (∀ q, S₃ q ∈ singleQubitCliffordGroup) ∧
      G₁ᵀ = G₁ ∧ (∀ i, G₁ i i = 0) ∧
      G₂ᵀ = G₂ ∧ (∀ i, G₂ i i = 0) ∧
      UpToPhase
        ((singleQubitLayer S₃).matrix * (czGraphLayer G₂).matrix *
          (singleQubitLayer S₂).matrix * (czGraphLayer G₁).matrix *
          linearPermUnitary L * (singleQubitLayer S₁).matrix)
        U := by
  have hUinv : IsCliffordUnitary U⁻¹ := hU.inv
  rcases hUinv.exists_symplectic with ⟨A, B, C, D, r, s, hsymp, hX, hZ⟩
  let M := fromBlocksFin A B C D
  rcases exists_clifford_of_symplectic hsymp r s with
    ⟨L₀, G₁, G₂, Smid, Sright, hG₁s, hG₁d, hG₂s, hG₂d, hSmid, hSright, _, hWX, hWZ⟩
  let W : unitaryGroup (Fin n → Bool) ℂ :=
    linearPermUnitary L₀ * (czGraphLayer G₁).matrix * (singleQubitLayer Smid).matrix *
      (czGraphLayer G₂).matrix * (singleQubitLayer Sright).matrix
  have hcolA : ∀ j, leftVec (M *ᵥ joinVec (Pi.single j true) 0) =
      fun i => boolToZMod2.symm (A i j) := by
    intro j
    rw [leftVec_fromBlocksFin_mulVec, applyBinMat_zero, add_zero]
    funext i; apply boolToZMod2.injective
    rw [applyBinMat_apply, boolToZMod2.apply_symm_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j]
    · simp [vecToZMod2_apply]
    · intro k _ hk; simp [vecToZMod2_apply, Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcolC : ∀ j, rightVec (M *ᵥ joinVec (Pi.single j true) 0) =
      fun i => boolToZMod2.symm (C i j) := by
    intro j
    rw [rightVec_fromBlocksFin_mulVec, applyBinMat_zero, add_zero]
    funext i; apply boolToZMod2.injective
    rw [applyBinMat_apply, boolToZMod2.apply_symm_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j]
    · simp [vecToZMod2_apply]
    · intro k _ hk; simp [vecToZMod2_apply, Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcolB : ∀ j, leftVec (M *ᵥ joinVec 0 (Pi.single j true)) =
      fun i => boolToZMod2.symm (B i j) := by
    intro j
    rw [leftVec_fromBlocksFin_mulVec, applyBinMat_zero, zero_add]
    funext i; apply boolToZMod2.injective
    rw [applyBinMat_apply, boolToZMod2.apply_symm_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j]
    · simp [vecToZMod2_apply]
    · intro k _ hk; simp [vecToZMod2_apply, Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcolD : ∀ j, rightVec (M *ᵥ joinVec 0 (Pi.single j true)) =
      fun i => boolToZMod2.symm (D i j) := by
    intro j
    rw [rightVec_fromBlocksFin_mulVec, applyBinMat_zero, zero_add]
    funext i; apply boolToZMod2.injective
    rw [applyBinMat_apply, boolToZMod2.apply_symm_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j]
    · simp [vecToZMod2_apply]
    · intro k _ hk; simp [vecToZMod2_apply, Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hWUinv : UpToPhase W U⁻¹ := by
    apply upToPhase_of_pauli_conj_eq
    · intro j; rw [hWX j, hcolA j, hcolC j, ← hX j]
    · intro j; rw [hWZ j, hcolB j, hcolD j, ← hZ j]
  have hWinvU : UpToPhase W⁻¹ U := by simpa using hWUinv.inv
  have hCZ1_inv : (czGraphLayer G₁).matrix⁻¹ = (czGraphLayer G₁).matrix :=
    inv_eq_of_mul_eq_one_right (czGraphLayer_mul_self G₁)
  have hCZ2_inv : (czGraphLayer G₂).matrix⁻¹ = (czGraphLayer G₂).matrix :=
    inv_eq_of_mul_eq_one_right (czGraphLayer_mul_self G₂)
  have hWinv_eq : W⁻¹ =
      (singleQubitLayer fun q => (Sright q)⁻¹).matrix * (czGraphLayer G₂).matrix *
        (singleQubitLayer fun q => (Smid q)⁻¹).matrix * (czGraphLayer G₁).matrix *
        linearPermUnitary L₀⁻¹ * (singleQubitLayer fun _ => (1 : Gate 1)).matrix := by
    dsimp only [W]
    simp only [_root_.mul_inv_rev, singleQubitLayer_inv, hCZ1_inv, hCZ2_inv, linearPermUnitary_inv,
      singleQubitLayer_one, mul_one, mul_assoc]
  refine ⟨fun _ => 1, fun q => (Smid q)⁻¹, fun q => (Sright q)⁻¹, L₀⁻¹, G₁, G₂,
    fun _ => one_mem _, fun q => inv_mem (hSmid q), fun q => inv_mem (hSright q),
    hG₁s, hG₁d, hG₂s, hG₂d, ?_⟩
  rw [← hWinv_eq]
  exact hWinvU

/-- **Corollary (`cor:main_clifford`)**: an arbitrary Clifford operation on `2m` qubits can be
computed (up to global phase) by an in-place layered circuit over `cliffordGateSet` with
commutative depth `16` and zero ancillas. -/
theorem cor_main_clifford {m : ℕ} (U : unitaryGroup (Fin (m + m) → Bool) ℂ)
    (hU : IsCliffordUnitary U) :
    ∃ C : LayeredCircuit cliffordGateSet (m + m),
      C.depth = 16 ∧ UpToPhase C.matrix U := by
  rcases thm_decompose_clifford U hU with
    ⟨S₁, S₂, S₃, L, G₁, G₂, hS₁, hS₂, hS₃, _, _, _, _, hdecomp⟩
  rcases cor_main_linear L with ⟨CL, hLd, hLm⟩
  let cS1 : LayeredCircuit cliffordGateSet (m + m) :=
    LayeredCircuit.single (singleQubitLayer S₁) (isCommutingLayer_singleQubitLayer S₁ hS₁)
  let cCNOT : LayeredCircuit cliffordGateSet (m + m) :=
    CL.mono cnotGateSet_subset_cliffordGateSet
  let cCZ1 : LayeredCircuit cliffordGateSet (m + m) :=
    LayeredCircuit.single (czGraphLayer G₁) (isCommutingLayer_czGraphLayer G₁)
  let cS2 : LayeredCircuit cliffordGateSet (m + m) :=
    LayeredCircuit.single (singleQubitLayer S₂) (isCommutingLayer_singleQubitLayer S₂ hS₂)
  let cCZ2 : LayeredCircuit cliffordGateSet (m + m) :=
    LayeredCircuit.single (czGraphLayer G₂) (isCommutingLayer_czGraphLayer G₂)
  let cS3 : LayeredCircuit cliffordGateSet (m + m) :=
    LayeredCircuit.single (singleQubitLayer S₃) (isCommutingLayer_singleQubitLayer S₃ hS₃)
  let C := ((((cS1.append cCNOT).append cCZ1).append cS2).append cCZ2).append cS3
  refine ⟨C, ?_, ?_⟩
  · simp [C, cS1, cCNOT, cCZ1, cS2, cCZ2, cS3, hLd]
  · have hCmat : C.matrix =
        (singleQubitLayer S₃).matrix * (czGraphLayer G₂).matrix *
          (singleQubitLayer S₂).matrix * (czGraphLayer G₁).matrix *
          linearPermUnitary L * (singleQubitLayer S₁).matrix := by
      simp only [C, LayeredCircuit.matrix_append, LayeredCircuit.matrix_single,
        LayeredCircuit.matrix_mono, cS1, cCNOT, cCZ1, cS2, cCZ2, cS3, hLm, mul_assoc]
    rw [hCmat]
    exact hdecomp

end Papers.arxiv_2510_04921
