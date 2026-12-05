module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Skaras, Paul Ginsparg, "Process
   Tomography for Clifford Unitaries", arXiv:2505.08069, https://arxiv.org/abs/2505.08069, DOI:
   https://doi.org/10.1103/zjfb-3jzb. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08069.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Representation and Complex-Conjugation Lemma for Clifford Unitaries

Formalization of the symplectic representation `𝒞_n → Sp(2n, 𝔽₂)` (Section II, eqs. (6)–(11)),
the canonical Pauli-coset decomposition `C = C̃ P^{h, f}` (eqs. `eqn:DecomposeC` and
`eqn:CtilDefinition`), and Lemma 3 (`eqn:StarTransform`, Section III.B, lines 466–507) of
*Process Tomography for Clifford Unitaries* (`arXiv:2505.08069`).

## Main definitions

* `Papers.arxiv_2505_08069.cliffordSymplectic`: the group homomorphism
  `𝒞_n →* Sp(2n, 𝔽₂)` sending a Clifford unitary to its symplectic matrix `S`.
* `Papers.arxiv_2505_08069.cliffordQuotRep`: the canonical coset representative `C̃ = C P^{h, f}`
  satisfying `C̃ Z_j C̃† = P^{a_j, b_j}` and `C̃ X_j C̃† = P^{c_j, d_j}` (eq. `eqn:CtilDefinition`).
* `Papers.arxiv_2505_08069.cliffordStarOffset`, `cliffordAffineOffset`: the bit strings
  `(α, β)` with `α_r = c_r · d_r`, `β_r = a_r · b_r`, and affine shift `F_0 = S F`.
* `Papers.arxiv_2505_08069.unitaryConj`, `unitaryTranspose`: entrywise conjugate `U^*` and
  transpose `Uᵀ` of a unitary matrix `U ∈ U(2^n)`.

## Main results

* `symplectic_inv_fromBlocks`: eq. (`eqn:SymplecticInv`), `S⁻¹ = Λ Sᵀ Λ = [[Dᵀ, Cᵀ], [Bᵀ, Aᵀ]]`.
* `clifford_conj_pauliOp`: general conjugation `C P^{a, b} C† = ± P^{S(a, b)}`.
* `cliffordSymplectic_eq_one_iff`: kernel characterization
  `S(C) = 1 ↔ ∃ h f, UpToGlobalPhase C P^{h, f}`.
* `clifford_decompose_quotRep`: eq. (`eqn:DecomposeC`), `C = C̃ P^{h, f}`.
* `clifford_conj_eq_mul_pauli` (Lemma 3, eq. `eqn:StarTransform`): `C^* = e^{i θ} C P^{α, β}`.
* `clifford_conj_transpose_pauliOp`: `C P^{i, j} Cᵀ = c • P^{S(i, j) + F_0}` with `‖c‖ = 1`.
-/

public section

namespace Papers.arxiv_2505_08069

open Matrix Finset Cslib.BitString Cslib.Quantum
open scoped BigOperators

/-! ### Unitary entrywise conjugate and transpose -/

private theorem matrix_map_star_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private theorem matrix_map_star_conjTranspose {ι : Type*} (A : Matrix ι ι ℂ) :
    (Aᴴ).map star = (A.map star)ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private theorem matrix_map_star_smul_real {ι : Type*} (r : ℝ) (A : Matrix ι ι ℂ) :
    ((r : ℂ) • A).map star = (r : ℂ) • A.map star := by
  ext i j
  simp [Complex.conj_ofReal]

/-- Entrywise complex conjugate `U^*` of a unitary matrix in the computational basis. -/
noncomputable def unitaryConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup ι ℂ :=
  ⟨(U : Matrix ι ι ℂ).map star, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    ext i j
    have hij := congrArg star (congrFun (congrFun hU i) j)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, map_sum, map_mul,
      apply_ite] using hij⟩

@[simp] theorem coe_unitaryConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    (unitaryConj U : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ).map star := by
  rfl

/-- Transpose `Uᵀ` of a unitary matrix in the computational basis. -/
noncomputable def unitaryTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup ι ℂ :=
  (unitaryConj U)⁻¹

@[simp] theorem coe_unitaryTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    (unitaryTranspose U : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ)ᵀ := by
  change star ((U : Matrix ι ι ℂ).map star) = (U : Matrix ι ι ℂ)ᵀ
  ext i j
  simp [Matrix.star_apply]

theorem unitaryConj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    unitaryConj (U * V) = unitaryConj U * unitaryConj V := by
  apply Subtype.ext
  rw [coe_unitaryConj, Submonoid.coe_mul, Submonoid.coe_mul, coe_unitaryConj, coe_unitaryConj]
  exact matrix_map_star_mul _ _

theorem unitaryTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    unitaryTranspose (U * V) = unitaryTranspose V * unitaryTranspose U := by
  apply Subtype.ext
  rw [coe_unitaryTranspose, Submonoid.coe_mul, Submonoid.coe_mul, coe_unitaryTranspose,
    coe_unitaryTranspose]
  exact Matrix.transpose_mul _ _

/-! ### Uniqueness of Pauli coordinates and Hermitian conjugation -/

/-- Two nonzero scalar multiples of Pauli operators are equal only if both their labels and
scalars coincide. -/
theorem pauliOp_smul_eq_iff {n : ℕ} {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0)
    {a₁ b₁ a₂ b₂ : Fin n → Bool}
    (h : c₁ • pauliOp a₁ b₁ = c₂ • pauliOp a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have htr := congrArg Matrix.trace (congrArg (· * pauliOp a₁ b₁) h)
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliOp_mul_pauliOp,
    and_self, ↓reduceIte] at htr
  have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  by_cases hab : a₂ = a₁ ∧ b₂ = b₁
  · obtain ⟨rfl, rfl⟩ := hab
    simp only [and_self, ↓reduceIte] at htr
    exact ⟨rfl, rfl, mul_right_cancel₀ h2 htr⟩
  · simp only [hab, ↓reduceIte, mul_zero] at htr
    exact absurd (mul_eq_zero.mp htr) (not_or.mpr ⟨hc₁, h2⟩)

/-- A Hermitian element of `𝒫_n` equals `± P^{a, b}` for unique `(s, a, b)`. -/
private theorem pauliGroup_hermitian_eq_sign {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ pauliGroup n)
    (hH : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian) :
    ∃ (s : Bool) (a b : Fin n → Bool),
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = (signVal s : ℂ) • pauliOp a b := by
  obtain ⟨k, a, b, hk⟩ := (mem_pauliGroup_iff U).mp hU
  have hstar : star (Complex.I ^ (k : ℕ)) = Complex.I ^ (k : ℕ) := by
    have h1 : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := hH.eq
    rw [hk, conjTranspose_smul, pauliOp_conjTranspose] at h1
    have hne : star (Complex.I ^ (k : ℕ)) ≠ 0 := by
      rw [star_pow, Complex.star_def, Complex.conj_I]
      exact pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    exact (pauliOp_smul_eq_iff hne h1).2.2
  fin_cases k
  · exact ⟨false, a, b, by simpa [signVal] using hk⟩
  · exfalso
    have him := congrArg Complex.im hstar
    norm_num [Complex.star_def, Complex.conj_I] at him
  · exact ⟨true, a, b, by simpa [signVal, Complex.I_sq] using hk⟩
  · exfalso
    have h3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    rw [h3, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at hstar
    have him := congrArg Complex.im hstar
    norm_num at him

/-- Conjugating a Pauli `P^{a, b}` by a Clifford `C ∈ 𝒞_n` yields `± P^{a', b'}` uniquely. -/
theorem clifford_conj_pauliOp_exists {n : ℕ} (C : cliffordGroup n) (a b : Fin n → Bool) :
    ∃ (s : Bool) (a' b' : Fin n → Bool),
      (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliOp a b *
          (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
        (signVal s : ℂ) • pauliOp a' b' := by
  have hmem : C.1 * pauliOpUnitary a b * C.1⁻¹ ∈ pauliGroup n :=
    (mem_cliffordGroup_iff C.1).mp C.2 (pauliOpUnitary a b) (pauliOpUnitary_mem_pauliGroup a b)
  set W : Matrix.unitaryGroup (Fin n → Bool) ℂ := C.1 * pauliOpUnitary a b * C.1⁻¹
  have hcoe : (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (C.1 : Matrix _ _ ℂ) * pauliOp a b * (C.1 : Matrix _ _ ℂ)ᴴ := by
    simp only [W, Submonoid.coe_mul, coe_pauliOpUnitary]
    change _ * star (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = _
    rw [Matrix.star_eq_conjTranspose]
  have hH : (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
    rw [IsHermitian, hcoe, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      pauliOp_conjTranspose, Matrix.mul_assoc]
  simpa only [hcoe] using pauliGroup_hermitian_eq_sign hmem hH

/-! ### Basis conjugation data and symplectic matrix `S` -/

/-- Sign bit `f_j` in `C Z_j C† = (-1)^{f_j} P^{a_j, b_j}` (eq. `eqn:CliffordBasis`). -/
noncomputable def cliffordZSign {n : ℕ} (C : cliffordGroup n) (j : Fin n) : Bool :=
  (clifford_conj_pauliOp_exists C (Pi.single j true) 0).choose

/-- `Z`-bitstring `a_j` in `C Z_j C† = (-1)^{f_j} P^{a_j, b_j}` (eq. `eqn:CliffordBasis`). -/
noncomputable def cliffordZA {n : ℕ} (C : cliffordGroup n) (j : Fin n) : Fin n → Bool :=
  (clifford_conj_pauliOp_exists C (Pi.single j true) 0).choose_spec.choose

/-- `X`-bitstring `b_j` in `C Z_j C† = (-1)^{f_j} P^{a_j, b_j}` (eq. `eqn:CliffordBasis`). -/
noncomputable def cliffordZB {n : ℕ} (C : cliffordGroup n) (j : Fin n) : Fin n → Bool :=
  (clifford_conj_pauliOp_exists C (Pi.single j true) 0).choose_spec.choose_spec.choose

/-- Eq. (`eqn:CliffordBasis`), `Z_j` part:
`C Z_j C† = (-1)^{f_j} P^{a_j, b_j}`. -/
theorem clifford_conj_pauliZSingle {n : ℕ} (C : cliffordGroup n) (j : Fin n) :
    (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliZSingle j *
        (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (signVal (cliffordZSign C j) : ℂ) • pauliOp (cliffordZA C j) (cliffordZB C j) := by
  rw [pauliZSingle_eq_pauliOp]
  exact (clifford_conj_pauliOp_exists C (Pi.single j true) 0).choose_spec.choose_spec.choose_spec

/-- Sign bit `h_j` in `C X_j C† = (-1)^{h_j} P^{c_j, d_j}` (eq. `eqn:CliffordBasis`). -/
noncomputable def cliffordXSign {n : ℕ} (C : cliffordGroup n) (j : Fin n) : Bool :=
  (clifford_conj_pauliOp_exists C 0 (Pi.single j true)).choose

/-- `Z`-bitstring `c_j` in `C X_j C† = (-1)^{h_j} P^{c_j, d_j}` (eq. `eqn:CliffordBasis`). -/
noncomputable def cliffordXC {n : ℕ} (C : cliffordGroup n) (j : Fin n) : Fin n → Bool :=
  (clifford_conj_pauliOp_exists C 0 (Pi.single j true)).choose_spec.choose

/-- `X`-bitstring `d_j` in `C X_j C† = (-1)^{h_j} P^{c_j, d_j}` (eq. `eqn:CliffordBasis`). -/
noncomputable def cliffordXD {n : ℕ} (C : cliffordGroup n) (j : Fin n) : Fin n → Bool :=
  (clifford_conj_pauliOp_exists C 0 (Pi.single j true)).choose_spec.choose_spec.choose

/-- Eq. (`eqn:CliffordBasis`), `X_j` part:
`C X_j C† = (-1)^{h_j} P^{c_j, d_j}`. -/
theorem clifford_conj_pauliXSingle {n : ℕ} (C : cliffordGroup n) (j : Fin n) :
    (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliXSingle j *
        (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (signVal (cliffordXSign C j) : ℂ) • pauliOp (cliffordXC C j) (cliffordXD C j) := by
  rw [pauliXSingle_eq_pauliOp]
  exact (clifford_conj_pauliOp_exists C 0 (Pi.single j true)).choose_spec.choose_spec.choose_spec

/-- The `2n × 2n` binary matrix `S = [[A, C], [B, D]]` associated with a Clifford unitary
(Section II, lines 212–227), whose first `n` columns are `(a_j, b_j)` and last `n` columns are
`(c_j, d_j)`. -/
noncomputable def cliffordSymplecticMatrix {n : ℕ} (C : cliffordGroup n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ bitEquiv.symm (cliffordZA C j i))
    (Matrix.of fun i j ↦ bitEquiv.symm (cliffordXC C j i))
    (Matrix.of fun i j ↦ bitEquiv.symm (cliffordZB C j i))
    (Matrix.of fun i j ↦ bitEquiv.symm (cliffordXD C j i))

private theorem signVal_ne_zero_complex (b : Bool) : (signVal b : ℂ) ≠ 0 := by
  cases b <;> simp [signVal]

private theorem clifford_conj_mul {n : ℕ} (C : cliffordGroup n)
    (M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (C.1 : Matrix _ _ ℂ) * (M * N) * (C.1 : Matrix _ _ ℂ)ᴴ =
      ((C.1 : Matrix _ _ ℂ) * M * (C.1 : Matrix _ _ ℂ)ᴴ) *
        ((C.1 : Matrix _ _ ℂ) * N * (C.1 : Matrix _ _ ℂ)ᴴ) := by
  have hunit : (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
    have h : star (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp C.1.2
    rwa [Matrix.star_eq_conjTranspose] at h
  calc (C.1 : Matrix _ _ ℂ) * (M * N) * (C.1 : Matrix _ _ ℂ)ᴴ
      = (C.1 : Matrix _ _ ℂ) * M * ((C.1 : Matrix _ _ ℂ)ᴴ * (C.1 : Matrix _ _ ℂ)) *
          N * (C.1 : Matrix _ _ ℂ)ᴴ := by
        rw [hunit, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = ((C.1 : Matrix _ _ ℂ) * M * (C.1 : Matrix _ _ ℂ)ᴴ) *
          ((C.1 : Matrix _ _ ℂ) * N * (C.1 : Matrix _ _ ℂ)ᴴ) := by
        simp only [Matrix.mul_assoc]

private theorem clifford_conj_one {n : ℕ} (C : cliffordGroup n) :
    (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * 1 *
        (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 := by
  rw [Matrix.mul_one]
  have h : (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      star (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp C.1.2
  rwa [Matrix.star_eq_conjTranspose] at h

private theorem clifford_conj_list_prod {n : ℕ} (C : cliffordGroup n)
    (l : List (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) :
    (C.1 : Matrix _ _ ℂ) * l.prod * (C.1 : Matrix _ _ ℂ)ᴴ =
      (l.map fun M ↦ (C.1 : Matrix _ _ ℂ) * M * (C.1 : Matrix _ _ ℂ)ᴴ).prod := by
  induction l with
  | nil =>
    simp only [List.prod_nil, List.map_nil]
    exact clifford_conj_one C
  | cons M t ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, clifford_conj_mul, ih]

/-- General conjugation of any Pauli `P^{a, b}` by a Clifford `C`:
`C P^{a, b} C† = ± P^{S(a, b)}` where `S = cliffordSymplecticMatrix C`. -/
theorem clifford_conj_pauliOp {n : ℕ} (C : cliffordGroup n) (a b : Fin n → Bool) :
    ∃ s : Bool,
      let ab' := (pairEquivSumZMod2 n).symm
        (cliffordSymplecticMatrix C *ᵥ pairEquivSumZMod2 n (a, b))
      (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliOp a b *
          (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
        (signVal s : ℂ) • pauliOp ab'.1 ab'.2 := by
  obtain ⟨s, a', b', hs⟩ := clifford_conj_pauliOp_exists C a b
  have hprod :
      ∃ c : ℂ, c ≠ 0 ∧
        (C.1 : Matrix _ _ ℂ) * pauliOp a b * (C.1 : Matrix _ _ ℂ)ᴴ =
          c • pauliOp
            ((pairEquivSumZMod2 n).symm
              (cliffordSymplecticMatrix C *ᵥ pairEquivSumZMod2 n (a, b))).1
            ((pairEquivSumZMod2 n).symm
              (cliffordSymplecticMatrix C *ᵥ pairEquivSumZMod2 n (a, b))).2 := by
    rw [pauliOp_decompose a b, Matrix.mul_smul, Matrix.smul_mul, clifford_conj_list_prod]
    have hfactor : ∀ (l : List (Fin n)),
        ∃ (c : ℂ), c ≠ 0 ∧
          (l.map fun j ↦ (C.1 : Matrix _ _ ℂ) *
              (pauliZSingle j ^ (a j).toNat * pauliXSingle j ^ (b j).toNat) *
              (C.1 : Matrix _ _ ℂ)ᴴ).prod =
            c • pauliOp
              (fun i ↦ (l.map fun j ↦
                (a j && cliffordZA C j i) + (b j && cliffordXC C j i)).sum)
              (fun i ↦ (l.map fun j ↦
                (a j && cliffordZB C j i) + (b j && cliffordXD C j i)).sum) := by
      intro l
      induction l with
      | nil =>
        refine ⟨1, one_ne_zero, ?_⟩
        simp only [List.map_nil, List.prod_nil, List.sum_nil, one_smul]
        exact (pauliOp_zero n).symm
      | cons j t ih =>
        obtain ⟨ct, hct, iht⟩ := ih
        rw [List.map_cons, List.prod_cons, iht, clifford_conj_mul]
        have hZ : ∃ cZ : ℂ, cZ ≠ 0 ∧
            (C.1 : Matrix _ _ ℂ) * pauliZSingle j ^ (a j).toNat * (C.1 : Matrix _ _ ℂ)ᴴ =
              cZ • pauliOp (fun i ↦ a j && cliffordZA C j i)
                (fun i ↦ a j && cliffordZB C j i) := by
          cases haj : a j
          · refine ⟨1, one_ne_zero, ?_⟩
            simp only [Bool.toNat_false, pow_zero, Bool.false_and, one_smul]
            rw [clifford_conj_one]
            exact (pauliOp_zero n).symm
          · refine ⟨signVal (cliffordZSign C j), signVal_ne_zero_complex _, ?_⟩
            simpa only [Bool.toNat_true, pow_one, Bool.true_and] using
              clifford_conj_pauliZSingle C j
        have hX : ∃ cX : ℂ, cX ≠ 0 ∧
            (C.1 : Matrix _ _ ℂ) * pauliXSingle j ^ (b j).toNat * (C.1 : Matrix _ _ ℂ)ᴴ =
              cX • pauliOp (fun i ↦ b j && cliffordXC C j i)
                (fun i ↦ b j && cliffordXD C j i) := by
          cases hbj : b j
          · refine ⟨1, one_ne_zero, ?_⟩
            simp only [Bool.toNat_false, pow_zero, Bool.false_and, one_smul]
            rw [clifford_conj_one]
            exact (pauliOp_zero n).symm
          · refine ⟨signVal (cliffordXSign C j), signVal_ne_zero_complex _, ?_⟩
            simpa only [Bool.toNat_true, pow_one, Bool.true_and] using
              clifford_conj_pauliXSingle C j
        obtain ⟨cZ, hcZ, hZeq⟩ := hZ
        obtain ⟨cX, hcX, hXeq⟩ := hX
        rw [hZeq, hXeq]
        obtain ⟨k₁, hk₁⟩ := pauliOp_mul_exists_phase
          (fun i ↦ a j && cliffordZA C j i) (fun i ↦ a j && cliffordZB C j i)
          (fun i ↦ b j && cliffordXC C j i) (fun i ↦ b j && cliffordXD C j i)
        obtain ⟨k₂, hk₂⟩ := pauliOp_mul_exists_phase
          ((fun i ↦ a j && cliffordZA C j i) + (fun i ↦ b j && cliffordXC C j i))
          ((fun i ↦ a j && cliffordZB C j i) + (fun i ↦ b j && cliffordXD C j i))
          (fun i ↦ (t.map fun r ↦ (a r && cliffordZA C r i) + (b r && cliffordXC C r i)).sum)
          (fun i ↦ (t.map fun r ↦ (a r && cliffordZB C r i) + (b r && cliffordXD C r i)).sum)
        refine ⟨cZ * cX * ct * Complex.I ^ (k₁ : ℕ) * Complex.I ^ (k₂ : ℕ), ?_, ?_⟩
        · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcZ hcX) hct)
            (pow_ne_zero _ Complex.I_ne_zero)) (pow_ne_zero _ Complex.I_ne_zero)
        · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          rw [hk₁, Matrix.smul_mul, hk₂, smul_smul, smul_smul]
          simp only [List.map_cons, List.sum_cons]
          have hsc : ct * (cX * cZ) * Complex.I ^ (k₁ : ℕ) * Complex.I ^ (k₂ : ℕ) =
              cZ * cX * ct * Complex.I ^ (k₁ : ℕ) * Complex.I ^ (k₂ : ℕ) := by ring
          rw [hsc]
          rfl
    obtain ⟨c, hc, hfac⟩ := hfactor (List.finRange n)
    have hmap :
        ((List.finRange n).map fun j ↦
          pauliZSingle j ^ (a j).toNat * pauliXSingle j ^ (b j).toNat).map
          (fun M ↦ (C.1 : Matrix _ _ ℂ) * M * (C.1 : Matrix _ _ ℂ)ᴴ) =
        (List.finRange n).map fun j ↦
          (C.1 : Matrix _ _ ℂ) *
            (pauliZSingle j ^ (a j).toNat * pauliXSingle j ^ (b j).toNat) *
            (C.1 : Matrix _ _ ℂ)ᴴ := List.map_map
    rw [hmap, hfac, smul_smul]
    refine ⟨(-Complex.I) ^ dotNat a b * c,
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) hc, ?_⟩
    have hlist : ∀ f : Fin n → Bool,
        ((List.finRange n).map f).sum = ∑ j : Fin n, f j := fun f ↦
      (Fin.sum_univ_def f).symm
    have hfst :
        (fun i ↦ ((List.finRange n).map fun j ↦
            (a j && cliffordZA C j i) + (b j && cliffordXC C j i)).sum) =
          ((pairEquivSumZMod2 n).symm
            (cliffordSymplecticMatrix C *ᵥ pairEquivSumZMod2 n (a, b))).1 := by
      ext i
      rw [hlist, pairEquivSumZMod2_symm_fst]
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, cliffordSymplecticMatrix,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
        pairEquivSumZMod2_inl, pairEquivSumZMod2_inr]
      rw [map_add, map_sum, map_sum]
      simp only [map_mul, RingEquiv.apply_symm_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Bool.mul_eq_and, Bool.and_comm]
    have hsnd :
        (fun i ↦ ((List.finRange n).map fun j ↦
            (a j && cliffordZB C j i) + (b j && cliffordXD C j i)).sum) =
          ((pairEquivSumZMod2 n).symm
            (cliffordSymplecticMatrix C *ᵥ pairEquivSumZMod2 n (a, b))).2 := by
      ext i
      rw [hlist, pairEquivSumZMod2_symm_snd]
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, cliffordSymplecticMatrix,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        pairEquivSumZMod2_inl, pairEquivSumZMod2_inr]
      rw [map_add, map_sum, map_sum]
      simp only [map_mul, RingEquiv.apply_symm_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Bool.mul_eq_and, Bool.and_comm]
    rw [hfst, hsnd]
  obtain ⟨c, hc, hceq⟩ := hprod
  have heq := hs.symm.trans hceq
  obtain ⟨ha', hb', _⟩ := pauliOp_smul_eq_iff (signVal_ne_zero_complex s) heq
  refine ⟨s, ?_⟩
  dsimp only
  rw [← ha', ← hb']
  exact hs

/-- In characteristic `2`, the standard symplectic form `Matrix.J (Fin n) (ZMod 2)` equals
`Λ(n) = [[0, I], [I, 0]]` (eq. `eqn:SymplecticDef`). -/
theorem J_zmod2_eq_fromBlocks (n : ℕ) :
    Matrix.J (Fin n) (ZMod 2) = Matrix.fromBlocks 0 1 1 0 := by
  have hneg1 : (-1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
    ext i j
    have hneg : ∀ z : ZMod 2, -z = z := by decide
    simp [hneg]
  rw [Matrix.J, hneg1]

private theorem symplectic_inner_eq_comm_bit {n : ℕ} (a b c d : Fin n → Bool) :
    pairEquivSumZMod2 n (a, b) ⬝ᵥ
        (Matrix.J (Fin n) (ZMod 2) *ᵥ pairEquivSumZMod2 n (c, d)) =
      bitEquiv.symm (a ⬝ᵥ d + b ⬝ᵥ c) := by
  rw [J_zmod2_eq_fromBlocks, dotProduct, Fintype.sum_sum_type]
  have hL (i : Fin n) :
      (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) (ZMod 2))
        (1 : Matrix (Fin n) (Fin n) (ZMod 2))
        (1 : Matrix (Fin n) (Fin n) (ZMod 2))
        (0 : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
        pairEquivSumZMod2 n (c, d)) (Sum.inl i) = bitEquiv.symm (d i) := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hR (i : Fin n) :
      (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) (ZMod 2))
        (1 : Matrix (Fin n) (Fin n) (ZMod 2))
        (1 : Matrix (Fin n) (Fin n) (ZMod 2))
        (0 : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
        pairEquivSumZMod2 n (c, d)) (Sum.inr i) = bitEquiv.symm (c i) := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  simp only [hL, hR, pairEquivSumZMod2_inl, pairEquivSumZMod2_inr]
  rw [map_add, ← dotProduct_bitEquiv_symm a d, ← dotProduct_bitEquiv_symm b c]
  rfl

/-- Every Clifford unitary induces a symplectic matrix in `Sp(2n, 𝔽₂)`
(eq. `eqn:SymplecticDef`: `Sᵀ Λ(n) S = Λ(n)`). -/
theorem cliffordSymplecticMatrix_mem_symplecticGroup {n : ℕ} (C : cliffordGroup n) :
    cliffordSymplecticMatrix C ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff']
  set S := cliffordSymplecticMatrix C
  have hform : ∀ u v : Fin n ⊕ Fin n → ZMod 2,
      (S *ᵥ u) ⬝ᵥ (Matrix.J (Fin n) (ZMod 2) *ᵥ (S *ᵥ v)) =
        u ⬝ᵥ (Matrix.J (Fin n) (ZMod 2) *ᵥ v) := by
    intro u v
    set ab := (pairEquivSumZMod2 n).symm u
    set cd := (pairEquivSumZMod2 n).symm v
    have hu : u = pairEquivSumZMod2 n ab := ((pairEquivSumZMod2 n).apply_symm_apply u).symm
    have hv : v = pairEquivSumZMod2 n cd := ((pairEquivSumZMod2 n).apply_symm_apply v).symm
    obtain ⟨s₁, hs₁⟩ := clifford_conj_pauliOp C ab.1 ab.2
    obtain ⟨s₂, hs₂⟩ := clifford_conj_pauliOp C cd.1 cd.2
    set ab' := (pairEquivSumZMod2 n).symm (S *ᵥ pairEquivSumZMod2 n ab)
    set cd' := (pairEquivSumZMod2 n).symm (S *ᵥ pairEquivSumZMod2 n cd)
    have hconj1 : (C.1 : Matrix _ _ ℂ) * (pauliOp ab.1 ab.2 * pauliOp cd.1 cd.2) *
        (C.1 : Matrix _ _ ℂ)ᴴ =
        (signVal (ab.1 ⬝ᵥ cd.2 + ab.2 ⬝ᵥ cd.1) : ℂ) •
          ((C.1 : Matrix _ _ ℂ) * (pauliOp cd.1 cd.2 * pauliOp ab.1 ab.2) *
            (C.1 : Matrix _ _ ℂ)ᴴ) := by
      rw [pauliOp_commute_sign ab.1 ab.2 cd.1 cd.2, Matrix.mul_smul, Matrix.smul_mul]
    rw [clifford_conj_mul, clifford_conj_mul, hs₁, hs₂] at hconj1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      pauliOp_commute_sign ab'.1 ab'.2 cd'.1 cd'.2] at hconj1
    simp only [smul_smul] at hconj1
    obtain ⟨k, hk⟩ := pauliOp_mul_exists_phase cd'.1 cd'.2 ab'.1 ab'.2
    rw [hk, smul_smul, smul_smul] at hconj1
    have hne : (signVal s₁ : ℂ) * ((signVal s₂ : ℂ) *
        (signVal (ab'.1 ⬝ᵥ cd'.2 + ab'.2 ⬝ᵥ cd'.1) : ℂ)) * Complex.I ^ (k : ℕ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (signVal_ne_zero_complex _)
        (mul_ne_zero (signVal_ne_zero_complex _) (signVal_ne_zero_complex _)))
        (pow_ne_zero _ Complex.I_ne_zero)
    have hsc := (pauliOp_smul_eq_iff hne hconj1).2.2
    have hfac : (signVal s₁ : ℂ) * (signVal s₂ : ℂ) * Complex.I ^ (k : ℕ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (signVal_ne_zero_complex _) (signVal_ne_zero_complex _))
        (pow_ne_zero _ Complex.I_ne_zero)
    have hsign : (signVal (ab'.1 ⬝ᵥ cd'.2 + ab'.2 ⬝ᵥ cd'.1) : ℂ) =
        (signVal (ab.1 ⬝ᵥ cd.2 + ab.2 ⬝ᵥ cd.1) : ℂ) := by
      apply mul_right_cancel₀ hfac
      linear_combination hsc
    have hbool : ab'.1 ⬝ᵥ cd'.2 + ab'.2 ⬝ᵥ cd'.1 = ab.1 ⬝ᵥ cd.2 + ab.2 ⬝ᵥ cd.1 := by
      cases h1 : ab'.1 ⬝ᵥ cd'.2 + ab'.2 ⬝ᵥ cd'.1 <;>
        cases h2 : ab.1 ⬝ᵥ cd.2 + ab.2 ⬝ᵥ cd.1 <;>
        simp [h1, h2, signVal] at hsign ⊢
      · norm_num at hsign
      · norm_num at hsign
    rw [hu, hv, symplectic_inner_eq_comm_bit ab.1 ab.2 cd.1 cd.2, ← hbool,
      ← symplectic_inner_eq_comm_bit ab'.1 ab'.2 cd'.1 cd'.2]
    have hab' : pairEquivSumZMod2 n (ab'.1, ab'.2) = S *ᵥ pairEquivSumZMod2 n ab := by
      rw [Prod.mk.eta]
      exact (pairEquivSumZMod2 n).apply_symm_apply _
    have hcd' : pairEquivSumZMod2 n (cd'.1, cd'.2) = S *ᵥ pairEquivSumZMod2 n cd := by
      rw [Prod.mk.eta]
      exact (pairEquivSumZMod2 n).apply_symm_apply _
    rw [hab', hcd']
  have hsingle (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2))
      (x y : Fin n ⊕ Fin n) :
      Pi.single x (1 : ZMod 2) ⬝ᵥ (M *ᵥ Pi.single y 1) = M x y := by
    simp [Matrix.mulVec_single, single_dotProduct]
  ext x y
  have hxy := hform (Pi.single x 1) (Pi.single y 1)
  have hlhs : (S *ᵥ Pi.single x 1) ⬝ᵥ (Matrix.J (Fin n) (ZMod 2) *ᵥ (S *ᵥ Pi.single y 1)) =
      (Sᵀ * Matrix.J (Fin n) (ZMod 2) * S) x y := by
    calc (S *ᵥ Pi.single x 1) ⬝ᵥ (Matrix.J (Fin n) (ZMod 2) *ᵥ (S *ᵥ Pi.single y 1))
        = (S *ᵥ Pi.single x 1) ⬝ᵥ ((Matrix.J (Fin n) (ZMod 2) * S) *ᵥ Pi.single y 1) := by
          rw [Matrix.mulVec_mulVec]
      _ = (Pi.single x 1 ᵥ* Sᵀ) ⬝ᵥ ((Matrix.J (Fin n) (ZMod 2) * S) *ᵥ Pi.single y 1) := by
          rw [Matrix.vecMul_transpose]
      _ = Pi.single x 1 ⬝ᵥ (Sᵀ *ᵥ ((Matrix.J (Fin n) (ZMod 2) * S) *ᵥ Pi.single y 1)) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = Pi.single x 1 ⬝ᵥ ((Sᵀ * Matrix.J (Fin n) (ZMod 2) * S) *ᵥ Pi.single y 1) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Sᵀ * Matrix.J (Fin n) (ZMod 2) * S) x y := hsingle _ x y
  rw [hlhs, hsingle] at hxy
  exact hxy

/-- The symplectic representation homomorphism `𝒞_n →* Sp(2n, 𝔽₂)`
(Section II, lines 171–227). -/
noncomputable def cliffordSymplectic (n : ℕ) :
    cliffordGroup n →* Matrix.symplecticGroup (Fin n) (ZMod 2) where
  toFun C := ⟨cliffordSymplecticMatrix C, cliffordSymplecticMatrix_mem_symplecticGroup C⟩
  map_one' := by
    apply Subtype.ext
    change cliffordSymplecticMatrix (1 : cliffordGroup n) = 1
    have h1 : (((1 : cliffordGroup n).1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
      rw [OneMemClass.coe_one, OneMemClass.coe_one]
    have hZ (j : Fin n) : cliffordZA (1 : cliffordGroup n) j = Pi.single j true ∧
        cliffordZB (1 : cliffordGroup n) j = 0 := by
      have h := clifford_conj_pauliZSingle (1 : cliffordGroup n) j
      rw [pauliZSingle_eq_pauliOp, h1, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h
      have h' : (1 : ℂ) • pauliOp (Pi.single j true) 0 =
          (signVal (cliffordZSign 1 j) : ℂ) • pauliOp (cliffordZA 1 j) (cliffordZB 1 j) := by
        simpa using h
      obtain ⟨ha, hb, _⟩ := pauliOp_smul_eq_iff one_ne_zero h'
      exact ⟨ha.symm, hb.symm⟩
    have hX (j : Fin n) : cliffordXC (1 : cliffordGroup n) j = 0 ∧
        cliffordXD (1 : cliffordGroup n) j = Pi.single j true := by
      have h := clifford_conj_pauliXSingle (1 : cliffordGroup n) j
      rw [pauliXSingle_eq_pauliOp, h1, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h
      have h' : (1 : ℂ) • pauliOp 0 (Pi.single j true) =
          (signVal (cliffordXSign 1 j) : ℂ) • pauliOp (cliffordXC 1 j) (cliffordXD 1 j) := by
        simpa using h
      obtain ⟨hc, hd, _⟩ := pauliOp_smul_eq_iff one_ne_zero h'
      exact ⟨hc.symm, hd.symm⟩
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
          (hZ j).1, Matrix.one_apply, Sum.inl.injEq]
        by_cases hij : i = j <;> simp [hij]
      | inr j =>
        simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
          (hX j).1, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        simp
    | inr i =>
      cases y with
      | inl j =>
        simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
          (hZ j).2, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        simp
      | inr j =>
        simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          (hX j).2, Matrix.one_apply, Sum.inr.injEq]
        by_cases hij : i = j <;> simp [hij]
  map_mul' C₁ C₂ := by
    apply Subtype.ext
    change cliffordSymplecticMatrix (C₁ * C₂) =
      cliffordSymplecticMatrix C₁ * cliffordSymplecticMatrix C₂
    have hmulVec (a b : Fin n → Bool) :
        cliffordSymplecticMatrix (C₁ * C₂) *ᵥ pairEquivSumZMod2 n (a, b) =
          (cliffordSymplecticMatrix C₁ * cliffordSymplecticMatrix C₂) *ᵥ
            pairEquivSumZMod2 n (a, b) := by
      obtain ⟨s, hs⟩ := clifford_conj_pauliOp (C₁ * C₂) a b
      obtain ⟨s₂, hs₂⟩ := clifford_conj_pauliOp C₂ a b
      set p₂ := (pairEquivSumZMod2 n).symm
        (cliffordSymplecticMatrix C₂ *ᵥ pairEquivSumZMod2 n (a, b))
      obtain ⟨s₁, hs₁⟩ := clifford_conj_pauliOp C₁ p₂.1 p₂.2
      have hchain : ((C₁ * C₂).1 : Matrix _ _ ℂ) * pauliOp a b * ((C₁ * C₂).1 : Matrix _ _ ℂ)ᴴ =
          ((signVal s₂ : ℂ) * (signVal s₁ : ℂ)) •
            pauliOp
              ((pairEquivSumZMod2 n).symm
                (cliffordSymplecticMatrix C₁ *ᵥ pairEquivSumZMod2 n p₂)).1
              ((pairEquivSumZMod2 n).symm
                (cliffordSymplecticMatrix C₁ *ᵥ pairEquivSumZMod2 n p₂)).2 := by
        have hcoe : ((C₁ * C₂).1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
            (C₁.1 : Matrix _ _ ℂ) * (C₂.1 : Matrix _ _ ℂ) := by
          rw [Subgroup.coe_mul, Submonoid.coe_mul]
        rw [hcoe, Matrix.conjTranspose_mul]
        calc (C₁.1 : Matrix _ _ ℂ) * (C₂.1 : Matrix _ _ ℂ) * pauliOp a b *
              ((C₂.1 : Matrix _ _ ℂ)ᴴ * (C₁.1 : Matrix _ _ ℂ)ᴴ)
            = (C₁.1 : Matrix _ _ ℂ) *
                ((C₂.1 : Matrix _ _ ℂ) * pauliOp a b * (C₂.1 : Matrix _ _ ℂ)ᴴ) *
                (C₁.1 : Matrix _ _ ℂ)ᴴ := by simp only [Matrix.mul_assoc]
          _ = (C₁.1 : Matrix _ _ ℂ) * ((signVal s₂ : ℂ) • pauliOp p₂.1 p₂.2) *
                (C₁.1 : Matrix _ _ ℂ)ᴴ := by rw [hs₂]
          _ = ((signVal s₂ : ℂ) * (signVal s₁ : ℂ)) • _ := by
                rw [Matrix.mul_smul, Matrix.smul_mul, hs₁, smul_smul]
      have heq := hs.symm.trans hchain
      obtain ⟨ha, hb, _⟩ := pauliOp_smul_eq_iff (signVal_ne_zero_complex s) heq
      have hpair :
          (pairEquivSumZMod2 n).symm
              (cliffordSymplecticMatrix (C₁ * C₂) *ᵥ pairEquivSumZMod2 n (a, b)) =
            (pairEquivSumZMod2 n).symm
              (cliffordSymplecticMatrix C₁ *ᵥ pairEquivSumZMod2 n p₂) :=
        Prod.ext ha hb
      have hvec := (pairEquivSumZMod2 n).symm.injective hpair
      rw [hvec, ← Matrix.mulVec_mulVec]
      simp [p₂]
    ext x y
    set p := (pairEquivSumZMod2 n).symm (Pi.single y 1)
    have hv := congrFun (hmulVec p.1 p.2) x
    have hp : pairEquivSumZMod2 n (p.1, p.2) = Pi.single y 1 :=
      (pairEquivSumZMod2 n).apply_symm_apply (Pi.single y 1)
    rw [hp, Matrix.mulVec_single, Matrix.mulVec_single] at hv
    simpa [Matrix.col_apply] using hv

@[simp] theorem cliffordSymplectic_apply_inl_inl {n : ℕ} (C : cliffordGroup n) (i j : Fin n) :
    (cliffordSymplectic n C).1 (Sum.inl i) (Sum.inl j) = bitEquiv.symm (cliffordZA C j i) := by
  simp [cliffordSymplectic, cliffordSymplecticMatrix]

@[simp] theorem cliffordSymplectic_apply_inl_inr {n : ℕ} (C : cliffordGroup n) (i j : Fin n) :
    (cliffordSymplectic n C).1 (Sum.inl i) (Sum.inr j) = bitEquiv.symm (cliffordXC C j i) := by
  simp [cliffordSymplectic, cliffordSymplecticMatrix]

@[simp] theorem cliffordSymplectic_apply_inr_inl {n : ℕ} (C : cliffordGroup n) (i j : Fin n) :
    (cliffordSymplectic n C).1 (Sum.inr i) (Sum.inl j) = bitEquiv.symm (cliffordZB C j i) := by
  simp [cliffordSymplectic, cliffordSymplecticMatrix]

@[simp] theorem cliffordSymplectic_apply_inr_inr {n : ℕ} (C : cliffordGroup n) (i j : Fin n) :
    (cliffordSymplectic n C).1 (Sum.inr i) (Sum.inr j) = bitEquiv.symm (cliffordXD C j i) := by
  simp [cliffordSymplectic, cliffordSymplecticMatrix]

/-- Eq. (`eqn:SymplecticInv`, Section II, line 230): for `S = [[A, C], [B, D]] ∈ Sp(2n, 𝔽₂)`,
`S⁻¹ = Λ Sᵀ Λ = [[Dᵀ, Cᵀ], [Bᵀ, Aᵀ]]`. -/
theorem symplectic_inv_fromBlocks {n : ℕ}
    (A C B D : Matrix (Fin n) (Fin n) (ZMod 2))
    (hS : Matrix.fromBlocks A C B D ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    (⟨Matrix.fromBlocks A C B D, hS⟩⁻¹ : Matrix.symplecticGroup (Fin n) (ZMod 2)).1 =
      Matrix.fromBlocks Dᵀ Cᵀ Bᵀ Aᵀ := by
  rw [SymplecticGroup.coe_inv]
  have hnegJ : -Matrix.J (Fin n) (ZMod 2) = Matrix.J (Fin n) (ZMod 2) := by
    ext x y
    have : ∀ z : ZMod 2, -z = z := by decide
    exact this _
  rw [hnegJ, J_zmod2_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- Two unitaries with identical conjugation action on all `Z_j` and `X_j` agree up to a
global phase. -/
theorem upToGlobalPhase_of_conj_pauliZX_eq {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hZ : ∀ j : Fin n,
      (U : Matrix _ _ ℂ) * pauliZSingle j * (U : Matrix _ _ ℂ)ᴴ =
        (V : Matrix _ _ ℂ) * pauliZSingle j * (V : Matrix _ _ ℂ)ᴴ)
    (hX : ∀ j : Fin n,
      (U : Matrix _ _ ℂ) * pauliXSingle j * (U : Matrix _ _ ℂ)ᴴ =
        (V : Matrix _ _ ℂ) * pauliXSingle j * (V : Matrix _ _ ℂ)ᴴ) :
    UpToGlobalPhase U V := by
  have hVunit : (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
    have h : star (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hVunit' : (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 := by
    have h : (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        star (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp V.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hUunit : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
    have h : star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  set W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (V : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)
  have hcomm (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (hP : (U : Matrix _ _ ℂ) * P * (U : Matrix _ _ ℂ)ᴴ =
        (V : Matrix _ _ ℂ) * P * (V : Matrix _ _ ℂ)ᴴ) :
      W * P = P * W := by
    calc W * P
        = (V : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * P *
            ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ))) := by
          rw [hUunit, Matrix.mul_one]
          simp only [W, Matrix.mul_assoc]
      _ = (V : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * P * (U : Matrix _ _ ℂ)ᴴ) *
            (U : Matrix _ _ ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix _ _ ℂ)ᴴ * ((V : Matrix _ _ ℂ) * P * (V : Matrix _ _ ℂ)ᴴ) *
            (U : Matrix _ _ ℂ) := by
          rw [hP]
      _ = ((V : Matrix _ _ ℂ)ᴴ * (V : Matrix _ _ ℂ)) * P *
            ((V : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = P * W := by
          rw [hVunit, Matrix.one_mul]
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute_pauliZX (fun j ↦ hcomm _ (hZ j)) (fun j ↦ hcomm _ (hX j))
  have hUV : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      c • (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    calc (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        = ((V : Matrix _ _ ℂ) * (V : Matrix _ _ ℂ)ᴴ) * (U : Matrix _ _ ℂ) := by
          rw [hVunit', Matrix.one_mul]
      _ = (V : Matrix _ _ ℂ) * W := by simp only [W, Matrix.mul_assoc]
      _ = c • (V : Matrix _ _ ℂ) := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
  have hcnorm : ‖c‖ = 1 := by
    have h1 : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = (star c * c) • 1 := by
      rw [hUV, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVunit]
    rw [hUunit] at h1
    have h00 := congrFun (congrFun h1 0) 0
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h00
    have hsq : ‖c‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re h00
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, Complex.one_re] at hre
      exact hre.symm
    nlinarith [norm_nonneg c]
  exact (upToGlobalPhase_iff_exists_norm_one U V).mpr ⟨c, hcnorm, hUV⟩

/-! ### Canonical coset decomposition `C = C̃ P^{h, f}`
(eqs. `eqn:DecomposeC`, `eqn:CtilDefinition`) -/

/-- The canonical Clifford coset representative `C̃ = C P^{h, f}` satisfying
`C̃ Z_j C̃† = P^{a_j, b_j}` and `C̃ X_j C̃† = P^{c_j, d_j}` (eqs. `eqn:DecomposeC`,
`eqn:CtilDefinition`). -/
noncomputable def cliffordQuotRep {n : ℕ} (C : cliffordGroup n) : cliffordGroup n :=
  C * ⟨pauliOpUnitary (cliffordXSign C) (cliffordZSign C),
    pauliGroup_le_cliffordGroup n (pauliOpUnitary_mem_pauliGroup _ _)⟩

/-- Eq. (`eqn:DecomposeC`): `C = C̃ P^{h, f}`. -/
theorem clifford_decompose_quotRep {n : ℕ} (C : cliffordGroup n) :
    C.1 = (cliffordQuotRep C).1 * pauliOpUnitary (cliffordXSign C) (cliffordZSign C) := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_pauliOpUnitary]
  have hcoe : ((cliffordQuotRep C).1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (C.1 : Matrix _ _ ℂ) * pauliOp (cliffordXSign C) (cliffordZSign C) := by
    rw [cliffordQuotRep, Subgroup.coe_mul, Submonoid.coe_mul, coe_pauliOpUnitary]
  rw [hcoe, Matrix.mul_assoc, pauliOp_mul_self, Matrix.mul_one]

/-- Conjugating `Z_j` by `P^{h, f}` yields `(-1)^{f_j} Z_j`. -/
theorem pauliOp_conj_pauliZSingle {n : ℕ} (h f : Fin n → Bool) (j : Fin n) :
    pauliOp h f * pauliZSingle j * pauliOp h f = (signVal (f j) : ℂ) • pauliZSingle j := by
  rw [pauliZSingle_eq_pauliOp, pauliOp_commute_sign h f (Pi.single j true) 0, Matrix.smul_mul,
    Matrix.mul_assoc, pauliOp_mul_self, Matrix.mul_one]
  have hdot : h ⬝ᵥ (0 : Fin n → Bool) + f ⬝ᵥ Pi.single j true = f j := by
    rw [dotProduct_zero, zero_add, dotProduct, Finset.sum_eq_single j]
    · simp [Bool.mul_eq_and]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · simp
  rw [hdot]

/-- Conjugating `X_j` by `P^{h, f}` yields `(-1)^{h_j} X_j`. -/
theorem pauliOp_conj_pauliXSingle {n : ℕ} (h f : Fin n → Bool) (j : Fin n) :
    pauliOp h f * pauliXSingle j * pauliOp h f = (signVal (h j) : ℂ) • pauliXSingle j := by
  rw [pauliXSingle_eq_pauliOp, pauliOp_commute_sign h f 0 (Pi.single j true), Matrix.smul_mul,
    Matrix.mul_assoc, pauliOp_mul_self, Matrix.mul_one]
  have hdot : h ⬝ᵥ Pi.single j true + f ⬝ᵥ (0 : Fin n → Bool) = h j := by
    rw [dotProduct_zero, add_zero, dotProduct, Finset.sum_eq_single j]
    · simp [Bool.mul_eq_and]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · simp
  rw [hdot]

/-- Eq. (`eqn:CtilDefinition`), `Z_j` part: `C̃ Z_j C̃† = P^{a_j, b_j}`. -/
theorem cliffordQuotRep_conj_pauliZSingle {n : ℕ} (C : cliffordGroup n) (j : Fin n) :
    ((cliffordQuotRep C).1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliZSingle j *
        ((cliffordQuotRep C).1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      pauliOp (cliffordZA C j) (cliffordZB C j) := by
  have hcoe : ((cliffordQuotRep C).1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (C.1 : Matrix _ _ ℂ) * pauliOp (cliffordXSign C) (cliffordZSign C) := by
    rw [cliffordQuotRep, Subgroup.coe_mul, Submonoid.coe_mul, coe_pauliOpUnitary]
  rw [hcoe, Matrix.conjTranspose_mul, pauliOp_conjTranspose]
  calc (C.1 : Matrix _ _ ℂ) * pauliOp (cliffordXSign C) (cliffordZSign C) * pauliZSingle j *
        (pauliOp (cliffordXSign C) (cliffordZSign C) * (C.1 : Matrix _ _ ℂ)ᴴ)
      = (C.1 : Matrix _ _ ℂ) *
          (pauliOp (cliffordXSign C) (cliffordZSign C) * pauliZSingle j *
            pauliOp (cliffordXSign C) (cliffordZSign C)) * (C.1 : Matrix _ _ ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (signVal (cliffordZSign C j) : ℂ) •
          ((C.1 : Matrix _ _ ℂ) * pauliZSingle j * (C.1 : Matrix _ _ ℂ)ᴴ) := by
        rw [pauliOp_conj_pauliZSingle, Matrix.mul_smul, Matrix.smul_mul]
    _ = pauliOp (cliffordZA C j) (cliffordZB C j) := by
        rw [clifford_conj_pauliZSingle, smul_smul, ← Complex.ofReal_mul, signVal_mul_self,
          Complex.ofReal_one, one_smul]

/-- Eq. (`eqn:CtilDefinition`), `X_j` part: `C̃ X_j C̃† = P^{c_j, d_j}`. -/
theorem cliffordQuotRep_conj_pauliXSingle {n : ℕ} (C : cliffordGroup n) (j : Fin n) :
    ((cliffordQuotRep C).1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliXSingle j *
        ((cliffordQuotRep C).1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      pauliOp (cliffordXC C j) (cliffordXD C j) := by
  have hcoe : ((cliffordQuotRep C).1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (C.1 : Matrix _ _ ℂ) * pauliOp (cliffordXSign C) (cliffordZSign C) := by
    rw [cliffordQuotRep, Subgroup.coe_mul, Submonoid.coe_mul, coe_pauliOpUnitary]
  rw [hcoe, Matrix.conjTranspose_mul, pauliOp_conjTranspose]
  calc (C.1 : Matrix _ _ ℂ) * pauliOp (cliffordXSign C) (cliffordZSign C) * pauliXSingle j *
        (pauliOp (cliffordXSign C) (cliffordZSign C) * (C.1 : Matrix _ _ ℂ)ᴴ)
      = (C.1 : Matrix _ _ ℂ) *
          (pauliOp (cliffordXSign C) (cliffordZSign C) * pauliXSingle j *
            pauliOp (cliffordXSign C) (cliffordZSign C)) * (C.1 : Matrix _ _ ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (signVal (cliffordXSign C j) : ℂ) •
          ((C.1 : Matrix _ _ ℂ) * pauliXSingle j * (C.1 : Matrix _ _ ℂ)ᴴ) := by
        rw [pauliOp_conj_pauliXSingle, Matrix.mul_smul, Matrix.smul_mul]
    _ = pauliOp (cliffordXC C j) (cliffordXD C j) := by
        rw [clifford_conj_pauliXSingle, smul_smul, ← Complex.ofReal_mul, signVal_mul_self,
          Complex.ofReal_one, one_smul]

/-- Every Pauli operator has trivial symplectic matrix `1`. -/
theorem cliffordSymplectic_pauliOp {n : ℕ} (a b : Fin n → Bool) :
    cliffordSymplectic n
        ⟨pauliOpUnitary a b, pauliGroup_le_cliffordGroup n (pauliOpUnitary_mem_pauliGroup a b)⟩ =
      1 := by
  set P : cliffordGroup n :=
    ⟨pauliOpUnitary a b, pauliGroup_le_cliffordGroup n (pauliOpUnitary_mem_pauliGroup a b)⟩
  have hPcoe : (P.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliOp a b :=
    coe_pauliOpUnitary a b
  apply Subtype.ext
  change cliffordSymplecticMatrix P = 1
  have hZ (j : Fin n) : cliffordZA P j = Pi.single j true ∧ cliffordZB P j = 0 := by
    have h := clifford_conj_pauliZSingle P j
    have hP : (P.1 : Matrix _ _ ℂ) * pauliZSingle j * (P.1 : Matrix _ _ ℂ)ᴴ =
        (signVal (b j) : ℂ) • pauliOp (Pi.single j true) 0 := by
      rw [hPcoe, pauliOp_conjTranspose, pauliOp_conj_pauliZSingle, pauliZSingle_eq_pauliOp]
    rw [hP] at h
    obtain ⟨ha, hb, _⟩ := pauliOp_smul_eq_iff (signVal_ne_zero_complex _) h
    exact ⟨ha.symm, hb.symm⟩
  have hX (j : Fin n) : cliffordXC P j = 0 ∧ cliffordXD P j = Pi.single j true := by
    have h := clifford_conj_pauliXSingle P j
    have hP : (P.1 : Matrix _ _ ℂ) * pauliXSingle j * (P.1 : Matrix _ _ ℂ)ᴴ =
        (signVal (a j) : ℂ) • pauliOp 0 (Pi.single j true) := by
      rw [hPcoe, pauliOp_conjTranspose, pauliOp_conj_pauliXSingle, pauliXSingle_eq_pauliOp]
    rw [hP] at h
    obtain ⟨hc, hd, _⟩ := pauliOp_smul_eq_iff (signVal_ne_zero_complex _) h
    exact ⟨hc.symm, hd.symm⟩
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, (hZ j).1,
        Matrix.one_apply, Sum.inl.injEq]
      by_cases hij : i = j <;> simp [hij]
    | inr j =>
      simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, (hX j).1,
        Matrix.one_apply, reduceCtorEq, ↓reduceIte]
      simp
  | inr i =>
    cases y with
    | inl j =>
      simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, (hZ j).2,
        Matrix.one_apply, reduceCtorEq, ↓reduceIte]
      simp
    | inr j =>
      simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, (hX j).2,
        Matrix.one_apply, Sum.inr.injEq]
      by_cases hij : i = j <;> simp [hij]

theorem cliffordSymplectic_quotRep {n : ℕ} (C : cliffordGroup n) :
    cliffordSymplectic n (cliffordQuotRep C) = cliffordSymplectic n C := by
  unfold cliffordQuotRep
  rw [map_mul, cliffordSymplectic_pauliOp, mul_one]

/-- Kernel characterization of the symplectic representation: `S(C) = 1` iff `C` is a Pauli
operator up to global phase. -/
theorem cliffordSymplectic_eq_one_iff {n : ℕ} (C : cliffordGroup n) :
    cliffordSymplectic n C = 1 ↔
      ∃ (h f : Fin n → Bool), UpToGlobalPhase C.1 (pauliOpUnitary h f) := by
  constructor
  · intro hS
    have hSmat : cliffordSymplecticMatrix C = 1 := congrArg Subtype.val hS
    have hZA (j : Fin n) : cliffordZA C j = Pi.single j true := by
      ext i
      have h := congrFun (congrFun hSmat (Sum.inl i)) (Sum.inl j)
      simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        Matrix.one_apply, Sum.inl.injEq] at h
      have h' := congrArg bitEquiv h
      by_cases hij : i = j <;> simpa [hij, Bool.one_eq_true] using h'
    have hZB (j : Fin n) : cliffordZB C j = 0 := by
      ext i
      have h := congrFun (congrFun hSmat (Sum.inr i)) (Sum.inl j)
      simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
        Matrix.one_apply, reduceCtorEq, ↓reduceIte] at h
      have h' := congrArg bitEquiv h
      simpa using h'
    have hXC (j : Fin n) : cliffordXC C j = 0 := by
      ext i
      have h := congrFun (congrFun hSmat (Sum.inl i)) (Sum.inr j)
      simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
        Matrix.one_apply, reduceCtorEq, ↓reduceIte] at h
      have h' := congrArg bitEquiv h
      simpa using h'
    have hXD (j : Fin n) : cliffordXD C j = Pi.single j true := by
      ext i
      have h := congrFun (congrFun hSmat (Sum.inr i)) (Sum.inr j)
      simp only [cliffordSymplecticMatrix, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        Matrix.one_apply, Sum.inr.injEq] at h
      have h' := congrArg bitEquiv h
      by_cases hij : i = j <;> simpa [hij, Bool.one_eq_true] using h'
    refine ⟨cliffordXSign C, cliffordZSign C, ?_⟩
    apply upToGlobalPhase_of_conj_pauliZX_eq
    · intro j
      rw [clifford_conj_pauliZSingle, hZA j, hZB j, coe_pauliOpUnitary, pauliOp_conjTranspose,
        pauliOp_conj_pauliZSingle, pauliZSingle_eq_pauliOp]
    · intro j
      rw [clifford_conj_pauliXSingle, hXC j, hXD j, coe_pauliOpUnitary, pauliOp_conjTranspose,
        pauliOp_conj_pauliXSingle, pauliXSingle_eq_pauliOp]
  · rintro ⟨h, f, hphase_eq⟩
    obtain ⟨θ, hθ⟩ := (upToGlobalPhase_iff _ _).mp hphase_eq
    set P : cliffordGroup n :=
      ⟨pauliOpUnitary h f, pauliGroup_le_cliffordGroup n (pauliOpUnitary_mem_pauliGroup h f)⟩
    have hCeq : cliffordSymplectic n C = cliffordSymplectic n P := by
      apply Subtype.ext
      change cliffordSymplecticMatrix C = cliffordSymplecticMatrix P
      have hconj_eq (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
          (C.1 : Matrix _ _ ℂ) * M * (C.1 : Matrix _ _ ℂ)ᴴ =
            (P.1 : Matrix _ _ ℂ) * M * (P.1 : Matrix _ _ ℂ)ᴴ := by
        rw [hθ, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        have hphase : Complex.exp (Complex.I * (θ : ℂ)) *
            star (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
          rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          have : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
            simp [Complex.conj_I, Complex.conj_ofReal]
          rw [this, Complex.exp_zero]
        rw [mul_comm (star _), hphase, one_smul]
      have hZ (j : Fin n) : cliffordZA C j = cliffordZA P j ∧ cliffordZB C j = cliffordZB P j := by
        have h1 := (clifford_conj_pauliZSingle C j).symm.trans (hconj_eq _)
        rw [clifford_conj_pauliZSingle] at h1
        obtain ⟨ha, hb, _⟩ := pauliOp_smul_eq_iff (signVal_ne_zero_complex _) h1
        exact ⟨ha, hb⟩
      have hX (j : Fin n) : cliffordXC C j = cliffordXC P j ∧ cliffordXD C j = cliffordXD P j := by
        have h1 := (clifford_conj_pauliXSingle C j).symm.trans (hconj_eq _)
        rw [clifford_conj_pauliXSingle] at h1
        obtain ⟨hc, hd, _⟩ := pauliOp_smul_eq_iff (signVal_ne_zero_complex _) h1
        exact ⟨hc, hd⟩
      ext x y
      cases x <;> cases y <;> simp [cliffordSymplecticMatrix, hZ, hX]
    rw [hCeq, cliffordSymplectic_pauliOp]

/-- Two Cliffords with the same symplectic matrix differ by right-multiplication by a Pauli
operator and a global phase. -/
theorem cliffordSymplectic_eq_iff {n : ℕ} (C₁ C₂ : cliffordGroup n) :
    cliffordSymplectic n C₁ = cliffordSymplectic n C₂ ↔
      ∃ (h f : Fin n → Bool), UpToGlobalPhase C₁.1 (C₂.1 * pauliOpUnitary h f) := by
  have hiff : cliffordSymplectic n C₁ = cliffordSymplectic n C₂ ↔
      cliffordSymplectic n (C₂⁻¹ * C₁) = 1 := by
    rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
  rw [hiff, cliffordSymplectic_eq_one_iff]
  constructor
  · rintro ⟨h, f, hphase_eq⟩
    obtain ⟨θ, hθ⟩ := (upToGlobalPhase_iff _ _).mp hphase_eq
    refine ⟨h, f, (upToGlobalPhase_iff _ _).mpr ⟨θ, ?_⟩⟩
    have hmul := congrArg ((C₂.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ·) hθ
    have hC2 : (C₂.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        ((C₂.1⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Submonoid.coe_mul] at hmul
    rw [← Matrix.mul_assoc, hC2, Matrix.one_mul, Matrix.mul_smul, coe_pauliOpUnitary] at hmul
    simpa [Submonoid.coe_mul, coe_pauliOpUnitary] using hmul
  · rintro ⟨h, f, hphase_eq⟩
    obtain ⟨θ, hθ⟩ := (upToGlobalPhase_iff _ _).mp hphase_eq
    refine ⟨h, f, (upToGlobalPhase_iff _ _).mpr ⟨θ, ?_⟩⟩
    have hmul := congrArg
      (((C₂.1⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) * ·) hθ
    have hC2 : ((C₂.1⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) *
        (C₂.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Submonoid.coe_mul]
    rw [Submonoid.coe_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hC2, Matrix.one_mul] at hmul
    exact hmul

/-! ### Lemma 3 (`eqn:StarTransform`, Section III.B, lines 466–507) -/

/-- The bit strings `(α, β)` associated with a symplectic matrix `S = [[A, C], [B, D]]`:
`α_r = c_r · d_r` and `β_r = a_r · b_r` (Section III.B, Lemma 3 and Section III.A, line 317). -/
def cliffordStarOffset {n : ℕ} (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    (Fin n → Bool) × (Fin n → Bool) :=
  (fun r ↦ (fun i ↦ bitEquiv (S.1 (Sum.inl i) (Sum.inr r))) ⬝ᵥ
      (fun i ↦ bitEquiv (S.1 (Sum.inr i) (Sum.inr r))),
   fun r ↦ (fun i ↦ bitEquiv (S.1 (Sum.inl i) (Sum.inl r))) ⬝ᵥ
      (fun i ↦ bitEquiv (S.1 (Sum.inr i) (Sum.inl r))))

theorem cliffordStarOffset_cliffordSymplectic_fst {n : ℕ} (C : cliffordGroup n) (r : Fin n) :
    (cliffordStarOffset (cliffordSymplectic n C)).1 r = cliffordXC C r ⬝ᵥ cliffordXD C r := by
  simp [cliffordStarOffset, cliffordSymplectic, cliffordSymplecticMatrix]

theorem cliffordStarOffset_cliffordSymplectic_snd {n : ℕ} (C : cliffordGroup n) (r : Fin n) :
    (cliffordStarOffset (cliffordSymplectic n C)).2 r = cliffordZA C r ⬝ᵥ cliffordZB C r := by
  simp [cliffordStarOffset, cliffordSymplectic, cliffordSymplecticMatrix]

/-- The affine offset `F_0 = S F ∈ 𝔽₂^{2n}` in Lemma 1 (`eqn:AffineTransform`, line 343),
depending solely on the symplectic matrix `S`. -/
def cliffordAffineOffset {n : ℕ} (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    Fin n ⊕ Fin n → ZMod 2 :=
  S.1 *ᵥ pairEquivSumZMod2 n (cliffordStarOffset S)

theorem cliffordAffineOffset_eq {n : ℕ} (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    cliffordAffineOffset S = S.1 *ᵥ pairEquivSumZMod2 n (cliffordStarOffset S) := by
  rfl

/-- **Lemma 3 (`eqn:StarTransform`, Section III.B, lines 466–507)**:
For any `n`-qubit Clifford unitary `C ∈ 𝒞_n`, its entrywise complex conjugate in the
computational basis satisfies `C^* = e^{i θ} C P^{α, β}` for some `θ ∈ ℝ`, where
`α_r = c_r · d_r` and `β_r = a_r · b_r`. -/
theorem clifford_conj_eq_mul_pauli {n : ℕ} (C : cliffordGroup n) :
    let αβ := cliffordStarOffset (cliffordSymplectic n C)
    UpToGlobalPhase (unitaryConj C.1) (C.1 * pauliOpUnitary αβ.1 αβ.2) := by
  intro αβ
  apply upToGlobalPhase_of_conj_pauliZX_eq
  · intro j
    have hconj : (unitaryConj C.1 : Matrix _ _ ℂ) * pauliZSingle j *
        (unitaryConj C.1 : Matrix _ _ ℂ)ᴴ =
        ((C.1 : Matrix _ _ ℂ) * pauliZSingle j * (C.1 : Matrix _ _ ℂ)ᴴ).map star := by
      rw [matrix_map_star_mul, matrix_map_star_mul, matrix_map_star_conjTranspose,
        pauliZSingle_conj, coe_unitaryConj]
    rw [hconj, clifford_conj_pauliZSingle, matrix_map_star_smul_real,
      pauliOp_conj, smul_smul,
      Submonoid.coe_mul, coe_pauliOpUnitary, Matrix.conjTranspose_mul, pauliOp_conjTranspose]
    symm
    calc (C.1 : Matrix _ _ ℂ) * pauliOp αβ.1 αβ.2 * pauliZSingle j *
          (pauliOp αβ.1 αβ.2 * (C.1 : Matrix _ _ ℂ)ᴴ)
        = (C.1 : Matrix _ _ ℂ) *
            (pauliOp αβ.1 αβ.2 * pauliZSingle j * pauliOp αβ.1 αβ.2) *
            (C.1 : Matrix _ _ ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (signVal (αβ.2 j) : ℂ) •
            ((C.1 : Matrix _ _ ℂ) * pauliZSingle j * (C.1 : Matrix _ _ ℂ)ᴴ) := by
          rw [pauliOp_conj_pauliZSingle, Matrix.mul_smul, Matrix.smul_mul]
      _ = ((signVal (cliffordZSign C j) : ℂ) *
            (signVal (cliffordZA C j ⬝ᵥ cliffordZB C j) : ℂ)) •
            pauliOp (cliffordZA C j) (cliffordZB C j) := by
          rw [clifford_conj_pauliZSingle, smul_smul, cliffordStarOffset_cliffordSymplectic_snd,
            mul_comm]
  · intro j
    have hconj : (unitaryConj C.1 : Matrix _ _ ℂ) * pauliXSingle j *
        (unitaryConj C.1 : Matrix _ _ ℂ)ᴴ =
        ((C.1 : Matrix _ _ ℂ) * pauliXSingle j * (C.1 : Matrix _ _ ℂ)ᴴ).map star := by
      rw [matrix_map_star_mul, matrix_map_star_mul, matrix_map_star_conjTranspose,
        pauliXSingle_conj, coe_unitaryConj]
    rw [hconj, clifford_conj_pauliXSingle, matrix_map_star_smul_real,
      pauliOp_conj, smul_smul,
      Submonoid.coe_mul, coe_pauliOpUnitary, Matrix.conjTranspose_mul, pauliOp_conjTranspose]
    symm
    calc (C.1 : Matrix _ _ ℂ) * pauliOp αβ.1 αβ.2 * pauliXSingle j *
          (pauliOp αβ.1 αβ.2 * (C.1 : Matrix _ _ ℂ)ᴴ)
        = (C.1 : Matrix _ _ ℂ) *
            (pauliOp αβ.1 αβ.2 * pauliXSingle j * pauliOp αβ.1 αβ.2) *
            (C.1 : Matrix _ _ ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (signVal (αβ.1 j) : ℂ) •
            ((C.1 : Matrix _ _ ℂ) * pauliXSingle j * (C.1 : Matrix _ _ ℂ)ᴴ) := by
          rw [pauliOp_conj_pauliXSingle, Matrix.mul_smul, Matrix.smul_mul]
      _ = ((signVal (cliffordXSign C j) : ℂ) *
            (signVal (cliffordXC C j ⬝ᵥ cliffordXD C j) : ℂ)) •
            pauliOp (cliffordXC C j) (cliffordXD C j) := by
          rw [clifford_conj_pauliXSingle, smul_smul, cliffordStarOffset_cliffordSymplectic_fst,
            mul_comm]

/-- Transpose corollary of Lemma 3 (`eqn:StarTransform`):
`Cᵀ = e^{-i θ} P^{α, β} C†`. -/
theorem clifford_transpose_eq_pauli_mul_conjTranspose {n : ℕ} (C : cliffordGroup n) :
    let αβ := cliffordStarOffset (cliffordSymplectic n C)
    ∃ θ : ℝ, (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ =
      Complex.exp (Complex.I * θ) • (pauliOp αβ.1 αβ.2 * (C.1 : Matrix _ _ ℂ)ᴴ) := by
  intro αβ
  obtain ⟨θ, hθ⟩ := (upToGlobalPhase_iff _ _).mp (clifford_conj_eq_mul_pauli C)
  refine ⟨-θ, ?_⟩
  have htr : (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ =
      (unitaryConj C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [htr, hθ, Submonoid.coe_mul, coe_pauliOpUnitary, conjTranspose_smul, conjTranspose_mul,
    pauliOp_conjTranspose]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal]

/-- Combining Lemma 3 with the symplectic action (Section III.B, lines 538–549):
for any `C ∈ 𝒞_n` and `i, j ∈ {0, 1}^n`, `C P^{i, j} Cᵀ` equals `P^{S(i, j) + F_0}` up to a
unit-modulus scalar phase. -/
theorem clifford_conj_transpose_pauliOp {n : ℕ} (C : cliffordGroup n) (i j : Fin n → Bool) :
    let kl := (pairEquivSumZMod2 n).symm
      ((cliffordSymplectic n C).1 *ᵥ pairEquivSumZMod2 n (i, j) +
        cliffordAffineOffset (cliffordSymplectic n C))
    UpToGlobalPhase (C.1 * pauliOpUnitary i j * unitaryTranspose C.1)
      (pauliOpUnitary kl.1 kl.2) := by
  intro kl
  set αβ := cliffordStarOffset (cliffordSymplectic n C)
  obtain ⟨θ, hθ⟩ := clifford_transpose_eq_pauli_mul_conjTranspose C
  obtain ⟨k, hk⟩ := pauliOp_mul_exists_phase i j αβ.1 αβ.2
  obtain ⟨s, hs⟩ := clifford_conj_pauliOp C (i + αβ.1) (j + αβ.2)
  have hkl :
      (pairEquivSumZMod2 n).symm
          (cliffordSymplecticMatrix C *ᵥ pairEquivSumZMod2 n (i + αβ.1, j + αβ.2)) = kl := by
    simp only [kl, cliffordAffineOffset, cliffordSymplectic, MonoidHom.coe_mk, OneHom.coe_mk,
      pairEquivSumZMod2_add, Matrix.mulVec_add, αβ]
  rw [upToGlobalPhase_iff_exists_norm_one]
  refine ⟨Complex.exp (Complex.I * θ) * Complex.I ^ (k : ℕ) * (signVal s : ℂ), ?_, ?_⟩
  · rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_pow,
      Complex.norm_I, one_pow, Complex.norm_real, Real.norm_eq_abs]
    cases s <;> simp [signVal]
  · rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_pauliOpUnitary, coe_pauliOpUnitary,
      coe_unitaryTranspose, hθ, Matrix.mul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauliOp i j), hk, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, hs, hkl, smul_smul, smul_smul]

end Papers.arxiv_2505_08069
