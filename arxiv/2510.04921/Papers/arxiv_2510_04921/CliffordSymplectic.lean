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

public import Papers.arxiv_2510_04921.LinearOps
import Mathlib.Tactic.LinearCombination

/-!
# Symplectic Representation of Clifford Operations and Elementary Layers

This module develops the Pauli-string algebra (`pauliString_mul`, `pauliString_zero`,
`pauliString_mul_self`), symplectic representation `Sp(2n, 𝔽₂)` of
`IsCliffordUnitary` operations, Schur's lemma via `Cslib.Quantum.sum_pauliTwirl`, and exact
Pauli-conjugation formulas for single-qubit layers (`singleQubitLayer`), CZ layers
(`czGraphLayer`), and linear CNOT unitaries (`linearPermUnitary`), supporting Section 4.2
(`CliffordDecomp`) and Section 4.3 (`LowerBounds`) of Cleve–Ding–Schaeffer (`arXiv:2510.04921`).
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Pauli-string multiplication, commutation, and Hermitian normalization -/

private theorem boolVec_add_self {n : ℕ} (a : Fin n → Bool) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  cases a i <;> rfl

theorem pauliString_mul {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → Bool) :
    pauliString a₁ b₁ * pauliString a₂ b₂ =
      (signVal (b₁ ⬝ᵥ a₂) : ℂ) • pauliString (a₁ + a₂) (b₁ + b₂) := by
  unfold pauliString
  calc pauliXPow a₁ * pauliZPow b₁ * (pauliXPow a₂ * pauliZPow b₂)
      = pauliXPow a₁ * (pauliZPow b₁ * pauliXPow a₂) * pauliZPow b₂ := by
          simp only [Matrix.mul_assoc]
    _ = pauliXPow a₁ * ((signVal (a₂ ⬝ᵥ b₁) : ℂ) • (pauliXPow a₂ * pauliZPow b₁)) *
          pauliZPow b₂ := by rw [pauliZPow_mul_pauliXPow]
    _ = (signVal (b₁ ⬝ᵥ a₂) : ℂ) •
          ((pauliXPow a₁ * pauliXPow a₂) * (pauliZPow b₁ * pauliZPow b₂)) := by
        rw [dotProduct_comm b₁ a₂, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
    _ = (signVal (b₁ ⬝ᵥ a₂) : ℂ) • (pauliXPow (a₁ + a₂) * pauliZPow (b₁ + b₂)) := by
        rw [pauliXPow_mul, pauliZPow_mul]

theorem pauliString_comm_sign {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → Bool) :
    pauliString a₁ b₁ * pauliString a₂ b₂ =
      (signVal (a₁ ⬝ᵥ b₂ + b₁ ⬝ᵥ a₂) : ℂ) • (pauliString a₂ b₂ * pauliString a₁ b₁) := by
  rw [pauliString_mul, pauliString_mul, smul_smul, add_comm a₂ a₁, add_comm b₂ b₁]
  congr 1
  have hsq : (signVal (b₂ ⬝ᵥ a₁) : ℂ) * signVal (b₂ ⬝ᵥ a₁) = 1 := by
    exact_mod_cast signVal_mul_self (b₂ ⬝ᵥ a₁)
  have hadd : (signVal (a₁ ⬝ᵥ b₂ + b₁ ⬝ᵥ a₂) : ℂ) =
      signVal (b₂ ⬝ᵥ a₁) * signVal (b₁ ⬝ᵥ a₂) := by
    rw [dotProduct_comm b₂ a₁]
    change (signVal ((a₁ ⬝ᵥ b₂) ^^ (b₁ ⬝ᵥ a₂)) : ℂ) = _
    exact_mod_cast signVal_xor _ _
  rw [hadd]
  linear_combination -(signVal (b₁ ⬝ᵥ a₂) : ℂ) * hsq

theorem pauliString_zero (n : ℕ) :
    pauliString (0 : Fin n → Bool) (0 : Fin n → Bool) = 1 := by
  rw [pauliString, pauliXPow_zero, pauliZPow_zero, Matrix.one_mul]

theorem pauliString_mul_self {n : ℕ} (a b : Fin n → Bool) :
    pauliString a b * pauliString a b = (signVal (a ⬝ᵥ b) : ℂ) • 1 := by
  rw [pauliString_mul, boolVec_add_self, boolVec_add_self, pauliString_zero, dotProduct_comm]

theorem pauliString_conjTranspose {n : ℕ} (a b : Fin n → Bool) :
    (pauliString a b)ᴴ = (signVal (a ⬝ᵥ b) : ℂ) • pauliString a b := by
  rw [pauliString, conjTranspose_mul, (pauliXPow_isHermitian a).eq, (pauliZPow_isHermitian b).eq,
    pauliZPow_mul_pauliXPow]

/-- Uniqueness of Pauli-string representation up to nonzero scalar. -/
theorem pauliString_smul_eq_iff {n : ℕ} {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0)
    {a₁ b₁ a₂ b₂ : Fin n → Bool}
    (h : c₁ • pauliString a₁ b₁ = c₂ • pauliString a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have ha : a₁ = a₂ := by
    have h0 := congrFun (congrFun h 0) a₁
    simp only [Matrix.smul_apply, smul_eq_mul, pauliString_apply, zero_add, ↓reduceIte] at h0
    by_contra hne
    rw [ite_eq_right hne, mul_zero] at h0
    have hs : (signVal (b₁ ⬝ᵥ a₁) : ℂ) ≠ 0 := by
      cases b₁ ⬝ᵥ a₁ <;> simp
    exact mul_ne_zero hc₁ hs h0
  subst ha
  have hc : c₁ = c₂ := by
    have h0 := congrFun (congrFun h a₁) 0
    simp only [Matrix.smul_apply, smul_eq_mul, pauliString_apply, boolVec_add_self, ↓reduceIte,
      dotProduct_zero] at h0
    have hs0 : signVal (0 : Bool) = 1 := signVal_false
    simpa [hs0] using h0
  subst hc
  refine ⟨rfl, ?_, rfl⟩
  funext j
  have hj := congrFun (congrFun h (Pi.single j true + a₁)) (Pi.single j true)
  simp only [Matrix.smul_apply, smul_eq_mul, pauliString_apply, add_assoc, boolVec_add_self,
    add_zero, ↓reduceIte] at hj
  have h1 : b₁ ⬝ᵥ Pi.single j true = b₁ j := by
    rw [dotProduct, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]; cases b₁ j <;> rfl
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : b₂ ⬝ᵥ Pi.single j true = b₂ j := by
    rw [dotProduct, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]; cases b₂ j <;> rfl
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1, h2] at hj
  have hsign : (signVal (b₁ j) : ℂ) = signVal (b₂ j) := mul_left_cancel₀ hc₁ hj
  cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp [hb1, hb2] at hsign ⊢ <;> norm_num at hsign

/-- Hermitian involutive Pauli string `i^{a·b} X^a Z^b`. -/
noncomputable def hermPauli {n : ℕ} (a b : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (if a ⬝ᵥ b then Complex.I else 1) • pauliString a b

theorem hermPauli_eq_smul_pauliString {n : ℕ} (a b : Fin n → Bool) :
    hermPauli a b = (if a ⬝ᵥ b then Complex.I else 1) • pauliString a b := by rfl

theorem hermPauli_mul_self {n : ℕ} (a b : Fin n → Bool) :
    hermPauli a b * hermPauli a b = 1 := by
  rw [hermPauli, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliString_mul_self, smul_smul]
  cases hab : a ⬝ᵥ b <;> simp

theorem hermPauli_isHermitian {n : ℕ} (a b : Fin n → Bool) :
    (hermPauli a b).IsHermitian := by
  rw [Matrix.IsHermitian, hermPauli, conjTranspose_smul, pauliString_conjTranspose, smul_smul]
  cases hab : a ⬝ᵥ b <;> simp

theorem hermPauli_eq_pauliString_of_dot_false {n : ℕ} {a b : Fin n → Bool} (h : a ⬝ᵥ b = false) :
    hermPauli a b = pauliString a b := by
  simp [hermPauli, h]

/-- Single-qubit Pauli `X_j` on qubit `j : Fin n`. -/
noncomputable def pauliXBasis (n : ℕ) (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliString (Pi.single j true) 0

theorem pauliXBasis_eq_pauliString (n : ℕ) (j : Fin n) :
    pauliXBasis n j = pauliString (Pi.single j true) 0 := by rfl

/-- Single-qubit Pauli `Z_j` on qubit `j : Fin n`. -/
noncomputable def pauliZBasis (n : ℕ) (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliString 0 (Pi.single j true)

theorem pauliZBasis_eq_pauliString (n : ℕ) (j : Fin n) :
    pauliZBasis n j = pauliString 0 (Pi.single j true) := by rfl

theorem pauliXBasis_eq_placeOne (n : ℕ) (j : Fin n) :
    pauliXBasis n j = ((placeOne Gate.not j).matrix : Matrix _ _ ℂ) := by
  ext y x
  rw [pauliXBasis, pauliString_apply, placeOne_matrix_apply, Gate.not_apply]
  have hs : signVal ((0 : Fin n → Bool) ⬝ᵥ x) = 1 := by rw [zero_dotProduct]; exact signVal_false
  rw [hs, Complex.ofReal_one]
  have hiff : (x = y + Pi.single j true) ↔ ((∀ k, k ≠ j → y k = x k) ∧ y j = !x j) := by
    constructor
    · intro h; subst h
      refine ⟨fun k hk => by simp [Pi.single_eq_of_ne hk], ?_⟩
      simp only [Pi.add_apply, Pi.single_eq_same]; cases y j <;> decide
    · rintro ⟨hoff, hon⟩
      funext k
      by_cases hkj : k = j
      · subst hkj; simp only [Pi.add_apply, Pi.single_eq_same, hon]
        cases x k <;> decide
      · simp [Pi.single_eq_of_ne hkj, hoff k hkj]
  by_cases h : x = y + Pi.single j true
  · have h' := hiff.mp h
    rw [ite_eq_left h, ite_eq_left h'.1, ite_eq_left (funext fun _ => h'.2)]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ k, k ≠ j → y k = x k
    · have h2 : (fun _ : Fin 1 => y j) ≠ (fun _ : Fin 1 => !x j) := fun he =>
        h (hiff.mpr ⟨h1, congrFun he 0⟩)
      rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

theorem pauliZBasis_eq_placeOne (n : ℕ) (j : Fin n) :
    pauliZBasis n j = ((placeOne Gate.pauliZ j).matrix : Matrix _ _ ℂ) := by
  ext y x
  rw [pauliZBasis, pauliString_apply, placeOne_matrix_apply, Gate.pauliZ_apply, add_zero]
  have hdot : Pi.single j true ⬝ᵥ x = x j := by
    rw [dotProduct, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]; cases x j <;> rfl
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hdot]
  have hiff : x = y ↔ (∀ k, k ≠ j → y k = x k) ∧ y j = x j := by
    constructor
    · intro h; subst h; exact ⟨fun _ _ => rfl, rfl⟩
    · rintro ⟨hoff, hon⟩; funext k; by_cases hkj : k = j
      · subst hkj; exact hon.symm
      · exact (hoff k hkj).symm
  by_cases h : x = y
  · have h' := hiff.mp h
    rw [ite_eq_left h, ite_eq_left h'.1, ite_eq_left h'.2]
    cases hx : x j <;> simp [h'.2, hx]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ k, k ≠ j → y k = x k
    · have h2 : y j ≠ x j := fun he => h (hiff.mpr ⟨h1, he⟩)
      rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

theorem pauliXBasis_mul_self (n : ℕ) (j : Fin n) :
    pauliXBasis n j * pauliXBasis n j = 1 := by
  rw [pauliXBasis, pauliString_mul_self, dotProduct_zero]
  have h0 : signVal (0 : Bool) = 1 := signVal_false
  simp [h0]

theorem pauliZBasis_mul_self (n : ℕ) (j : Fin n) :
    pauliZBasis n j * pauliZBasis n j = 1 := by
  rw [pauliZBasis, pauliString_mul_self, zero_dotProduct]
  have h0 : signVal (0 : Bool) = 1 := signVal_false
  simp [h0]

/-! ### Pauli-twirl uniqueness: matching generator conjugations determines a unitary up to phase -/

private theorem unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (U : unitaryGroup α ℂ) :
    (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp U.2)

private theorem unitary_conjTranspose_mul {α : Type*} [Fintype α] [DecidableEq α]
    (U : unitaryGroup α ℂ) :
    (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp U.2)

/-- If a unitary `W` commutes with all single-qubit `X_j` and `Z_j`, then `W` is a global phase
times the identity (`UpToPhase W 1`). -/
theorem upToPhase_one_of_commute_generators {n : ℕ} (W : unitaryGroup (Fin n → Bool) ℂ)
    (hX : ∀ j : Fin n,
      (W : Matrix _ _ ℂ) * pauliXBasis n j = pauliXBasis n j * (W : Matrix _ _ ℂ))
    (hZ : ∀ j : Fin n,
      (W : Matrix _ _ ℂ) * pauliZBasis n j = pauliZBasis n j * (W : Matrix _ _ ℂ)) :
    UpToPhase W 1 := by
  have hcomm_X : ∀ a : Fin n → Bool,
      (W : Matrix _ _ ℂ) * pauliXPow a = pauliXPow a * (W : Matrix _ _ ℂ) := by
    intro a
    have haux : ∀ S : Finset (Fin n),
        (W : Matrix _ _ ℂ) * pauliXPow (fun j => decide (j ∈ S)) =
          pauliXPow (fun j => decide (j ∈ S)) * (W : Matrix _ _ ℂ) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0 : (fun j : Fin n => decide (j ∈ (∅ : Finset (Fin n)))) = 0 := by
          funext _; simp; rfl
        rw [h0, pauliXPow_zero, Matrix.mul_one, Matrix.one_mul]
      | insert j S hj ih =>
        have hadd : (fun k : Fin n => decide (k ∈ insert j S)) =
            Pi.single j true + fun k => decide (k ∈ S) := by
          funext k
          by_cases hkj : k = j
          · subst hkj
            simp only [Finset.mem_insert_self, decide_true, Pi.add_apply, Pi.single_eq_same,
              hj, decide_false]
            rfl
          · simp [hkj]
        rw [hadd, ← pauliXPow_mul]
        have hXj : pauliXPow (Pi.single j true) = pauliXBasis n j := by
          simp [pauliXBasis, pauliString, pauliZPow_zero]
        rw [hXj, ← Matrix.mul_assoc, hX j, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
    have ha : a = fun j => decide (j ∈ Finset.univ.filter fun k => a k = true) := by
      funext j; cases ha_j : a j <;> simp [ha_j]
    rw [ha]; exact haux _
  have hcomm_Z : ∀ b : Fin n → Bool,
      (W : Matrix _ _ ℂ) * pauliZPow b = pauliZPow b * (W : Matrix _ _ ℂ) := by
    intro b
    have haux : ∀ S : Finset (Fin n),
        (W : Matrix _ _ ℂ) * pauliZPow (fun j => decide (j ∈ S)) =
          pauliZPow (fun j => decide (j ∈ S)) * (W : Matrix _ _ ℂ) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0 : (fun j : Fin n => decide (j ∈ (∅ : Finset (Fin n)))) = 0 := by
          funext _; simp; rfl
        rw [h0, pauliZPow_zero, Matrix.mul_one, Matrix.one_mul]
      | insert j S hj ih =>
        have hadd : (fun k : Fin n => decide (k ∈ insert j S)) =
            Pi.single j true + fun k => decide (k ∈ S) := by
          funext k
          by_cases hkj : k = j
          · subst hkj
            simp only [Finset.mem_insert_self, decide_true, Pi.add_apply, Pi.single_eq_same,
              hj, decide_false]
            rfl
          · simp [hkj]
        rw [hadd, ← pauliZPow_mul]
        have hZj : pauliZPow (Pi.single j true) = pauliZBasis n j := by
          simp [pauliZBasis, pauliString, pauliXPow_zero]
        rw [hZj, ← Matrix.mul_assoc, hZ j, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
    have hb : b = fun j => decide (j ∈ Finset.univ.filter fun k => b k = true) := by
      funext j; cases hb_j : b j <;> simp [hb_j]
    rw [hb]; exact haux _
  have hconj : ∀ a b : Fin n → Bool,
      pauliString a b * (W : Matrix _ _ ℂ) * (pauliString a b)ᴴ = (W : Matrix _ _ ℂ) := by
    intro a b
    have hcomm : pauliString a b * (W : Matrix _ _ ℂ) = (W : Matrix _ _ ℂ) * pauliString a b := by
      rw [pauliString, Matrix.mul_assoc, ← hcomm_Z b, ← Matrix.mul_assoc, ← hcomm_X a,
        Matrix.mul_assoc]
    rw [hcomm, Matrix.mul_assoc, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (pauliString_mem_unitaryGroup a b), Matrix.mul_one]
  have htwirl := sum_pauliTwirl (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  simp_rw [hconj] at htwirl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow,
    Nat.cast_ofNat] at htwirl
  let c : ℂ := Matrix.trace (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) / (2 : ℂ) ^ n
  have hW_eq : (W : Matrix _ _ ℂ) = c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have h4ne : ((2 : ℂ) ^ n * (2 : ℂ) ^ n) ≠ 0 := mul_ne_zero h2ne h2ne
    have hmul : ((2 : ℂ) ^ n * (2 : ℂ) ^ n) • (W : Matrix _ _ ℂ) =
        ((2 : ℂ) ^ n * (2 : ℂ) ^ n) • (c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
      rw [smul_smul]
      have h1 : (2 : ℂ) ^ n * (2 : ℂ) ^ n * c =
          (2 : ℂ) ^ n * Matrix.trace (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        dsimp only [c]; field_simp
      rw [h1]
      exact htwirl
    exact smul_right_injective _ h4ne hmul
  rw [upToPhase_iff]
  refine ⟨c, ?_, by simpa using hW_eq⟩
  have h1 := unitary_mul_conjTranspose W
  rw [hW_eq, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul] at h1
  have h00 := congrFun (congrFun h1 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hnsq : ‖c‖ ^ 2 = 1 := by
    have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hcc] at h00
    exact_mod_cast h00
  nlinarith [norm_nonneg c]

/-- Two unitaries with identical conjugation action on all single-qubit `X_j` and `Z_j` are equal
up to a global phase. -/
theorem upToPhase_of_pauli_conj_eq {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ)
    (hX : ∀ j : Fin n,
      (U : Matrix _ _ ℂ) * pauliXBasis n j * (U : Matrix _ _ ℂ)ᴴ =
        (V : Matrix _ _ ℂ) * pauliXBasis n j * (V : Matrix _ _ ℂ)ᴴ)
    (hZ : ∀ j : Fin n,
      (U : Matrix _ _ ℂ) * pauliZBasis n j * (U : Matrix _ _ ℂ)ᴴ =
        (V : Matrix _ _ ℂ) * pauliZBasis n j * (V : Matrix _ _ ℂ)ᴴ) :
    UpToPhase U V := by
  have hcomm : ∀ P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      (U : Matrix _ _ ℂ) * P * (U : Matrix _ _ ℂ)ᴴ =
        (V : Matrix _ _ ℂ) * P * (V : Matrix _ _ ℂ)ᴴ →
      ((V⁻¹ * U : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) * P =
        P * ((V⁻¹ * U : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) := by
    intro P hP
    let Um : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U
    let Vm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := V
    have hVinv : ((V⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) = Vmᴴ := rfl
    change (Vmᴴ * Um) * P = P * (Vmᴴ * Um)
    calc (Vmᴴ * Um) * P
        = Vmᴴ * (Um * P * (Umᴴ * Um)) := by
            rw [unitary_conjTranspose_mul U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Vmᴴ * (Um * P * Umᴴ) * Um := by simp only [Matrix.mul_assoc]
      _ = Vmᴴ * (Vm * P * Vmᴴ) * Um := by rw [hP]
      _ = (Vmᴴ * Vm) * P * Vmᴴ * Um := by simp only [Matrix.mul_assoc]
      _ = P * (Vmᴴ * Um) := by
            rw [unitary_conjTranspose_mul V, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hW : UpToPhase (V⁻¹ * U) 1 :=
    upToPhase_one_of_commute_generators (V⁻¹ * U)
      (fun j => hcomm (pauliXBasis n j) (hX j))
      (fun j => hcomm (pauliZBasis n j) (hZ j))
  simpa using (UpToPhase.refl V).mul hW

/-! ### Symplectic group `Sp(2n, 𝔽₂)` -/

/-- A `(2n × 2n)` binary matrix `M` is **symplectic** (`M ∈ Sp(2n, 𝔽₂)`) if `Mᵀ Ω M = Ω` where
`Ω = [[0, I], [I, 0]] = (swapBlocksGL n).val`. -/
def IsSymplectic {n : ℕ} (M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)) : Prop :=
  Mᵀ * (swapBlocksGL n).val * M = (swapBlocksGL n).val

theorem isSymplectic_iff {n : ℕ} (M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)) :
    IsSymplectic M ↔ Mᵀ * (swapBlocksGL n).val * M = (swapBlocksGL n).val := by rfl

theorem swapBlocksGL_val_mul_self (n : ℕ) :
    (swapBlocksGL n).val * (swapBlocksGL n).val = 1 := by
  rw [swapBlocksGL_val, fromBlocksFin_mul]
  simp [fromBlocksFin_one]

theorem isSymplectic_one (n : ℕ) :
    IsSymplectic (1 : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)) := by
  simp [IsSymplectic]

theorem IsSymplectic.mul {n : ℕ} {M₁ M₂ : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)}
    (h₁ : IsSymplectic M₁) (h₂ : IsSymplectic M₂) : IsSymplectic (M₁ * M₂) := by
  rw [IsSymplectic, Matrix.transpose_mul]
  calc M₂ᵀ * M₁ᵀ * (swapBlocksGL n).val * (M₁ * M₂)
      = M₂ᵀ * (M₁ᵀ * (swapBlocksGL n).val * M₁) * M₂ := by simp only [Matrix.mul_assoc]
    _ = (swapBlocksGL n).val := by rw [h₁, h₂]

/-- The symplectic inverse `Ω Mᵀ Ω` satisfies `(Ω Mᵀ Ω) * M = 1` and `M * (Ω Mᵀ Ω) = 1`. -/
theorem IsSymplectic.inv_mul {n : ℕ} {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)}
    (hM : IsSymplectic M) :
    ((swapBlocksGL n).val * Mᵀ * (swapBlocksGL n).val) * M = 1 := by
  calc (swapBlocksGL n).val * Mᵀ * (swapBlocksGL n).val * M
      = (swapBlocksGL n).val * (Mᵀ * (swapBlocksGL n).val * M) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hM, swapBlocksGL_val_mul_self]

theorem IsSymplectic.mul_inv {n : ℕ} {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)}
    (hM : IsSymplectic M) :
    M * ((swapBlocksGL n).val * Mᵀ * (swapBlocksGL n).val) = 1 :=
  _root_.mul_eq_one_comm.mp hM.inv_mul

theorem IsSymplectic.transpose {n : ℕ} {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)}
    (hM : IsSymplectic M) : IsSymplectic Mᵀ := by
  rw [IsSymplectic, Matrix.transpose_transpose]
  calc M * (swapBlocksGL n).val * Mᵀ
      = (M * ((swapBlocksGL n).val * Mᵀ * (swapBlocksGL n).val)) * (swapBlocksGL n).val := by
        simp only [Matrix.mul_assoc, swapBlocksGL_val_mul_self, Matrix.mul_one]
    _ = (swapBlocksGL n).val := by rw [hM.mul_inv, Matrix.one_mul]

/-- Convert a symplectic matrix into `GL (Fin (n + n)) (ZMod 2)`. -/
def IsSymplectic.toGL {n : ℕ} {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)}
    (hM : IsSymplectic M) : GL (Fin (n + n)) (ZMod 2) where
  val := M
  inv := (swapBlocksGL n).val * Mᵀ * (swapBlocksGL n).val
  val_inv := hM.mul_inv
  inv_val := hM.inv_mul

theorem fromBlocksFin_transpose {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (fromBlocksFin A B C D)ᵀ = fromBlocksFin Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, fromBlocksFin_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

theorem isSymplectic_fromBlocksFin_iff {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsSymplectic (fromBlocksFin A B C D) ↔
      Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D + Cᵀ * B = 1 := by
  rw [IsSymplectic, fromBlocksFin_transpose, swapBlocksGL_val, fromBlocksFin_mul, fromBlocksFin_mul]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  constructor
  · intro h
    have h11 : Cᵀ * A + Aᵀ * C = 0 := by
      ext i j
      have := congrFun (congrFun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
      rw [fromBlocksFin_apply, fromBlocksFin_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at this
      exact this
    have h12 : Cᵀ * B + Aᵀ * D = 1 := by
      ext i j
      have := congrFun (congrFun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inr j))
      rw [fromBlocksFin_apply, fromBlocksFin_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at this
      exact this
    have h22 : Dᵀ * B + Bᵀ * D = 0 := by
      ext i j
      have := congrFun (congrFun h (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
      rw [fromBlocksFin_apply, fromBlocksFin_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at this
      exact this
    refine ⟨?_, ?_, by rw [add_comm]; exact h12⟩
    · ext i j
      have := congrFun (congrFun h11 i) j
      simp only [Matrix.add_apply, Matrix.zero_apply] at this
      calc (Aᵀ * C) i j = (Cᵀ * A) i j + (Aᵀ * C) i j + (Cᵀ * A) i j := by
            rw [add_comm _ ((Aᵀ * C) i j), add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = (Cᵀ * A) i j := by rw [this, zero_add]
    · ext i j
      have := congrFun (congrFun h22 i) j
      simp only [Matrix.add_apply, Matrix.zero_apply] at this
      calc (Bᵀ * D) i j = (Dᵀ * B) i j + (Bᵀ * D) i j + (Dᵀ * B) i j := by
            rw [add_comm _ ((Bᵀ * D) i j), add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = (Dᵀ * B) i j := by rw [this, zero_add]
  · rintro ⟨h1, h2, h3⟩
    have h1' : Cᵀ * A + Aᵀ * C = 0 := by
      rw [h1]; ext i j; simp [CharTwo.add_self_eq_zero]
    have h2' : Dᵀ * B + Bᵀ * D = 0 := by
      rw [h2]; ext i j; simp [CharTwo.add_self_eq_zero]
    have h3' : Dᵀ * A + Bᵀ * C = 1 := by
      have ht := congrArg Matrix.transpose h3
      simpa [Matrix.transpose_add, Matrix.transpose_mul, add_comm] using ht
    rw [h1', h2', add_comm (Cᵀ * B), h3, h3']

theorem IsSymplectic.right_block_rels {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : IsSymplectic (fromBlocksFin A B C D)) :
    A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ ∧ A * Dᵀ + B * Cᵀ = 1 := by
  have ht := h.transpose
  rw [fromBlocksFin_transpose, isSymplectic_fromBlocksFin_iff] at ht
  simpa using ht

/-! ### Extracting the symplectic matrix and phase signs of an `IsCliffordUnitary` -/

/-- Every Clifford unitary maps each Hermitian Pauli string to `± hermPauli a' b'`. -/
theorem IsCliffordUnitary.conj_hermPauli {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordUnitary U) (a b : Fin n → Bool) :
    ∃ (s : Bool) (a' b' : Fin n → Bool),
      (U : Matrix _ _ ℂ) * hermPauli a b * (U : Matrix _ _ ℂ)ᴴ =
        (signVal s : ℂ) • hermPauli a' b' := by
  rcases (isCliffordUnitary_iff.mp hU) a b with ⟨ζ, a', b', _, hconj⟩
  let α : ℂ := if a ⬝ᵥ b then Complex.I else 1
  let β : ℂ := if a' ⬝ᵥ b' then Complex.I else 1
  have hβne : β ≠ 0 := by dsimp only [β]; split_ifs <;> simp
  let γ : ℂ := α * ζ / β
  have h1 : (U : Matrix _ _ ℂ) * hermPauli a b * (U : Matrix _ _ ℂ)ᴴ =
      γ • hermPauli a' b' := by
    rw [hermPauli, hermPauli, Matrix.mul_smul, Matrix.smul_mul, hconj, smul_smul, smul_smul]
    congr 1
    change α * ζ = γ * β
    dsimp only [γ]
    rw [div_mul_cancel₀ _ hβne]
  have hsq : γ * γ = 1 := by
    let Um : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U
    have hmul : (Um * hermPauli a b * Umᴴ) * (Um * hermPauli a b * Umᴴ) = 1 := by
      calc Um * hermPauli a b * Umᴴ * (Um * hermPauli a b * Umᴴ)
          = Um * hermPauli a b * (Umᴴ * Um) * hermPauli a b * Umᴴ := by
              simp only [Matrix.mul_assoc]
        _ = Um * (hermPauli a b * hermPauli a b) * Umᴴ := by
            rw [unitary_conjTranspose_mul U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hermPauli_mul_self, Matrix.mul_one, unitary_mul_conjTranspose U]
    change Um * hermPauli a b * Umᴴ = γ • hermPauli a' b' at h1
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauli_mul_self] at hmul
    have h00 := congrFun (congrFun hmul 0) 0
    simpa using h00
  have hγ : γ = 1 ∨ γ = -1 := by
    have hfac : (γ - 1) * (γ + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases hγ with hγ1 | hγm1
  · exact ⟨false, a', b', by simpa [hγ1] using h1⟩
  · exact ⟨true, a', b', by simpa [hγm1] using h1⟩

/-- Every `IsCliffordUnitary U` has a symplectic matrix `M ∈ Sp(2n, 𝔽₂)` and sign vectors
`r, s : Fin n → Bool` describing `U X_j Uᴴ` and `U Z_j Uᴴ`. -/
theorem IsCliffordUnitary.exists_symplectic {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordUnitary U) :
    ∃ (A B C D : Matrix (Fin n) (Fin n) (ZMod 2)) (r s : Fin n → Bool),
      IsSymplectic (fromBlocksFin A B C D) ∧
      (∀ j : Fin n,
        (U : Matrix _ _ ℂ) * pauliXBasis n j * (U : Matrix _ _ ℂ)ᴴ =
          (signVal (r j) : ℂ) •
            hermPauli (fun i => boolToZMod2.symm (A i j)) (fun i => boolToZMod2.symm (C i j))) ∧
      (∀ j : Fin n,
        (U : Matrix _ _ ℂ) * pauliZBasis n j * (U : Matrix _ _ ℂ)ᴴ =
          (signVal (s j) : ℂ) •
            hermPauli (fun i => boolToZMod2.symm (B i j)) (fun i => boolToZMod2.symm (D i j))) := by
  have hX : ∀ j : Fin n, ∃ (rj : Bool) (aj cj : Fin n → Bool),
      (U : Matrix _ _ ℂ) * pauliXBasis n j * (U : Matrix _ _ ℂ)ᴴ =
        (signVal rj : ℂ) • hermPauli aj cj := by
    intro j
    have h0 : Pi.single j true ⬝ᵥ (0 : Fin n → Bool) = false := by rw [dotProduct_zero]; rfl
    simpa [pauliXBasis, hermPauli_eq_pauliString_of_dot_false h0] using
      hU.conj_hermPauli (Pi.single j true) 0
  have hZ : ∀ j : Fin n, ∃ (sj : Bool) (bj dj : Fin n → Bool),
      (U : Matrix _ _ ℂ) * pauliZBasis n j * (U : Matrix _ _ ℂ)ᴴ =
        (signVal sj : ℂ) • hermPauli bj dj := by
    intro j
    have h0 : (0 : Fin n → Bool) ⬝ᵥ Pi.single j true = false := by rw [zero_dotProduct]; rfl
    simpa [pauliZBasis, hermPauli_eq_pauliString_of_dot_false h0] using
      hU.conj_hermPauli 0 (Pi.single j true)
  choose r a c hX_eq using hX
  choose s b d hZ_eq using hZ
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => boolToZMod2 (a j i)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => boolToZMod2 (b j i)
  let C : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => boolToZMod2 (c j i)
  let D : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => boolToZMod2 (d j i)
  -- Helper: conjugation by `U` preserves commutation sign of any two Pauli strings.
  have hcomm_pres : ∀ (p₁ q₁ p₂ q₂ u₁ v₁ u₂ v₂ : Fin n → Bool) (c₁ c₂ : ℂ),
      c₁ ≠ 0 → c₂ ≠ 0 →
      (U : Matrix _ _ ℂ) * pauliString p₁ q₁ * (U : Matrix _ _ ℂ)ᴴ = c₁ • pauliString u₁ v₁ →
      (U : Matrix _ _ ℂ) * pauliString p₂ q₂ * (U : Matrix _ _ ℂ)ᴴ = c₂ • pauliString u₂ v₂ →
      p₁ ⬝ᵥ q₂ + q₁ ⬝ᵥ p₂ = u₁ ⬝ᵥ v₂ + v₁ ⬝ᵥ u₂ := by
    intro p₁ q₁ p₂ q₂ u₁ v₁ u₂ v₂ c₁ c₂ hc₁ hc₂ h1 h2
    have hmul1 : (U : Matrix _ _ ℂ) * (pauliString p₁ q₁ * pauliString p₂ q₂) *
        (U : Matrix _ _ ℂ)ᴴ = (c₁ * c₂) • (pauliString u₁ v₁ * pauliString u₂ v₂) := by
      let Um : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U
      calc Um * (pauliString p₁ q₁ * pauliString p₂ q₂) * Umᴴ
          = Um * pauliString p₁ q₁ * (Umᴴ * Um) * pauliString p₂ q₂ * Umᴴ := by
              rw [unitary_conjTranspose_mul U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Um * pauliString p₁ q₁ * Umᴴ) * (Um * pauliString p₂ q₂ * Umᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = (c₁ * c₂) • (pauliString u₁ v₁ * pauliString u₂ v₂) := by
            rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul2 : (U : Matrix _ _ ℂ) * (pauliString p₂ q₂ * pauliString p₁ q₁) *
        (U : Matrix _ _ ℂ)ᴴ = (c₁ * c₂) • (pauliString u₂ v₂ * pauliString u₁ v₁) := by
      let Um : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U
      calc Um * (pauliString p₂ q₂ * pauliString p₁ q₁) * Umᴴ
          = Um * pauliString p₂ q₂ * (Umᴴ * Um) * pauliString p₁ q₁ * Umᴴ := by
              rw [unitary_conjTranspose_mul U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Um * pauliString p₂ q₂ * Umᴴ) * (Um * pauliString p₁ q₁ * Umᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = (c₁ * c₂) • (pauliString u₂ v₂ * pauliString u₁ v₁) := by
            rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c₂ c₁]
    rw [pauliString_comm_sign p₁ q₁ p₂ q₂, Matrix.mul_smul, Matrix.smul_mul, hmul2,
      pauliString_comm_sign u₁ v₁ u₂ v₂, smul_smul, smul_smul, pauliString_mul] at hmul1
    rw [smul_smul, smul_smul] at hmul1
    have hne : (signVal (p₁ ⬝ᵥ q₂ + q₁ ⬝ᵥ p₂) : ℂ) * (c₁ * c₂) * signVal (v₂ ⬝ᵥ u₁) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero hc₁ hc₂)) ?_
      · cases p₁ ⬝ᵥ q₂ + q₁ ⬝ᵥ p₂ <;> simp
      · cases v₂ ⬝ᵥ u₁ <;> simp
    have hceq := (pauliString_smul_eq_iff hne hmul1).2.2
    have hne2 : (c₁ * c₂) * (signVal (v₂ ⬝ᵥ u₁) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hc₁ hc₂) ?_
      cases v₂ ⬝ᵥ u₁ <;> simp
    have hseq : (signVal (p₁ ⬝ᵥ q₂ + q₁ ⬝ᵥ p₂) : ℂ) = signVal (u₁ ⬝ᵥ v₂ + v₁ ⬝ᵥ u₂) := by
      apply mul_right_cancel₀ hne2
      linear_combination hceq
    cases hL : p₁ ⬝ᵥ q₂ + q₁ ⬝ᵥ p₂ <;> cases hR : u₁ ⬝ᵥ v₂ + v₁ ⬝ᵥ u₂ <;>
      simp [hL, hR] at hseq ⊢ <;> norm_num at hseq
  have hcoef_ne : ∀ (t : Bool) (u v : Fin n → Bool),
      (signVal t : ℂ) * (if u ⬝ᵥ v then Complex.I else 1) ≠ 0 := by
    intro t u v; refine mul_ne_zero ?_ ?_
    · cases t <;> simp
    · split_ifs <;> simp
  have hsymp : IsSymplectic (fromBlocksFin A B C D) := by
    rw [isSymplectic_fromBlocksFin_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      have hc := hcomm_pres (Pi.single i true) 0 (Pi.single j true) 0 (a i) (c i) (a j) (c j)
        _ _ (hcoef_ne (r i) (a i) (c i)) (hcoef_ne (r j) (a j) (c j))
        (by simpa [pauliXBasis, hermPauli, smul_smul] using hX_eq i)
        (by simpa [pauliXBasis, hermPauli, smul_smul] using hX_eq j)
      simp only [dotProduct_zero, zero_dotProduct, add_zero] at hc
      have h0 : boolToZMod2 (a i ⬝ᵥ c j + c i ⬝ᵥ a j) = 0 := by rw [← hc]; exact boolToZMod2_zero
      rw [boolToZMod2.map_add, vecToZMod2_dotProduct, vecToZMod2_dotProduct] at h0
      have h1 : (Aᵀ * C) i j = vecToZMod2 n (a i) ⬝ᵥ vecToZMod2 n (c j) := by
        rw [Matrix.mul_apply, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply, vecToZMod2_apply, vecToZMod2_apply]
      have h2 : (Cᵀ * A) i j = vecToZMod2 n (c i) ⬝ᵥ vecToZMod2 n (a j) := by
        rw [Matrix.mul_apply, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply, vecToZMod2_apply, vecToZMod2_apply]
      rw [h1, h2]
      calc vecToZMod2 n (a i) ⬝ᵥ vecToZMod2 n (c j)
          = (vecToZMod2 n (a i) ⬝ᵥ vecToZMod2 n (c j) +
              vecToZMod2 n (c i) ⬝ᵥ vecToZMod2 n (a j)) +
              vecToZMod2 n (c i) ⬝ᵥ vecToZMod2 n (a j) := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = vecToZMod2 n (c i) ⬝ᵥ vecToZMod2 n (a j) := by rw [h0, zero_add]
    · ext i j
      have hc := hcomm_pres 0 (Pi.single i true) 0 (Pi.single j true) (b i) (d i) (b j) (d j)
        _ _ (hcoef_ne (s i) (b i) (d i)) (hcoef_ne (s j) (b j) (d j))
        (by simpa [pauliZBasis, hermPauli, smul_smul] using hZ_eq i)
        (by simpa [pauliZBasis, hermPauli, smul_smul] using hZ_eq j)
      simp only [dotProduct_zero, zero_dotProduct, add_zero] at hc
      have h0 : boolToZMod2 (b i ⬝ᵥ d j + d i ⬝ᵥ b j) = 0 := by rw [← hc]; exact boolToZMod2_zero
      rw [boolToZMod2.map_add, vecToZMod2_dotProduct, vecToZMod2_dotProduct] at h0
      have h1 : (Bᵀ * D) i j = vecToZMod2 n (b i) ⬝ᵥ vecToZMod2 n (d j) := by
        rw [Matrix.mul_apply, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply, vecToZMod2_apply, vecToZMod2_apply]
      have h2 : (Dᵀ * B) i j = vecToZMod2 n (d i) ⬝ᵥ vecToZMod2 n (b j) := by
        rw [Matrix.mul_apply, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply, vecToZMod2_apply, vecToZMod2_apply]
      rw [h1, h2]
      calc vecToZMod2 n (b i) ⬝ᵥ vecToZMod2 n (d j)
          = (vecToZMod2 n (b i) ⬝ᵥ vecToZMod2 n (d j) +
              vecToZMod2 n (d i) ⬝ᵥ vecToZMod2 n (b j)) +
              vecToZMod2 n (d i) ⬝ᵥ vecToZMod2 n (b j) := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = vecToZMod2 n (d i) ⬝ᵥ vecToZMod2 n (b j) := by rw [h0, zero_add]
    · ext i j
      have hc := hcomm_pres (Pi.single i true) 0 0 (Pi.single j true) (a i) (c i) (b j) (d j)
        _ _ (hcoef_ne (r i) (a i) (c i)) (hcoef_ne (s j) (b j) (d j))
        (by simpa [pauliXBasis, hermPauli, smul_smul] using hX_eq i)
        (by simpa [pauliZBasis, hermPauli, smul_smul] using hZ_eq j)
      simp only [zero_dotProduct, add_zero] at hc
      have hL : Pi.single i true ⬝ᵥ Pi.single j true = decide (i = j) := by
        rw [dotProduct, Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp only [Pi.single_eq_same, decide_true]; rfl
          · rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, decide_eq_false hij]; rfl
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL] at hc
      have h1 := congrArg boolToZMod2 hc.symm
      rw [boolToZMod2.map_add, vecToZMod2_dotProduct, vecToZMod2_dotProduct] at h1
      rw [Matrix.add_apply, Matrix.one_apply]
      have hAD : (Aᵀ * D) i j = vecToZMod2 n (a i) ⬝ᵥ vecToZMod2 n (d j) := by
        rw [Matrix.mul_apply, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply, vecToZMod2_apply, vecToZMod2_apply]
      have hCB : (Cᵀ * B) i j = vecToZMod2 n (c i) ⬝ᵥ vecToZMod2 n (b j) := by
        rw [Matrix.mul_apply, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply, vecToZMod2_apply, vecToZMod2_apply]
      rw [hAD, hCB, h1]
      by_cases hij : i = j <;> simp [hij]
  refine ⟨A, B, C, D, r, s, hsymp, ?_, ?_⟩
  · intro j
    have ha : (fun i => boolToZMod2.symm (A i j)) = a j := by funext i; simp [A]
    have hc : (fun i => boolToZMod2.symm (C i j)) = c j := by funext i; simp [C]
    rw [ha, hc]; exact hX_eq j
  · intro j
    have hb : (fun i => boolToZMod2.symm (B i j)) = b j := by funext i; simp [B]
    have hd : (fun i => boolToZMod2.symm (D i j)) = d j := by funext i; simp [D]
    rw [hb, hd]; exact hZ_eq j

/-! ### Elementary Clifford layers and their exact Pauli conjugations -/

/-- A single-qubit layer applying `f q : Gate 1` to each qubit `q : Fin n`. -/
noncomputable def singleQubitLayer {n : ℕ} (f : Fin n → Gate 1) : Circuit n :=
  (List.finRange n).map fun q => placeOne (f q) q

theorem singleQubitLayer_eq {n : ℕ} (f : Fin n → Gate 1) :
    singleQubitLayer f = (List.finRange n).map fun q => placeOne (f q) q := by rfl

theorem isCommutingLayer_singleQubitLayer {n : ℕ} (f : Fin n → Gate 1)
    (hf : ∀ q, f q ∈ singleQubitCliffordGroup) :
    IsCommutingLayer cliffordGateSet (singleQubitLayer f) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨q, _, rfl⟩
    exact placeOne_mem_cliffordGateSet (hf q) q
  · intro g₁ hg₁ g₂ hg₂
    rcases List.mem_map.mp hg₁ with ⟨q₁, _, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨q₂, _, rfl⟩
    by_cases hq : q₁ = q₂
    · subst hq; exact Commute.refl _
    · exact PlacedGate.commute_of_disjoint _ _ (fun _ _ => by simp [hq])

private theorem singleQubitPrefix_commute {n : ℕ} (f : Fin n → Gate 1) (L : List (Fin n))
    (q : Fin n) (hq : q ∉ L) (G : Gate 1) :
    Commute (Circuit.matrix (L.map fun r => placeOne (f r) r)) (placeOne G q).matrix := by
  induction L with
  | nil => simp [Commute.one_left]
  | cons r rs ih =>
    simp only [List.mem_cons, not_or] at hq
    simp only [List.map_cons, Circuit.matrix_cons]
    exact (ih hq.2).mul_left
      (PlacedGate.commute_of_disjoint _ _ (fun _ _ => by simp [Ne.symm hq.1]))

theorem singleQubitLayer_matrix_mul {n : ℕ} (f g : Fin n → Gate 1) :
    (singleQubitLayer f).matrix * (singleQubitLayer g).matrix =
      (singleQubitLayer fun q => f q * g q).matrix := by
  have haux : ∀ L : List (Fin n), L.Nodup →
      Circuit.matrix (L.map fun q => placeOne (f q) q) *
        Circuit.matrix (L.map fun q => placeOne (g q) q) =
      Circuit.matrix (L.map fun q => placeOne (f q * g q) q) := by
    intro L hL
    induction L with
    | nil => simp
    | cons r rs ih =>
      rcases List.nodup_cons.mp hL with ⟨hr, hrs⟩
      simp only [List.map_cons, Circuit.matrix_cons]
      have hc := (singleQubitPrefix_commute g rs r hr (f r)).eq
      calc Circuit.matrix (rs.map fun q => placeOne (f q) q) * (placeOne (f r) r).matrix *
            (Circuit.matrix (rs.map fun q => placeOne (g q) q) * (placeOne (g r) r).matrix)
          = Circuit.matrix (rs.map fun q => placeOne (f q) q) *
              ((placeOne (f r) r).matrix * Circuit.matrix (rs.map fun q => placeOne (g q) q)) *
              (placeOne (g r) r).matrix := by simp only [mul_assoc]
        _ = (Circuit.matrix (rs.map fun q => placeOne (f q) q) *
              Circuit.matrix (rs.map fun q => placeOne (g q) q)) *
              ((placeOne (f r) r).matrix * (placeOne (g r) r).matrix) := by
            rw [← hc]; simp only [mul_assoc]
        _ = Circuit.matrix (rs.map fun q => placeOne (f q * g q) q) *
              (placeOne (f r * g r) r).matrix := by
            rw [ih hrs, placeOne_matrix_mul]
  exact haux (List.finRange n) (List.nodup_finRange n)

theorem singleQubitLayer_one (n : ℕ) :
    (singleQubitLayer (fun _ : Fin n => (1 : Gate 1))).matrix = 1 := by
  have haux : ∀ L : List (Fin n),
      Circuit.matrix (L.map fun q => placeOne (1 : Gate 1) q) = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, Circuit.matrix_cons, ih, placeOne_matrix_one, mul_one]
  exact haux (List.finRange n)

theorem singleQubitLayer_conj_placeOne {n : ℕ} (f : Fin n → Gate 1) (G : Gate 1) (q : Fin n) :
    ((singleQubitLayer f).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      ((placeOne G q).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      ((singleQubitLayer f).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      ((placeOne (f q * G * (f q)⁻¹) q).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  have hinv : ((singleQubitLayer f).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      ((singleQubitLayer fun r => (f r)⁻¹).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    have hmul : (singleQubitLayer f).matrix * (singleQubitLayer fun r => (f r)⁻¹).matrix = 1 := by
      rw [singleQubitLayer_matrix_mul]
      simpa using singleQubitLayer_one n
    have h1 : (singleQubitLayer fun r => (f r)⁻¹).matrix = (singleQubitLayer f).matrix⁻¹ :=
      (inv_eq_of_mul_eq_one_right hmul).symm
    rw [h1]
    exact (star_eq_conjTranspose _).symm
  rw [hinv]
  have hG : (placeOne G q).matrix =
      (singleQubitLayer fun r => if r = q then G else 1).matrix := by
    have haux : ∀ L : List (Fin n), L.Nodup →
        Circuit.matrix (L.map fun r => placeOne (if r = q then G else 1) r) =
          if q ∈ L then (placeOne G q).matrix else 1 := by
      intro L hL
      induction L with
      | nil => simp
      | cons r rs ih =>
        rcases List.nodup_cons.mp hL with ⟨hr, hrs⟩
        simp only [List.map_cons, Circuit.matrix_cons, ih hrs, List.mem_cons]
        by_cases hrq : r = q
        · subst hrq
          simp [hr]
        · have hne : q ≠ r := fun h => hrq h.symm
          simp [hrq, hne, placeOne_matrix_one]
    have h := haux (List.finRange n) (List.nodup_finRange n)
    simpa [singleQubitLayer] using h.symm
  have hG' : (placeOne (f q * G * (f q)⁻¹) q).matrix =
      (singleQubitLayer fun r => f r * (if r = q then G else 1) * (f r)⁻¹).matrix := by
    have hfn : (fun r => f r * (if r = q then G else 1) * (f r)⁻¹) =
        (fun r => if r = q then f q * G * (f q)⁻¹ else 1) := by
      funext r; by_cases hrq : r = q
      · subst hrq; simp
      · simp [hrq]
    rw [hfn]
    have haux : ∀ L : List (Fin n), L.Nodup →
        Circuit.matrix (L.map fun r => placeOne (if r = q then f q * G * (f q)⁻¹ else 1) r) =
          if q ∈ L then (placeOne (f q * G * (f q)⁻¹) q).matrix else 1 := by
      intro L hL
      induction L with
      | nil => simp
      | cons r rs ih =>
        rcases List.nodup_cons.mp hL with ⟨hr, hrs⟩
        simp only [List.map_cons, Circuit.matrix_cons, ih hrs, List.mem_cons]
        by_cases hrq : r = q
        · subst hrq; simp [hr]
        · have hne : q ≠ r := fun h => hrq h.symm
          simp [hrq, hne, placeOne_matrix_one]
    simpa [singleQubitLayer] using (haux (List.finRange n) (List.nodup_finRange n)).symm
  change ((singleQubitLayer f).matrix * (placeOne G q).matrix *
    (singleQubitLayer fun r => (f r)⁻¹).matrix : unitaryGroup (Fin n → Bool) ℂ).val = _
  rw [hG, singleQubitLayer_matrix_mul, singleQubitLayer_matrix_mul, ← hG']

/-- Single-qubit Pauli conjugation facts on `Gate 1`. -/
theorem phaseS_conj_not : phaseS * Gate.not * phaseS⁻¹ =
    ⟨Complex.I • ((Gate.not * Gate.pauliZ : Gate 1) : Matrix _ _ ℂ), by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, unitary_mul_conjTranspose (Gate.not * Gate.pauliZ)]
      simp⟩ := by
  have hSinv : ((phaseS⁻¹ : unitaryGroup (Fin 1 → Bool) ℂ) :
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ :=
    star_eq_conjTranspose _
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, hSinv, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_apply, phaseS_apply, Gate.not_apply, Gate.pauliZ_apply]
  have hsum : ∀ g : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, g z) = g (fun _ => false) + g (fun _ => true) := by
    intro g; rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    congr 1
  have hyx : ∀ a b : Fin 1 → Bool, (a = fun _ => !b 0) ↔ a 0 = !b 0 := by
    intro a b; constructor
    · intro h; subst h; rfl
    · intro h; funext i; fin_cases i; exact h
  simp only [hsum, hyx]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

theorem phaseS_conj_pauliZ : phaseS * Gate.pauliZ * phaseS⁻¹ = Gate.pauliZ := by
  have hSinv : ((phaseS⁻¹ : unitaryGroup (Fin 1 → Bool) ℂ) :
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ :=
    star_eq_conjTranspose _
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, hSinv, Matrix.mul_apply, conjTranspose_apply, phaseS_apply,
    Gate.pauliZ_apply]
  have hsum : ∀ g : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, g z) = g (fun _ => false) + g (fun _ => true) := by
    intro g; rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    congr 1
  simp only [hsum]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

theorem hadamard_conj_pauliZ : Gate.hadamard * Gate.pauliZ * Gate.hadamard⁻¹ = Gate.not := by
  have hinv : Gate.hadamard⁻¹ = Gate.hadamard := inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self
  rw [hinv, hadamard_mul_pauliZ_mul_hadamard]

theorem hadamard_conj_not : Gate.hadamard * Gate.not * Gate.hadamard⁻¹ = Gate.pauliZ := by
  have hinv : Gate.hadamard⁻¹ = Gate.hadamard := inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self
  rw [hinv, ← hadamard_mul_pauliZ_mul_hadamard]
  simp only [mul_assoc, Gate.hadamard_mul_self, mul_one]
  rw [← mul_assoc, Gate.hadamard_mul_self, one_mul]

/-- The CZ layer for a symmetric zero-diagonal binary adjacency matrix `G` (placing `CZ_{i,j}` for
every pair `i < j` with `G i j = 1`). -/
noncomputable def czGraphPairs {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2)) :
    List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).filter
    fun p => decide (p.1 < p.2 ∧ G p.1 p.2 = 1)

private theorem nodup_czGraphPairs {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (czGraphPairs G).Nodup := by
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange n).map (fun j₁ j₂ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange n).imp_of_mem ?_
  intro i₁ i₂ _ _ hne p hp₁ hp₂
  simp only [List.mem_map] at hp₁ hp₂
  rcases hp₁ with ⟨_, _, rfl⟩
  rcases hp₂ with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).1.symm

theorem mem_czGraphPairs {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2))
    (p : Fin n × Fin n) : p ∈ czGraphPairs G ↔ p.1 < p.2 ∧ G p.1 p.2 = 1 := by
  simp [czGraphPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange]

/-- A single commuting layer of `CZ` gates for the upper-triangular edges of `G`. -/
noncomputable def czGraphLayer {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2)) : Circuit n :=
  (czGraphPairs G).attach.map fun ⟨p, hp⟩ =>
    czPlaced p.1 p.2 (ne_of_lt ((mem_czGraphPairs G p).mp hp).1)

theorem isCommutingLayer_czGraphLayer {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsCommutingLayer cliffordGateSet (czGraphLayer G) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨⟨p, hp⟩, _, rfl⟩
    exact czPlaced_mem_cliffordGateSet p.1 p.2 _
  · intro g₁ hg₁ g₂ hg₂
    rcases List.mem_map.mp hg₁ with ⟨⟨p₁, hp₁⟩, _, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨⟨p₂, hp₂⟩, _, rfl⟩
    exact czPlaced_commute _ _ _ _ _ _

theorem czGraphLayer_matrix_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2))
    (y x : Fin n → Bool) :
    ((czGraphLayer G).matrix : Matrix _ _ ℂ) y x =
      if y = x then
        ∏ p ∈ (czGraphPairs G).toFinset, (signVal (x p.1 && x p.2) : ℂ)
      else 0 := by
  have haux : ∀ (L : List (Fin n × Fin n)) (hL : L.Nodup) (hlt : ∀ p ∈ L, p.1 < p.2),
      ((Circuit.matrix (L.attach.map fun ⟨p, hp⟩ => czPlaced p.1 p.2 (ne_of_lt (hlt p hp))) :
          unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) y x =
        if y = x then ∏ p ∈ L.toFinset, (signVal (x p.1 && x p.2) : ℂ) else 0 := by
    intro L hL hlt
    induction L with
    | nil => simp [Matrix.one_apply]
    | cons p ps ih =>
      rcases List.nodup_cons.mp hL with ⟨hp_not, hps⟩
      simp only [List.attach_cons, List.map_cons, List.map_map, Circuit.matrix_cons,
        Submonoid.coe_mul, Matrix.mul_apply]
      have hmap : ps.attach.map ((fun q : {q // q ∈ p :: ps} =>
            czPlaced q.1.1 q.1.2 (ne_of_lt (hlt q.1 q.2))) ∘
            fun q => ⟨q.1, List.mem_cons_of_mem p q.2⟩) =
          ps.attach.map (fun q : {q // q ∈ ps} =>
            czPlaced q.1.1 q.1.2 (ne_of_lt (hlt q.1 (List.mem_cons_of_mem p q.2)))) :=
        List.map_congr_left (fun _ _ => rfl)
      rw [hmap]
      have ih' := ih hps (fun q hq => hlt q (List.mem_cons_of_mem p hq))
      rw [Finset.sum_eq_single x]
      · have hcz : ((czPlaced p.1 p.2 (ne_of_lt (hlt p (by simp)))).matrix : Matrix _ _ ℂ) x x =
            (signVal (x p.1 && x p.2) : ℂ) := by
          rw [czPlaced_matrix_apply, ite_eq_left rfl]
          cases x p.1 <;> cases x p.2 <;> simp
        rw [hcz, ih']
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte, List.toFinset_cons,
            Finset.prod_insert (show p ∉ ps.toFinset by simp [hp_not]), mul_comm]
        · simp [hyx]
      · intro z _ hz
        rw [czPlaced_matrix_apply, ite_eq_right hz, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  exact haux (czGraphPairs G) (nodup_czGraphPairs G) (fun p hp => ((mem_czGraphPairs G p).mp hp).1)

theorem czGraphLayer_mul_self {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (czGraphLayer G).matrix * (czGraphLayer G).matrix = 1 := by
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, czGraphLayer_matrix_apply, OneMemClass.coe_one,
    Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one; intro p _
      exact_mod_cast signVal_mul_self (y p.1 && y p.2)
    · simp [hyx]
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Conjugating `X_j` by `czGraphLayer G` (for symmetric zero-diagonal `G`) yields
`X_j Z^{row j of G}`. -/
theorem czGraphLayer_conj_pauliXBasis {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : Gᵀ = G) (hdiag : ∀ i, G i i = 0) (j : Fin n) :
    ((czGraphLayer G).matrix : Matrix _ _ ℂ) * pauliXBasis n j *
      ((czGraphLayer G).matrix : Matrix _ _ ℂ)ᴴ =
      pauliString (Pi.single j true) (fun k => boolToZMod2.symm (G j k)) := by
  have hH : ((czGraphLayer G).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      ((czGraphLayer G).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    have hinv : (czGraphLayer G).matrix⁻¹ = (czGraphLayer G).matrix :=
      inv_eq_of_mul_eq_one_right (czGraphLayer_mul_self G)
    rw [← star_eq_conjTranspose]
    exact congrArg Subtype.val hinv
  rw [hH]
  ext y x
  simp only [Matrix.mul_apply, czGraphLayer_matrix_apply, pauliXBasis, pauliString_apply]
  rw [Finset.sum_eq_single x]
  · rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single y]
    · rw [ite_eq_left rfl]
      by_cases hxy : x = y + Pi.single j true
      · subst hxy
        let y' : Fin n → Bool := y + Pi.single j true
        have hs0 : signVal ((0 : Fin n → Bool) ⬝ᵥ y') = 1 := by
          rw [zero_dotProduct]; exact signVal_false
        rw [ite_eq_left rfl, ite_eq_left rfl, hs0, Complex.ofReal_one, mul_one]
        rw [← Finset.prod_mul_distrib]
        have hft : (false + true : Bool) = true := rfl
        have htt : (true + true : Bool) = false := rfl
        have hterm : ∀ p : Fin n × Fin n, p ∈ (czGraphPairs G).toFinset →
            (signVal (y p.1 && y p.2) : ℂ) * signVal (y' p.1 && y' p.2) =
              if p.1 = j then (signVal (y p.2) : ℂ)
              else if p.2 = j then (signVal (y p.1) : ℂ)
              else 1 := by
          intro p hp
          have hlt : p.1 < p.2 := ((mem_czGraphPairs G p).mp (List.mem_toFinset.mp hp)).1
          have hne : p.1 ≠ p.2 := ne_of_lt hlt
          by_cases h1 : p.1 = j
          · subst h1
            have h2 : p.2 ≠ p.1 := hne.symm
            simp only [y', ↓reduceIte, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h2,
              add_zero]
            cases y p.1 <;> cases y p.2 <;> simp [hft, htt]
          · by_cases h2 : p.2 = j
            · subst h2
              simp only [y', h1, ↓reduceIte, Pi.add_apply, Pi.single_eq_same,
                Pi.single_eq_of_ne h1, add_zero]
              cases y p.1 <;> cases y p.2 <;> simp [hft, htt]
            · simp only [y', h1, h2, ↓reduceIte, Pi.add_apply, Pi.single_eq_of_ne h1,
                Pi.single_eq_of_ne h2, add_zero]
              exact_mod_cast signVal_mul_self (y p.1 && y p.2)
        rw [Finset.prod_congr rfl hterm]
        -- Group the product over all `k : Fin n` with `G j k = 1`!
        have hprod_all :
            (∏ p ∈ (czGraphPairs G).toFinset,
              if p.1 = j then (signVal (y p.2) : ℂ)
              else if p.2 = j then (signVal (y p.1) : ℂ)
              else 1) =
            ∏ k : Fin n, (signVal (boolToZMod2.symm (G j k) && y' k) : ℂ) := by
          let S1 := Finset.univ.filter fun k : Fin n => j < k ∧ G j k = 1
          let S2 := Finset.univ.filter fun k : Fin n => k < j ∧ G j k = 1
          let e1 : Fin n ↪ Fin n × Fin n := ⟨fun k => (j, k), fun _ _ h => (Prod.mk.inj h).2⟩
          let e2 : Fin n ↪ Fin n × Fin n := ⟨fun k => (k, j), fun _ _ h => (Prod.mk.inj h).1⟩
          have hsplit : (czGraphPairs G).toFinset =
              ((S1.map e1) ∪ (S2.map e2)) ∪
              ((czGraphPairs G).toFinset.filter fun p => p.1 ≠ j ∧ p.2 ≠ j) := by
            ext p
            simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, List.mem_toFinset,
              mem_czGraphPairs, Finset.mem_univ, true_and, S1, S2, e1, e2]
            constructor
            · rintro ⟨hlt, hG⟩
              by_cases h1 : p.1 = j
              · left; left; exact ⟨p.2, ⟨h1 ▸ hlt, h1 ▸ hG⟩, Prod.ext h1.symm rfl⟩
              · by_cases h2 : p.2 = j
                · left; right
                  have hG' : G j p.1 = 1 := by
                    have hsym' : G j p.1 = G p.1 j := by
                      simpa [Matrix.transpose_apply] using congrFun (congrFun hsym p.1) j
                    rw [hsym', ← h2]; exact hG
                  exact ⟨p.1, ⟨h2 ▸ hlt, hG'⟩, Prod.ext rfl h2.symm⟩
                · right; exact ⟨⟨hlt, hG⟩, h1, h2⟩
            · rintro ((⟨k, ⟨hlt, hG⟩, rfl⟩ | ⟨k, ⟨hlt, hG⟩, rfl⟩) | ⟨h, _, _⟩)
              · exact ⟨hlt, hG⟩
              · refine ⟨hlt, ?_⟩
                have hsym' : G j k = G k j := by
                  simpa [Matrix.transpose_apply] using congrFun (congrFun hsym k) j
                change G k j = 1
                rw [← hsym']
                exact hG
              · exact h
          have hd12 : Disjoint (S1.map e1) (S2.map e2) := by
            rw [Finset.disjoint_left]; intro p hp1 hp2
            rcases Finset.mem_map.mp hp1 with ⟨k1, hk1, rfl⟩
            rcases Finset.mem_map.mp hp2 with ⟨k2, hk2, h⟩
            have h1 : k2 = j := (Prod.mk.inj h).1
            have hlt : k2 < j := (Finset.mem_filter.mp hk2).2.1
            omega
          have hd3 : Disjoint ((S1.map e1) ∪ (S2.map e2))
              ((czGraphPairs G).toFinset.filter fun p => p.1 ≠ j ∧ p.2 ≠ j) := by
            rw [Finset.disjoint_left]; intro p hp1 hp2
            have hp2' := (Finset.mem_filter.mp hp2).2
            rcases Finset.mem_union.mp hp1 with h | h
            · rcases Finset.mem_map.mp h with ⟨_, _, rfl⟩; exact hp2'.1 rfl
            · rcases Finset.mem_map.mp h with ⟨_, _, rfl⟩; exact hp2'.2 rfl
          rw [hsplit, Finset.prod_union hd3, Finset.prod_union hd12]
          have h3 : (∏ p ∈ (czGraphPairs G).toFinset.filter fun p => p.1 ≠ j ∧ p.2 ≠ j,
              if p.1 = j then (signVal (y p.2) : ℂ) else if p.2 = j then signVal (y p.1) else 1) =
              1 := by
            apply Finset.prod_eq_one; intro p hp
            have hne := (Finset.mem_filter.mp hp).2
            simp [hne.1, hne.2]
          rw [h3, mul_one, Finset.prod_map, Finset.prod_map]
          have he1 : ∀ k, e1 k = (j, k) := fun _ => rfl
          have he2 : ∀ k, e2 k = (k, j) := fun _ => rfl
          have hS1 : (∏ k ∈ S1,
              if (e1 k).1 = j then (signVal (y (e1 k).2) : ℂ)
              else if (e1 k).2 = j then signVal (y (e1 k).1) else 1) =
              ∏ k ∈ S1, (signVal (y k) : ℂ) := by
            simp [he1]
          have hS2 : (∏ k ∈ S2,
              if (e2 k).1 = j then (signVal (y (e2 k).2) : ℂ)
              else if (e2 k).2 = j then signVal (y (e2 k).1) else 1) =
              ∏ k ∈ S2, (signVal (y k) : ℂ) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hne : k ≠ j := ne_of_lt (Finset.mem_filter.mp hk).2.1
            simp [he2, hne]
          rw [hS1, hS2]
          have hdS : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            have h1 := (Finset.mem_filter.mp hk1).2.1
            have h2 := (Finset.mem_filter.mp hk2).2.1
            exact lt_asymm h1 h2
          rw [← Finset.prod_union hdS]
          symm
          rw [← Finset.prod_subset (Finset.subset_univ (S1 ∪ S2))]
          · refine Finset.prod_congr rfl fun k hk => ?_
            rcases Finset.mem_union.mp hk with hk | hk
            · have hk' := (Finset.mem_filter.mp hk).2
              simp [y', hk'.2, Pi.single_eq_of_ne (ne_of_gt hk'.1)]
            · have hk' := (Finset.mem_filter.mp hk).2
              simp [y', hk'.2, Pi.single_eq_of_ne (ne_of_lt hk'.1)]
          · intro k _ hk
            have hG0 : G j k = 0 := by
              by_cases hkj : k = j
              · subst hkj; exact hdiag k
              · rcases zmod2_eq_zero_or_one (G j k) with h0 | h1
                · exact h0
                · exfalso; apply hk
                  rcases lt_or_gt_of_ne hkj with hlt | hgt
                  · exact Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h1⟩)
                  · exact Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, h1⟩)
            simp [hG0]
        rw [hprod_all]
        have hdot : ∀ s : Finset (Fin n),
            (∏ k ∈ s, (signVal (boolToZMod2.symm (G j k) && y' k) : ℂ)) =
              (signVal (∑ k ∈ s, boolToZMod2.symm (G j k) * y' k) : ℂ) := by
          intro s
          induction s using Finset.cons_induction with
          | empty =>
            have h0 : (0 : Bool) = false := rfl; simp [h0]
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.sum_cons, ih]
            change _ = (signVal ((boolToZMod2.symm (G j a) && y' a) ^^ _) : ℂ)
            rw [signVal_xor, Complex.ofReal_mul]
        exact hdot Finset.univ
      · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero, zero_mul]
    · intro z _ hz; rw [ite_eq_right hz.symm, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro z _ hz; rw [ite_eq_right hz, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem czGraphLayer_conj_pauliZBasis {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2)) (j : Fin n) :
    ((czGraphLayer G).matrix : Matrix _ _ ℂ) * pauliZBasis n j *
      ((czGraphLayer G).matrix : Matrix _ _ ℂ)ᴴ = pauliZBasis n j := by
  have hcomm : ((czGraphLayer G).matrix : Matrix _ _ ℂ) * pauliZBasis n j =
      pauliZBasis n j * ((czGraphLayer G).matrix : Matrix _ _ ℂ) := by
    ext y x
    simp only [Matrix.mul_apply, czGraphLayer_matrix_apply, pauliZBasis, pauliString_apply,
      add_zero]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx; simp [mul_comm]
      · simp [hyx]
    · intro z _ hz; rw [ite_eq_right hz, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz; rw [ite_eq_right hz.symm, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hcomm, Matrix.mul_assoc, unitary_mul_conjTranspose, Matrix.mul_one]

/-! ### Pauli conjugation of `linearPermUnitary L` -/

theorem linearPermUnitary_conj_pauliXPow {n : ℕ} (L : GL (Fin n) (ZMod 2)) (a : Fin n → Bool) :
    (linearPermUnitary L : Matrix _ _ ℂ) * pauliXPow a * (linearPermUnitary L : Matrix _ _ ℂ)ᴴ =
      pauliXPow (applyBinMat L.val a) := by
  have hH : (linearPermUnitary L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (linearPermUnitary L⁻¹ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [← star_eq_conjTranspose]
    exact (congrArg Subtype.val (linearPermUnitary_inv L)).symm
  have hLinv : (L⁻¹ : GL (Fin n) (ZMod 2)).val = L.inv := rfl
  rw [hH]
  ext y x
  simp only [Matrix.mul_apply, linearPermUnitary_apply, pauliXPow_apply, hLinv]
  rw [Finset.sum_eq_single (applyBinMat L.inv x)]
  · rw [ite_eq_left rfl, mul_one]
    rw [Finset.sum_eq_single (applyBinMat L.inv x + a)]
    · have hself : applyBinMat L.inv x = applyBinMat L.inv x + a + a := by
        rw [add_assoc, boolVec_add_self, add_zero]
      rw [ite_eq_left hself, mul_one]
      have hiff : y = applyBinMat L.val (applyBinMat L.inv x + a) ↔
          x = y + applyBinMat L.val a := by
        have hLx : applyBinMat L.val (applyBinMat L.inv x) = x := by
          rw [← applyBinMat_mul, L.val_inv, applyBinMat_one]
        have hlin : applyBinMat L.val (applyBinMat L.inv x + a) = x + applyBinMat L.val a := by
          funext i; apply boolToZMod2.injective
          rw [applyBinMat_apply, vecToZMod2_add, Matrix.mulVec_add, Pi.add_apply,
            ← applyBinMat_apply, ← applyBinMat_apply, hLx, Pi.add_apply, map_add]
        rw [hlin]
        constructor
        · intro h; rw [h, add_assoc, boolVec_add_self, add_zero]
        · intro h; rw [h, add_assoc, boolVec_add_self, add_zero]
      exact if_congr hiff rfl rfl
    · intro z _ hz
      have hne : applyBinMat L.inv x ≠ z + a := fun h =>
        hz (by rw [h, add_assoc, boolVec_add_self, add_zero])
      rw [ite_eq_right hne, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro z _ hz; rw [ite_eq_right hz, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem linearPermUnitary_conj_pauliZPow {n : ℕ} (L : GL (Fin n) (ZMod 2)) (b : Fin n → Bool) :
    (linearPermUnitary L : Matrix _ _ ℂ) * pauliZPow b * (linearPermUnitary L : Matrix _ _ ℂ)ᴴ =
      pauliZPow (applyBinMat L.invᵀ b) := by
  have hH : (linearPermUnitary L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (linearPermUnitary L⁻¹ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [← star_eq_conjTranspose]
    exact (congrArg Subtype.val (linearPermUnitary_inv L)).symm
  have hLinv : (L⁻¹ : GL (Fin n) (ZMod 2)).val = L.inv := rfl
  rw [hH]
  ext y x
  simp only [Matrix.mul_apply, linearPermUnitary_apply, pauliZPow_apply, hLinv]
  rw [Finset.sum_eq_single (applyBinMat L.inv x)]
  · rw [ite_eq_left rfl, mul_one]
    rw [Finset.sum_eq_single (applyBinMat L.inv x)]
    · rw [ite_eq_left rfl]
      have hLx : applyBinMat L.val (applyBinMat L.inv x) = x := by
        rw [← applyBinMat_mul, L.val_inv, applyBinMat_one]
      rw [hLx]
      have hdot : b ⬝ᵥ applyBinMat L.inv x = applyBinMat L.invᵀ b ⬝ᵥ x := by
        apply boolToZMod2.injective
        rw [vecToZMod2_dotProduct, vecToZMod2_dotProduct]
        have h1 : vecToZMod2 n (applyBinMat L.inv x) = L.inv *ᵥ vecToZMod2 n x := by
          funext i; rw [vecToZMod2_apply, applyBinMat_apply]
        have h2 : vecToZMod2 n (applyBinMat L.invᵀ b) = L.invᵀ *ᵥ vecToZMod2 n b := by
          funext i; rw [vecToZMod2_apply, applyBinMat_apply]
        rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      by_cases hyx : y = x
      · subst hyx; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, hdot]
      · rw [ite_eq_right hyx, ite_eq_right hyx, zero_mul]
    · intro z _ hz; rw [ite_eq_right hz, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro z _ hz; rw [ite_eq_right hz, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end Papers.arxiv_2510_04921
