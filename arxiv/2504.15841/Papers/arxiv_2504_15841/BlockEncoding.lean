module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szymon Pliś, Emil Zak, "Quantum Discrete
   Variable Representations", arXiv:2504.15841, https://arxiv.org/abs/2504.15841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2504_15841.RecursiveOracle

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DVR Block-Encoding, Amplitude Amplification, and `arcsin` Quantum Arithmetic (Sec. 4.2–4.3)

Formalizes Sections 4.2 (`sec:DVRunitary-be`) and 4.3 (`sec:DVRunitary-be-art`) of
arXiv:2504.15841:

- Controlled single-qubit rotation `P` via the `arcsin` oracle (`eq:arcsin_oracle`,
  `eq:controlled-rot-be`, `main.tex:437-447`).
- Exact unitary block-encoding of `(1 / 2^n) T` on `2n + 1` qubits (`main.tex:442`).
- Amplitude amplification 2D rotation iterate (`main.tex:442`).
- Degree-9 Maclaurin polynomial approximation of `arcsin(x)` achieving `< 2⁻¹⁶` error on
  `[-1/2, 1/2]` (`main.tex:456`), plus a counterexample documenting the `5/102` vs `5/112`
  coefficient typo in `main.tex:456`.
- Odd-polynomial quantum arithmetic Toffoli gate-count identity (`main.tex:458-463`).

## Main results

- `arcsinRotMatrix_mem_unitaryGroup` & `arcsinRotMatrix_mulVec_zero`: unitarity and action of the
  controlled rotation `P`.
- `abs_entry_le_one_of_mem_orthogonalGroup`: every entry of an orthogonal DVR matrix satisfies
  `|T_{pq}| ≤ 1`.
- `dvrBlockEncoding_mem_unitaryGroup` & `dvrBlockEncoding_topLeft_block`: unitary block-encoding
  of `(1 / 2^n) T`.
- `amplitudeAmplification_iterate`: `k`-step amplitude amplification formula.
- `abs_arcsin_sub_taylor9_lt_pow_neg_16` & `sourceNote_arcsin_coeff_counterexample`: verified
  16-bit accuracy of the repaired degree-9 `arcsin` polynomial.
- `oddPolyArithCost_eq`: exact Toffoli gate-count formula for odd-polynomial arithmetic
  (`main.tex:458-463`).
-/

public section

namespace Papers.arxiv_2504_15841

open BigOperators Matrix

/-- Single-qubit controlled rotation matrix `P(a)` (`eq:controlled-rot-be`, `main.tex:445`)
mapping `|0⟩ ↦ a |0⟩ + √(1 - a²) |1⟩`. -/
noncomputable def arcsinRotMatrix (a : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun y x ↦
    match y, x with
    | false, false => (a : ℂ)
    | false, true => -(Real.sqrt (1 - a ^ 2) : ℂ)
    | true, false => (Real.sqrt (1 - a ^ 2) : ℂ)
    | true, true => (a : ℂ)

/-- Unitarity of `arcsinRotMatrix a` for `|a| ≤ 1`. -/
theorem arcsinRotMatrix_mem_unitaryGroup {a : ℝ} (ha : |a| ≤ 1) :
    arcsinRotMatrix a ∈ Matrix.unitaryGroup Bool ℂ := by
  have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith [abs_le.mp ha]
  have hsq : (Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) =
      ((1 - a ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_bool,
      arcsinRotMatrix, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, map_neg, ite_true,
      Bool.false_eq_true, Bool.true_eq_false, ite_false]
  · rw [hsq]; push_cast; ring
  · ring
  · ring
  · rw [neg_mul_neg, hsq]; push_cast; ring

/-- Action of `arcsinRotMatrix a` on `|0⟩` (`eq:controlled-rot-be`, `main.tex:445`):
`P(a) |0⟩ = a |0⟩ + √(1 - a²) |1⟩`, where `a = sin((π/2) * ((2/π) arcsin a))`. -/
theorem arcsinRotMatrix_mulVec_zero {a : ℝ} (ha : |a| ≤ 1) :
    arcsinRotMatrix a *ᵥ (fun b : Bool ↦ if b then 0 else 1) =
      (fun b : Bool ↦ if b then (Real.sqrt (1 - a ^ 2) : ℂ) else (a : ℂ)) ∧
      Real.sin (Real.pi / 2 * (2 / Real.pi * Real.arcsin a)) = a := by
  constructor
  · ext b
    cases b <;> simp [Matrix.mulVec, dotProduct, arcsinRotMatrix]
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have harg : Real.pi / 2 * (2 / Real.pi * Real.arcsin a) = Real.arcsin a := by
      field_simp [hpi]
    rw [harg]
    exact Real.sin_arcsin (abs_le.mp ha).1 (abs_le.mp ha).2

/-- Every entry of an orthogonal matrix has absolute value at most `1` (so any Gaussian DVR matrix
satisfies `|T_{pq}| ≤ 1` for the `arcsin` oracle `eq:arcsin_oracle`). -/
theorem abs_entry_le_one_of_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.orthogonalGroup ι ℝ) (p q : ι) :
    |T p q| ≤ 1 := by
  have hcol := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hT) q) q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] at hcol
  have hle : T p q * T p q ≤ ∑ k : ι, T k q * T k q :=
    Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (T k q)) (Finset.mem_univ p)
  rw [hcol] at hle
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- `n`-qubit Walsh–Hadamard unitary matrix `H^{⊗ n}` on `Fin n → Bool`. -/
noncomputable def hadamardTensor (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    (∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)

/-- `H^{⊗ n}` is Hermitian. -/
theorem hadamardTensor_isHermitian (n : ℕ) : (hadamardTensor n)ᴴ = hadamardTensor n := by
  ext y x
  simp only [hadamardTensor, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul,
    Complex.star_def, map_prod]
  rw [mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i <;> cases y i <;> simp
  · simp

/-- `H^{⊗ n} * H^{⊗ n} = 1` (`H^{⊗ n} ∈ U(2^n, ℂ)`). -/
theorem hadamardTensor_mul_self (n : ℕ) : hadamardTensor n * hadamardTensor n = 1 := by
  ext y x
  simp only [Matrix.mul_apply, hadamardTensor, Matrix.of_apply, Matrix.one_apply]
  have hinv_sq :
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) =
        (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_cast
  have hterm : ∀ z : Fin n → Bool,
      (∏ i : Fin n, if y i && z i then (-1 : ℂ) else 1) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
        ((∏ i : Fin n, if z i && x i then (-1 : ℂ) else 1) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) =
      (∏ i : Fin n, if z i then (if y i = x i then (1 : ℂ) else -1) else 1) *
        (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
    intro z
    calc (∏ i : Fin n, if y i && z i then (-1 : ℂ) else 1) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
          ((∏ i : Fin n, if z i && x i then (-1 : ℂ) else 1) *
            ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ))
        = (∏ i : Fin n, (if y i && z i then (-1 : ℂ) else 1) *
            (if z i && x i then (-1 : ℂ) else 1)) *
            (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = (∏ i : Fin n, if z i then (if y i = x i then (1 : ℂ) else -1) else 1) *
            (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
          rw [hinv_sq]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          cases y i <;> cases x i <;> cases z i <;> simp
  simp_rw [hterm, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦
    if b then (if y i = x i then (1 : ℂ) else -1) else 1)]
  have hfac : ∀ i : Fin n,
      (∑ b : Bool, if b then (if y i = x i then (1 : ℂ) else -1) else 1) =
        if y i = x i then 2 else 0 := by
    intro i
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    split_ifs <;> ring
  simp_rw [hfac]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    exact mul_inv_cancel₀ h2ne
  · simp only [hyx, ite_false]
    have hex : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]

/-- `H^{⊗ n} ∈ U(2^n, ℂ)`. -/
theorem hadamardTensor_mem_unitaryGroup (n : ℕ) :
    hadamardTensor n ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadamardTensor_isHermitian]
  exact hadamardTensor_mul_self n

/-- Block-encoding unitary of `(1 / 2^n) T` (`sec:DVRunitary-be`, `main.tex:435-447`) on
`2n + 1` qubits (`Bool × (Fin n → Bool) × (Fin n → Bool)`):
`(I ⊗ H^{⊗ n} ⊗ I) · (I ⊗ SWAP) · C-Rot(T) · (I ⊗ H^{⊗ n} ⊗ I)`. -/
noncomputable def dvrBlockEncoding (n : ℕ)
    (T : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) :
    Matrix (Bool × (Fin n → Bool) × (Fin n → Bool))
      (Bool × (Fin n → Bool) × (Fin n → Bool)) ℂ :=
  let hAnc : Matrix (Bool × (Fin n → Bool) × (Fin n → Bool))
      (Bool × (Fin n → Bool) × (Fin n → Bool)) ℂ :=
    Matrix.of fun y x ↦
      if y.1 = x.1 ∧ y.2.2 = x.2.2 then hadamardTensor n y.2.1 x.2.1 else 0
  let swapReg : Equiv.Perm (Bool × (Fin n → Bool) × (Fin n → Bool)) :=
    (Equiv.refl Bool).prodCongr (Equiv.prodComm _ _)
  let cRot : Matrix (Bool × (Fin n → Bool) × (Fin n → Bool))
      (Bool × (Fin n → Bool) × (Fin n → Bool)) ℂ :=
    Matrix.of fun y x ↦
      if y.2 = x.2 then arcsinRotMatrix (T x.2.1 x.2.2) y.1 x.1 else 0
  hAnc * (permUnitary swapReg : Matrix _ _ ℂ) * cRot * hAnc

/-- `dvrBlockEncoding n T` is unitary whenever `∀ p q, |T p q| ≤ 1`. -/
theorem dvrBlockEncoding_mem_unitaryGroup (n : ℕ)
    (T : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (hT : ∀ p q, |T p q| ≤ 1) :
    dvrBlockEncoding n T ∈
      Matrix.unitaryGroup (Bool × (Fin n → Bool) × (Fin n → Bool)) ℂ := by
  let hAnc : Matrix (Bool × (Fin n → Bool) × (Fin n → Bool))
      (Bool × (Fin n → Bool) × (Fin n → Bool)) ℂ :=
    Matrix.of fun y x ↦
      if y.1 = x.1 ∧ y.2.2 = x.2.2 then hadamardTensor n y.2.1 x.2.1 else 0
  let swapReg : Equiv.Perm (Bool × (Fin n → Bool) × (Fin n → Bool)) :=
    (Equiv.refl Bool).prodCongr (Equiv.prodComm _ _)
  let cRot : Matrix (Bool × (Fin n → Bool) × (Fin n → Bool))
      (Bool × (Fin n → Bool) × (Fin n → Bool)) ℂ :=
    Matrix.of fun y x ↦
      if y.2 = x.2 then arcsinRotMatrix (T x.2.1 x.2.2) y.1 x.1 else 0
  have hhAnc : hAnc ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext ⟨b₁, p₁, q₁⟩ ⟨b₂, p₂, q₂⟩
    simp only [hAnc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hbq : b₁ = b₂ ∧ q₁ = q₂
    · rcases hbq with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single b₁]
      · simp only [true_and]
        have hinner : ∀ p : Fin n → Bool,
            ∑ q : Fin n → Bool,
              star (if q = q₁ then hadamardTensor n p p₁ else 0) *
                (if q = q₁ then hadamardTensor n p p₂ else 0) =
            star (hadamardTensor n p p₁) * hadamardTensor n p p₂ := by
          intro p
          rw [Finset.sum_eq_single q₁]
          · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ q₁) h
        simp_rw [hinner]
        have hH := congrFun (congrFun
          (Matrix.mem_unitaryGroup_iff'.mp (hadamardTensor_mem_unitaryGroup n)) p₁) p₂
        rw [Matrix.star_eq_conjTranspose] at hH
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hH
        rw [hH]
        by_cases hp : p₁ = p₂
        · subst hp; simp
        · simp [hp]
      · intro b _ hb
        refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        simp [hb]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    · have hne : (b₁, p₁, q₁) ≠ (b₂, p₂, q₂) := fun h ↦ hbq ⟨congrArg Prod.fst h,
        congrArg (fun z ↦ z.2.2) h⟩
      simp only [hne, ite_false]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun p _ ↦
        Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases h1 : b = b₁ ∧ q = q₁
      · have h2 : ¬(b = b₂ ∧ q = q₂) := fun h ↦ hbq ⟨h1.1.symm.trans h.1, h1.2.symm.trans h.2⟩
        simp [h2]
      · simp [h1]
  have hcRot : cRot ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext ⟨b₁, p₁, q₁⟩ ⟨b₂, p₂, q₂⟩
    simp only [cRot, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hpq : (p₁, q₁) = (p₂, q₂)
    · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
      have hinner : ∀ b : Bool,
          ∑ p : Fin n → Bool, ∑ q : Fin n → Bool,
            star (if (p, q) = (p₁, q₁) then arcsinRotMatrix (T p₁ q₁) b b₁ else 0) *
              (if (p, q) = (p₁, q₁) then arcsinRotMatrix (T p₁ q₁) b b₂ else 0) =
          star (arcsinRotMatrix (T p₁ q₁) b b₁) * arcsinRotMatrix (T p₁ q₁) b b₂ := by
        intro b
        rw [Finset.sum_eq_single p₁]
        · rw [Finset.sum_eq_single q₁]
          · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ q₁) h
        · intro p _ hp
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          simp [hp]
        · intro h; exact absurd (Finset.mem_univ p₁) h
      simp_rw [hinner]
      have hR := congrFun (congrFun
        (Matrix.mem_unitaryGroup_iff'.mp (arcsinRotMatrix_mem_unitaryGroup (hT p₁ q₁))) b₁) b₂
      rw [Matrix.star_eq_conjTranspose] at hR
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hR
      rw [hR]
      by_cases hb : b₁ = b₂
      · subst hb; simp
      · simp [hb]
    · have hne : (b₁, p₁, q₁) ≠ (b₂, p₂, q₂) := fun h ↦ hpq (congrArg Prod.snd h)
      simp only [hne, ite_false]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun p _ ↦
        Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases h1 : (p, q) = (p₁, q₁)
      · have h2 : (p, q) ≠ (p₂, q₂) := fun h ↦ hpq (h1.symm.trans h)
        simp [h2]
      · simp [h1]
  exact mul_mem (mul_mem (mul_mem hhAnc (permUnitary swapReg).2) hcRot) hhAnc

/-- Exact Block-Encoding Theorem (`sec:DVRunitary-be`, `main.tex:442`): the top-left
`(signal = false, anc = 0^n)` block of `dvrBlockEncoding n T` equals `(1 / 2^n) T`. -/
theorem dvrBlockEncoding_topLeft_block (n : ℕ)
    (T : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) (p q : Fin n → Bool) :
    let z : Fin n → Bool := fun _ ↦ false
    dvrBlockEncoding n T (false, z, p) (false, z, q) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) * (T p q : ℂ) := by
  intro z
  have hHz : ∀ x : Fin n → Bool, hadamardTensor n z x = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) := by
    intro x; simp [hadamardTensor, z]
  have hHz' : ∀ x : Fin n → Bool, hadamardTensor n x z = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) := by
    intro x; simp [hadamardTensor, z]
  have hinv_sq :
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) =
        (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_cast
  have hswap_apply :
      ∀ y : Bool × (Fin n → Bool) × (Fin n → Bool),
        ((Equiv.refl Bool).prodCongr (Equiv.prodComm (Fin n → Bool) (Fin n → Bool))) y =
          (y.1, y.2.2, y.2.1) := fun ⟨_, _, _⟩ ↦ rfl
  simp only [dvrBlockEncoding, Matrix.mul_apply, Matrix.of_apply, permUnitary_apply, hswap_apply]
  rw [Finset.sum_eq_single (false, p, q)]
  · rw [Finset.sum_eq_single (false, p, q)]
    · rw [Finset.sum_eq_single (false, q, p)]
      · simp only [and_self, ite_true, mul_one, hHz, hHz', arcsinRotMatrix, Matrix.of_apply]
        calc ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * (T p q : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)
            = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) *
                (T p q : ℂ) := by ring
          _ = (((2 : ℝ) ^ n)⁻¹ : ℂ) * (T p q : ℂ) := by rw [hinv_sq]
      · rintro ⟨b, u, v⟩ _ hne
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨b, u, v⟩ _ hne
      by_cases h2 : (u, v) = (p, q)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        have hb : b ≠ false := fun h ↦ hne (Prod.ext h rfl)
        have hsum0 : ∑ a : Bool × (Fin n → Bool) × (Fin n → Bool),
            (if false = a.1 ∧ u = a.2.2 then hadamardTensor n z a.2.1 else 0) *
              (if a = (b, v, u) then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          by_cases ha : a = (b, v, u)
          · subst ha; simp [hb.symm]
          · simp [ha]
        rw [hsum0, zero_mul]
      · simp [h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨b, u, v⟩ _ hne
    by_cases h1 : b = false ∧ v = q
    · obtain ⟨rfl, rfl⟩ := h1
      have hu : u ≠ p := fun h ↦ hne (Prod.ext rfl (Prod.ext h rfl))
      have hzero : ∑ y : Bool × (Fin n → Bool) × (Fin n → Bool),
          (∑ a : Bool × (Fin n → Bool) × (Fin n → Bool),
            (if false = a.1 ∧ p = a.2.2 then hadamardTensor n z a.2.1 else 0) *
              (if a = (y.1, y.2.2, y.2.1) then (1 : ℂ) else 0)) *
            (if y.2 = (u, v) then arcsinRotMatrix (T u v) y.1 false else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy : y.2 = (u, v)
        · have hy1 : y.2.1 = u := congrArg Prod.fst hy
          have hinner0 : ∑ a : Bool × (Fin n → Bool) × (Fin n → Bool),
              (if false = a.1 ∧ p = a.2.2 then hadamardTensor n z a.2.1 else 0) *
                (if a = (y.1, y.2.2, y.2.1) then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            by_cases ha : a = (y.1, y.2.2, y.2.1)
            · subst ha; simp [hy1, hu.symm]
            · simp [ha]
          rw [hinner0, zero_mul]
        · simp [hy]
      rw [hzero, zero_mul]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Amplitude amplification 2D iterate (`main.tex:442`, Brassard et al.):
applying `k` iterations of the `2θ` rotation matrix to `(sin θ, cos θ)` yields
`(sin((2k + 1) θ), cos((2k + 1) θ))`. -/
theorem amplitudeAmplification_iterate (θ : ℝ) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Real.cos (2 * θ)
        | 0, 1 => Real.sin (2 * θ)
        | 1, 0 => -Real.sin (2 * θ)
        | 1, 1 => Real.cos (2 * θ)
    ∀ k : ℕ,
      (Q ^ k) *ᵥ ![Real.sin θ, Real.cos θ] =
        ![Real.sin ((2 * (k : ℝ) + 1) * θ), Real.cos ((2 * (k : ℝ) + 1) * θ)] := by
  intro Q k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i
    · have harg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * (k : ℝ) + 1) * θ + 2 * θ := by
        push_cast; ring
      change (Q *ᵥ ![Real.sin ((2 * (k : ℝ) + 1) * θ), Real.cos ((2 * (k : ℝ) + 1) * θ)]) 0 =
        Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Q,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [harg, Real.sin_add]
      ring
    · have harg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * (k : ℝ) + 1) * θ + 2 * θ := by
        push_cast; ring
      change (Q *ᵥ ![Real.sin ((2 * (k : ℝ) + 1) * θ), Real.cos ((2 * (k : ℝ) + 1) * θ)]) 1 =
        Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Q,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [harg, Real.cos_add]
      ring

/-- Degree-9 Maclaurin polynomial of `arcsin(x)` (`main.tex:456`, repairing the `x⁷` coefficient
`5 / 102` to `5 / 112 = 5!! / (6!! · 7)`). -/
noncomputable def arcsinTaylor9 (x : ℝ) : ℝ :=
  x + x ^ 3 / 6 + 3 * x ^ 5 / 40 + 5 * x ^ 7 / 112 + 35 * x ^ 9 / 1152

/-- The degree-9 polynomial printed in `main.tex:456` (with `5 / 102` on `x⁷`). -/
noncomputable def arcsinPaper9 (x : ℝ) : ℝ :=
  x + x ^ 3 / 6 + 3 * x ^ 5 / 40 + 5 * x ^ 7 / 102 + 35 * x ^ 9 / 1152

private theorem hasDerivAt_arcsinTaylor9 (x : ℝ) :
    HasDerivAt arcsinTaylor9
      (1 + x ^ 2 / 2 + 3 * x ^ 4 / 8 + 5 * x ^ 6 / 16 + 35 * x ^ 8 / 128) x := by
  unfold arcsinTaylor9
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (x ^ 2 / 2) x := by
    convert ((hasDerivAt_pow 3 x).div_const 6) using 1; ring
  have h5 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 5 / 40) (3 * x ^ 4 / 8) x := by
    convert (((hasDerivAt_pow 5 x).const_mul 3).div_const 40) using 1; ring
  have h7 : HasDerivAt (fun t : ℝ ↦ 5 * t ^ 7 / 112) (5 * x ^ 6 / 16) x := by
    convert (((hasDerivAt_pow 7 x).const_mul 5).div_const 112) using 1; ring
  have h9 : HasDerivAt (fun t : ℝ ↦ 35 * t ^ 9 / 1152) (35 * x ^ 8 / 128) x := by
    convert (((hasDerivAt_pow 9 x).const_mul 35).div_const 1152) using 1; ring
  exact (((h1.add h3).add h5).add h7).add h9

private theorem arcsin_sub_taylor9_bounds_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ Real.arcsin x - arcsinTaylor9 x ∧
      Real.arcsin x - arcsinTaylor9 x ≤ x ^ 11 / 33 := by
  set P : ℝ → ℝ := fun u ↦ 1 + u / 2 + 3 * u ^ 2 / 8 + 5 * u ^ 3 / 16 + 35 * u ^ 4 / 128
  have hP_pos : ∀ u : ℝ, 0 ≤ u → 0 < P u := fun u hu ↦ by simp only [P]; positivity
  have hlow_poly : ∀ u : ℝ, 0 ≤ u → (1 - u) * (P u) ^ 2 ≤ 1 := by
    intro u hu
    have hid : 1 - (1 - u) * (P u) ^ 2 =
        u ^ 5 * (63 / 128 + 105 / 512 * u + 135 / 1024 * u ^ 2 +
          1575 / 16384 * u ^ 3 + 1225 / 16384 * u ^ 4) := by
      simp only [P]; ring
    have hnonneg : 0 ≤ 1 - (1 - u) * (P u) ^ 2 := by rw [hid]; positivity
    linarith
  have hhigh_poly : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 →
      1 ≤ (1 - u) * (P u + u ^ 5 / 3) ^ 2 := by
    intro u hu0 hu1
    have hid : (1 - u) * (P u + u ^ 5 / 3) ^ 2 - 1 =
        u ^ 5 * (67 / 384 - 827 / 1536 * u - 661 / 3072 * u ^ 2 -
          6773 / 49152 * u ^ 3 - 4955 / 49152 * u ^ 4 - 41 / 576 * u ^ 5 - 1 / 9 * u ^ 6) := by
      simp only [P]; ring
    have hu2 : u ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
    have hu3 : u ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
    have hu4 : u ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hu0 hu1 4
    have hu5 : u ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ hu0 hu1 5
    have hu6 : u ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ hu0 hu1 6
    have hinner : 0 ≤ 67 / 384 - 827 / 1536 * u - 661 / 3072 * u ^ 2 -
        6773 / 49152 * u ^ 3 - 4955 / 49152 * u ^ 4 - 41 / 576 * u ^ 5 - 1 / 9 * u ^ 6 := by
      linarith
    have hnonneg : 0 ≤ (1 - u) * (P u + u ^ 5 / 3) ^ 2 - 1 := by
      rw [hid]
      exact mul_nonneg (pow_nonneg hu0 5) hinner
    linarith
  have hderiv_bounds : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 ≤ (Real.sqrt (1 - t ^ 2))⁻¹ - P (t ^ 2) ∧
        (Real.sqrt (1 - t ^ 2))⁻¹ - P (t ^ 2) ≤ t ^ 10 / 3 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 / 2 := ht.2
    have hu0 : 0 ≤ t ^ 2 := sq_nonneg t
    have hu1 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have h1mu : 0 < 1 - t ^ 2 := by linarith
    have hsq_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1mu
    have hP0 : 0 ≤ P (t ^ 2) := (hP_pos (t ^ 2) hu0).le
    constructor
    · rw [sub_nonneg, ← one_div, le_div_iff₀ hsq_pos]
      have hsq : (P (t ^ 2) * Real.sqrt (1 - t ^ 2)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1mu.le, one_pow, mul_comm]
        exact hlow_poly (t ^ 2) hu0
      nlinarith [mul_nonneg hP0 hsq_pos.le]
    · rw [sub_le_iff_le_add']
      have hP1 : 0 ≤ P (t ^ 2) + t ^ 10 / 3 := by positivity
      have hmul : 1 ≤ (P (t ^ 2) + t ^ 10 / 3) * Real.sqrt (1 - t ^ 2) := by
        have hsq : 1 ^ 2 ≤ ((P (t ^ 2) + t ^ 10 / 3) * Real.sqrt (1 - t ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h1mu.le, one_pow, mul_comm]
          have hpow10 : t ^ 10 = (t ^ 2) ^ 5 := by ring
          rw [hpow10]
          exact hhigh_poly (t ^ 2) hu0 hu1
        nlinarith [mul_nonneg hP1 hsq_pos.le]
      have hinv : (Real.sqrt (1 - t ^ 2))⁻¹ ≤ P (t ^ 2) + t ^ 10 / 3 := by
        rw [inv_le_iff_one_le_mul₀ hsq_pos]
        linarith
      linarith
  let f₁ : ℝ → ℝ := fun t ↦ Real.arcsin t - arcsinTaylor9 t
  let f₂ : ℝ → ℝ := fun t ↦ t ^ 11 / 33 - (Real.arcsin t - arcsinTaylor9 t)
  have hf1_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f₁ ((Real.sqrt (1 - t ^ 2))⁻¹ - P (t ^ 2)) t := by
    intro t ht
    have ht1 : t ≠ 1 := by linarith [ht.2]
    have htm1 : t ≠ -1 := by linarith [ht.1]
    have hda := Real.hasDerivAt_arcsin htm1 ht1
    have hdt := hasDerivAt_arcsinTaylor9 t
    have hsub : HasDerivAt (fun s ↦ Real.arcsin s - arcsinTaylor9 s)
        (1 / Real.sqrt (1 - t ^ 2) -
          (1 + t ^ 2 / 2 + 3 * t ^ 4 / 8 + 5 * t ^ 6 / 16 + 35 * t ^ 8 / 128)) t :=
      hda.sub hdt
    simpa only [f₁, P, one_div, show (t ^ 2) ^ 2 = t ^ 4 by ring,
      show (t ^ 2) ^ 3 = t ^ 6 by ring, show (t ^ 2) ^ 4 = t ^ 8 by ring] using hsub
  have hf2_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f₂ (t ^ 10 / 3 - ((Real.sqrt (1 - t ^ 2))⁻¹ - P (t ^ 2))) t := by
    intro t ht
    have hdp : HasDerivAt (fun t : ℝ ↦ t ^ 11 / 33) (t ^ 10 / 3) t := by
      convert ((hasDerivAt_pow 11 t).div_const 33) using 1; ring
    exact hdp.sub (hf1_deriv t ht)
  have hf1_mono : MonotoneOn f₁ (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hf1_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf1_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hf1_deriv t (interior_subset ht)).deriv]
        exact (hderiv_bounds t (interior_subset ht)).1)
  have hf2_mono : MonotoneOn f₂ (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hf2_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf2_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hf2_deriv t (interior_subset ht)).deriv]
        linarith [(hderiv_bounds t (interior_subset ht)).2])
  have hf1_0 : f₁ 0 = 0 := by simp [f₁, arcsinTaylor9]
  have hf2_0 : f₂ 0 = 0 := by simp [f₂, arcsinTaylor9]
  have h1 := hf1_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have h2 := hf2_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  rw [hf1_0] at h1
  rw [hf2_0] at h2
  exact ⟨h1, by dsimp [f₂] at h2; linarith⟩

/-- Verified 16-bit accuracy of the repaired degree-9 `arcsin` Taylor polynomial (`main.tex:456`):
for every `x ∈ [-1/2, 1/2]`, `|arcsin x - arcsinTaylor9 x| < 2⁻¹⁶`. -/
theorem abs_arcsin_sub_taylor9_lt_pow_neg_16 {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.arcsin x - arcsinTaylor9 x| < (2 : ℝ)⁻¹ ^ 16 := by
  have hodd : ∀ t : ℝ, arcsinTaylor9 (-t) = -arcsinTaylor9 t := by
    intro t; simp only [arcsinTaylor9]; ring
  have hbound : |Real.arcsin x - arcsinTaylor9 x| ≤ |x| ^ 11 / 33 := by
    by_cases hx0 : 0 ≤ x
    · have hb := arcsin_sub_taylor9_bounds_nonneg hx0 (by rwa [abs_of_nonneg hx0] at hx)
      rw [abs_of_nonneg hb.1, abs_of_nonneg hx0]
      exact hb.2
    · push Not at hx0
      have hneg0 : 0 ≤ -x := by linarith
      have hneg1 : -x ≤ 1 / 2 := by rw [abs_of_neg hx0] at hx; exact hx
      have hb := arcsin_sub_taylor9_bounds_nonneg hneg0 hneg1
      have hsym : Real.arcsin x - arcsinTaylor9 x = -(Real.arcsin (-x) - arcsinTaylor9 (-x)) := by
        rw [Real.arcsin_neg, hodd]; ring
      rw [hsym, abs_neg, abs_of_nonneg hb.1, abs_of_neg hx0]
      exact hb.2
  have hpow : |x| ^ 11 / 33 ≤ (1 / 2 : ℝ) ^ 11 / 33 := by
    gcongr
  have hnum : (1 / 2 : ℝ) ^ 11 / 33 < (2 : ℝ)⁻¹ ^ 16 := by norm_num
  linarith

/-- Source note counterexample (`main.tex:456`): the printed `x⁷` coefficient `5/102` differs
from the true Taylor coefficient `5!! / (6!! · 7) = 5/112`, and at `x = 1/2` the printed
approximation `arcsinPaper9` fails the claimed 16-bit accuracy bound `2⁻¹⁶`. -/
theorem sourceNote_arcsin_coeff_counterexample :
    (5 : ℝ) / 112 ≠ 5 / 102 ∧
      (2 : ℝ)⁻¹ ^ 16 < |Real.arcsin (1 / 2) - arcsinPaper9 (1 / 2)| := by
  refine ⟨by norm_num, ?_⟩
  have hb := arcsin_sub_taylor9_bounds_nonneg (x := 1 / 2) (by norm_num) le_rfl
  have hdiff : arcsinPaper9 (1 / 2) - arcsinTaylor9 (1 / 2) = 25 / 731136 := by
    simp only [arcsinPaper9, arcsinTaylor9]; norm_num
  have hgap : (2 : ℝ)⁻¹ ^ 16 < arcsinPaper9 (1 / 2) - Real.arcsin (1 / 2) := by
    have hnum : (1 / 2 : ℝ) ^ 11 / 33 + (2 : ℝ)⁻¹ ^ 16 < 25 / 731136 := by norm_num
    linarith [hb.2]
  have hneg : Real.arcsin (1 / 2) - arcsinPaper9 (1 / 2) < 0 := by linarith
  rw [abs_of_neg hneg]
  linarith

/-- Quantum arithmetic Toffoli gate cost for odd degree-`(2p - 1)` polynomial evaluation
(`main.tex:458-463`): `N² + 2 p m² + p (m² + m) = N² + 3 p m² + p m`. -/
theorem oddPolyArithCost_eq (N p m : ℕ) :
    N ^ 2 + 2 * p * m ^ 2 + p * (m ^ 2 + m) = N ^ 2 + 3 * p * m ^ 2 + p * m := by
  ring

end Papers.arxiv_2504_15841
