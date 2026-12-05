module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Shibata, "Advance sharing for
   stabilizer-based quantum secret sharing schemes", arXiv:2502.06247 (v1),
   https://arxiv.org/abs/2502.06247v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06247.EaqeccAdvanceSharing

import Mathlib.Tactic.FinCases

/-!
# Example 1: A Forbidden Set That Is Not EAQECC Advance Shareable

This module formalizes the seven-qubit binary stabilizer example showing that a forbidden set need
not be advance shareable in the EAQECC scheme, together with the explicit counterexample and
repair for the shortened codespace dimension formula at `arXiv.tex:183`.

## Main declarations

- `Papers.arxiv_2502_06247.negOne_isPrimitiveRoot`: `-1 : ℂ` as a primitive `2`-nd root of
  unity.
- `Papers.arxiv_2502_06247.exOneVec`, `Papers.arxiv_2502_06247.exOneGen`,
  `Papers.arxiv_2502_06247.exOneDualExtra`, `Papers.arxiv_2502_06247.exOneS`: the six
  stabilizer generators $M_1, \dots, M_6 \in E_7$, their symplectic code $f(S)$ of dimension `6`,
  and the symplectic dual $f(S)^\perp$ of dimension `8`.
- `Papers.arxiv_2502_06247.exOneJ`, `Papers.arxiv_2502_06247.exOneA`,
  `Papers.arxiv_2502_06247.exOne_isQualifiedSet`,
  `Papers.arxiv_2502_06247.exOne_isForbiddenSet`,
  `Papers.arxiv_2502_06247.exOne_not_isEaqeccAdvanceShareable`: proof that
  $J = \{5, 6, 7\}$ (zero-indexed `{4, 5, 6}`) is qualified, $\overline{J} = \{1, 2, 3, 4\}$
  (zero-indexed `{0, 1, 2, 3}`) is forbidden, yet $\overline{J}$ fails the EAQECC criterion
  $\dim f(S)_{(s)}^{(\overline{J})} + 2|\overline{J}| = \dim f(S)$ ($1 + 8 = 9 \ne 6$).
- `Papers.arxiv_2502_06247.exOne_isCompatibleChar_trivial`: non-vacuity witness showing the
  trivial character `1 : exOneS →* ℂˣ` is compatible with central scalars.
- `Papers.arxiv_2502_06247.exOne_erratum_line183_disproof`,
  `Papers.arxiv_2502_06247.exOne_shortened_codespace_dim_repaired`: disproof of the literal
  formula $\ell = \dim Q(S_{(s)}^{(J)})$ at `arXiv.tex:183` ($\ell = 1 \ne 2 = \dim Q$) and proof
  of the repaired identity $\dim Q(S_{(s)}^{(J)}) = 2^\ell = 2$.

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Section 2.3 (`arXiv.tex:183`)
  and Section 3, Example 1 (`arXiv.tex:204-247`):
  - Generators $M_1, \dots, M_6$ (`arXiv.tex:207-213`) and symplectic rows `exOneVec`
    (`arXiv.tex:215-226`): `exOneGen`, `exOneVec`, `exOneS`, `exOne_stabilizerCode_eq`.
  - Symplectic dual basis (`arXiv.tex:228-241`): `exOneDualExtra`, `exOne_dual_eq`.
  - Qualified set $J = \{5, 6, 7\}$ and forbidden non-EAQECC set $\overline{J} = \{1, 2, 3, 4\}$
    (`arXiv.tex:242-246`): `exOneJ`, `exOneA`, `exOne_isQualifiedSet`, `exOne_isForbiddenSet`,
    `exOne_not_isEaqeccAdvanceShareable`.

## Formalization Notes

- At `arXiv.tex:183`, the paper writes $\ell = \dim Q(S_{(s)}^{(J)})$ instead of
  $\dim Q(S_{(s)}^{(J)}) = p^\ell$ (with $\ell = |\overline{J}| - \dim f(S)_{(s)}^{(J)}$). On
  Example 1 with $J = \{5, 6, 7\}$ (zero-indexed `{4, 5, 6}`), `exOne_ell_eq` gives $\ell = 1$,
  while `exOne_shortened_codespace_dim_repaired` gives
  $\dim_{\mathbb{C}} Q(S_{(s)}^{(J)}, 1) = 2^1 = 2$, so `exOne_erratum_line183_disproof` refutes
  $\ell = \dim Q(S_{(s)}^{(J)})$ (`1 ≠ 2`) and `exOne_erratum_line183_basis_card_ne` refutes
  $p^{\dim Q} = \dim Q$ (`4 ≠ 2`).
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix
open scoped BigOperators

section Generators

/-- `-1 : ℂ` is a primitive `2`-nd root of unity. -/
theorem negOne_isPrimitiveRoot : IsPrimitiveRoot (-1 : ℂ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by ring⟩
  · exfalso
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hpow] at hl
    norm_num at hl

/-- The six symplectic generator rows of the seven-qubit binary stabilizer code. -/
def exOneVec : Fin 6 → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)
  | 0 => (![1, 1, 1, 1, 0, 0, 0], 0)
  | 1 => (0, ![1, 1, 0, 0, 0, 0, 0])
  | 2 => (0, ![0, 0, 1, 1, 0, 0, 0])
  | 3 => (![1, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 1])
  | 4 => (![0, 0, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 1])
  | 5 => (![0, 0, 0, 0, 0, 1, 1], ![0, 1, 1, 0, 1, 0, 0])

/-- Definitional expansion of `exOneVec`. -/
theorem exOneVec_def :
    exOneVec = fun i : Fin 6 ↦
      match i with
      | 0 => (![1, 1, 1, 1, 0, 0, 0], 0)
      | 1 => (0, ![1, 1, 0, 0, 0, 0, 0])
      | 2 => (0, ![0, 0, 1, 1, 0, 0, 0])
      | 3 => (![1, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 1])
      | 4 => (![0, 0, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 1])
      | 5 => (![0, 0, 0, 0, 0, 1, 1], ![0, 1, 1, 0, 1, 0, 0]) := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem exOneVec_zero : exOneVec 0 = (![1, 1, 1, 1, 0, 0, 0], 0) := by rfl

@[simp]
theorem exOneVec_one : exOneVec 1 = (0, ![1, 1, 0, 0, 0, 0, 0]) := by rfl

@[simp]
theorem exOneVec_two : exOneVec 2 = (0, ![0, 0, 1, 1, 0, 0, 0]) := by rfl

@[simp]
theorem exOneVec_three :
    exOneVec 3 = (![1, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 1]) := by rfl

@[simp]
theorem exOneVec_four :
    exOneVec 4 = (![0, 0, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 1]) := by rfl

@[simp]
theorem exOneVec_five :
    exOneVec 5 = (![0, 0, 0, 0, 0, 1, 1], ![0, 1, 1, 0, 1, 0, 0]) := by rfl

/-- The two additional symplectic basis vectors spanning the symplectic dual together with
`exOneVec`. -/
def exOneDualExtra : Fin 2 → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)
  | 0 => (![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0])
  | 1 => (![0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1, 1])

/-- Definitional expansion of `exOneDualExtra`. -/
theorem exOneDualExtra_def :
    exOneDualExtra = fun j : Fin 2 ↦
      match j with
      | 0 => (![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0])
      | 1 => (![0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1, 1]) := by
  funext j
  fin_cases j <;> rfl

@[simp]
theorem exOneDualExtra_zero :
    exOneDualExtra 0 = (![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0]) := by rfl

@[simp]
theorem exOneDualExtra_one :
    exOneDualExtra 1 = (![0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1, 1]) := by rfl

/-- The six seven-qubit Pauli group generators `M₁, ..., M₆` of the stabilizer subgroup. -/
noncomputable def exOneGen (i : Fin 6) :
    pauliGroup 2 (-1) negOne_isPrimitiveRoot (Fin 7) :=
  pauliGroupElem negOne_isPrimitiveRoot 0 (exOneVec i).1 (exOneVec i).2

/-- Definitional expansion of `exOneGen`. -/
theorem exOneGen_def :
    exOneGen = fun i : Fin 6 ↦
      pauliGroupElem negOne_isPrimitiveRoot 0 (exOneVec i).1 (exOneVec i).2 := by
  rfl

/-- Symplectic projection of each generator `exOneGen i`. -/
@[simp]
theorem pauliToSymplectic_exOneGen (i : Fin 6) :
    pauliToSymplectic negOne_isPrimitiveRoot (exOneGen i) = exOneVec i := by
  rw [exOneGen, pauliToSymplectic_elem]

/-- Matrix representation of each generator `exOneGen i` as a seven-qubit Pauli tensor word. -/
@[simp]
theorem pauliMat_exOneGen (i : Fin 6) :
    pauliMat (exOneGen i) = pauliWord 2 (-1) (exOneVec i).1 (exOneVec i).2 := by
  simp [exOneGen]

private lemma singlePauli_two_one_zero :
    singlePauli 2 (-1 : ℂ) 1 0 = Matrix.quditShift 2 := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h0 : (0 : ZMod 2).val = 0 := rfl
  rw [singlePauli_def, h1, h0]
  simp

private lemma singlePauli_two_zero_one :
    singlePauli 2 (-1 : ℂ) 0 1 = quditPhaseMat 2 (-1) := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h0 : (0 : ZMod 2).val = 0 := rfl
  rw [singlePauli_def, h1, h0]
  simp

/-- Explicit Kronecker tensor factorization of the six generators in terms of `X₂`, `Z₋₁`, and
`I₂`. -/
theorem pauliMat_exOneGen_kronecker :
    pauliMat (exOneGen 0) = Matrix.piKronecker
        ![Matrix.quditShift 2, Matrix.quditShift 2, Matrix.quditShift 2, Matrix.quditShift 2,
          1, 1, 1] ∧
      pauliMat (exOneGen 1) = Matrix.piKronecker
        ![quditPhaseMat 2 (-1), quditPhaseMat 2 (-1), 1, 1, 1, 1, 1] ∧
      pauliMat (exOneGen 2) = Matrix.piKronecker
        ![1, 1, quditPhaseMat 2 (-1), quditPhaseMat 2 (-1), 1, 1, 1] ∧
      pauliMat (exOneGen 3) = Matrix.piKronecker
        ![Matrix.quditShift 2, Matrix.quditShift 2, 1, 1, Matrix.quditShift 2,
          quditPhaseMat 2 (-1), quditPhaseMat 2 (-1)] ∧
      pauliMat (exOneGen 4) = Matrix.piKronecker
        ![1, 1, Matrix.quditShift 2, Matrix.quditShift 2, quditPhaseMat 2 (-1),
          Matrix.quditShift 2, quditPhaseMat 2 (-1)] ∧
      pauliMat (exOneGen 5) = Matrix.piKronecker
        ![1, quditPhaseMat 2 (-1), quditPhaseMat 2 (-1), 1, quditPhaseMat 2 (-1),
          Matrix.quditShift 2, Matrix.quditShift 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [pauliMat_exOneGen, pauliWord_def]
    congr 1
    funext j
    fin_cases j <;>
      simp [singlePauli_two_one_zero, singlePauli_two_zero_one]

/-- The seven-qubit stabilizer subgroup `S` generated by `exOneGen 0, ..., exOneGen 5`. -/
noncomputable def exOneS : Subgroup (pauliGroup 2 (-1) negOne_isPrimitiveRoot (Fin 7)) :=
  Subgroup.closure (Set.range exOneGen)

/-- Definitional expansion of `exOneS`. -/
theorem exOneS_def : exOneS = Subgroup.closure (Set.range exOneGen) := by rfl

/-- Every generator `exOneGen i` belongs to `exOneS`. -/
theorem exOneGen_mem_exOneS (i : Fin 6) : exOneGen i ∈ exOneS :=
  Subgroup.subset_closure ⟨i, rfl⟩

end Generators

section SymplecticStructure

private lemma vec7_eval_0 (b0 b1 b2 b3 b4 b5 b6 : ZMod 2) :
    (![b0, b1, b2, b3, b4, b5, b6] : Fin 7 → ZMod 2) 0 = b0 := rfl

private lemma vec7_eval_1 (b0 b1 b2 b3 b4 b5 b6 : ZMod 2) :
    (![b0, b1, b2, b3, b4, b5, b6] : Fin 7 → ZMod 2) 1 = b1 := rfl

private lemma vec7_eval_2 (b0 b1 b2 b3 b4 b5 b6 : ZMod 2) :
    (![b0, b1, b2, b3, b4, b5, b6] : Fin 7 → ZMod 2) 2 = b2 := rfl

private lemma vec7_eval_3 (b0 b1 b2 b3 b4 b5 b6 : ZMod 2) :
    (![b0, b1, b2, b3, b4, b5, b6] : Fin 7 → ZMod 2) 3 = b3 := rfl

private lemma vec7_eval_4 (b0 b1 b2 b3 b4 b5 b6 : ZMod 2) :
    (![b0, b1, b2, b3, b4, b5, b6] : Fin 7 → ZMod 2) 4 = b4 := rfl

private lemma vec7_eval_5 (b0 b1 b2 b3 b4 b5 b6 : ZMod 2) :
    (![b0, b1, b2, b3, b4, b5, b6] : Fin 7 → ZMod 2) 5 = b5 := rfl

private lemma vec7_eval_6 (b0 b1 b2 b3 b4 b5 b6 : ZMod 2) :
    (![b0, b1, b2, b3, b4, b5, b6] : Fin 7 → ZMod 2) 6 = b6 := rfl

private lemma exOneVec_dot_snd_fst (i : Fin 6) : (exOneVec i).2 ⬝ᵥ (exOneVec i).1 = 0 := by
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ]

/-- All six symplectic generator rows are pairwise symplectically orthogonal. -/
theorem exOne_orthogonal_basis_code :
    ∀ i j : Fin 6, TauCeti.symplecticForm (exOneVec i) (exOneVec j) = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    (rw [TauCeti.symplecticForm_apply]; decide)

private lemma exOneVec_symplecticForm_extra :
    ∀ (i : Fin 6) (j : Fin 2),
      TauCeti.symplecticForm (exOneVec i) (exOneDualExtra j) = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    (rw [TauCeti.symplecticForm_apply]; decide)

/-- All six Pauli generators mutually commute. -/
theorem exOneGen_comm (i j : Fin 6) : exOneGen i * exOneGen j = exOneGen j * exOneGen i := by
  rw [commute_iff_symplecticForm_eq_zero, pauliToSymplectic_exOneGen, pauliToSymplectic_exOneGen]
  exact exOne_orthogonal_basis_code i j

/-- Every generator `exOneGen i` has order dividing `2`. -/
@[simp]
theorem exOneGen_sq (i : Fin 6) : exOneGen i ^ 2 = 1 := by
  apply pauliMat_injective
  rw [pauliMat_pow, sq, pauliMat_exOneGen, pauliWord_mul negOne_isPrimitiveRoot.pow_eq_one]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hadd1 : (exOneVec i).1 + (exOneVec i).1 = 0 := by
    rw [← two_smul (ZMod 2), h2, zero_smul]
  have hadd2 : (exOneVec i).2 + (exOneVec i).2 = 0 := by
    rw [← two_smul (ZMod 2), h2, zero_smul]
  rw [hadd1, hadd2, exOneVec_dot_snd_fst i, ZMod.val_zero, pow_zero, one_smul,
    pauliWord_zero_zero, pauliMat_one]

private lemma exOneGen_comm_closure (i : Fin 6)
    {h : pauliGroup 2 (-1) negOne_isPrimitiveRoot (Fin 7)} (hh : h ∈ exOneS) :
    exOneGen i * h = h * exOneGen i := by
  rw [exOneS_def] at hh
  induction hh using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨j, rfl⟩
    exact exOneGen_comm i j
  | one => simp
  | mul y₁ y₂ _ _ ih₁ ih₂ =>
    calc exOneGen i * (y₁ * y₂)
        = (exOneGen i * y₁) * y₂ := (mul_assoc _ _ _).symm
      _ = (y₁ * exOneGen i) * y₂ := by rw [ih₁]
      _ = y₁ * (exOneGen i * y₂) := mul_assoc _ _ _
      _ = y₁ * (y₂ * exOneGen i) := by rw [ih₂]
      _ = y₁ * y₂ * exOneGen i := (mul_assoc _ _ _).symm
  | inv y _ ih =>
    calc exOneGen i * y⁻¹
        = y⁻¹ * (y * (exOneGen i * y⁻¹)) := (inv_mul_cancel_left y _).symm
      _ = y⁻¹ * ((y * exOneGen i) * y⁻¹) := by rw [mul_assoc]
      _ = y⁻¹ * ((exOneGen i * y) * y⁻¹) := by rw [← ih]
      _ = y⁻¹ * exOneGen i := by rw [mul_inv_cancel_right]

/-- The subgroup `exOneS` is a commutative stabilizer subgroup of `E_7`. -/
theorem exOne_isStabilizer : IsStabilizer exOneS := by
  rw [isStabilizer_def]
  intro g hg h hh
  rw [exOneS_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact exOneGen_comm_closure i hh
  | one => simp
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
    calc (x₁ * x₂) * h
        = x₁ * (x₂ * h) := mul_assoc _ _ _
      _ = x₁ * (h * x₂) := by rw [ih₂]
      _ = (x₁ * h) * x₂ := (mul_assoc _ _ _).symm
      _ = (h * x₁) * x₂ := by rw [ih₁]
      _ = h * (x₁ * x₂) := mul_assoc _ _ _
  | inv x _ ih =>
    calc x⁻¹ * h
        = x⁻¹ * (h * (x * x⁻¹)) := by rw [mul_inv_cancel, mul_one]
      _ = x⁻¹ * ((h * x) * x⁻¹) := by rw [mul_assoc]
      _ = x⁻¹ * ((x * h) * x⁻¹) := by rw [ih]
      _ = (x⁻¹ * (x * h)) * x⁻¹ := (mul_assoc _ _ _).symm
      _ = h * x⁻¹ := by rw [inv_mul_cancel_left]

private noncomputable def exOneProd (c : Fin 6 → ZMod 2) :
    pauliGroup 2 (-1) negOne_isPrimitiveRoot (Fin 7) :=
  exOneGen 0 ^ (c 0).val * exOneGen 1 ^ (c 1).val * exOneGen 2 ^ (c 2).val *
    exOneGen 3 ^ (c 3).val * exOneGen 4 ^ (c 4).val * exOneGen 5 ^ (c 5).val

private lemma exOneProd_zero : exOneProd 0 = 1 := by
  simp [exOneProd]

private lemma exOneGen_pow_comm (i j : Fin 6) (m n : ℕ) :
    exOneGen i ^ m * exOneGen j ^ n = exOneGen j ^ n * exOneGen i ^ m :=
  (Commute.pow_pow (exOneGen_comm i j) m n).eq

private lemma exOneGen_pow_add (i : Fin 6) (a b : ZMod 2) :
    exOneGen i ^ a.val * exOneGen i ^ b.val = exOneGen i ^ (a + b).val := by
  rw [← pow_add, ZMod.val_add]
  have hdiv : a.val + b.val = 2 * ((a.val + b.val) / 2) + (a.val + b.val) % 2 :=
    (Nat.div_add_mod _ 2).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, exOneGen_sq, one_pow, one_mul]

private lemma exOneProd_congr {c₁ c₂ : Fin 6 → ZMod 2}
    (h0 : c₁ 0 = c₂ 0) (h1 : c₁ 1 = c₂ 1) (h2 : c₁ 2 = c₂ 2)
    (h3 : c₁ 3 = c₂ 3) (h4 : c₁ 4 = c₂ 4) (h5 : c₁ 5 = c₂ 5) :
    exOneProd c₁ = exOneProd c₂ := by
  simp only [exOneProd, h0, h1, h2, h3, h4, h5]

private lemma mul_right_comm_of_comm {G : Type*} [Monoid G] {a b c : G} (h : b * c = c * b) :
    a * b * c = a * c * b := by
  rw [mul_assoc, h, ← mul_assoc]

private lemma mul_assoc_pow_add (a : pauliGroup 2 (-1) negOne_isPrimitiveRoot (Fin 7))
    (i : Fin 6) (x y : ZMod 2) :
    a * exOneGen i ^ x.val * exOneGen i ^ y.val = a * exOneGen i ^ (x + y).val := by
  rw [mul_assoc, exOneGen_pow_add]

private lemma exOneProd_mul_gen_pow (c : Fin 6 → ZMod 2) (j : Fin 6) (b : ZMod 2) :
    exOneProd c * exOneGen j ^ b.val =
      exOneProd (c + (Pi.single j b : Fin 6 → ZMod 2)) := by
  have hcomm : ∀ i k : Fin 6,
      exOneGen i ^ (c i).val * exOneGen k ^ b.val =
        exOneGen k ^ b.val * exOneGen i ^ (c i).val := fun i k ↦ exOneGen_pow_comm i k _ _
  have heq : exOneProd (c + (Pi.single j b : Fin 6 → ZMod 2)) =
      exOneProd (fun k ↦ if k = j then c k + b else c k) := by
    apply exOneProd_congr <;> (simp only [Pi.add_apply]; split_ifs with h <;> simp [h])
  rw [heq]
  fin_cases j
  · change exOneProd c * exOneGen 0 ^ b.val = _
    dsimp only [exOneProd]
    rw [mul_right_comm_of_comm (hcomm 5 0), mul_right_comm_of_comm (hcomm 4 0),
      mul_right_comm_of_comm (hcomm 3 0), mul_right_comm_of_comm (hcomm 2 0),
      mul_right_comm_of_comm (hcomm 1 0), exOneGen_pow_add]
    rfl
  · change exOneProd c * exOneGen 1 ^ b.val = _
    dsimp only [exOneProd]
    rw [mul_right_comm_of_comm (hcomm 5 1), mul_right_comm_of_comm (hcomm 4 1),
      mul_right_comm_of_comm (hcomm 3 1), mul_right_comm_of_comm (hcomm 2 1),
      mul_assoc_pow_add]
    rfl
  · change exOneProd c * exOneGen 2 ^ b.val = _
    dsimp only [exOneProd]
    rw [mul_right_comm_of_comm (hcomm 5 2), mul_right_comm_of_comm (hcomm 4 2),
      mul_right_comm_of_comm (hcomm 3 2), mul_assoc_pow_add]
    rfl
  · change exOneProd c * exOneGen 3 ^ b.val = _
    dsimp only [exOneProd]
    rw [mul_right_comm_of_comm (hcomm 5 3), mul_right_comm_of_comm (hcomm 4 3),
      mul_assoc_pow_add]
    rfl
  · change exOneProd c * exOneGen 4 ^ b.val = _
    dsimp only [exOneProd]
    rw [mul_right_comm_of_comm (hcomm 5 4), mul_assoc_pow_add]
    rfl
  · change exOneProd c * exOneGen 5 ^ b.val = _
    dsimp only [exOneProd]
    rw [mul_assoc_pow_add]
    rfl

private lemma exOneProd_mul (c₁ c₂ : Fin 6 → ZMod 2) :
    exOneProd c₁ * exOneProd c₂ = exOneProd (c₁ + c₂) := by
  nth_rw 2 [exOneProd]
  simp only [← mul_assoc]
  rw [exOneProd_mul_gen_pow, exOneProd_mul_gen_pow, exOneProd_mul_gen_pow,
    exOneProd_mul_gen_pow, exOneProd_mul_gen_pow, exOneProd_mul_gen_pow]
  have hsum :
      c₁ + (Pi.single 0 (c₂ 0) : Fin 6 → ZMod 2) + (Pi.single 1 (c₂ 1) : Fin 6 → ZMod 2) +
          (Pi.single 2 (c₂ 2) : Fin 6 → ZMod 2) + (Pi.single 3 (c₂ 3) : Fin 6 → ZMod 2) +
          (Pi.single 4 (c₂ 4) : Fin 6 → ZMod 2) + (Pi.single 5 (c₂ 5) : Fin 6 → ZMod 2) =
        c₁ + c₂ := by
    ext i
    fin_cases i <;> simp
  rw [hsum]

private lemma exOneProd_mem_exOneS (c : Fin 6 → ZMod 2) : exOneProd c ∈ exOneS := by
  dsimp only [exOneProd]
  repeat apply Subgroup.mul_mem
  all_goals exact Subgroup.pow_mem _ (exOneGen_mem_exOneS _) _

private lemma mem_exOneS_iff_exists_exOneProd
    {g : pauliGroup 2 (-1) negOne_isPrimitiveRoot (Fin 7)} :
    g ∈ exOneS ↔ ∃ c : Fin 6 → ZMod 2, g = exOneProd c := by
  constructor
  · intro hg
    let H : Subgroup (pauliGroup 2 (-1) negOne_isPrimitiveRoot (Fin 7)) :=
      { carrier := {x | ∃ c : Fin 6 → ZMod 2, x = exOneProd c}
        one_mem' := ⟨0, exOneProd_zero.symm⟩
        mul_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨c₁ + c₂, exOneProd_mul c₁ c₂⟩
        inv_mem' := by
          rintro _ ⟨c, rfl⟩
          refine ⟨c, ?_⟩
          apply inv_eq_of_mul_eq_one_right
          have h2 : (2 : ZMod 2) = 0 := by decide
          have hcc : c + c = 0 := by rw [← two_smul (ZMod 2), h2, zero_smul]
          rw [exOneProd_mul, hcc, exOneProd_zero] }
    have hle : exOneS ≤ H := by
      rw [exOneS_def, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      have h1 : (1 : ZMod 2).val = 1 := rfl
      have h0 : (0 : ZMod 2).val = 0 := rfl
      fin_cases i <;> simp [exOneProd, h0, h1]
    exact hle hg
  · rintro ⟨c, rfl⟩
    exact exOneProd_mem_exOneS c

private lemma pauliToSymplectic_exOneProd (c : Fin 6 → ZMod 2) :
    pauliToSymplectic negOne_isPrimitiveRoot (exOneProd c) = ∑ i : Fin 6, c i • exOneVec i := by
  simp only [exOneProd, pauliToSymplectic_mul, pauliToSymplectic_pow, ZMod.natCast_zmod_val,
    pauliToSymplectic_exOneGen, Fin.sum_univ_six]

/-- The symplectic code `f(exOneS)` equals the `ZMod 2`-span of `exOneVec`. -/
theorem exOne_stabilizerCode_eq :
    stabilizerCode negOne_isPrimitiveRoot exOneS =
      Submodule.span (ZMod 2) (Set.range exOneVec) := by
  ext v
  rw [mem_stabilizerCode_iff, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨c, rfl⟩ := mem_exOneS_iff_exists_exOneProd.mp hg
    exact ⟨c, (pauliToSymplectic_exOneProd c).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨exOneProd c, exOneProd_mem_exOneS c, pauliToSymplectic_exOneProd c⟩

private lemma sum_elim_fst_apply (c : Fin 6 ⊕ Fin 2 → ZMod 2) (j : Fin 7) :
    (∑ x : Fin 6 ⊕ Fin 2, c x • Sum.elim exOneVec exOneDualExtra x).1 j =
      c (.inl 0) * (exOneVec 0).1 j + c (.inl 1) * (exOneVec 1).1 j +
        c (.inl 2) * (exOneVec 2).1 j + c (.inl 3) * (exOneVec 3).1 j +
        c (.inl 4) * (exOneVec 4).1 j + c (.inl 5) * (exOneVec 5).1 j +
        c (.inr 0) * (exOneDualExtra 0).1 j + c (.inr 1) * (exOneDualExtra 1).1 j := by
  rw [Prod.fst_sum, Finset.sum_apply, Fintype.sum_sum_type, Fin.sum_univ_six, Fin.sum_univ_two]
  simp only [Pi.smul_apply, Prod.smul_fst, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, add_assoc]

private lemma sum_elim_snd_apply (c : Fin 6 ⊕ Fin 2 → ZMod 2) (j : Fin 7) :
    (∑ x : Fin 6 ⊕ Fin 2, c x • Sum.elim exOneVec exOneDualExtra x).2 j =
      c (.inl 0) * (exOneVec 0).2 j + c (.inl 1) * (exOneVec 1).2 j +
        c (.inl 2) * (exOneVec 2).2 j + c (.inl 3) * (exOneVec 3).2 j +
        c (.inl 4) * (exOneVec 4).2 j + c (.inl 5) * (exOneVec 5).2 j +
        c (.inr 0) * (exOneDualExtra 0).2 j + c (.inr 1) * (exOneDualExtra 1).2 j := by
  rw [Prod.snd_sum, Finset.sum_apply, Fintype.sum_sum_type, Fin.sum_univ_six, Fin.sum_univ_two]
  simp only [Pi.smul_apply, Prod.smul_snd, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, add_assoc]

/-- The eight vectors `(exOneVec, exOneDualExtra)` are linearly independent over `ZMod 2`. -/
theorem exOne_linearIndependent_dual :
    LinearIndependent (ZMod 2) (Sum.elim exOneVec exOneDualExtra) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfst : ∀ j : Fin 7,
      (∑ x : Fin 6 ⊕ Fin 2, c x • Sum.elim exOneVec exOneDualExtra x).1 j = 0 := fun j ↦ by
    rw [hc]; rfl
  have hsnd : ∀ j : Fin 7,
      (∑ x : Fin 6 ⊕ Fin 2, c x • Sum.elim exOneVec exOneDualExtra x).2 j = 0 := fun j ↦ by
    rw [hc]; rfl
  have hz0 : c (.inl 1) = 0 := by
    have h := hsnd 0
    rw [sum_elim_snd_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_0] using h
  have hz3 : c (.inl 2) = 0 := by
    have h := hsnd 3
    rw [sum_elim_snd_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_3] using h
  have hz1 : c (.inl 5) = 0 := by
    have h := hsnd 1
    rw [sum_elim_snd_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_1, hz0] using h
  have hx6 : c (.inr 1) = 0 := by
    have h := hfst 6
    rw [sum_elim_fst_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_6, hz1] using h
  have hx5 : c (.inl 4) = 0 := by
    have h := hfst 5
    rw [sum_elim_fst_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_5, hz1, hx6] using h
  have hx2 : c (.inl 0) = 0 := by
    have h := hfst 2
    rw [sum_elim_fst_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_2, hx5] using h
  have hx0 : c (.inl 3) = 0 := by
    have h := hfst 0
    rw [sum_elim_fst_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_0, hx2] using h
  have hx4 : c (.inr 0) = 0 := by
    have h := hfst 4
    rw [sum_elim_fst_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_4, hx0] using h
  intro x
  rcases x with i | j
  · fin_cases i
    · exact hx2
    · exact hz0
    · exact hz3
    · exact hx0
    · exact hx5
    · exact hz1
  · fin_cases j
    · exact hx4
    · exact hx6

/-- The six symplectic generator rows `exOneVec` are linearly independent over `ZMod 2`. -/
theorem exOne_linearIndependent_code : LinearIndependent (ZMod 2) exOneVec :=
  exOne_linearIndependent_dual.comp Sum.inl Sum.inl_injective

/-- The symplectic code `f(exOneS)` has dimension `6` over `ZMod 2`. -/
theorem exOne_finrank_code :
    Module.finrank (ZMod 2) (stabilizerCode negOne_isPrimitiveRoot exOneS) = 6 := by
  rw [exOne_stabilizerCode_eq, finrank_span_eq_card exOne_linearIndependent_code,
    Fintype.card_fin]

private lemma finrank_add_finrank_symplecticDual_local {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))) :
    Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) (TauCeti.symplecticDual C) =
      2 * Fintype.card ι := by
  have hdual_eq : TauCeti.symplecticDual C = TauCeti.symplecticForm.orthogonal C := by
    ext v
    rw [TauCeti.mem_symplecticDual, LinearMap.BilinForm.mem_orthogonal_iff]
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal
    (TauCeti.isRefl_symplecticForm (F := ZMod 2) (ι := ι)) C
  have hbot : C ⊓ TauCeti.symplecticForm.orthogonal ⊤ = ⊥ := by
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot TauCeti.nondegenerate_symplecticForm,
      inf_bot_eq]
  have htot : Module.finrank (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)) = 2 * Fintype.card ι := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, two_mul]
  rw [hbot, finrank_bot, add_zero, htot, ← hdual_eq] at hsum
  exact hsum

/-- The symplectic dual `f(exOneS)^⊥` has dimension `8` over `ZMod 2`. -/
theorem exOne_finrank_dual :
    Module.finrank (ZMod 2)
      (TauCeti.symplecticDual (stabilizerCode negOne_isPrimitiveRoot exOneS)) = 8 := by
  have hsum :=
    finrank_add_finrank_symplecticDual_local (stabilizerCode negOne_isPrimitiveRoot exOneS)
  rw [exOne_finrank_code, Fintype.card_fin] at hsum
  omega

/-- The symplectic dual `f(exOneS)^⊥` equals the `ZMod 2`-span of
`(exOneVec, exOneDualExtra)`. -/
theorem exOne_dual_eq :
    TauCeti.symplecticDual (stabilizerCode negOne_isPrimitiveRoot exOneS) =
      Submodule.span (ZMod 2) (Set.range (Sum.elim exOneVec exOneDualExtra)) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    change Sum.elim exOneVec exOneDualExtra x ∈
      TauCeti.symplecticDual (stabilizerCode negOne_isPrimitiveRoot exOneS)
    rw [TauCeti.mem_symplecticDual, exOne_stabilizerCode_eq]
    intro u hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    rcases hu with ⟨c, rfl⟩
    change TauCeti.symplecticForm (∑ i : Fin 6, c i • exOneVec i)
        (Sum.elim exOneVec exOneDualExtra x) = 0
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rcases x with j | k
    · rw [Sum.elim_inl, exOne_orthogonal_basis_code i j, mul_zero]
    · rw [Sum.elim_inr, exOneVec_symplecticForm_extra i k, mul_zero]
  · rw [finrank_span_eq_card exOne_linearIndependent_dual, exOne_finrank_dual,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

end SymplecticStructure

section AccessStructureAndCounterexample

/-- Qualified three-qubit share subset `{4, 5, 6}` (representing `{5, 6, 7}` in 1-based
indexing). -/
def exOneJ : Finset (Fin 7) := {4, 5, 6}

/-- Definitional expansion of `exOneJ`. -/
theorem exOneJ_def : exOneJ = ({4, 5, 6} : Finset (Fin 7)) := by rfl

/-- Forbidden four-qubit share subset `{0, 1, 2, 3}` (representing `{1, 2, 3, 4}` in 1-based
indexing). -/
def exOneA : Finset (Fin 7) := {0, 1, 2, 3}

/-- Definitional expansion of `exOneA`. -/
theorem exOneA_def : exOneA = ({0, 1, 2, 3} : Finset (Fin 7)) := by rfl

/-- `exOneA` is the complement of `exOneJ`. -/
theorem exOneA_eq_compl : exOneA = exOneJᶜ := by
  ext i
  fin_cases i <;> decide

/-- `exOneJ` has cardinality `3`. -/
@[simp]
theorem exOneJ_card : exOneJ.card = 3 := by decide

/-- `exOneA` has cardinality `4`. -/
@[simp]
theorem exOneA_card : exOneA.card = 4 := by decide

private lemma exOne_shortened_J_dual_le :
    symplecticShorten (TauCeti.symplecticDual (stabilizerCode negOne_isPrimitiveRoot exOneS))
        exOneJ ≤
      symplecticShorten (stabilizerCode negOne_isPrimitiveRoot exOneS) exOneJ := by
  intro y hy
  rw [mem_symplecticShorten_iff_extend, exOne_dual_eq,
    Submodule.mem_span_range_iff_exists_fun] at hy
  rcases hy with ⟨c, hc⟩
  have hfst : ∀ j ∈ exOneJ,
      (∑ x : Fin 6 ⊕ Fin 2, c x • Sum.elim exOneVec exOneDualExtra x).1 j = 0 := fun j hj ↦ by
    rw [hc, symplecticExtend_fst_of_mem exOneJ y hj]
  have hsnd : ∀ j ∈ exOneJ,
      (∑ x : Fin 6 ⊕ Fin 2, c x • Sum.elim exOneVec exOneDualExtra x).2 j = 0 := fun j hj ↦ by
    rw [hc, symplecticExtend_snd_of_mem exOneJ y hj]
  have hz5 : c (.inl 3) + c (.inr 0) + c (.inr 1) = 0 := by
    have h := hsnd 5 (by simp [exOneJ_def])
    rw [sum_elim_snd_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_5, add_assoc] using h
  have hx4 : c (.inl 3) + c (.inr 0) = 0 := by
    have h := hfst 4 (by simp [exOneJ_def])
    rw [sum_elim_fst_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_4] using h
  have hc_inr1 : c (.inr 1) = 0 := by
    have h0 : c (.inl 3) + c (.inr 0) + c (.inr 1) = 0 + c (.inr 1) := by rw [hx4]
    rw [hz5, zero_add] at h0
    exact h0.symm
  have hc_inl5 : c (.inl 5) = 0 := by
    have h := hfst 6 (by simp [exOneJ_def])
    rw [sum_elim_fst_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_6, hc_inr1] using h
  have hc_inl4 : c (.inl 4) = 0 := by
    have h := hsnd 4 (by simp [exOneJ_def])
    rw [sum_elim_snd_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_4, hc_inl5] using h
  have hc_inl3 : c (.inl 3) = 0 := by
    have h := hsnd 6 (by simp [exOneJ_def])
    rw [sum_elim_snd_apply] at h
    simpa [exOneVec, exOneDualExtra, vec7_eval_6, hc_inl4, hc_inr1] using h
  have hc_inr0 : c (.inr 0) = 0 := by simpa [hc_inl3] using hx4
  rw [mem_symplecticShorten_iff_extend, exOne_stabilizerCode_eq,
    Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i ↦ c (.inl i), ?_⟩
  rw [← hc, Fintype.sum_sum_type, Fin.sum_univ_two, hc_inr0, hc_inr1]
  simp

/-- The symplectic qualified-set condition holds for `exOneJ`. -/
theorem exOne_isQualifiedSymplectic :
    IsQualifiedSymplectic (stabilizerCode negOne_isPrimitiveRoot exOneS) exOneJ :=
  (isQualifiedSymplectic_def _ _).mpr <| le_antisymm
    (symplecticShorten_mono (stabilizerCode_le_symplecticDual exOne_isStabilizer) exOneJ)
    exOne_shortened_J_dual_le

private def exOneShortJBasis (i : Fin 3) :
    (↥exOneJᶜ → ZMod 2) × (↥exOneJᶜ → ZMod 2) :=
  (fun j ↦ (exOneVec ⟨i.1, Nat.lt_trans i.2 (by decide)⟩).1 j.1,
   fun j ↦ (exOneVec ⟨i.1, Nat.lt_trans i.2 (by decide)⟩).2 j.1)

private lemma exOneVec_vanish_J (i : Fin 3) {j : Fin 7} (hj : j ∈ exOneJ) :
    (exOneVec ⟨i.1, Nat.lt_trans i.2 (by decide)⟩).1 j = 0 ∧
      (exOneVec ⟨i.1, Nat.lt_trans i.2 (by decide)⟩).2 j = 0 := by
  fin_cases i <;>
  · rw [exOneJ_def] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;>
      simp [exOneVec, vec7_eval_4, vec7_eval_5, vec7_eval_6]

private lemma exOneShortJBasis_linearIndependent :
    LinearIndependent (ZMod 2) exOneShortJBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0x : (∑ i : Fin 3, c i • exOneShortJBasis i).1 ⟨0, by decide⟩ = 0 := by rw [hc]; rfl
  have h0z : (∑ i : Fin 3, c i • exOneShortJBasis i).2 ⟨0, by decide⟩ = 0 := by rw [hc]; rfl
  have h2z : (∑ i : Fin 3, c i • exOneShortJBasis i).2 ⟨2, by decide⟩ = 0 := by rw [hc]; rfl
  rw [Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_three] at h0x
  rw [Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_three] at h0z h2z
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, exOneShortJBasis,
    exOneVec, vec7_eval_0, vec7_eval_2, Pi.zero_apply, smul_eq_mul, mul_zero, mul_one,
    zero_add, add_zero] at h0x h0z h2z
  intro i
  fin_cases i
  · exact h0x
  · exact h0z
  · exact h2z

private lemma exOne_shortened_J_eq_span :
    symplecticShorten (stabilizerCode negOne_isPrimitiveRoot exOneS) exOneJ =
      Submodule.span (ZMod 2) (Set.range exOneShortJBasis) := by
  ext y
  rw [mem_symplecticShorten_iff_extend, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro hy
    rw [exOne_stabilizerCode_eq, Submodule.mem_span_range_iff_exists_fun] at hy
    rcases hy with ⟨c, hc⟩
    have hfst : ∀ j ∈ exOneJ, (∑ i : Fin 6, c i • exOneVec i).1 j = 0 := fun j hj ↦ by
      rw [hc, symplecticExtend_fst_of_mem exOneJ y hj]
    have hsnd : ∀ j ∈ exOneJ, (∑ i : Fin 6, c i • exOneVec i).2 j = 0 := fun j hj ↦ by
      rw [hc, symplecticExtend_snd_of_mem exOneJ y hj]
    have hx4 : c 3 = 0 := by
      have h := hfst 4 (by simp [exOneJ_def])
      rw [Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_six] at h
      simpa [exOneVec, vec7_eval_4] using h
    have hz4 : c 4 + c 5 = 0 := by
      have h := hsnd 4 (by simp [exOneJ_def])
      rw [Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_six] at h
      simpa [exOneVec, vec7_eval_4] using h
    have hz6 : c 3 + c 4 = 0 := by
      have h := hsnd 6 (by simp [exOneJ_def])
      rw [Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_six] at h
      simpa [exOneVec, vec7_eval_6] using h
    have hc4 : c 4 = 0 := by simpa [hx4] using hz6
    have hc5 : c 5 = 0 := by simpa [hc4] using hz4
    refine ⟨fun i ↦ c ⟨i.1, Nat.lt_trans i.2 (by decide)⟩, ?_⟩
    ext j
    · have h1 := congrFun (congrArg Prod.fst hc) j.1
      rw [symplecticExtend_fst_coe] at h1
      rw [← h1, Prod.fst_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_apply,
        Fin.sum_univ_three, Fin.sum_univ_six]
      simp only [Pi.smul_apply, Prod.smul_fst, exOneShortJBasis, smul_eq_mul,
        hx4, hc4, hc5, zero_mul, add_zero]
      rfl
    · have h2 := congrFun (congrArg Prod.snd hc) j.1
      rw [symplecticExtend_snd_coe] at h2
      rw [← h2, Prod.snd_sum, Prod.snd_sum, Finset.sum_apply, Finset.sum_apply,
        Fin.sum_univ_three, Fin.sum_univ_six]
      simp only [Pi.smul_apply, Prod.smul_snd, exOneShortJBasis, smul_eq_mul,
        hx4, hc4, hc5, zero_mul, add_zero]
      rfl
  · rintro ⟨c, rfl⟩
    rw [exOne_stabilizerCode_eq, Submodule.mem_span_range_iff_exists_fun]
    let d : Fin 6 → ZMod 2 := fun i ↦ if hi : i.1 < 3 then c ⟨i.1, hi⟩ else 0
    have hd3 : d 3 = 0 := by simp [d]
    have hd4 : d 4 = 0 := by simp [d]
    have hd5 : d 5 = 0 := by simp [d]
    refine ⟨d, ?_⟩
    ext x
    · by_cases hx : x ∈ exOneJ
      · rw [symplecticExtend_fst_of_mem _ _ hx]
        have h0 : (exOneVec 0).1 x = 0 := (exOneVec_vanish_J 0 hx).1
        have h1 : (exOneVec 1).1 x = 0 := (exOneVec_vanish_J 1 hx).1
        have h2 : (exOneVec 2).1 x = 0 := (exOneVec_vanish_J 2 hx).1
        rw [Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_six]
        simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul, h0, h1, h2, hd3, hd4, hd5,
          mul_zero, zero_mul, add_zero]
      · have hxc : x ∈ exOneJᶜ := Finset.mem_compl.mpr hx
        rw [show x = (⟨x, hxc⟩ : ↥exOneJᶜ).1 from rfl, symplecticExtend_fst_coe,
          Prod.fst_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_apply,
          Fin.sum_univ_six, Fin.sum_univ_three]
        simp only [Pi.smul_apply, Prod.smul_fst, exOneShortJBasis, smul_eq_mul,
          hd3, hd4, hd5, zero_mul, add_zero]
        rfl
    · by_cases hx : x ∈ exOneJ
      · rw [symplecticExtend_snd_of_mem _ _ hx]
        have h0 : (exOneVec 0).2 x = 0 := (exOneVec_vanish_J 0 hx).2
        have h1 : (exOneVec 1).2 x = 0 := (exOneVec_vanish_J 1 hx).2
        have h2 : (exOneVec 2).2 x = 0 := (exOneVec_vanish_J 2 hx).2
        rw [Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_six]
        simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul, h0, h1, h2, hd3, hd4, hd5,
          mul_zero, zero_mul, add_zero]
      · have hxc : x ∈ exOneJᶜ := Finset.mem_compl.mpr hx
        rw [show x = (⟨x, hxc⟩ : ↥exOneJᶜ).1 from rfl, symplecticExtend_snd_coe,
          Prod.snd_sum, Prod.snd_sum, Finset.sum_apply, Finset.sum_apply,
          Fin.sum_univ_six, Fin.sum_univ_three]
        simp only [Pi.smul_apply, Prod.smul_snd, exOneShortJBasis, smul_eq_mul,
          hd3, hd4, hd5, zero_mul, add_zero]
        rfl

/-- Shortening `f(exOneS)` on `exOneJ` has dimension `3`. -/
theorem exOne_finrank_shortened_J :
    Module.finrank (ZMod 2)
      (symplecticShorten (stabilizerCode negOne_isPrimitiveRoot exOneS) exOneJ) = 3 := by
  rw [exOne_shortened_J_eq_span, finrank_span_eq_card exOneShortJBasis_linearIndependent,
    Fintype.card_fin]

private lemma finrank_symplecticShorten_congr
    (C : Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)))
    {K L : Finset (Fin 7)} (h : K = L) :
    Module.finrank (ZMod 2) (symplecticShorten C K) =
      Module.finrank (ZMod 2) (symplecticShorten C L) := by
  subst h
  rfl

/-- Shortening `f(exOneS)` on `exOneA` has dimension `1`. -/
theorem exOne_finrank_shortened_A :
    Module.finrank (ZMod 2)
      (symplecticShorten (stabilizerCode negOne_isPrimitiveRoot exOneS) exOneA) = 1 := by
  have hsum := finrank_symplecticShorten_add_two_card
    (stabilizerCode negOne_isPrimitiveRoot exOneS) exOneA
  have hcompl : exOneAᶜ = exOneJ := by rw [exOneA_eq_compl, compl_compl]
  have hdim_compl :
      Module.finrank (ZMod 2)
          (symplecticShorten
            (TauCeti.symplecticDual (stabilizerCode negOne_isPrimitiveRoot exOneS)) exOneAᶜ) =
        3 := by
    rw [finrank_symplecticShorten_congr _ hcompl,
      ← (isQualifiedSymplectic_def _ _).mp exOne_isQualifiedSymplectic,
      exOne_finrank_shortened_J]
  rw [exOneA_card, exOne_finrank_code, hdim_compl] at hsum
  omega

/-- For any compatible character `χ`, `exOneJ` is a qualified set for `(exOneS, χ)`. -/
theorem exOne_isQualifiedSet {χ : exOneS →* ℂˣ} (hχ : IsCompatibleChar exOneS χ) :
    IsQualifiedSet exOneS χ exOneJ :=
  (isQualifiedSet_iff_isQualifiedSymplectic exOneJ).mpr
    ⟨exOne_isStabilizer, hχ, exOne_isQualifiedSymplectic⟩

/-- For any compatible character `χ`, `exOneA` is a forbidden set for `(exOneS, χ)`. -/
theorem exOne_isForbiddenSet {χ : exOneS →* ℂˣ} (hχ : IsCompatibleChar exOneS χ) :
    IsForbiddenSet exOneS χ exOneA := by
  rw [exOneA_eq_compl, isForbiddenSet_iff_isQualifiedSet_compl, compl_compl]
  exact exOne_isQualifiedSet hχ

/-- For every character `χ : exOneS →* ℂˣ` (and in particular every compatible character),
`exOneA` is not advance shareable in the EAQECC scheme. -/
theorem exOne_not_isEaqeccAdvanceShareable {χ : exOneS →* ℂˣ} :
    ¬ IsEaqeccAdvanceShareable exOneS χ exOneA := by
  rw [isEaqeccAdvanceShareable_iff]
  rintro ⟨_, _, hdim⟩
  rw [exOne_finrank_shortened_A, exOneA_card, exOne_finrank_code] at hdim
  omega

/-- The trivial multiplicative character on `exOneS`. -/
noncomputable def exOneTrivialChar : exOneS →* ℂˣ := 1

/-- Definitional expansion of `exOneTrivialChar`. -/
theorem exOneTrivialChar_def : exOneTrivialChar = (1 : exOneS →* ℂˣ) := by rfl

@[simp]
theorem exOneTrivialChar_apply (g : exOneS) : exOneTrivialChar g = 1 := by rfl

/-- The trivial character `1 : exOneS →* ℂˣ` is compatible with central scalars, establishing
non-vacuity of the compatible-character assumption. -/
theorem exOne_isCompatibleChar_trivial : IsCompatibleChar exOneS (1 : exOneS →* ℂˣ) := by
  rw [isCompatibleChar_def]
  intro g i hg
  obtain ⟨c, hc⟩ := mem_exOneS_iff_exists_exOneProd.mp g.2
  have hsymp : ∑ k : Fin 6, c k • exOneVec k = 0 := by
    rw [← pauliToSymplectic_exOneProd c, ← hc, hg, pauliToSymplectic_pauliScalar]
  have hc0 : c = 0 := by
    have hli := (Fintype.linearIndependent_iff.mp exOne_linearIndependent_code) c hsymp
    exact funext hli
  have hg1 : g.1 = 1 := by
    rw [hc, hc0, exOneProd_zero]
  have hmat := congrArg pauliMat (hg.symm.trans hg1)
  rw [pauliMat_pauliScalar, pauliMat_one] at hmat
  have h00 := congr_fun₂ hmat (0 : Fin 7 → ZMod 2) (0 : Fin 7 → ZMod 2)
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
  rw [MonoidHom.one_apply, Units.val_one, h00]

/-- Compatibility of `exOneTrivialChar` with central scalars. -/
theorem exOne_isCompatibleChar_trivialChar : IsCompatibleChar exOneS exOneTrivialChar := by
  rw [exOneTrivialChar_def]
  exact exOne_isCompatibleChar_trivial

/-- Non-vacuity witness showing all hypotheses and conclusions hold jointly on `(exOneS, 1)`. -/
theorem exOne_nonvacuity_witness :
    IsStabilizer exOneS ∧
      IsCompatibleChar exOneS (1 : exOneS →* ℂˣ) ∧
      IsQualifiedSet exOneS (1 : exOneS →* ℂˣ) exOneJ ∧
      IsForbiddenSet exOneS (1 : exOneS →* ℂˣ) exOneA ∧
      ¬ IsEaqeccAdvanceShareable exOneS (1 : exOneS →* ℂˣ) exOneA :=
  ⟨exOne_isStabilizer, exOne_isCompatibleChar_trivial,
    exOne_isQualifiedSet exOne_isCompatibleChar_trivial,
    exOne_isForbiddenSet exOne_isCompatibleChar_trivial,
    exOne_not_isEaqeccAdvanceShareable⟩

end AccessStructureAndCounterexample

section ErratumLine183

/-- The shortened-code parameter `ℓ = |Jᶜ| - dim f(S)_{(s)}^{(J)}` equals `1` for
`(exOneS, exOneJ)`. -/
theorem exOne_ell_eq :
    exOneJᶜ.card -
      Module.finrank (ZMod 2) (symplecticShorten (stabilizerCode negOne_isPrimitiveRoot exOneS)
        exOneJ) = 1 := by
  have hcard : exOneJᶜ.card = 4 := by
    rw [← exOneA_eq_compl, exOneA_card]
  rw [hcard, exOne_finrank_shortened_J]

/-- Repaired dimension formula for the shortened stabilizer codespace `Q(S_{(s)}^{(J)}, χ)` on
`exOneJ`: `dim_ℂ Q(S_{(s)}^{(J)}, χ) = 2 ^ ℓ = 2` for every compatible character `χ`. -/
theorem exOne_shortened_codespace_dim_eq_two {χ : exOneS →* ℂˣ}
    (hχ : IsCompatibleChar exOneS χ) :
    Module.finrank ℂ (stabilizerCodespace (shortenedStabilizer exOneS exOneJ)
      (shortenedChar exOneS χ exOneJ)) = 2 := by
  rw [finrank_stabilizerCodespace_shortened exOne_isStabilizer hχ exOneJ, exOne_ell_eq, pow_one]

/-- Repaired dimension identity on `(exOneS, 1)`:
`dim_ℂ Q(S_{(s)}^{(J)}, 1) = 2 ^ (|Jᶜ| - dim f(S)_{(s)}^{(J)}) = 2`. -/
theorem exOne_shortened_codespace_dim_repaired :
    Module.finrank ℂ (stabilizerCodespace (shortenedStabilizer exOneS exOneJ)
        (shortenedChar exOneS (1 : exOneS →* ℂˣ) exOneJ)) =
      2 ^ (exOneJᶜ.card - Module.finrank (ZMod 2)
        (symplecticShorten (stabilizerCode negOne_isPrimitiveRoot exOneS) exOneJ)) ∧
      Module.finrank ℂ (stabilizerCodespace (shortenedStabilizer exOneS exOneJ)
        (shortenedChar exOneS (1 : exOneS →* ℂˣ) exOneJ)) = 2 := by
  refine ⟨?_, exOne_shortened_codespace_dim_eq_two exOne_isCompatibleChar_trivial⟩
  rw [finrank_stabilizerCodespace_shortened exOne_isStabilizer
    exOne_isCompatibleChar_trivial exOneJ]

/-- Disproof of the literal formula `ℓ = dim Q(S_{(s)}^{(J)})` (`1 ≠ 2` on
`(exOneS, 1, exOneJ)`). -/
theorem exOne_erratum_line183_disproof :
    exOneJᶜ.card -
        Module.finrank (ZMod 2) (symplecticShorten (stabilizerCode negOne_isPrimitiveRoot exOneS)
          exOneJ) ≠
      Module.finrank ℂ (stabilizerCodespace (shortenedStabilizer exOneS exOneJ)
        (shortenedChar exOneS (1 : exOneS →* ℂˣ) exOneJ)) := by
  rw [exOne_ell_eq, exOne_shortened_codespace_dim_eq_two exOne_isCompatibleChar_trivial]
  decide

/-- Disproof showing that setting `ℓ := dim Q(S_{(s)}^{(J)})` violates the basis cardinality
identity `p ^ ℓ = dim Q(S_{(s)}^{(J)})` (`2 ^ 2 ≠ 2` on `(exOneS, 1, exOneJ)`). -/
theorem exOne_erratum_line183_basis_card_ne :
    2 ^ Module.finrank ℂ (stabilizerCodespace (shortenedStabilizer exOneS exOneJ)
        (shortenedChar exOneS (1 : exOneS →* ℂˣ) exOneJ)) ≠
      Module.finrank ℂ (stabilizerCodespace (shortenedStabilizer exOneS exOneJ)
        (shortenedChar exOneS (1 : exOneS →* ℂˣ) exOneJ)) := by
  rw [exOne_shortened_codespace_dim_eq_two exOne_isCompatibleChar_trivial]
  decide

/-- Refutation of the universal claim `|Jᶜ| - dim f(S)_{(s)}^{(J)} = dim_ℂ Q(S_{(s)}^{(J)}, χ)`
under all standing stabilizer and compatible-character assumptions. -/
theorem not_forall_ell_eq_finrank_shortened_codespace :
    ¬ ∀ {p : ℕ} [Fact p.Prime] {ω : ℂ} (hω : IsPrimitiveRoot ω p) {ι : Type}
        [Fintype ι] [DecidableEq ι] (S : Subgroup (pauliGroup p ω hω ι)),
        IsStabilizer S →
        ∀ (χ : S →* ℂˣ), IsCompatibleChar S χ →
        ∀ (J : Finset ι),
          Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J) =
            Module.finrank ℂ
              (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J)) := by
  intro hall
  exact exOne_erratum_line183_disproof
    (hall negOne_isPrimitiveRoot exOneS exOne_isStabilizer (1 : exOneS →* ℂˣ)
      exOne_isCompatibleChar_trivial exOneJ)

end ErratumLine183

end Papers.arxiv_2502_06247
