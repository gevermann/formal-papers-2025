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

public import Papers.arxiv_2502_06247.ExampleTwo

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Example 2 (Part 2): Unitary Transformation, Initial State, and Errata Repairs

This module continues Example 2 (`ex_stabilizer`, `arXiv.tex:360-402`) from `ExampleTwo.lean`,
formalizing the explicit unitary matrix `exTwoUnitary` ($U_J$), the repaired initial state
`exTwoInitialState` ($|\Phi_J\rangle$), Eq. (13) on both pure states and quantum channels, unitary
advance shareability (`exTwo_isUnitaryAdvanceShareable`), and the Case-1 disproofs and repairs for
`arXiv.tex:386, 388, 393`.

## Main declarations

- `Papers.arxiv_2502_06247.exTwoUnitary`, `Papers.arxiv_2502_06247.exTwoInitialState`,
  `Papers.arxiv_2502_06247.exTwoInitialDensityMatrix`: explicit unitary $U_J$ and repaired
  initial state $|\Phi_J\rangle$.
- `Papers.arxiv_2502_06247.exTwo_eq13_basis`, `Papers.arxiv_2502_06247.exTwo_eq13`,
  `Papers.arxiv_2502_06247.exTwo_eq13_channel`,
  `Papers.arxiv_2502_06247.exTwo_isUnitaryAdvanceShareable`: Eq. (13) and unitary advance
  shareability of $\overline{J} = \{0, 1, 2, 3\}$.
- `Papers.arxiv_2502_06247.exTwo_codeword0_erratum`,
  `Papers.arxiv_2502_06247.exTwo_codeword1_erratum`,
  `Papers.arxiv_2502_06247.exTwo_initialState_erratum` and repaired counterparts: Case-1
  disproofs and repairs for `arXiv.tex:386, 388, 393`.

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Section 4, Example 2
  (`arXiv.tex:360-402`).

## Formalization Notes

- At `arXiv.tex:386, 388, 393`, the paper writes $|\varphi_{\overline{J}}(1)\rangle |010\rangle$,
  $|\varphi_{\overline{J}}(1)\rangle |011\rangle$, and
  $|\varphi_{\overline{J}}(1)\rangle |01\rangle$ with the first two qubits of the $J$-ancilla
  register swapped, whereas $U_J$ maps
  $|u_1\rangle|0\rangle|v_1\rangle \mapsto |\phi_J(u_1, v_1)\rangle$ (`arXiv.tex:360`).
  Replacing $|010\rangle, |011\rangle, |01\rangle$ by $|100\rangle, |101\rangle, |10\rangle$
  repairs all three equations.
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix QuantumInformation
open scoped BigOperators Kronecker

section PrivateHelpers

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma inv_sqrt2_mul_star' :
    ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [hstar, ← mul_inv, hsq]

private lemma inv_two_sqrt2_mul_star' :
    ((2 * Real.sqrt 2 : ℂ)⁻¹) * star ((2 * Real.sqrt 2 : ℂ)⁻¹) = (8 : ℂ)⁻¹ := by
  have hstar : star ((2 * Real.sqrt 2 : ℂ)⁻¹) = (2 * Real.sqrt 2 : ℂ)⁻¹ := by
    rw [star_inv₀, star_mul, star_ofNat, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hsq : (2 * Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ) = 8 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    calc (2 * Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ)
        = 4 * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
      _ = 8 := by rw [h2]; norm_num
  rw [hstar, ← mul_inv, hsq]

private lemma inv_sqrt2_mul_inv_two_sqrt2' :
    (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 * Real.sqrt 2 : ℂ)⁻¹) =
      (4 * Real.sqrt 2 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  calc (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 * Real.sqrt 2 : ℂ)⁻¹)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ))⁻¹ := by
        rw [← mul_inv, ← mul_inv, mul_assoc]
    _ = (4 * Real.sqrt 2 : ℂ)⁻¹ := by
        rw [hsq, show (2 : ℂ) * (2 * Real.sqrt 2) = 4 * Real.sqrt 2 by ring]

private lemma mem_exOneJ_iff' (j : Fin 7) : j ∈ exOneJ ↔ j = 4 ∨ j = 5 ∨ j = 6 := by
  rw [exOneJ_def]; simp [Finset.mem_insert, Finset.mem_singleton]

private lemma mem_exOneA_iff' (j : Fin 7) :
    j ∈ exOneA ↔ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rw [exOneA_def]; simp [Finset.mem_insert, Finset.mem_singleton]

private lemma mem_exOneJCompl_iff' (j : Fin 7) :
    j ∈ exOneJᶜ ↔ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rw [← exOneA_eq_compl, mem_exOneA_iff']

private lemma mem_J4' : (4 : Fin 7) ∈ exOneJ := (mem_exOneJ_iff' 4).mpr (Or.inl rfl)
private lemma mem_J5' : (5 : Fin 7) ∈ exOneJ := (mem_exOneJ_iff' 5).mpr (Or.inr (Or.inl rfl))
private lemma mem_J6' : (6 : Fin 7) ∈ exOneJ := (mem_exOneJ_iff' 6).mpr (Or.inr (Or.inr rfl))

private lemma mem_Jc0' : (0 : Fin 7) ∈ exOneJᶜ := (mem_exOneJCompl_iff' 0).mpr (Or.inl rfl)
private lemma mem_Jc1' : (1 : Fin 7) ∈ exOneJᶜ :=
  (mem_exOneJCompl_iff' 1).mpr (Or.inr (Or.inl rfl))
private lemma mem_Jc2' : (2 : Fin 7) ∈ exOneJᶜ :=
  (mem_exOneJCompl_iff' 2).mpr (Or.inr (Or.inr (Or.inl rfl)))
private lemma mem_Jc3' : (3 : Fin 7) ∈ exOneJᶜ :=
  (mem_exOneJCompl_iff' 3).mpr (Or.inr (Or.inr (Or.inr rfl)))

private lemma mem_A0' : (0 : Fin 7) ∈ exOneA := (mem_exOneA_iff' 0).mpr (Or.inl rfl)
private lemma mem_A1' : (1 : Fin 7) ∈ exOneA := (mem_exOneA_iff' 1).mpr (Or.inr (Or.inl rfl))
private lemma mem_A2' : (2 : Fin 7) ∈ exOneA :=
  (mem_exOneA_iff' 2).mpr (Or.inr (Or.inr (Or.inl rfl)))
private lemma mem_A3' : (3 : Fin 7) ∈ exOneA :=
  (mem_exOneA_iff' 3).mpr (Or.inr (Or.inr (Or.inr rfl)))

private def exOneJIdx' : Fin 3 ≃ ↥exOneJ where
  toFun k := if k = 0 then ⟨4, mem_J4'⟩ else if k = 1 then ⟨5, mem_J5'⟩ else ⟨6, mem_J6'⟩
  invFun j := if j.1 = 4 then 0 else if j.1 = 5 then 1 else 2
  left_inv k := by fin_cases k <;> rfl
  right_inv j := by
    rcases j with ⟨j, hj⟩
    rcases (mem_exOneJ_iff' j).mp hj with rfl | rfl | rfl <;> rfl

private lemma negOne_pow_val_eq_sign' (e : ZMod 2) :
    (-1 : ℂ) ^ e.val = ((if e = 0 then (1 : ℤ) else -1) : ℂ) := by
  rcases zmod2_eq_zero_or_one' e with rfl | rfl <;>
    simp [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

private lemma exTwoPhiBar_eval' (u : Fin 1 → ZMod 2) (x : ↥exOneJᶜ → ZMod 2) :
    (exTwoPhiBar u).ofLp x =
      if x ⟨0, mem_Jc0'⟩ = x ⟨1, mem_Jc1'⟩ ∧ x ⟨2, mem_Jc2'⟩ = x ⟨3, mem_Jc3'⟩ ∧
          (x ⟨0, mem_Jc0'⟩ = x ⟨2, mem_Jc2'⟩ ↔ u 0 = 0) then
        (Real.sqrt 2 : ℂ)⁻¹
      else 0 := by
  have h0 : (subsystemSplit (ZMod 2) exOneJ).symm (x, 0) 0 = x ⟨0, mem_Jc0'⟩ :=
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc0')
  have h1 : (subsystemSplit (ZMod 2) exOneJ).symm (x, 0) 1 = x ⟨1, mem_Jc1'⟩ :=
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc1')
  have h2 : (subsystemSplit (ZMod 2) exOneJ).symm (x, 0) 2 = x ⟨2, mem_Jc2'⟩ :=
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc2')
  have h3 : (subsystemSplit (ZMod 2) exOneJ).symm (x, 0) 3 = x ⟨3, mem_Jc3'⟩ :=
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc3')
  simp only [exTwoPhiBar_apply, h0, h1, h2, h3]

end PrivateHelpers

section UnitaryAndInitialState

private def uExp (c4 c5 c6 b4 b5 b6 : ZMod 2) : ZMod 2 :=
  b4 * b5 + (1 + c4 * c5 + c6) * b4 + (c5 + c4 * c5 + c6) * b5 +
    (c4 + (1 + c5) * c6) * b6 + (1 + c6) * (c4 + c5)

private def uSignInt (c4 c5 c6 b4 b5 b6 : ZMod 2) : ℤ :=
  if uExp c4 c5 c6 b4 b5 b6 = 0 then 1 else -1

/-- Explicit unitary matrix `U_J` on `↥exOneJ → ZMod 2` (`arXiv.tex:363-380`). -/
noncomputable def exTwoUnitary : Matrix (↥exOneJ → ZMod 2) (↥exOneJ → ZMod 2) ℂ :=
  Matrix.of fun x y ↦
    let bx := (subsystemSplit (ZMod 2) exOneJ).symm (0, x)
    let by_ := (subsystemSplit (ZMod 2) exOneJ).symm (0, y)
    (2 * Real.sqrt 2 : ℂ)⁻¹ *
      (-1 : ℂ) ^ (bx 4 * bx 5 + (1 + by_ 4 * by_ 5 + by_ 6) * bx 4 +
        (by_ 5 + by_ 4 * by_ 5 + by_ 6) * bx 5 +
        (by_ 4 + (1 + by_ 5) * by_ 6) * bx 6 + (1 + by_ 6) * (by_ 4 + by_ 5)).val

/-- Definitional expansion of `exTwoUnitary`. -/
theorem exTwoUnitary_def :
    exTwoUnitary = Matrix.of fun x y : ↥exOneJ → ZMod 2 ↦
      let bx := (subsystemSplit (ZMod 2) exOneJ).symm (0, x)
      let by_ := (subsystemSplit (ZMod 2) exOneJ).symm (0, y)
      (2 * Real.sqrt 2 : ℂ)⁻¹ *
        (-1 : ℂ) ^ (bx 4 * bx 5 + (1 + by_ 4 * by_ 5 + by_ 6) * bx 4 +
          (by_ 5 + by_ 4 * by_ 5 + by_ 6) * bx 5 +
          (by_ 4 + (1 + by_ 5) * by_ 6) * bx 6 + (1 + by_ 6) * (by_ 4 + by_ 5)).val := by
  rfl

/-- Entrywise evaluation of `exTwoUnitary`. -/
@[simp]
theorem exTwoUnitary_apply (x y : ↥exOneJ → ZMod 2) :
    exTwoUnitary x y =
      let bx := (subsystemSplit (ZMod 2) exOneJ).symm (0, x)
      let by_ := (subsystemSplit (ZMod 2) exOneJ).symm (0, y)
      (2 * Real.sqrt 2 : ℂ)⁻¹ *
        (-1 : ℂ) ^ (bx 4 * bx 5 + (1 + by_ 4 * by_ 5 + by_ 6) * bx 4 +
          (by_ 5 + by_ 4 * by_ 5 + by_ 6) * bx 5 +
          (by_ 4 + (1 + by_ 5) * by_ 6) * bx 6 + (1 + by_ 6) * (by_ 4 + by_ 5)).val := by
  rfl

private lemma exTwoUnitary_eval (x y : ↥exOneJ → ZMod 2) :
    exTwoUnitary x y =
      (2 * Real.sqrt 2 : ℂ)⁻¹ *
        (uSignInt (y ⟨4, mem_J4'⟩) (y ⟨5, mem_J5'⟩) (y ⟨6, mem_J6'⟩)
          (x ⟨4, mem_J4'⟩) (x ⟨5, mem_J5'⟩) (x ⟨6, mem_J6'⟩) : ℂ) := by
  have hx4 : (subsystemSplit (ZMod 2) exOneJ).symm (0, x) 4 = x ⟨4, mem_J4'⟩ :=
    subsystemSplit_symm_of_mem _ _ _ mem_J4'
  have hx5 : (subsystemSplit (ZMod 2) exOneJ).symm (0, x) 5 = x ⟨5, mem_J5'⟩ :=
    subsystemSplit_symm_of_mem _ _ _ mem_J5'
  have hx6 : (subsystemSplit (ZMod 2) exOneJ).symm (0, x) 6 = x ⟨6, mem_J6'⟩ :=
    subsystemSplit_symm_of_mem _ _ _ mem_J6'
  have hy4 : (subsystemSplit (ZMod 2) exOneJ).symm (0, y) 4 = y ⟨4, mem_J4'⟩ :=
    subsystemSplit_symm_of_mem _ _ _ mem_J4'
  have hy5 : (subsystemSplit (ZMod 2) exOneJ).symm (0, y) 5 = y ⟨5, mem_J5'⟩ :=
    subsystemSplit_symm_of_mem _ _ _ mem_J5'
  have hy6 : (subsystemSplit (ZMod 2) exOneJ).symm (0, y) 6 = y ⟨6, mem_J6'⟩ :=
    subsystemSplit_symm_of_mem _ _ _ mem_J6'
  rw [exTwoUnitary_apply]
  dsimp only
  rw [hx4, hx5, hx6, hy4, hy5, hy6]
  have hsign := negOne_pow_val_eq_sign'
    (uExp (y ⟨4, mem_J4'⟩) (y ⟨5, mem_J5'⟩) (y ⟨6, mem_J6'⟩)
      (x ⟨4, mem_J4'⟩) (x ⟨5, mem_J5'⟩) (x ⟨6, mem_J6'⟩))
  change (2 * Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^
      (uExp (y ⟨4, mem_J4'⟩) (y ⟨5, mem_J5'⟩) (y ⟨6, mem_J6'⟩)
        (x ⟨4, mem_J4'⟩) (x ⟨5, mem_J5'⟩) (x ⟨6, mem_J6'⟩)).val = _
  rw [hsign, uSignInt]
  split_ifs <;> simp

private lemma uSignInt_dot (c4 c5 c6 d4 d5 d6 : ZMod 2) :
    (∑ f : Fin 3 → ZMod 2,
        uSignInt c4 c5 c6 (f 0) (f 1) (f 2) * uSignInt d4 d5 d6 (f 0) (f 1) (f 2)) =
      if c4 = d4 ∧ c5 = d5 ∧ c6 = d6 then 8 else 0 := by
  revert c4 c5 c6 d4 d5 d6; decide

/-- `exTwoUnitary` belongs to `Matrix.unitaryGroup (↥exOneJ → ZMod 2) ℂ`. -/
theorem exTwoUnitary_mem_unitaryGroup :
    exTwoUnitary ∈ Matrix.unitaryGroup (↥exOneJ → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext y₁ y₂
  let eFin3 : (Fin 3 → ZMod 2) ≃ (↥exOneJ → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2) exOneJIdx'
  have hsum :
      (exTwoUnitaryᴴ * exTwoUnitary) y₁ y₂ =
        ((2 * Real.sqrt 2 : ℂ)⁻¹ * star ((2 * Real.sqrt 2 : ℂ)⁻¹)) *
          ((∑ f : Fin 3 → ZMod 2,
            uSignInt (y₁ ⟨4, mem_J4'⟩) (y₁ ⟨5, mem_J5'⟩) (y₁ ⟨6, mem_J6'⟩) (f 0) (f 1) (f 2) *
              uSignInt (y₂ ⟨4, mem_J4'⟩) (y₂ ⟨5, mem_J5'⟩) (y₂ ⟨6, mem_J6'⟩)
                (f 0) (f 1) (f 2) : ℤ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← eFin3.sum_comp]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hk (k : Fin 3) : eFin3 f (exOneJIdx' k) = f k := by simp [eFin3]
    rw [exTwoUnitary_eval, exTwoUnitary_eval]
    have h4 : (exOneJIdx' 0 : ↥exOneJ) = ⟨4, mem_J4'⟩ := rfl
    have h5 : (exOneJIdx' 1 : ↥exOneJ) = ⟨5, mem_J5'⟩ := rfl
    have h6 : (exOneJIdx' 2 : ↥exOneJ) = ⟨6, mem_J6'⟩ := rfl
    rw [← h4, ← h5, ← h6, hk 0, hk 1, hk 2, star_mul, star_intCast]
    ring
  rw [hsum, inv_two_sqrt2_mul_star', uSignInt_dot]
  have heq : y₁ = y₂ ↔
      y₁ ⟨4, mem_J4'⟩ = y₂ ⟨4, mem_J4'⟩ ∧ y₁ ⟨5, mem_J5'⟩ = y₂ ⟨5, mem_J5'⟩ ∧
        y₁ ⟨6, mem_J6'⟩ = y₂ ⟨6, mem_J6'⟩ := by
    constructor
    · intro h; simp [h]
    · intro ⟨h4, h5, h6⟩
      ext j
      rcases j with ⟨j, hj⟩
      rcases (mem_exOneJ_iff' j).mp hj with rfl | rfl | rfl
      · exact h4
      · exact h5
      · exact h6
  by_cases hy : y₁ = y₂
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (heq.mp hy) h), hy, Matrix.one_apply_eq]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (mt heq.mpr hy)), Matrix.one_apply_ne hy]; norm_num

/-- Index equivalence `Fin 2 ⊕ Fin 1 ≃ ↥exOneJ` aligning `|u₁⟩|0⟩|v₁⟩` with `{4, 5, 6}`. -/
def exTwoSplitEquiv : Fin 2 ⊕ Fin 1 ≃ ↥exOneJ where
  toFun x :=
    match x with
    | .inl 0 => ⟨4, mem_J4'⟩ | .inl 1 => ⟨5, mem_J5'⟩ | .inr 0 => ⟨6, mem_J6'⟩
  invFun j := if j.1 = 4 then .inl 0 else if j.1 = 5 then .inl 1 else .inr 0
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j; rfl
  right_inv j := by
    rcases j with ⟨j, hj⟩
    rcases (mem_exOneJ_iff' j).mp hj with rfl | rfl | rfl <;> rfl

/-- `exTwoUnitary` maps `|u⟩|0⟩|v⟩` (`|000⟩, |100⟩, |001⟩, |101⟩`) to `|ϕ_J(u, v)⟩`
(`arXiv.tex:360`). -/
theorem exTwoUnitary_mulVec_basis (u v : Fin 1 → ZMod 2) :
    exTwoUnitary *ᵥ Pi.single (sumPiEquiv exTwoSplitEquiv (![u 0, 0], v)) (1 : ℂ) =
      (exTwoPhiJ (u, v)).ofLp := by
  rw [Matrix.mulVec_single_one]
  ext x
  rw [Matrix.col_apply, exTwoUnitary_apply, exTwoPhiJ_apply]
  dsimp only
  have h4 : (subsystemSplit (ZMod 2) exOneJ).symm
      (0, sumPiEquiv exTwoSplitEquiv (![u 0, 0], v)) 4 = u 0 := by
    rw [subsystemSplit_symm_of_mem _ _ _ mem_J4']
    exact sumPiEquiv_apply_left exTwoSplitEquiv ![u 0, 0] v 0
  have h5 : (subsystemSplit (ZMod 2) exOneJ).symm
      (0, sumPiEquiv exTwoSplitEquiv (![u 0, 0], v)) 5 = 0 := by
    rw [subsystemSplit_symm_of_mem _ _ _ mem_J5']
    exact sumPiEquiv_apply_left exTwoSplitEquiv ![u 0, 0] v 1
  have h6 : (subsystemSplit (ZMod 2) exOneJ).symm
      (0, sumPiEquiv exTwoSplitEquiv (![u 0, 0], v)) 6 = v 0 := by
    rw [subsystemSplit_symm_of_mem _ _ _ mem_J6']
    exact sumPiEquiv_apply_right exTwoSplitEquiv ![u 0, 0] v 0
  rw [h4, h5, h6]
  congr 2
  ring

/-- Transport of `exTwoPhiBar u` onto `EuclideanSpace ℂ (↥exOneA → ZMod 2)`. -/
noncomputable def exTwoPhiA (u : Fin 1 → ZMod 2) : EuclideanSpace ℂ (↥exOneA → ZMod 2) :=
  WithLp.toLp 2 fun x ↦
    let b := (subsystemSplit (ZMod 2) exOneA).symm (0, x)
    if b 0 = b 1 ∧ b 2 = b 3 ∧ (b 0 = b 2 ↔ u 0 = 0) then (Real.sqrt 2 : ℂ)⁻¹ else 0

/-- Definitional expansion of `exTwoPhiA`. -/
theorem exTwoPhiA_def :
    exTwoPhiA = fun u : Fin 1 → ZMod 2 ↦
      WithLp.toLp 2 fun x : ↥exOneA → ZMod 2 ↦
        let b := (subsystemSplit (ZMod 2) exOneA).symm (0, x)
        if b 0 = b 1 ∧ b 2 = b 3 ∧ (b 0 = b 2 ↔ u 0 = 0) then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rfl

/-- Coordinatewise evaluation of `exTwoPhiA`. -/
@[simp]
theorem exTwoPhiA_apply (u : Fin 1 → ZMod 2) (x : ↥exOneA → ZMod 2) :
    (exTwoPhiA u).ofLp x =
      let b := (subsystemSplit (ZMod 2) exOneA).symm (0, x)
      if b 0 = b 1 ∧ b 2 = b 3 ∧ (b 0 = b 2 ↔ u 0 = 0) then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rfl

private lemma exTwoPhiA_eval (u : Fin 1 → ZMod 2) (x : ↥exOneA → ZMod 2) :
    (exTwoPhiA u).ofLp x =
      if x ⟨0, mem_A0'⟩ = x ⟨1, mem_A1'⟩ ∧ x ⟨2, mem_A2'⟩ = x ⟨3, mem_A3'⟩ ∧
          (x ⟨0, mem_A0'⟩ = x ⟨2, mem_A2'⟩ ↔ u 0 = 0) then
        (Real.sqrt 2 : ℂ)⁻¹
      else 0 := by
  simp only [exTwoPhiA_apply, subsystemSplit_symm_of_mem _ _ _ mem_A0',
    subsystemSplit_symm_of_mem _ _ _ mem_A1', subsystemSplit_symm_of_mem _ _ _ mem_A2',
    subsystemSplit_symm_of_mem _ _ _ mem_A3']

private lemma exTwoPhiA_eq_phiBar (u : Fin 1 → ZMod 2) (x : ↥exOneA → ZMod 2) :
    (exTwoPhiA u).ofLp x =
      (exTwoPhiBar u).ofLp (fun j ↦ x ⟨j.1, by rw [exOneA_eq_compl]; exact j.2⟩) := by
  rw [exTwoPhiA_eval, exTwoPhiBar_eval']

/-- Repaired initial state `|Φ_J⟩ = 1/√2 (|φ_{Jᶜ}(0)⟩|00⟩ + |φ_{Jᶜ}(1)⟩|10⟩)` on
`(↥exOneA → ZMod 2) × (Fin 2 → ZMod 2)` (`arXiv.tex:282, 393` repaired). -/
noncomputable def exTwoInitialState :
    EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (Fin 2 → ZMod 2)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (ketTensor (exTwoPhiA 0) (EuclideanSpace.single ![0, 0] (1 : ℂ)) +
      ketTensor (exTwoPhiA (fun _ ↦ 1)) (EuclideanSpace.single ![1, 0] (1 : ℂ)))

/-- Definitional expansion of `exTwoInitialState`. -/
theorem exTwoInitialState_def :
    exTwoInitialState =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (ketTensor (exTwoPhiA 0) (EuclideanSpace.single ![0, 0] (1 : ℂ)) +
          ketTensor (exTwoPhiA (fun _ ↦ 1)) (EuclideanSpace.single ![1, 0] (1 : ℂ))) := by
  rfl

/-- Density matrix `|Φ_J⟩⟨Φ_J|` of `exTwoInitialState`. -/
noncomputable def exTwoInitialDensityMatrix :
    CStarMatrix ((↥exOneA → ZMod 2) × (Fin 2 → ZMod 2))
      ((↥exOneA → ZMod 2) × (Fin 2 → ZMod 2)) ℂ :=
  CStarMatrix.pureState exTwoInitialState.ofLp

/-- `exTwoInitialDensityMatrix` is a valid density matrix. -/
theorem isDensityMatrix_exTwoInitialDensityMatrix :
    CStarMatrix.IsDensityMatrix exTwoInitialDensityMatrix := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  let eA : (↥exOneA → ZMod 2) ≃ (↥exOneJᶜ → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2)
      ⟨fun j ↦ ⟨j.1, (mem_exOneJCompl_iff' j.1).mpr ((mem_exOneA_iff' j.1).mp j.2)⟩,
       fun j ↦ ⟨j.1, (mem_exOneA_iff' j.1).mpr ((mem_exOneJCompl_iff' j.1).mp j.2)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  have horthA : ∀ u₁ u₂ : Fin 1 → ZMod 2,
      @inner ℂ _ _ (exTwoPhiA u₁) (exTwoPhiA u₂) = if u₁ = u₂ then 1 else 0 := fun u₁ u₂ ↦ by
    have h := (orthonormal_iff_ite.mp orthonormal_exTwoPhiBar) u₁ u₂
    rw [← h]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    refine eA.symm.sum_comp _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : (exTwoPhiBar u₁).ofLp x = (exTwoPhiA u₁).ofLp (eA.symm x) := by
      rw [exTwoPhiA_eq_phiBar]; rfl
    have heq2 : (exTwoPhiBar u₂).ofLp x = (exTwoPhiA u₂).ofLp (eA.symm x) := by
      rw [exTwoPhiA_eq_phiBar]; rfl
    rw [heq, heq2]
  have hnorm : @inner ℂ _ _ exTwoInitialState exTwoInitialState = 1 := by
    rw [exTwoInitialState_def, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right]
    simp only [inner_ketTensor, EuclideanSpace.inner_single_left, PiLp.single_apply,
      ↓reduceIte, map_one, one_mul]
    have h01 : (![0, 0] : Fin 2 → ZMod 2) ≠ ![1, 0] := by decide
    have h10 : (0 : Fin 1 → ZMod 2) ≠ (fun _ ↦ 1) := fun h ↦ by
      have := congrFun h 0; simp at this
    simp only [horthA, ↓reduceIte, h01, h01.symm, h10, h10.symm, mul_one, mul_zero, add_zero,
      zero_add]
    rw [starRingEnd_apply, ← mul_assoc, mul_comm (star ((Real.sqrt 2 : ℂ)⁻¹)), inv_sqrt2_mul_star']
    norm_num
  have hinner : ∑ i, exTwoInitialState.ofLp i * star (exTwoInitialState.ofLp i) =
      @inner ℂ _ _ exTwoInitialState exTwoInitialState := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  rw [hinner, hnorm]

/-- Index equivalence splitting `Fin 7 → ZMod 2` into `(↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2)`. -/
def exTwoSplitEquiv7 : (Fin 7 → ZMod 2) ≃ (↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2) where
  toFun x := (fun a ↦ x a.1, fun j ↦ x j.1)
  invFun p i :=
    if hi : i ∈ exOneJ then p.2 ⟨i, hi⟩
    else p.1 ⟨i, (mem_exOneA_iff' i).mpr
      ((mem_exOneJCompl_iff' i).mp (Finset.mem_compl.mpr hi))⟩
  left_inv x := by ext i; by_cases hi : i ∈ exOneJ <;> simp [hi]
  right_inv p := by
    refine Prod.ext (funext fun a ↦ ?_) (funext fun j ↦ ?_)
    · have ha : a.1 ∉ exOneJ := by
        have h := (mem_exOneJCompl_iff' a.1).mpr ((mem_exOneA_iff' a.1).mp a.2)
        exact Finset.mem_compl.mp h
      simp [ha]
    · simp [j.2]

private lemma exTwoSplitEquiv7_symm_mem (xA : ↥exOneA → ZMod 2) (xJ : ↥exOneJ → ZMod 2)
    {i : Fin 7} (hi : i ∈ exOneJ) :
    exTwoSplitEquiv7.symm (xA, xJ) i = xJ ⟨i, hi⟩ := by
  simp [exTwoSplitEquiv7, hi]

private lemma exTwoSplitEquiv7_symm_not_mem (xA : ↥exOneA → ZMod 2) (xJ : ↥exOneJ → ZMod 2)
    {i : Fin 7} (hi : i ∉ exOneJ) :
    exTwoSplitEquiv7.symm (xA, xJ) i =
      xA ⟨i, (mem_exOneA_iff' i).mpr ((mem_exOneJCompl_iff' i).mp (Finset.mem_compl.mpr hi))⟩ := by
  simp [exTwoSplitEquiv7, hi]

/-- Hilbert-space splitting `EuclideanSpace ℂ (Fin 7 → ZMod 2) ≃ₗᵢ[ℂ]
EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2))`. -/
noncomputable def exTwoHilbertSplit :
    EuclideanSpace ℂ (Fin 7 → ZMod 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ exTwoSplitEquiv7

/-- Register gluing map sending `(Φ : |Φ_J⟩, ψ : |ψ_1⟩)` to
`EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2))`. -/
noncomputable def exTwoGlue
    (Φ : EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (Fin 2 → ZMod 2)))
    (ψ : EuclideanSpace ℂ (Fin 1 → ZMod 2)) :
    EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (Equiv.refl (↥exOneA → ZMod 2)) (sumPiEquiv exTwoSplitEquiv))
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc _ _ _) (ketTensor Φ ψ))

private lemma exTwoGlue_basis (uPhi : Fin 1 → ZMod 2) (uAnc b1 : ZMod 2) (v : Fin 1 → ZMod 2) :
    exTwoGlue (ketTensor (exTwoPhiA uPhi) (EuclideanSpace.single ![uAnc, b1] (1 : ℂ)))
        (EuclideanSpace.single v (1 : ℂ)) =
      ketTensor (exTwoPhiA uPhi)
        (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![uAnc, b1], v)) (1 : ℂ)) := by
  ext ⟨xA, xJ⟩
  simp only [exTwoGlue, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
    Equiv.coe_fn_mk, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
    Equiv.prodAssoc_symm_apply, Prod.map_apply, Equiv.refl_apply, ketTensor_apply,
    PiLp.single_apply, mul_assoc]
  congr 1
  let eJ := sumPiEquiv (F := ZMod 2) exTwoSplitEquiv
  have heqv : (eJ.symm xJ).1 = ![uAnc, b1] ∧ (eJ.symm xJ).2 = v ↔
      xJ = eJ (![uAnc, b1], v) :=
    ⟨fun ⟨h1, h2⟩ ↦ eJ.symm_apply_eq.mp (Prod.ext h1 h2),
     fun h ↦ by rw [h, eJ.symm_apply_apply]; exact ⟨rfl, rfl⟩⟩
  by_cases hx : xJ = eJ (![uAnc, b1], v)
  · have h12 := heqv.mpr hx
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h12.1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h12.2 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx h), mul_one]
  · have hnot := mt heqv.mp hx
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    by_cases h1 : (eJ.symm xJ).1 = ![uAnc, b1]
    · have h2 : (eJ.symm xJ).2 ≠ v := fun h2 ↦ hnot ⟨h1, h2⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

private lemma toEuclideanLin_single_local {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (y : n) :
    Matrix.toEuclideanLin A (EuclideanSpace.single y (1 : ℂ)) = WithLp.toLp 2 (fun x ↦ A x y) := by
  ext x
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  have hs : (EuclideanSpace.single y (1 : ℂ)).ofLp = Pi.single y (1 : ℂ) := by
    ext i; simp [Pi.single_apply, eq_comm]
  rw [hs, Matrix.mulVec_single_one, Matrix.col_apply]

private lemma toEuclideanLin_one_exOneA (ψ : EuclideanSpace ℂ (↥exOneA → ZMod 2)) :
    Matrix.toEuclideanLin (1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ψ = ψ := by
  ext a; simp

/-- Basis-state Eq. (13) (`arXiv.tex:398`): `|Ψᵥ⟩ = (I_A ⊗ U_J)(|Φ_J⟩|v⟩)` for
`v : Fin 1 → ZMod 2`. -/
theorem exTwo_eq13_basis (v : Fin 1 → ZMod 2) :
    exTwoHilbertSplit (exTwoPsi v) =
      Matrix.toEuclideanLin
        ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
        (exTwoGlue exTwoInitialState (EuclideanSpace.single v (1 : ℂ))) := by
  have hglue :
      exTwoGlue exTwoInitialState (EuclideanSpace.single v (1 : ℂ)) =
        ((Real.sqrt 2 : ℂ)⁻¹) •
          (ketTensor (exTwoPhiA 0)
              (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![0, 0], v)) (1 : ℂ)) +
            ketTensor (exTwoPhiA (fun _ ↦ 1))
              (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![1, 0], v)) (1 : ℂ))) := by
    ext ⟨xA, xJ⟩
    have h0 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (xA, xJ))
      (exTwoGlue_basis 0 0 0 v)
    have h1 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (xA, xJ))
      (exTwoGlue_basis (fun _ ↦ 1) 1 0 v)
    simp only [exTwoGlue, exTwoInitialState_def, ketTensor_smul_left, ketTensor_add_left,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.coe_fn_mk,
      Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
      WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ketTensor_apply] at h0 h1 ⊢
    rw [← h0, ← h1]
  have hU0 : Matrix.toEuclideanLin exTwoUnitary
      (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![0, 0], v)) (1 : ℂ)) =
      exTwoPhiJ (0, v) := by
    rw [toEuclideanLin_single_local]
    have hm := exTwoUnitary_mulVec_basis 0 v
    rw [Matrix.mulVec_single_one] at hm
    ext x
    rw [WithLp.ofLp_toLp, ← Matrix.col_apply exTwoUnitary]
    exact congrFun hm x
  have hU1 : Matrix.toEuclideanLin exTwoUnitary
      (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![1, 0], v)) (1 : ℂ)) =
      exTwoPhiJ (fun _ ↦ 1, v) := by
    rw [toEuclideanLin_single_local]
    have hm := exTwoUnitary_mulVec_basis (fun _ ↦ 1) v
    rw [Matrix.mulVec_single_one] at hm
    ext x
    rw [WithLp.ofLp_toLp, ← Matrix.col_apply exTwoUnitary]
    exact congrFun hm x
  rw [hglue, map_smul, map_add, toEuclideanLin_kronecker_ketTensor,
    toEuclideanLin_kronecker_ketTensor, toEuclideanLin_one_exOneA, toEuclideanLin_one_exOneA,
    hU0, hU1]
  have hsp := exTwoPsi_eq_sum_tensor v
  ext ⟨xA, xJ⟩
  have hc := congrArg (fun z : EuclideanSpace ℂ _ ↦
    z.ofLp (fun j ↦ xA ⟨j.1, by rw [exOneA_eq_compl]; exact j.2⟩, xJ)) hsp
  have hsub : (subsystemSplit (ZMod 2) exOneJ).symm
      (fun j ↦ xA ⟨j.1, by rw [exOneA_eq_compl]; exact j.2⟩, xJ) =
      exTwoSplitEquiv7.symm (xA, xJ) := by
    ext i
    by_cases hi : i ∈ exOneJ
    · rw [subsystemSplit_symm_of_mem _ _ _ hi, exTwoSplitEquiv7_symm_mem xA xJ hi]
    · rw [subsystemSplit_symm_of_not_mem _ _ _ hi, exTwoSplitEquiv7_symm_not_mem xA xJ hi]
  simp only [hilbertSplit_apply, hsub, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, ketTensor_apply] at hc
  let e1 : Fin 2 ≃ (Fin 1 → ZMod 2) :=
    ⟨fun c _ ↦ (c.1 : ZMod 2), fun u ↦ ⟨(u 0).val, (u 0).val_lt⟩,
     fun c ↦ by fin_cases c <;> rfl,
     fun u ↦ funext fun i ↦ by
       fin_cases i
       rcases zmod2_eq_zero_or_one' (u 0) with h | h <;> simp [h]⟩
  have hsum2 : ∀ f : (Fin 1 → ZMod 2) → ℂ,
      ∑ u : Fin 1 → ZMod 2, f u = f 0 + f (fun _ ↦ 1) := by
    intro f
    rw [← e1.sum_comp, Fin.sum_univ_two]
    have he0 : e1 0 = 0 := funext fun i ↦ by fin_cases i; rfl
    have he1 : e1 1 = fun _ ↦ 1 := funext fun i ↦ by fin_cases i; rfl
    rw [he0, he1]
  rw [hsum2, ← exTwoPhiA_eq_phiBar 0 xA, ← exTwoPhiA_eq_phiBar (fun _ ↦ 1) xA] at hc
  simpa [exTwoHilbertSplit, LinearIsometryEquiv.piLpCongrLeft_apply, mul_add] using hc

/-- General Eq. (13) (`arXiv.tex:398`): for any 1-qubit secret `ψ`,
`exTwoHilbertSplit (Matrix.toEuclideanLin exTwoEncoder ψ) = (I_A ⊗ U_J)(|Φ_J⟩|ψ⟩)`. -/
theorem exTwo_eq13 (ψ : EuclideanSpace ℂ (Fin 1 → ZMod 2)) :
    exTwoHilbertSplit (Matrix.toEuclideanLin exTwoEncoder ψ) =
      Matrix.toEuclideanLin
        ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
        (exTwoGlue exTwoInitialState ψ) := by
  have hdecomp : ψ = ∑ v : Fin 1 → ZMod 2, ψ.ofLp v • EuclideanSpace.single v (1 : ℂ) := by
    ext v'
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single v']
    · simp
    · intro v _ hv; simp [hv.symm]
    · intro hv; exact absurd (Finset.mem_univ v') hv
  have hE_single : ∀ v : Fin 1 → ZMod 2,
      Matrix.toEuclideanLin exTwoEncoder (EuclideanSpace.single v (1 : ℂ)) = exTwoPsi v := by
    intro v
    rw [toEuclideanLin_single_local]
    ext x
    rw [WithLp.ofLp_toLp, exTwoEncoder_apply]
  have hglue_sum :
      exTwoGlue exTwoInitialState
          (∑ v : Fin 1 → ZMod 2, ψ.ofLp v • EuclideanSpace.single v (1 : ℂ)) =
        ∑ v : Fin 1 → ZMod 2,
          ψ.ofLp v • exTwoGlue exTwoInitialState (EuclideanSpace.single v (1 : ℂ)) := by
    have hket :
        ketTensor exTwoInitialState
            (∑ v : Fin 1 → ZMod 2, ψ.ofLp v • EuclideanSpace.single v (1 : ℂ)) =
          ∑ v : Fin 1 → ZMod 2,
            ψ.ofLp v • ketTensor exTwoInitialState (EuclideanSpace.single v (1 : ℂ)) := by
      ext ⟨p, v'⟩
      simp only [ketTensor_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    simp only [exTwoGlue, hket, map_sum, map_smul]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [map_sum, map_sum, hglue_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, map_smul, map_smul, hE_single v, exTwo_eq13_basis v]

/-- Isometry identity `exTwoUnitaryᴴ * exTwoUnitary = 1`. -/
theorem exTwoUnitary_conjTranspose_mul_self : exTwoUnitaryᴴ * exTwoUnitary = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff'.mp exTwoUnitary_mem_unitaryGroup

private lemma id_kronecker_unitary_comp_reindex_ketBra_exTwo
    (u₁ u₂ : EuclideanSpace ℂ ((↥exOneA → ZMod 2) × ((Fin 2 → ZMod 2) × (Fin 1 → ZMod 2)))) :
    ((QuantumChannel.id (↥exOneA → ZMod 2)).kronecker
        ((unitaryChannel exTwoUnitary exTwoUnitary_conjTranspose_mul_self).comp
          (reindexChannel (sumPiEquiv exTwoSplitEquiv))))
        (CStarMatrix.ofMatrix (ketBra u₁ u₂)) =
      CStarMatrix.ofMatrix (ketBra
        (Matrix.toEuclideanLin
          ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            (Equiv.prodCongr (Equiv.refl (↥exOneA → ZMod 2)) (sumPiEquiv exTwoSplitEquiv)) u₁))
        (Matrix.toEuclideanLin
          ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            (Equiv.prodCongr (Equiv.refl (↥exOneA → ZMod 2))
              (sumPiEquiv exTwoSplitEquiv)) u₂))) := by
  classical
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  change (((QuantumChannel.id (↥exOneA → ZMod 2)).kronecker _).toCP
      (CStarMatrix.ofMatrix (ketBra u₁ u₂))) (a₁, y₁) (a₂, y₂) = _
  rw [QuantumChannel.toCP_kronecker, CompletelyPositiveMap.kronecker_def,
    CompletelyPositiveMap.kroneckerLinearMap_apply]
  have hid (a b c d : ↥exOneA → ZMod 2) :
      ((QuantumChannel.id (↥exOneA → ZMod 2)).toCP (CStarMatrix.stdBasis a b)) c d =
        if c = a ∧ d = b then 1 else 0 := by
    change (QuantumChannel.id _ (CStarMatrix.stdBasis a b)) c d = _
    simp [CStarMatrix.stdBasis_apply, eq_comm]
  rw [Finset.sum_eq_single a₁ _ (fun hm ↦ absurd (Finset.mem_univ a₁) hm),
    Finset.sum_eq_single a₂ _ (fun hm ↦ absurd (Finset.mem_univ a₂) hm)]
  · have hterm (i₂ j₂ : (Fin 2 → ZMod 2) × (Fin 1 → ZMod 2)) :
        (((unitaryChannel exTwoUnitary exTwoUnitary_conjTranspose_mul_self).comp
            (reindexChannel (sumPiEquiv exTwoSplitEquiv))).toCP
          (CStarMatrix.stdBasis i₂ j₂)) y₁ y₂ =
          exTwoUnitary y₁ (sumPiEquiv exTwoSplitEquiv i₂) *
            star (exTwoUnitary y₂ (sumPiEquiv exTwoSplitEquiv j₂)) := by
      change (unitaryChannel exTwoUnitary _ (reindexChannel (sumPiEquiv exTwoSplitEquiv)
        (CStarMatrix.stdBasis i₂ j₂))) y₁ y₂ = _
      have hr : reindexChannel (sumPiEquiv exTwoSplitEquiv) (CStarMatrix.stdBasis i₂ j₂) =
          CStarMatrix.stdBasis (sumPiEquiv exTwoSplitEquiv i₂)
            (sumPiEquiv exTwoSplitEquiv j₂) := by
        rw [reindexChannel_apply]; ext r c
        simp [CStarMatrix.stdBasis_apply, Equiv.eq_symm_apply]
      rw [hr, unitaryChannel_apply, CStarMatrix.ofMatrix_apply]
      change (exTwoUnitary * Matrix.single (sumPiEquiv exTwoSplitEquiv i₂)
          (sumPiEquiv exTwoSplitEquiv j₂) (1 : ℂ) * exTwoUnitaryᴴ) y₁ y₂ = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single]
      rw [Finset.sum_eq_single (sumPiEquiv exTwoSplitEquiv j₂)
        (fun c _ hc ↦ mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ ↦ by simp [hc.symm]) _)
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
        Finset.sum_eq_single (sumPiEquiv exTwoSplitEquiv i₂)
          (fun r _ hr' ↦ by simp [hr'.symm]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp
    have hid1 : ((QuantumChannel.id _).toCP (CStarMatrix.stdBasis a₁ a₂)) a₁ a₂ = 1 := by
      rw [hid, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
    simp_rw [hid1, mul_one, CStarMatrix.ofMatrix_apply, ketBra_apply, hterm]
    have hmulVec (a : ↥exOneA → ZMod 2) (y : ↥exOneJ → ZMod 2)
        (u : EuclideanSpace ℂ ((↥exOneA → ZMod 2) × ((Fin 2 → ZMod 2) × (Fin 1 → ZMod 2)))) :
        (Matrix.toEuclideanLin
            ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
              (Equiv.prodCongr (Equiv.refl (↥exOneA → ZMod 2))
                (sumPiEquiv exTwoSplitEquiv)) u)).ofLp (a, y) =
          ∑ i₂ : (Fin 2 → ZMod 2) × (Fin 1 → ZMod 2),
            exTwoUnitary y (sumPiEquiv exTwoSplitEquiv i₂) * u.ofLp (a, i₂) := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, one_mul, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
          Equiv.coe_fn_mk, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.refl_apply]
        rw [← Equiv.sum_comp (sumPiEquiv exTwoSplitEquiv) fun x ↦
          exTwoUnitary y x * u.ofLp (a, (sumPiEquiv exTwoSplitEquiv).symm x)]
        simp only [Equiv.symm_apply_apply]
        exact Fintype.sum_prod_type fun x ↦
          exTwoUnitary y (sumPiEquiv exTwoSplitEquiv x) * u.ofLp (a, x)
      · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha'.symm]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    rw [hmulVec a₁ y₁ u₁, hmulVec a₂ y₂ u₂, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ by simp only [star_mul]; ring
  · intro j₁ _ hj₁
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [hid, ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hj₁)]; simp
  · intro i₁ _ hi₁
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        rw [hid, ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hi₁)]; simp

/-- Explicit channel-level Eq. (13) witness using `exTwoInitialDensityMatrix`, `exTwoUnitary`,
and `exTwoEncoder`. -/
theorem exTwo_eq13_channel :
    ((QuantumChannel.id (↥exOneA → ZMod 2)).kronecker
        ((unitaryChannel exTwoUnitary exTwoUnitary_conjTranspose_mul_self).comp
          (reindexChannel (sumPiEquiv exTwoSplitEquiv)))).comp
      ((reindexChannel (Equiv.prodAssoc _ _ _)).comp
        (appendLeftChannel exTwoInitialDensityMatrix
          isDensityMatrix_exTwoInitialDensityMatrix)) =
    (reindexChannel exTwoSplitEquiv7).comp
      (QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ CStarMatrix.ofMatrix exTwoEncoder)
        (by
          rw [Fintype.sum_unique]
          exact CStarMatrix.ofMatrix.symm.injective exTwoEncoder_conjTranspose_mul_self)) := by
  classical
  refine QuantumChannel.ext fun X ↦ ?_
  rw [CStarMatrix.matrix_eq_sum_stdBasis X]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ congrArg₂ (· • ·) rfl ?_
  have hstd : CStarMatrix.stdBasis v₁ v₂ =
      CStarMatrix.ofMatrix (ketBra (EuclideanSpace.single v₁ (1 : ℂ))
        (EuclideanSpace.single v₂ (1 : ℂ))) := by
    ext a b; simp only [CStarMatrix.stdBasis_apply]
    by_cases ha : v₁ = a <;> by_cases hb : v₂ = b <;> simp [ha, hb, eq_comm]
  have hket_eq :
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm exTwoInitialDensityMatrix ⊗ₖ
          ketBra (EuclideanSpace.single v₁ (1 : ℂ)) (EuclideanSpace.single v₂ (1 : ℂ))) =
        CStarMatrix.ofMatrix
          (ketBra (ketTensor exTwoInitialState (EuclideanSpace.single v₁ (1 : ℂ)))
            (ketTensor exTwoInitialState (EuclideanSpace.single v₂ (1 : ℂ)))) := by
    apply congrArg CStarMatrix.ofMatrix
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [Matrix.kroneckerMap_apply]
    change CStarMatrix.ofMatrix.symm exTwoInitialDensityMatrix a₁ a₂ * _ = _
    rw [exTwoInitialDensityMatrix, CStarMatrix.pureState_def, CStarMatrix.ofMatrix.symm_apply_apply]
    simp only [Matrix.of_apply, ketBra_apply, ketTensor_apply, star_mul]
    ring
  have hre : reindexChannel (Equiv.prodAssoc _ _ _)
      (CStarMatrix.ofMatrix (ketBra (ketTensor exTwoInitialState (EuclideanSpace.single v₁ (1 : ℂ)))
        (ketTensor exTwoInitialState (EuclideanSpace.single v₂ (1 : ℂ))))) =
      CStarMatrix.ofMatrix (ketBra
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc _ _ _)
          (ketTensor exTwoInitialState (EuclideanSpace.single v₁ (1 : ℂ))))
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc _ _ _)
          (ketTensor exTwoInitialState (EuclideanSpace.single v₂ (1 : ℂ))))) := by
    rw [reindexChannel_apply, CStarMatrix.ofMatrix.symm_apply_apply]
    apply congrArg CStarMatrix.ofMatrix; ext a b
    simp [ketBra_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hLHS :
      (((QuantumChannel.id (↥exOneA → ZMod 2)).kronecker
          ((unitaryChannel exTwoUnitary exTwoUnitary_conjTranspose_mul_self).comp
            (reindexChannel (sumPiEquiv exTwoSplitEquiv)))).comp
        ((reindexChannel (Equiv.prodAssoc _ _ _)).comp
          (appendLeftChannel exTwoInitialDensityMatrix
            isDensityMatrix_exTwoInitialDensityMatrix))) (CStarMatrix.stdBasis v₁ v₂) =
        CStarMatrix.ofMatrix
          (ketBra (exTwoHilbertSplit (exTwoPsi v₁)) (exTwoHilbertSplit (exTwoPsi v₂))) := by
    rw [QuantumChannel.comp_apply, QuantumChannel.comp_apply, appendLeftChannel_apply, hstd,
      CStarMatrix.ofMatrix.symm_apply_apply, hket_eq, hre,
      id_kronecker_unitary_comp_reindex_ketBra_exTwo]
    change CStarMatrix.ofMatrix (ketBra
      (Matrix.toEuclideanLin _ (exTwoGlue exTwoInitialState (EuclideanSpace.single v₁ (1 : ℂ))))
      (Matrix.toEuclideanLin _ (exTwoGlue exTwoInitialState (EuclideanSpace.single v₂ (1 : ℂ))))) =
      _
    rw [← exTwo_eq13_basis v₁, ← exTwo_eq13_basis v₂]
  have hRHS :
      ((reindexChannel exTwoSplitEquiv7).comp
          (QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ CStarMatrix.ofMatrix exTwoEncoder)
            (by rw [Fintype.sum_unique]
                exact CStarMatrix.ofMatrix.symm.injective exTwoEncoder_conjTranspose_mul_self)))
          (CStarMatrix.stdBasis v₁ v₂) =
        CStarMatrix.ofMatrix
          (ketBra (exTwoHilbertSplit (exTwoPsi v₁)) (exTwoHilbertSplit (exTwoPsi v₂))) := by
    rw [QuantumChannel.comp_apply, QuantumChannel.ofSchrodingerKraus_apply, Fintype.sum_unique,
      reindexChannel_apply]
    apply congrArg CStarMatrix.ofMatrix
    ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
    simp only [Matrix.submatrix_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
      CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply, CStarMatrix.stdBasis_apply,
      ketBra_apply, exTwoHilbertSplit, LinearIsometryEquiv.piLpCongrLeft_apply, exTwoEncoder_apply]
    have hmul : ∀ x₁ x₂ : Fin 7 → ZMod 2,
        (∑ r : Fin 1 → ZMod 2, (∑ s : Fin 1 → ZMod 2,
          exTwoEncoder x₁ s * (if v₁ = s ∧ v₂ = r then (1 : ℂ) else 0)) *
            star (exTwoEncoder x₂ r)) =
          (exTwoPsi v₁).ofLp x₁ * star ((exTwoPsi v₂).ofLp x₂) := fun x₁ x₂ ↦ by
      rw [Finset.sum_eq_single v₂ (fun r _ hr ↦ by
          rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hr.symm], zero_mul])
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
        Finset.sum_eq_single v₁ (fun s _ hs ↦ by simp [hs.symm])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp
    simpa [exTwoEncoder_apply] using hmul (exTwoSplitEquiv7.symm (a₁, y₁))
      (exTwoSplitEquiv7.symm (a₂, y₂))
  rw [hLHS, hRHS]

/-- `exOneA` is unitarily advance shareable for `(exOneS, exTwoChi)` (`arXiv.tex:395-401`). -/
theorem exTwo_isUnitaryAdvanceShareable :
    IsUnitaryAdvanceShareable exOneS exTwoChi exOneA :=
  (isUnitaryAdvanceShareable_iff_isForbiddenSet exOneA).mpr exTwo_isForbiddenSet

end UnitaryAndInitialState

section ErratumLines386_388_393

/-- Literal ket `1/√2 (|φ_{Jᶜ}(0)⟩|000⟩ + |φ_{Jᶜ}(1)⟩|010⟩)` from `arXiv.tex:386`. -/
noncomputable def exTwoWrongKet0 :
    EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (ketTensor (exTwoPhiA 0)
        (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![0, 0], 0)) (1 : ℂ)) +
      ketTensor (exTwoPhiA (fun _ ↦ 1))
        (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![0, 1], 0)) (1 : ℂ)))

/-- Literal ket `1/√2 (|φ_{Jᶜ}(0)⟩|001⟩ + |φ_{Jᶜ}(1)⟩|011⟩)` from `arXiv.tex:388`. -/
noncomputable def exTwoWrongKet1 :
    EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (ketTensor (exTwoPhiA 0)
        (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![0, 0], fun _ ↦ 1)) (1 : ℂ)) +
      ketTensor (exTwoPhiA (fun _ ↦ 1))
        (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![0, 1], fun _ ↦ 1)) (1 : ℂ)))

/-- Literal initial state `1/√2 (|φ_{Jᶜ}(0)⟩|00⟩ + |φ_{Jᶜ}(1)⟩|01⟩)` from `arXiv.tex:393`. -/
noncomputable def exTwoWrongPhiJ :
    EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (Fin 2 → ZMod 2)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (ketTensor (exTwoPhiA 0) (EuclideanSpace.single ![0, 0] (1 : ℂ)) +
      ketTensor (exTwoPhiA (fun _ ↦ 1)) (EuclideanSpace.single ![0, 1] (1 : ℂ)))

/-- Repaired ket `1/√2 (|φ_{Jᶜ}(0)⟩|000⟩ + |φ_{Jᶜ}(1)⟩|100⟩)` for `arXiv.tex:386`. -/
noncomputable def exTwoRepairedKet0 :
    EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (ketTensor (exTwoPhiA 0)
        (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![0, 0], 0)) (1 : ℂ)) +
      ketTensor (exTwoPhiA (fun _ ↦ 1))
        (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![1, 0], 0)) (1 : ℂ)))

/-- Repaired ket `1/√2 (|φ_{Jᶜ}(0)⟩|001⟩ + |φ_{Jᶜ}(1)⟩|101⟩)` for `arXiv.tex:388`. -/
noncomputable def exTwoRepairedKet1 :
    EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (ketTensor (exTwoPhiA 0)
        (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![0, 0], fun _ ↦ 1)) (1 : ℂ)) +
      ketTensor (exTwoPhiA (fun _ ↦ 1))
        (EuclideanSpace.single (sumPiEquiv exTwoSplitEquiv (![1, 0], fun _ ↦ 1)) (1 : ℂ)))

private def pt0011 : ↥exOneA → ZMod 2 := fun a ↦ if a.1 < 2 then 0 else 1

private lemma exTwoPhiA_pt0011 :
    (exTwoPhiA 0).ofLp pt0011 = 0 ∧
      (exTwoPhiA (fun _ ↦ 1)).ofLp pt0011 = (Real.sqrt 2 : ℂ)⁻¹ := by
  have h01 : pt0011 ⟨0, mem_A0'⟩ = pt0011 ⟨1, mem_A1'⟩ := by decide
  have h23 : pt0011 ⟨2, mem_A2'⟩ = pt0011 ⟨3, mem_A3'⟩ := by decide
  have h02 : pt0011 ⟨0, mem_A0'⟩ ≠ pt0011 ⟨2, mem_A2'⟩ := by decide
  rw [exTwoPhiA_eval, exTwoPhiA_eval]
  constructor
  · rw [ite_eq_right_iff]
    intro h
    exact absurd h.2.2 (by simp [h02])
  · rw [ite_eq_left_iff]
    intro h
    exact absurd ⟨h01, h23, by simp [h02]⟩ h

private lemma exTwoSplitEquiv7_symm_pt0011 (b4 b5 b6 : ZMod 2) :
    exTwoSplitEquiv7.symm (pt0011, sumPiEquiv exTwoSplitEquiv (![b4, b5], fun _ ↦ b6)) =
      ![0, 0, 1, 1, b4, b5, b6] := by
  ext i
  rcases i with ⟨i, hi⟩
  have h0nj : (0 : Fin 7) ∉ exOneJ := by rw [mem_exOneJ_iff']; decide
  have h1nj : (1 : Fin 7) ∉ exOneJ := by rw [mem_exOneJ_iff']; decide
  have h2nj : (2 : Fin 7) ∉ exOneJ := by rw [mem_exOneJ_iff']; decide
  have h3nj : (3 : Fin 7) ∉ exOneJ := by rw [mem_exOneJ_iff']; decide
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (exTwoSplitEquiv7_symm_not_mem _ _ h0nj).trans rfl
  · exact (exTwoSplitEquiv7_symm_not_mem _ _ h1nj).trans rfl
  · exact (exTwoSplitEquiv7_symm_not_mem _ _ h2nj).trans rfl
  · exact (exTwoSplitEquiv7_symm_not_mem _ _ h3nj).trans rfl
  · exact (exTwoSplitEquiv7_symm_mem _ _ mem_J4').trans
      (sumPiEquiv_apply_left exTwoSplitEquiv ![b4, b5] (fun _ ↦ b6) 0)
  · exact (exTwoSplitEquiv7_symm_mem _ _ mem_J5').trans
      (sumPiEquiv_apply_left exTwoSplitEquiv ![b4, b5] (fun _ ↦ b6) 1)
  · exact (exTwoSplitEquiv7_symm_mem _ _ mem_J6').trans
      (sumPiEquiv_apply_right exTwoSplitEquiv ![b4, b5] (fun _ ↦ b6) 0)

private lemma exTwoUnitary_ket_entry (a4 a5 a6 b4 b5 b6 : ZMod 2) :
    exTwoUnitary (sumPiEquiv exTwoSplitEquiv (![a4, a5], fun _ ↦ a6))
        (sumPiEquiv exTwoSplitEquiv (![b4, b5], fun _ ↦ b6)) =
      (2 * Real.sqrt 2 : ℂ)⁻¹ * (uSignInt b4 b5 b6 a4 a5 a6 : ℂ) := by
  rw [exTwoUnitary_eval]
  have ha4 : sumPiEquiv exTwoSplitEquiv (![a4, a5], fun _ ↦ a6) ⟨4, mem_J4'⟩ = a4 :=
    sumPiEquiv_apply_left exTwoSplitEquiv ![a4, a5] (fun _ ↦ a6) 0
  have ha5 : sumPiEquiv exTwoSplitEquiv (![a4, a5], fun _ ↦ a6) ⟨5, mem_J5'⟩ = a5 :=
    sumPiEquiv_apply_left exTwoSplitEquiv ![a4, a5] (fun _ ↦ a6) 1
  have ha6 : sumPiEquiv exTwoSplitEquiv (![a4, a5], fun _ ↦ a6) ⟨6, mem_J6'⟩ = a6 :=
    sumPiEquiv_apply_right exTwoSplitEquiv ![a4, a5] (fun _ ↦ a6) 0
  have hb4 : sumPiEquiv exTwoSplitEquiv (![b4, b5], fun _ ↦ b6) ⟨4, mem_J4'⟩ = b4 :=
    sumPiEquiv_apply_left exTwoSplitEquiv ![b4, b5] (fun _ ↦ b6) 0
  have hb5 : sumPiEquiv exTwoSplitEquiv (![b4, b5], fun _ ↦ b6) ⟨5, mem_J5'⟩ = b5 :=
    sumPiEquiv_apply_left exTwoSplitEquiv ![b4, b5] (fun _ ↦ b6) 1
  have hb6 : sumPiEquiv exTwoSplitEquiv (![b4, b5], fun _ ↦ b6) ⟨6, mem_J6'⟩ = b6 :=
    sumPiEquiv_apply_right exTwoSplitEquiv ![b4, b5] (fun _ ↦ b6) 0
  rw [ha4, ha5, ha6, hb4, hb5, hb6]

private lemma neg_inv_four_sqrt2_ne_pos :
    -((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 * Real.sqrt 2 : ℂ)⁻¹)) ≠
      (4 * Real.sqrt 2 : ℂ)⁻¹ := by
  rw [inv_sqrt2_mul_inv_two_sqrt2']
  intro hc
  have hne : (4 * Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hs.ne')
  have h2 : (2 : ℂ) * (4 * Real.sqrt 2 : ℂ)⁻¹ = 0 := by linear_combination -hc
  exact absurd (mul_eq_zero.mp h2) (by push Not; exact ⟨by norm_num, hne⟩)

/-- Disproof of the literal `arXiv.tex:386` formula for `|Ψ₀⟩` under `exTwoUnitary`. -/
theorem exTwo_codeword0_erratum :
    Matrix.toEuclideanLin
        ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
        exTwoWrongKet0 ≠
      exTwoHilbertSplit (exTwoPsi 0) := by
  intro heq
  let y : ↥exOneJ → ZMod 2 := sumPiEquiv exTwoSplitEquiv (![0, 0], fun _ ↦ 1)
  have hc := congrArg (fun z : EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2)) ↦
    z.ofLp (pt0011, y)) heq
  rw [exTwoWrongKet0, map_smul, map_add, toEuclideanLin_kronecker_ketTensor,
    toEuclideanLin_kronecker_ketTensor, toEuclideanLin_one_exOneA, toEuclideanLin_one_exOneA,
    toEuclideanLin_single_local, toEuclideanLin_single_local] at hc
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    ketTensor_apply, exTwoPhiA_pt0011.1, exTwoPhiA_pt0011.2, zero_mul, zero_add] at hc
  have hU : exTwoUnitary y (sumPiEquiv exTwoSplitEquiv (![0, 1], 0)) =
      -(2 * Real.sqrt 2 : ℂ)⁻¹ := by
    have hs : uSignInt 0 1 0 0 0 1 = -1 := by decide
    change exTwoUnitary (sumPiEquiv exTwoSplitEquiv (![0, 0], fun _ ↦ 1))
      (sumPiEquiv exTwoSplitEquiv (![0, 1], fun _ ↦ 0)) = _
    rw [exTwoUnitary_ket_entry, hs]; norm_num
  have hR : (exTwoHilbertSplit (exTwoPsi 0)).ofLp (pt0011, y) = (4 * Real.sqrt 2 : ℂ)⁻¹ := by
    rw [exTwoHilbertSplit, LinearIsometryEquiv.piLpCongrLeft_apply]
    change (exTwoPsi 0).ofLp (exTwoSplitEquiv7.symm (pt0011, y)) = _
    rw [show y = sumPiEquiv exTwoSplitEquiv (![0, 0], fun _ ↦ 1) from rfl,
      exTwoSplitEquiv7_symm_pt0011, exTwoPsi_apply]
    have h01 : (![0, 0, 1, 1, 0, 0, 1] : Fin 7 → ZMod 2) 0 =
        ![0, 0, 1, 1, 0, 0, 1] 1 := by decide
    have h23 : (![0, 0, 1, 1, 0, 0, 1] : Fin 7 → ZMod 2) 2 =
        ![0, 0, 1, 1, 0, 0, 1] 3 := by decide
    have hexp : ((![0, 0, 1, 1, 0, 0, 1] : Fin 7 → ZMod 2) 4 * ![0, 0, 1, 1, 0, 0, 1] 5 +
        (1 + (0 : Fin 1 → ZMod 2) 0) * ![0, 0, 1, 1, 0, 0, 1] 4 +
        (0 : Fin 1 → ZMod 2) 0 * ![0, 0, 1, 1, 0, 0, 1] 5 +
        (![0, 0, 1, 1, 0, 0, 1] 0 + ![0, 0, 1, 1, 0, 0, 1] 2 + (0 : Fin 1 → ZMod 2) 0) *
          ![0, 0, 1, 1, 0, 0, 1] 6 +
        (![0, 0, 1, 1, 0, 0, 1] 0 + ![0, 0, 1, 1, 0, 0, 1] 2) *
          (1 + (0 : Fin 1 → ZMod 2) 0)) = 0 := by decide
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h01, h23⟩ h), hexp, ZMod.val_zero, pow_zero, mul_one]
  rw [WithLp.ofLp_toLp, hU, hR] at hc
  have hc' : -((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 * Real.sqrt 2 : ℂ)⁻¹)) =
      (4 * Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← hc]; ring
  exact neg_inv_four_sqrt2_ne_pos hc'

/-- Disproof of the literal `arXiv.tex:388` formula for `|Ψ₁⟩` under `exTwoUnitary`. -/
theorem exTwo_codeword1_erratum :
    Matrix.toEuclideanLin
        ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
        exTwoWrongKet1 ≠
      exTwoHilbertSplit (exTwoPsi (fun _ ↦ 1)) := by
  intro heq
  let y : ↥exOneJ → ZMod 2 := sumPiEquiv exTwoSplitEquiv (![1, 1], fun _ ↦ 0)
  have hc := congrArg (fun z : EuclideanSpace ℂ ((↥exOneA → ZMod 2) × (↥exOneJ → ZMod 2)) ↦
    z.ofLp (pt0011, y)) heq
  rw [exTwoWrongKet1, map_smul, map_add, toEuclideanLin_kronecker_ketTensor,
    toEuclideanLin_kronecker_ketTensor, toEuclideanLin_one_exOneA, toEuclideanLin_one_exOneA,
    toEuclideanLin_single_local, toEuclideanLin_single_local] at hc
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    ketTensor_apply, exTwoPhiA_pt0011.1, exTwoPhiA_pt0011.2, zero_mul, zero_add] at hc
  have hU : exTwoUnitary y (sumPiEquiv exTwoSplitEquiv (![0, 1], fun _ ↦ 1)) =
      -(2 * Real.sqrt 2 : ℂ)⁻¹ := by
    have hs : uSignInt 0 1 1 1 1 0 = -1 := by decide
    rw [exTwoUnitary_ket_entry, hs]; norm_num
  have hR : (exTwoHilbertSplit (exTwoPsi (fun _ ↦ 1))).ofLp (pt0011, y) =
      (4 * Real.sqrt 2 : ℂ)⁻¹ := by
    rw [exTwoHilbertSplit, LinearIsometryEquiv.piLpCongrLeft_apply]
    change (exTwoPsi (fun _ ↦ 1)).ofLp (exTwoSplitEquiv7.symm (pt0011, y)) = _
    rw [show y = sumPiEquiv exTwoSplitEquiv (![1, 1], fun _ ↦ 0) from rfl,
      exTwoSplitEquiv7_symm_pt0011, exTwoPsi_apply]
    have h01 : (![0, 0, 1, 1, 1, 1, 0] : Fin 7 → ZMod 2) 0 =
        ![0, 0, 1, 1, 1, 1, 0] 1 := by decide
    have h23 : (![0, 0, 1, 1, 1, 1, 0] : Fin 7 → ZMod 2) 2 =
        ![0, 0, 1, 1, 1, 1, 0] 3 := by decide
    have hexp : ((![0, 0, 1, 1, 1, 1, 0] : Fin 7 → ZMod 2) 4 * ![0, 0, 1, 1, 1, 1, 0] 5 +
        (1 + (1 : ZMod 2)) * ![0, 0, 1, 1, 1, 1, 0] 4 +
        (1 : ZMod 2) * ![0, 0, 1, 1, 1, 1, 0] 5 +
        (![0, 0, 1, 1, 1, 1, 0] 0 + ![0, 0, 1, 1, 1, 1, 0] 2 + 1) *
          ![0, 0, 1, 1, 1, 1, 0] 6 +
        (![0, 0, 1, 1, 1, 1, 0] 0 + ![0, 0, 1, 1, 1, 1, 0] 2) * (1 + 1)) = 0 := by decide
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h01, h23⟩ h), hexp, ZMod.val_zero, pow_zero, mul_one]
  rw [WithLp.ofLp_toLp, hU, hR] at hc
  have hc' : -((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 * Real.sqrt 2 : ℂ)⁻¹)) =
      (4 * Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← hc]; ring
  exact neg_inv_four_sqrt2_ne_pos hc'

/-- Disproof of the literal `arXiv.tex:393, 398` initial state formula under `exTwoUnitary`. -/
theorem exTwo_initialState_erratum :
    Matrix.toEuclideanLin
        ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
        (exTwoGlue exTwoWrongPhiJ (EuclideanSpace.single 0 (1 : ℂ))) ≠
      exTwoHilbertSplit (exTwoPsi 0) := by
  have hglue : exTwoGlue exTwoWrongPhiJ (EuclideanSpace.single 0 (1 : ℂ)) = exTwoWrongKet0 := by
    ext ⟨xA, xJ⟩
    have h0 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (xA, xJ)) (exTwoGlue_basis 0 0 0 0)
    have h1 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (xA, xJ))
      (exTwoGlue_basis (fun _ ↦ 1) 0 1 0)
    simp only [exTwoGlue, exTwoWrongPhiJ, exTwoWrongKet0, ketTensor_smul_left, ketTensor_add_left,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.coe_fn_mk,
      Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
      WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ketTensor_apply] at h0 h1 ⊢
    rw [← h0, ← h1]
  rw [hglue]
  exact exTwo_codeword0_erratum

/-- Repaired Eq. (14a) (`arXiv.tex:386` with `|100⟩` in place of `|010⟩`). -/
theorem exTwo_codeword0_repaired :
    Matrix.toEuclideanLin
        ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
        exTwoRepairedKet0 =
      exTwoHilbertSplit (exTwoPsi 0) := by
  have hglue : exTwoGlue exTwoInitialState (EuclideanSpace.single 0 (1 : ℂ)) =
      exTwoRepairedKet0 := by
    ext ⟨xA, xJ⟩
    have h0 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (xA, xJ)) (exTwoGlue_basis 0 0 0 0)
    have h1 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (xA, xJ))
      (exTwoGlue_basis (fun _ ↦ 1) 1 0 0)
    simp only [exTwoGlue, exTwoInitialState_def, exTwoRepairedKet0, ketTensor_smul_left,
      ketTensor_add_left, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
      Equiv.coe_fn_mk, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
      Equiv.prodAssoc_symm_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, ketTensor_apply] at h0 h1 ⊢
    rw [← h0, ← h1]
  rw [← hglue]
  exact (exTwo_eq13_basis 0).symm

/-- Repaired Eq. (14b) (`arXiv.tex:388` with `|101⟩` in place of `|011⟩`). -/
theorem exTwo_codeword1_repaired :
    Matrix.toEuclideanLin
        ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
        exTwoRepairedKet1 =
      exTwoHilbertSplit (exTwoPsi (fun _ ↦ 1)) := by
  have hglue : exTwoGlue exTwoInitialState (EuclideanSpace.single (fun _ ↦ 1) (1 : ℂ)) =
      exTwoRepairedKet1 := by
    ext ⟨xA, xJ⟩
    have h0 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (xA, xJ))
      (exTwoGlue_basis 0 0 0 (fun _ ↦ 1))
    have h1 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (xA, xJ))
      (exTwoGlue_basis (fun _ ↦ 1) 1 0 (fun _ ↦ 1))
    simp only [exTwoGlue, exTwoInitialState_def, exTwoRepairedKet1, ketTensor_smul_left,
      ketTensor_add_left, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
      Equiv.coe_fn_mk, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
      Equiv.prodAssoc_symm_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, ketTensor_apply] at h0 h1 ⊢
    rw [← h0, ← h1]
  rw [← hglue]
  exact (exTwo_eq13_basis (fun _ ↦ 1)).symm

/-- Repaired Eq. (12)–(13) (`arXiv.tex:393, 398` with `|10⟩` in place of `|01⟩`). -/
theorem exTwo_initialState_repaired :
    Matrix.toEuclideanLin
        ((1 : Matrix (↥exOneA → ZMod 2) (↥exOneA → ZMod 2) ℂ) ⊗ₖ exTwoUnitary)
        (exTwoGlue exTwoInitialState (EuclideanSpace.single 0 (1 : ℂ))) =
      exTwoHilbertSplit (exTwoPsi 0) :=
  (exTwo_eq13_basis 0).symm

end ErratumLines386_388_393

end Papers.arxiv_2502_06247
