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

public import Papers.arxiv_2502_06247.ExampleOne
public import Papers.arxiv_2502_06247.UnitaryAdvanceSharing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Example 2 (Part 1): Character, Shortened/Restricted Bases, Codewords, and Encoder

This module formalizes the first part of Example 2 (`ex_stabilizer`, `arXiv.tex:312-359`) for the
seven-qubit binary stabilizer code $S$ of Example 1 with character $\chi$ sending $M_5 \mapsto -1$
and $M_1, M_2, M_3, M_4, M_6 \mapsto 1$. It proves that $\overline{J} = \{1, 2, 3, 4\}$
(zero-indexed `{0, 1, 2, 3}`) is forbidden yet not EAQECC advance shareable, constructs the
explicit shortened basis $\{|\varphi_{\overline{J}}(u)\rangle\}$, restricted basis
$\{|\phi_J(u, v)\rangle\}$, explicit codewords $\{|\Psi_v\rangle\}$, and isometric stabilizer
encoder. See `ExampleTwoUnitary.lean` for $U_J$, $|\Phi_J\rangle$, Eq. (13), unitary advance
shareability, and the `arXiv.tex:386, 388, 393` errata.

## Main declarations

- `Papers.arxiv_2502_06247.exTwoChi`, `Papers.arxiv_2502_06247.exTwo_isCompatibleChar`,
  `Papers.arxiv_2502_06247.exTwo_isQualifiedSet`,
  `Papers.arxiv_2502_06247.exTwo_isForbiddenSet`,
  `Papers.arxiv_2502_06247.exTwo_not_isEaqeccAdvanceShareable`: compatible character sending
  $M_5 \mapsto -1$ and access structure on $J = \{4, 5, 6\}$, $A = \{0, 1, 2, 3\}$.
- `Papers.arxiv_2502_06247.exTwoPhiBar`, `Papers.arxiv_2502_06247.exTwoPhiBasis`,
  `Papers.arxiv_2502_06247.exTwoPhiJ`, `Papers.arxiv_2502_06247.exTwoPsi`,
  `Papers.arxiv_2502_06247.exTwoEncoder`, `Papers.arxiv_2502_06247.exTwo_isStabilizerEncoder`:
  explicit shortened/restricted orthonormal bases, basis codewords, and stabilizer encoder.

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Section 4, Example 2
  (`arXiv.tex:312-359`).

## Formalization Notes

None in this module (see `ExampleTwoUnitary.lean` for the `arXiv.tex:386, 388, 393` qubit-ordering
errata).
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix QuantumInformation
open scoped BigOperators Kronecker

section PrivateHelpers

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private lemma negOne_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 + 1 : ZMod 2) = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl,
      show (0 : ZMod 2).val = 0 from rfl]

private lemma inv_sqrt2_mul_star :
    ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [hstar, ← mul_inv, hsq]

private lemma inv_two_sqrt2_mul_star :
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

private lemma inv_sqrt2_mul_inv_two_sqrt2 :
    (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 * Real.sqrt 2 : ℂ)⁻¹) =
      (4 * Real.sqrt 2 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  calc (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 * Real.sqrt 2 : ℂ)⁻¹)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ))⁻¹ := by
        rw [← mul_inv, ← mul_inv, mul_assoc]
    _ = (4 * Real.sqrt 2 : ℂ)⁻¹ := by
        rw [hsq, show (2 : ℂ) * (2 * Real.sqrt 2) = 4 * Real.sqrt 2 by ring]

private lemma mem_exOneJ_iff (j : Fin 7) : j ∈ exOneJ ↔ j = 4 ∨ j = 5 ∨ j = 6 := by
  rw [exOneJ_def]; simp [Finset.mem_insert, Finset.mem_singleton]

private lemma mem_exOneA_iff (j : Fin 7) :
    j ∈ exOneA ↔ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rw [exOneA_def]; simp [Finset.mem_insert, Finset.mem_singleton]

private lemma mem_exOneJCompl_iff (j : Fin 7) :
    j ∈ exOneJᶜ ↔ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rw [← exOneA_eq_compl, mem_exOneA_iff]

private lemma mem_J4 : (4 : Fin 7) ∈ exOneJ := (mem_exOneJ_iff 4).mpr (Or.inl rfl)
private lemma mem_J5 : (5 : Fin 7) ∈ exOneJ := (mem_exOneJ_iff 5).mpr (Or.inr (Or.inl rfl))
private lemma mem_J6 : (6 : Fin 7) ∈ exOneJ := (mem_exOneJ_iff 6).mpr (Or.inr (Or.inr rfl))

private lemma mem_Jc0 : (0 : Fin 7) ∈ exOneJᶜ := (mem_exOneJCompl_iff 0).mpr (Or.inl rfl)
private lemma mem_Jc1 : (1 : Fin 7) ∈ exOneJᶜ :=
  (mem_exOneJCompl_iff 1).mpr (Or.inr (Or.inl rfl))
private lemma mem_Jc2 : (2 : Fin 7) ∈ exOneJᶜ :=
  (mem_exOneJCompl_iff 2).mpr (Or.inr (Or.inr (Or.inl rfl)))
private lemma mem_Jc3 : (3 : Fin 7) ∈ exOneJᶜ :=
  (mem_exOneJCompl_iff 3).mpr (Or.inr (Or.inr (Or.inr rfl)))

private lemma mem_A0 : (0 : Fin 7) ∈ exOneA := (mem_exOneA_iff 0).mpr (Or.inl rfl)
private lemma mem_A1 : (1 : Fin 7) ∈ exOneA := (mem_exOneA_iff 1).mpr (Or.inr (Or.inl rfl))
private lemma mem_A2 : (2 : Fin 7) ∈ exOneA :=
  (mem_exOneA_iff 2).mpr (Or.inr (Or.inr (Or.inl rfl)))
private lemma mem_A3 : (3 : Fin 7) ∈ exOneA :=
  (mem_exOneA_iff 3).mpr (Or.inr (Or.inr (Or.inr rfl)))

private lemma pauliWord_toEuclideanLin_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b : κ → ZMod 2) (ψ : EuclideanSpace ℂ (κ → ZMod 2)) (y : κ → ZMod 2) :
    (Matrix.toEuclideanLin (pauliWord 2 (-1) a b) ψ).ofLp y =
      (-1 : ℂ) ^ (b ⬝ᵥ (y + a)).val * ψ.ofLp (y + a) := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, pauliWord_apply, singlePauli_apply]
  have hya : ∀ x : κ → ZMod 2, (∀ j : κ, y j = x j + a j) ↔ x = y + a := fun x ↦ by
    constructor
    · intro h; ext j
      calc x j = x j + (a j + a j) := by rw [zmod2_add_self, add_zero]
        _ = (x j + a j) + a j := (add_assoc _ _ _).symm
        _ = y j + a j := by rw [h j]
    · rintro rfl j
      calc y j = y j + (a j + a j) := by rw [zmod2_add_self, add_zero]
        _ = (y j + a j) + a j := (add_assoc _ _ _).symm
  rw [Finset.sum_eq_single (y + a)]
  · have hcond : ∀ j : κ, y j = (y + a) j + a j := fun j ↦ (hya (y + a)).mpr rfl j
    simp only [hcond, ↓reduceIte]
    congr 1
    have hp : ∀ s : Finset κ,
        (∏ j ∈ s, (-1 : ℂ) ^ ((b j).val * (y j + a j).val)) =
          (-1 : ℂ) ^ (∑ j ∈ s, b j * (y j + a j)).val := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, ih]
        have hmul : (b j).val * (y j + a j).val =
            2 * (((b j).val * (y j + a j).val) / 2) + (b j * (y j + a j)).val := by
          rw [ZMod.val_mul, Nat.div_add_mod]
        have hpow1 : (-1 : ℂ) ^ ((b j).val * (y j + a j).val) =
            (-1 : ℂ) ^ (b j * (y j + a j)).val := by
          rw [hmul, pow_add, pow_mul]; norm_num
        rw [hpow1, negOne_pow_val_add]
    exact hp Finset.univ
  · intro x _ hx
    obtain ⟨j, hj⟩ := not_forall.mp (fun h ↦ hx ((hya x).mp h))
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end PrivateHelpers

section CharacterAndAccessStructure

/-- Compatible character on `exOneS` sending `M₅ ↦ -1` and `M₁, M₂, M₃, M₄, M₆ ↦ 1`. -/
noncomputable def exTwoChi : exOneS →* ℂˣ where
  toFun g :=
    (-1 : ℂˣ) ^
      ((pauliToSymplectic negOne_isPrimitiveRoot g.1).1 5 +
        (pauliToSymplectic negOne_isPrimitiveRoot g.1).1 6).val
  map_one' := by simp
  map_mul' g h := by
    apply Units.ext
    simp only [Subgroup.coe_mul, pauliToSymplectic_mul, Prod.fst_add, Pi.add_apply,
      Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hadd :
        ((pauliToSymplectic negOne_isPrimitiveRoot g.1).1 5 +
            (pauliToSymplectic negOne_isPrimitiveRoot h.1).1 5) +
          ((pauliToSymplectic negOne_isPrimitiveRoot g.1).1 6 +
            (pauliToSymplectic negOne_isPrimitiveRoot h.1).1 6) =
          ((pauliToSymplectic negOne_isPrimitiveRoot g.1).1 5 +
            (pauliToSymplectic negOne_isPrimitiveRoot g.1).1 6) +
          ((pauliToSymplectic negOne_isPrimitiveRoot h.1).1 5 +
            (pauliToSymplectic negOne_isPrimitiveRoot h.1).1 6) := by
      ring
    rw [hadd, negOne_pow_val_add]

/-- Definitional expansion of `exTwoChi`. -/
theorem exTwoChi_def (g : exOneS) :
    exTwoChi g =
      (-1 : ℂˣ) ^
        ((pauliToSymplectic negOne_isPrimitiveRoot g.1).1 5 +
          (pauliToSymplectic negOne_isPrimitiveRoot g.1).1 6).val := by
  rfl

/-- Evaluation of `exTwoChi` on the six stabilizer generators (`M₅ ↦ -1`, others `↦ 1`). -/
@[simp]
theorem exTwoChi_gen (i : Fin 6) :
    exTwoChi ⟨exOneGen i, exOneGen_mem_exOneS i⟩ = if i = 4 then (-1 : ℂˣ) else 1 := by
  rw [exTwoChi_def, pauliToSymplectic_exOneGen]
  have h0v : (0 : ZMod 2).val = 0 := rfl
  have h1v : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  fin_cases i <;> apply Units.ext <;> simp [h0v, h1v, h11]

private lemma eq_one_of_mem_exOneS_of_pauliToSymplectic_eq_zero
    {g : pauliGroup 2 (-1) negOne_isPrimitiveRoot (Fin 7)} (hg : g ∈ exOneS)
    (hsym : pauliToSymplectic negOne_isPrimitiveRoot g = 0) : g = 1 := by
  obtain ⟨i, hi⟩ := (pauliToSymplectic_eq_zero_iff negOne_isPrimitiveRoot).mp hsym
  have h1 := (isCompatibleChar_def exOneS 1).mp exOne_isCompatibleChar_trivial ⟨g, hg⟩ i hi
  rcases zmod2_eq_zero_or_one i with rfl | rfl
  · rw [hi, pauliScalar_zero]
  · simp [show (1 : ZMod 2).val = 1 from rfl] at h1
    norm_num at h1

/-- `exTwoChi` is compatible with central scalars on `exOneS`. -/
theorem exTwo_isCompatibleChar : IsCompatibleChar exOneS exTwoChi := by
  rw [isCompatibleChar_def]
  intro g i hg
  have h1 := (isCompatibleChar_def exOneS 1).mp exOne_isCompatibleChar_trivial g i hg
  rcases zmod2_eq_zero_or_one i with rfl | rfl
  · have hg1 : g = 1 := Subtype.ext (by rw [hg, pauliScalar_zero]; rfl)
    rw [hg1, map_one]
    simp [show (0 : ZMod 2).val = 0 from rfl]
  · simp [show (1 : ZMod 2).val = 1 from rfl] at h1
    norm_num at h1

/-- `exOneJ = {4, 5, 6}` is a qualified set for `(exOneS, exTwoChi)`. -/
theorem exTwo_isQualifiedSet : IsQualifiedSet exOneS exTwoChi exOneJ :=
  exOne_isQualifiedSet exTwo_isCompatibleChar

/-- `exOneA = {0, 1, 2, 3}` is a forbidden set for `(exOneS, exTwoChi)`. -/
theorem exTwo_isForbiddenSet : IsForbiddenSet exOneS exTwoChi exOneA :=
  exOne_isForbiddenSet exTwo_isCompatibleChar

/-- `exOneA` is not advance shareable in the EAQECC scheme under `(exOneS, exTwoChi)`. -/
theorem exTwo_not_isEaqeccAdvanceShareable :
    ¬ IsEaqeccAdvanceShareable exOneS exTwoChi exOneA :=
  exOne_not_isEaqeccAdvanceShareable

end CharacterAndAccessStructure

section ShortenedAndRestrictedBases

/-- Explicit shortened basis vectors `|φ_{Jᶜ}(0)⟩, |φ_{Jᶜ}(1)⟩` of `arXiv.tex:341-342`. -/
noncomputable def exTwoPhiBar (u : Fin 1 → ZMod 2) :
    EuclideanSpace ℂ (↥exOneJᶜ → ZMod 2) :=
  WithLp.toLp 2 fun x ↦
    let b := (subsystemSplit (ZMod 2) exOneJ).symm (x, 0)
    if b 0 = b 1 ∧ b 2 = b 3 ∧ (b 0 = b 2 ↔ u 0 = 0) then (Real.sqrt 2 : ℂ)⁻¹ else 0

/-- Definitional expansion of `exTwoPhiBar`. -/
theorem exTwoPhiBar_def :
    exTwoPhiBar = fun u : Fin 1 → ZMod 2 ↦
      WithLp.toLp 2 fun x : ↥exOneJᶜ → ZMod 2 ↦
        let b := (subsystemSplit (ZMod 2) exOneJ).symm (x, 0)
        if b 0 = b 1 ∧ b 2 = b 3 ∧ (b 0 = b 2 ↔ u 0 = 0) then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rfl

/-- Coordinatewise evaluation of `exTwoPhiBar`. -/
@[simp, grind =]
theorem exTwoPhiBar_apply (u : Fin 1 → ZMod 2) (x : ↥exOneJᶜ → ZMod 2) :
    (exTwoPhiBar u).ofLp x =
      let b := (subsystemSplit (ZMod 2) exOneJ).symm (x, 0)
      if b 0 = b 1 ∧ b 2 = b 3 ∧ (b 0 = b 2 ↔ u 0 = 0) then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rfl

private def exOneJComplIdx : Fin 4 ≃ ↥exOneJᶜ where
  toFun k :=
    if k = 0 then ⟨0, mem_Jc0⟩ else if k = 1 then ⟨1, mem_Jc1⟩
    else if k = 2 then ⟨2, mem_Jc2⟩ else ⟨3, mem_Jc3⟩
  invFun j := if j.1 = 0 then 0 else if j.1 = 1 then 1 else if j.1 = 2 then 2 else 3
  left_inv k := by fin_cases k <;> rfl
  right_inv j := by
    rcases j with ⟨j, hj⟩
    rcases (mem_exOneJCompl_iff j).mp hj with rfl | rfl | rfl | rfl <;> rfl

private lemma exTwoPhiBar_eval (u : Fin 1 → ZMod 2) (x : ↥exOneJᶜ → ZMod 2) :
    (exTwoPhiBar u).ofLp x =
      if x ⟨0, mem_Jc0⟩ = x ⟨1, mem_Jc1⟩ ∧ x ⟨2, mem_Jc2⟩ = x ⟨3, mem_Jc3⟩ ∧
          (x ⟨0, mem_Jc0⟩ = x ⟨2, mem_Jc2⟩ ↔ u 0 = 0) then
        (Real.sqrt 2 : ℂ)⁻¹
      else 0 := by
  have h0 : (subsystemSplit (ZMod 2) exOneJ).symm (x, 0) 0 = x ⟨0, mem_Jc0⟩ :=
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc0)
  have h1 : (subsystemSplit (ZMod 2) exOneJ).symm (x, 0) 1 = x ⟨1, mem_Jc1⟩ :=
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc1)
  have h2 : (subsystemSplit (ZMod 2) exOneJ).symm (x, 0) 2 = x ⟨2, mem_Jc2⟩ :=
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc2)
  have h3 : (subsystemSplit (ZMod 2) exOneJ).symm (x, 0) 3 = x ⟨3, mem_Jc3⟩ :=
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc3)
  simp only [exTwoPhiBar_apply, h0, h1, h2, h3]

private def phiBarBit (u₀ b0 b1 b2 b3 : ZMod 2) : ℤ :=
  if b0 = b1 ∧ b2 = b3 ∧ (b0 = b2 ↔ u₀ = 0) then 1 else 0

private lemma phiBarBit_dot (u₁ u₂ : ZMod 2) :
    (∑ f : Fin 4 → ZMod 2,
        phiBarBit u₂ (f 0) (f 1) (f 2) (f 3) * phiBarBit u₁ (f 0) (f 1) (f 2) (f 3)) =
      if u₁ = u₂ then 2 else 0 := by
  revert u₁ u₂; decide

/-- `exTwoPhiBar` is an orthonormal pair in `EuclideanSpace ℂ (↥exOneJᶜ → ZMod 2)`. -/
theorem orthonormal_exTwoPhiBar : Orthonormal ℂ exTwoPhiBar := by
  rw [orthonormal_iff_ite]
  intro u₁ u₂
  let eFin4 : (Fin 4 → ZMod 2) ≃ (↥exOneJᶜ → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2) exOneJComplIdx
  have hsum :
      @inner ℂ _ _ (exTwoPhiBar u₁) (exTwoPhiBar u₂) =
        ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) *
          ((∑ f : Fin 4 → ZMod 2,
            phiBarBit (u₂ 0) (f 0) (f 1) (f 2) (f 3) *
              phiBarBit (u₁ 0) (f 0) (f 1) (f 2) (f 3) : ℤ) : ℂ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    rw [← eFin4.sum_comp]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hpt (u : Fin 1 → ZMod 2) :
        (exTwoPhiBar u).ofLp (eFin4 f) =
          (Real.sqrt 2 : ℂ)⁻¹ * (phiBarBit (u 0) (f 0) (f 1) (f 2) (f 3) : ℂ) := by
      rw [exTwoPhiBar_eval]
      have hk (k : Fin 4) : eFin4 f (exOneJComplIdx k) = f k := by simp [eFin4]
      change (if eFin4 f (exOneJComplIdx 0) = eFin4 f (exOneJComplIdx 1) ∧
            eFin4 f (exOneJComplIdx 2) = eFin4 f (exOneJComplIdx 3) ∧
            (eFin4 f (exOneJComplIdx 0) = eFin4 f (exOneJComplIdx 2) ↔ u 0 = 0)
          then (Real.sqrt 2 : ℂ)⁻¹ else 0) = _
      simp only [hk, phiBarBit]
      split_ifs <;> simp
    rw [hpt u₂, hpt u₁, star_mul, star_intCast]
    ring
  rw [hsum, inv_sqrt2_mul_star, phiBarBit_dot]
  have heqv : u₁ = u₂ ↔ u₁ 0 = u₂ 0 :=
    ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  by_cases hu : u₁ = u₂
  · simp [hu]
  · simp [hu, mt heqv.mpr hu]

private lemma exTwo_shortened_J_elem (g₀ : shortenedStabilizer exOneS exOneJ) :
    ∃ c0 c1 c2 : ZMod 2,
      pauliEmbedSet negOne_isPrimitiveRoot exOneJᶜ g₀.1 =
        exOneGen 0 ^ c0.val * exOneGen 1 ^ c1.val * exOneGen 2 ^ c2.val := by
  have hgS : pauliEmbedSet negOne_isPrimitiveRoot exOneJᶜ g₀.1 ∈ exOneS :=
    mem_shortenedStabilizer_iff.mp g₀.2
  have hcode : pauliToSymplectic negOne_isPrimitiveRoot
      (pauliEmbedSet negOne_isPrimitiveRoot exOneJᶜ g₀.1) ∈
      Submodule.span (ZMod 2) (Set.range exOneVec) := by
    rw [← exOne_stabilizerCode_eq, mem_stabilizerCode_iff]; exact ⟨_, hgS, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hcode
  obtain ⟨c, hc⟩ := hcode
  have hvan : ∀ j ∈ exOneJ,
      (∑ i : Fin 6, c i • exOneVec i).1 j = 0 ∧
        (∑ i : Fin 6, c i • exOneVec i).2 j = 0 := fun j hj ↦ by
    have hjc : j ∉ exOneJᶜ := by simpa using hj
    have hps := pauliToSymplectic_pauliEmbedSet negOne_isPrimitiveRoot exOneJᶜ g₀.1
    rw [← hc] at hps
    exact ⟨by simpa [hjc] using congrFun (congrArg Prod.fst hps) j,
      by simpa [hjc] using congrFun (congrArg Prod.snd hps) j⟩
  have hx4 : c 3 = 0 := by
    have h := (hvan 4 mem_J4).1
    rw [Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_six] at h
    simpa using h
  have hz4 : c 4 + c 5 = 0 := by
    have h := (hvan 4 mem_J4).2
    rw [Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_six] at h
    simpa using h
  have hz6 : c 3 + c 4 = 0 := by
    have h := (hvan 6 mem_J6).2
    rw [Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_six] at h
    simpa using h
  have hc4 : c 4 = 0 := by simpa [hx4] using hz6
  have hc5 : c 5 = 0 := by simpa [hc4] using hz4
  let g' := exOneGen 0 ^ (c 0).val * exOneGen 1 ^ (c 1).val * exOneGen 2 ^ (c 2).val
  have hg'S : g' ∈ exOneS :=
    exOneS.mul_mem (exOneS.mul_mem (exOneS.pow_mem (exOneGen_mem_exOneS 0) _)
      (exOneS.pow_mem (exOneGen_mem_exOneS 1) _))
      (exOneS.pow_mem (exOneGen_mem_exOneS 2) _)
  have hsym' : pauliToSymplectic negOne_isPrimitiveRoot g' = ∑ i : Fin 6, c i • exOneVec i := by
    simp only [g', pauliToSymplectic_mul, pauliToSymplectic_pow, ZMod.natCast_zmod_val,
      pauliToSymplectic_exOneGen, Fin.sum_univ_six, hx4, hc4, hc5, zero_smul, add_zero]
  have hdiff : pauliEmbedSet negOne_isPrimitiveRoot exOneJᶜ g₀.1 * g'⁻¹ = 1 := by
    apply eq_one_of_mem_exOneS_of_pauliToSymplectic_eq_zero
      (exOneS.mul_mem hgS (exOneS.inv_mem hg'S))
    rw [pauliToSymplectic_mul, pauliToSymplectic_inv, hsym', hc, add_neg_cancel]
  exact ⟨c 0, c 1, c 2, mul_inv_eq_one.mp hdiff⟩

private noncomputable def exTwoShortGen (k : Fin 3) :
    pauliGroup 2 (-1) negOne_isPrimitiveRoot ↥exOneJᶜ :=
  match k with
  | 0 => pauliGroupElem negOne_isPrimitiveRoot 0 (fun _ ↦ 1) 0
  | 1 => pauliGroupElem negOne_isPrimitiveRoot 0 0 (fun j ↦ if j.1 < 2 then 1 else 0)
  | 2 => pauliGroupElem negOne_isPrimitiveRoot 0 0 (fun j ↦ if j.1 < 2 then 0 else 1)

private lemma pauliEmbedSet_exTwoShortGen (k : Fin 3) :
    pauliEmbedSet negOne_isPrimitiveRoot exOneJᶜ (exTwoShortGen k) =
      exOneGen ⟨k.1, Nat.lt_trans k.2 (by decide)⟩ := by
  rw [exOneGen_def]
  fin_cases k <;>
  · simp only [exTwoShortGen, pauliEmbedSet_apply_pauliGroupElem]
    congr 1 <;> funext x <;> fin_cases x <;>
      simp [mem_exOneJ_iff]

private lemma exTwoShortGen_eigen (u : Fin 1 → ZMod 2) (k : Fin 3) :
    Matrix.toEuclideanLin (pauliMat (exTwoShortGen k)) (exTwoPhiBar u) = exTwoPhiBar u := by
  ext y
  rw [show pauliMat (exTwoShortGen k) = _ from rfl]
  fin_cases k
  · simp only [exTwoShortGen, pauliMat_pauliGroupElem, ZMod.val_zero, pow_zero, one_smul]
    rw [pauliWord_toEuclideanLin_apply, zero_dotProduct, ZMod.val_zero, pow_zero, one_mul,
      exTwoPhiBar_eval, exTwoPhiBar_eval]
    simp
  · simp only [exTwoShortGen, pauliMat_pauliGroupElem, ZMod.val_zero, pow_zero, one_smul]
    rw [pauliWord_toEuclideanLin_apply, add_zero]
    by_cases hy : y ⟨0, mem_Jc0⟩ = y ⟨1, mem_Jc1⟩ ∧ y ⟨2, mem_Jc2⟩ = y ⟨3, mem_Jc3⟩ ∧
        (y ⟨0, mem_Jc0⟩ = y ⟨2, mem_Jc2⟩ ↔ u 0 = 0)
    · have hdot : (fun j : ↥exOneJᶜ ↦ if j.1 < 2 then (1 : ZMod 2) else 0) ⬝ᵥ y = 0 := by
        simp only [dotProduct]
        rw [← exOneJComplIdx.sum_comp, Fin.sum_univ_four]
        simp [exOneJComplIdx, hy.1, zmod2_add_self]
      rw [hdot, ZMod.val_zero, pow_zero, one_mul]
    · rw [exTwoPhiBar_eval, ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero]
  · simp only [exTwoShortGen, pauliMat_pauliGroupElem, ZMod.val_zero, pow_zero, one_smul]
    rw [pauliWord_toEuclideanLin_apply, add_zero]
    by_cases hy : y ⟨0, mem_Jc0⟩ = y ⟨1, mem_Jc1⟩ ∧ y ⟨2, mem_Jc2⟩ = y ⟨3, mem_Jc3⟩ ∧
        (y ⟨0, mem_Jc0⟩ = y ⟨2, mem_Jc2⟩ ↔ u 0 = 0)
    · have hdot : (fun j : ↥exOneJᶜ ↦ if j.1 < 2 then (0 : ZMod 2) else 1) ⬝ᵥ y = 0 := by
        simp only [dotProduct]
        rw [← exOneJComplIdx.sum_comp, Fin.sum_univ_four]
        simp [exOneJComplIdx, hy.2.1, zmod2_add_self]
      rw [hdot, ZMod.val_zero, pow_zero, one_mul]
    · rw [exTwoPhiBar_eval, ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero]

/-- Every `exTwoPhiBar u` lies in the shortened stabilizer codespace `Q(S_{(s)}^{(J)}, χ)`. -/
theorem exTwoPhiBar_mem_shortened (u : Fin 1 → ZMod 2) :
    exTwoPhiBar u ∈
      stabilizerCodespace (shortenedStabilizer exOneS exOneJ)
        (shortenedChar exOneS exTwoChi exOneJ) := by
  rw [mem_stabilizerCodespace_iff]
  intro g₀
  obtain ⟨c0, c1, c2, hg⟩ := exTwo_shortened_J_elem g₀
  have hchar : (shortenedChar exOneS exTwoChi exOneJ g₀ : ℂ) = 1 := by
    rw [shortenedChar_apply]
    have hsub : (⟨pauliEmbedSet negOne_isPrimitiveRoot exOneJᶜ g₀.1,
        mem_shortenedStabilizer_iff.mp g₀.2⟩ : exOneS) =
        ⟨exOneGen 0, exOneGen_mem_exOneS 0⟩ ^ c0.val *
          ⟨exOneGen 1, exOneGen_mem_exOneS 1⟩ ^ c1.val *
          ⟨exOneGen 2, exOneGen_mem_exOneS 2⟩ ^ c2.val :=
      Subtype.ext hg
    rw [hsub, map_mul, map_mul, map_pow, map_pow, map_pow, exTwoChi_gen, exTwoChi_gen,
      exTwoChi_gen]
    simp
  have hg₀_eq : g₀.1 =
      exTwoShortGen 0 ^ c0.val * exTwoShortGen 1 ^ c1.val * exTwoShortGen 2 ^ c2.val := by
    apply pauliEmbedSet_injective negOne_isPrimitiveRoot exOneJᶜ
    rw [hg, map_mul, map_mul, map_pow, map_pow, map_pow, pauliEmbedSet_exTwoShortGen 0,
      pauliEmbedSet_exTwoShortGen 1, pauliEmbedSet_exTwoShortGen 2]
    rfl
  have hpow (k : Fin 3) (c : ZMod 2) :
      Matrix.toEuclideanLin (pauliMat (exTwoShortGen k ^ c.val)) (exTwoPhiBar u) =
        exTwoPhiBar u := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [ZMod.val_zero, pow_zero, pauliMat_one, Matrix.toLpLin_one]; rfl
    · rw [ZMod.val_one, pow_one]; exact exTwoShortGen_eigen u k
  rw [hchar, one_smul, hg₀_eq, pauliMat_mul, pauliMat_mul, Matrix.toLpLin_mul,
    Matrix.toLpLin_mul, LinearMap.comp_apply, LinearMap.comp_apply, hpow 2 c2, hpow 1 c1,
    hpow 0 c0]

/-- Explicit orthonormal basis `{|φ_{Jᶜ}(0)⟩, |φ_{Jᶜ}(1)⟩}` of `Q(S_{(s)}^{(J)}, exTwoChi)`. -/
noncomputable def exTwoPhiBasis :
    OrthonormalBasis (Fin 1 → ZMod 2) ℂ
      (stabilizerCodespace (shortenedStabilizer exOneS exOneJ)
        (shortenedChar exOneS exTwoChi exOneJ)) :=
  let v : (Fin 1 → ZMod 2) →
      stabilizerCodespace (shortenedStabilizer exOneS exOneJ)
        (shortenedChar exOneS exTwoChi exOneJ) :=
    fun u ↦ ⟨exTwoPhiBar u, exTwoPhiBar_mem_shortened u⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro u₁ u₂
    simpa [v] using (orthonormal_iff_ite.mp orthonormal_exTwoPhiBar) u₁ u₂
  have hcard : Fintype.card (Fin 1 → ZMod 2) =
      Module.finrank ℂ (stabilizerCodespace (shortenedStabilizer exOneS exOneJ)
        (shortenedChar exOneS exTwoChi exOneJ)) := by
    rw [exOne_shortened_codespace_dim_eq_two exTwo_isCompatibleChar, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin]
    norm_num
  (basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard).toOrthonormalBasis (by
    change Orthonormal ℂ
      (⇑(basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard))
    simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hv)

/-- Applying `exTwoPhiBasis` recovers `exTwoPhiBar`. -/
@[simp]
theorem exTwoPhiBasis_apply (u : Fin 1 → ZMod 2) :
    (exTwoPhiBasis u : EuclideanSpace ℂ (↥exOneJᶜ → ZMod 2)) = exTwoPhiBar u := by
  dsimp only [exTwoPhiBasis]
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

private def phiJExp (u v b4 b5 b6 : ZMod 2) : ZMod 2 :=
  b4 * b5 + (1 + v) * b4 + v * b5 + (u + v) * b6 + u * (1 + v)

private def phiJSignInt (u v b4 b5 b6 : ZMod 2) : ℤ :=
  if phiJExp u v b4 b5 b6 = 0 then 1 else -1

private lemma negOne_pow_val_eq_sign (e : ZMod 2) :
    (-1 : ℂ) ^ e.val = ((if e = 0 then (1 : ℤ) else -1) : ℂ) := by
  rcases zmod2_eq_zero_or_one e with rfl | rfl <;>
    simp [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

/-- Explicit orthonormal basis vectors `|ϕ_J(u, v)⟩` on `↥exOneJ → ZMod 2` (`arXiv.tex:346-353`). -/
noncomputable def exTwoPhiJ (uv : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) :
    EuclideanSpace ℂ (↥exOneJ → ZMod 2) :=
  WithLp.toLp 2 fun y ↦
    let b := (subsystemSplit (ZMod 2) exOneJ).symm (0, y)
    (2 * Real.sqrt 2 : ℂ)⁻¹ *
      (-1 : ℂ) ^ (b 4 * b 5 + (1 + uv.2 0) * b 4 + uv.2 0 * b 5 +
        (uv.1 0 + uv.2 0) * b 6 + uv.1 0 * (1 + uv.2 0)).val

/-- Definitional expansion of `exTwoPhiJ`. -/
theorem exTwoPhiJ_def :
    exTwoPhiJ = fun uv : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) ↦
      WithLp.toLp 2 fun y : ↥exOneJ → ZMod 2 ↦
        let b := (subsystemSplit (ZMod 2) exOneJ).symm (0, y)
        (2 * Real.sqrt 2 : ℂ)⁻¹ *
          (-1 : ℂ) ^ (b 4 * b 5 + (1 + uv.2 0) * b 4 + uv.2 0 * b 5 +
            (uv.1 0 + uv.2 0) * b 6 + uv.1 0 * (1 + uv.2 0)).val := by
  rfl

/-- Coordinatewise evaluation of `exTwoPhiJ`. -/
@[simp, grind =]
theorem exTwoPhiJ_apply (uv : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) (y : ↥exOneJ → ZMod 2) :
    (exTwoPhiJ uv).ofLp y =
      let b := (subsystemSplit (ZMod 2) exOneJ).symm (0, y)
      (2 * Real.sqrt 2 : ℂ)⁻¹ *
        (-1 : ℂ) ^ (b 4 * b 5 + (1 + uv.2 0) * b 4 + uv.2 0 * b 5 +
          (uv.1 0 + uv.2 0) * b 6 + uv.1 0 * (1 + uv.2 0)).val := by
  rfl

private def exOneJIdx : Fin 3 ≃ ↥exOneJ where
  toFun k := if k = 0 then ⟨4, mem_J4⟩ else if k = 1 then ⟨5, mem_J5⟩ else ⟨6, mem_J6⟩
  invFun j := if j.1 = 4 then 0 else if j.1 = 5 then 1 else 2
  left_inv k := by fin_cases k <;> rfl
  right_inv j := by
    rcases j with ⟨j, hj⟩
    rcases (mem_exOneJ_iff j).mp hj with rfl | rfl | rfl <;> rfl

private lemma exTwoPhiJ_eval (uv : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) (y : ↥exOneJ → ZMod 2) :
    (exTwoPhiJ uv).ofLp y =
      (2 * Real.sqrt 2 : ℂ)⁻¹ *
        (phiJSignInt (uv.1 0) (uv.2 0) (y ⟨4, mem_J4⟩) (y ⟨5, mem_J5⟩) (y ⟨6, mem_J6⟩) : ℂ) := by
  have h4 : (subsystemSplit (ZMod 2) exOneJ).symm (0, y) 4 = y ⟨4, mem_J4⟩ :=
    subsystemSplit_symm_of_mem _ _ _ mem_J4
  have h5 : (subsystemSplit (ZMod 2) exOneJ).symm (0, y) 5 = y ⟨5, mem_J5⟩ :=
    subsystemSplit_symm_of_mem _ _ _ mem_J5
  have h6 : (subsystemSplit (ZMod 2) exOneJ).symm (0, y) 6 = y ⟨6, mem_J6⟩ :=
    subsystemSplit_symm_of_mem _ _ _ mem_J6
  rw [exTwoPhiJ_apply]
  dsimp only
  rw [h4, h5, h6]
  have hsign := negOne_pow_val_eq_sign
    (phiJExp (uv.1 0) (uv.2 0) (y ⟨4, mem_J4⟩) (y ⟨5, mem_J5⟩) (y ⟨6, mem_J6⟩))
  change (2 * Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^
      (phiJExp (uv.1 0) (uv.2 0) (y ⟨4, mem_J4⟩) (y ⟨5, mem_J5⟩) (y ⟨6, mem_J6⟩)).val = _
  rw [hsign, phiJSignInt]
  split_ifs <;> simp

private lemma phiJSignInt_dot (u₁ v₁ u₂ v₂ : ZMod 2) :
    (∑ f : Fin 3 → ZMod 2,
        phiJSignInt u₁ v₁ (f 0) (f 1) (f 2) * phiJSignInt u₂ v₂ (f 0) (f 1) (f 2)) =
      if u₁ = u₂ ∧ v₁ = v₂ then 8 else 0 := by
  revert u₁ v₁ u₂ v₂; decide

/-- `exTwoPhiJ` is an orthonormal family of four vectors on `↥exOneJ → ZMod 2`. -/
theorem orthonormal_exTwoPhiJ : Orthonormal ℂ exTwoPhiJ := by
  rw [orthonormal_iff_ite]
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  let eFin3 : (Fin 3 → ZMod 2) ≃ (↥exOneJ → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2) exOneJIdx
  have hsum :
      @inner ℂ _ _ (exTwoPhiJ (u₁, v₁)) (exTwoPhiJ (u₂, v₂)) =
        ((2 * Real.sqrt 2 : ℂ)⁻¹ * star ((2 * Real.sqrt 2 : ℂ)⁻¹)) *
          ((∑ f : Fin 3 → ZMod 2,
            phiJSignInt (u₂ 0) (v₂ 0) (f 0) (f 1) (f 2) *
              phiJSignInt (u₁ 0) (v₁ 0) (f 0) (f 1) (f 2) : ℤ) : ℂ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    rw [← eFin3.sum_comp]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hk (k : Fin 3) : eFin3 f (exOneJIdx k) = f k := by simp [eFin3]
    rw [exTwoPhiJ_eval, exTwoPhiJ_eval]
    have h0 : (exOneJIdx 0 : ↥exOneJ) = ⟨4, mem_J4⟩ := rfl
    have h1 : (exOneJIdx 1 : ↥exOneJ) = ⟨5, mem_J5⟩ := rfl
    have h2 : (exOneJIdx 2 : ↥exOneJ) = ⟨6, mem_J6⟩ := rfl
    rw [← h0, ← h1, ← h2]
    dsimp only
    rw [hk 0, hk 1, hk 2, star_mul, star_intCast]
    ring
  rw [hsum, inv_two_sqrt2_mul_star, phiJSignInt_dot]
  have heqv : (u₁, v₁) = (u₂, v₂) ↔ u₂ 0 = u₁ 0 ∧ v₂ 0 = v₁ 0 :=
    ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩,
      fun ⟨hu, hv⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i; exact hu.symm)
        (funext fun i ↦ by fin_cases i; exact hv.symm)⟩
  by_cases huv : (u₁, v₁) = (u₂, v₂)
  · simp [huv, (heqv.mp huv).1, (heqv.mp huv).2]
  · simp [huv, mt heqv.mpr huv]

private lemma exOneGen_034_eq :
    exOneGen 0 * exOneGen 3 * exOneGen 4 =
      pauliGroupElem negOne_isPrimitiveRoot 1
        ![0, 0, 0, 0, 1, 1, 0] ![0, 0, 0, 0, 1, 1, 0] := by
  apply pauliMat_injective
  simp only [pauliMat_mul, pauliMat_exOneGen, pauliMat_pauliGroupElem]
  rw [pauliWord_mul negOne_isPrimitiveRoot.pow_eq_one, smul_mul_assoc,
    pauliWord_mul negOne_isPrimitiveRoot.pow_eq_one, smul_smul]
  have hdot1 : (exOneVec 0).2 ⬝ᵥ (exOneVec 3).1 = 0 := by simp [dotProduct]
  have hdot2 : ((exOneVec 0).2 + (exOneVec 3).2) ⬝ᵥ (exOneVec 4).1 = 1 := by
    simp [dotProduct, Fin.sum_univ_seven]
  have hpow : (-1 : ℂ) ^ (0 : ZMod 2).val * (-1 : ℂ) ^ (1 : ZMod 2).val =
      (-1 : ℂ) ^ (1 : ZMod 2).val := by
    simp [show (0 : ZMod 2).val = 0 from rfl]
  rw [hdot1, hdot2, hpow]
  congr 1
  rw [exOneVec_zero, exOneVec_three, exOneVec_four]
  congr 1 <;> funext j <;> fin_cases j <;> decide

private lemma exTwo_restricted_J_elem (h : restrictedStabilizer exOneS exOneJ) :
    h.1 = 1 ∨
      h.1 = pauliGroupElem negOne_isPrimitiveRoot 1
        (fun j : ↥exOneJ ↦ if j.1 = 6 then 0 else 1)
        (fun j : ↥exOneJ ↦ if j.1 = 6 then 0 else 1) := by
  have hgS : pauliEmbedSet negOne_isPrimitiveRoot exOneJ h.1 ∈ exOneS :=
    mem_restrictedStabilizer_iff.mp h.2
  have hcode : pauliToSymplectic negOne_isPrimitiveRoot
      (pauliEmbedSet negOne_isPrimitiveRoot exOneJ h.1) ∈
      Submodule.span (ZMod 2) (Set.range exOneVec) := by
    rw [← exOne_stabilizerCode_eq, mem_stabilizerCode_iff]; exact ⟨_, hgS, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hcode
  obtain ⟨c, hc⟩ := hcode
  have hvan : ∀ j ∉ exOneJ,
      (∑ i : Fin 6, c i • exOneVec i).1 j = 0 ∧
        (∑ i : Fin 6, c i • exOneVec i).2 j = 0 := fun j hj ↦ by
    have hps := pauliToSymplectic_pauliEmbedSet negOne_isPrimitiveRoot exOneJ h.1
    rw [← hc] at hps
    exact ⟨by simpa [hj] using congrFun (congrArg Prod.fst hps) j,
      by simpa [hj] using congrFun (congrArg Prod.snd hps) j⟩
  have h0nj : (0 : Fin 7) ∉ exOneJ := by rw [mem_exOneJ_iff]; decide
  have h1nj : (1 : Fin 7) ∉ exOneJ := by rw [mem_exOneJ_iff]; decide
  have h2nj : (2 : Fin 7) ∉ exOneJ := by rw [mem_exOneJ_iff]; decide
  have hc1 : c 1 = 0 := by
    have h0 := (hvan 0 h0nj).2
    rw [Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_six] at h0; simpa using h0
  have hc5 : c 5 = 0 := by
    have h1 := (hvan 1 h1nj).2
    rw [Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_six] at h1; simpa [hc1] using h1
  have hc2 : c 2 = 0 := by
    have h2 := (hvan 2 h2nj).2
    rw [Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_six] at h2; simpa [hc5] using h2
  have hc3 : c 3 = c 0 := by
    have h0 := (hvan 0 h0nj).1
    rw [Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_six] at h0
    have hadd : c 0 + c 3 = 0 := by simpa using h0
    rcases zmod2_eq_zero_or_one (c 0) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (c 3) with hb | hb <;> simp_all
  have hc4 : c 4 = c 0 := by
    have h2 := (hvan 2 h2nj).1
    rw [Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_six] at h2
    have hadd : c 0 + c 4 = 0 := by simpa using h2
    rcases zmod2_eq_zero_or_one (c 0) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (c 4) with hb | hb <;> simp_all
  let g034 := exOneGen 0 * exOneGen 3 * exOneGen 4
  have hg034S : g034 ∈ exOneS :=
    exOneS.mul_mem (exOneS.mul_mem (exOneGen_mem_exOneS 0) (exOneGen_mem_exOneS 3))
      (exOneGen_mem_exOneS 4)
  have hsym034 : pauliToSymplectic negOne_isPrimitiveRoot (g034 ^ (c 0).val) =
      ∑ i : Fin 6, c i • exOneVec i := by
    simp only [g034, pauliToSymplectic_pow, pauliToSymplectic_mul, ZMod.natCast_zmod_val,
      pauliToSymplectic_exOneGen, Fin.sum_univ_six, hc1, hc2, hc3, hc4, hc5, zero_smul, add_zero,
      smul_add]
  have heq : pauliEmbedSet negOne_isPrimitiveRoot exOneJ h.1 = g034 ^ (c 0).val := by
    have hdiff : pauliEmbedSet negOne_isPrimitiveRoot exOneJ h.1 * (g034 ^ (c 0).val)⁻¹ = 1 := by
      apply eq_one_of_mem_exOneS_of_pauliToSymplectic_eq_zero
        (exOneS.mul_mem hgS (exOneS.inv_mem (exOneS.pow_mem hg034S _)))
      rw [pauliToSymplectic_mul, pauliToSymplectic_inv, hsym034, hc, add_neg_cancel]
    exact mul_inv_eq_one.mp hdiff
  rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0
  · left
    apply pauliEmbedSet_injective negOne_isPrimitiveRoot exOneJ
    rw [heq, hc0, ZMod.val_zero, pow_zero, map_one]
  · right
    apply pauliEmbedSet_injective negOne_isPrimitiveRoot exOneJ
    rw [heq, hc0, ZMod.val_one, pow_one]
    change exOneGen 0 * exOneGen 3 * exOneGen 4 = _
    rw [exOneGen_034_eq, pauliEmbedSet_apply_pauliGroupElem]
    congr 1 <;> ext i <;> fin_cases i <;>
      simp [mem_exOneJ_iff]

private lemma phiJExp_gen (u v b4 b5 b6 : ZMod 2) :
    (b4 + 1) + (b5 + 1) + phiJExp u v (b4 + 1) (b5 + 1) b6 = phiJExp u v b4 b5 b6 := by
  revert u v b4 b5 b6; decide

/-- Every `exTwoPhiJ uv` lies in the restricted stabilizer codespace
`Q(S_{(s)}^{(\overline{J})}, χ)`. -/
theorem exTwoPhiJ_mem_restricted (uv : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) :
    exTwoPhiJ uv ∈
      stabilizerCodespace (restrictedStabilizer exOneS exOneJ)
        (restrictedChar exOneS exTwoChi exOneJ) := by
  rw [mem_stabilizerCodespace_iff]
  intro h
  rcases exTwo_restricted_J_elem h with h1 | hgen
  · have hs : (⟨pauliEmbedSet negOne_isPrimitiveRoot exOneJ h.1,
        mem_restrictedStabilizer_iff.mp h.2⟩ : exOneS) = 1 :=
      Subtype.ext (show pauliEmbedSet negOne_isPrimitiveRoot exOneJ h.1 = (1 : _ ) by
        rw [h1, map_one])
    have hchar : (restrictedChar exOneS exTwoChi exOneJ h : ℂ) = 1 := by
      rw [restrictedChar_apply, hs, map_one, Units.val_one]
    rw [hchar, one_smul, h1, pauliMat_one, Matrix.toLpLin_one]; rfl
  · have hs : (⟨pauliEmbedSet negOne_isPrimitiveRoot exOneJ h.1,
        mem_restrictedStabilizer_iff.mp h.2⟩ : exOneS) =
        ⟨exOneGen 0, exOneGen_mem_exOneS 0⟩ * ⟨exOneGen 3, exOneGen_mem_exOneS 3⟩ *
          ⟨exOneGen 4, exOneGen_mem_exOneS 4⟩ := by
      apply Subtype.ext
      have h' : pauliEmbedSet negOne_isPrimitiveRoot exOneJ h.1 =
          pauliEmbedSet negOne_isPrimitiveRoot exOneJ
            (pauliGroupElem negOne_isPrimitiveRoot 1
              (fun j : ↥exOneJ ↦ if j.1 = 6 then 0 else 1)
              (fun j : ↥exOneJ ↦ if j.1 = 6 then 0 else 1)) :=
        congrArg (pauliEmbedSet negOne_isPrimitiveRoot exOneJ) hgen
      change pauliEmbedSet negOne_isPrimitiveRoot exOneJ h.1 =
        exOneGen 0 * exOneGen 3 * exOneGen 4
      rw [h', pauliEmbedSet_apply_pauliGroupElem, exOneGen_034_eq]
      congr 1 <;> ext i <;> fin_cases i <;>
        simp [mem_exOneJ_iff]
    have hchar : (restrictedChar exOneS exTwoChi exOneJ h : ℂ) = -1 := by
      rw [restrictedChar_apply, hs, map_mul, map_mul, exTwoChi_gen, exTwoChi_gen, exTwoChi_gen]
      norm_num
    rw [hchar, hgen, pauliMat_pauliGroupElem, ZMod.val_one, pow_one, map_smul,
      LinearMap.smul_apply]
    congr 1
    ext y
    rw [pauliWord_toEuclideanLin_apply]
    let aJ : ↥exOneJ → ZMod 2 := fun j ↦ if j.1 = 6 then 0 else 1
    have h4 : (y + aJ) ⟨4, mem_J4⟩ = y ⟨4, mem_J4⟩ + 1 := by simp [aJ]
    have h5 : (y + aJ) ⟨5, mem_J5⟩ = y ⟨5, mem_J5⟩ + 1 := by simp [aJ]
    have h6 : (y + aJ) ⟨6, mem_J6⟩ = y ⟨6, mem_J6⟩ := by simp [aJ]
    have hdot : aJ ⬝ᵥ (y + aJ) = (y ⟨4, mem_J4⟩ + 1) + (y ⟨5, mem_J5⟩ + 1) := by
      simp only [dotProduct]
      rw [← exOneJIdx.sum_comp, Fin.sum_univ_three]
      simp [aJ, exOneJIdx, h4, h5]
    have hval (z : ↥exOneJ → ZMod 2) :
        (exTwoPhiJ uv).ofLp z =
          (2 * Real.sqrt 2 : ℂ)⁻¹ *
            (-1 : ℂ) ^ (phiJExp (uv.1 0) (uv.2 0)
              (z ⟨4, mem_J4⟩) (z ⟨5, mem_J5⟩) (z ⟨6, mem_J6⟩)).val := by
      rw [exTwoPhiJ_apply]
      dsimp only
      rw [subsystemSplit_symm_of_mem _ _ _ mem_J4, subsystemSplit_symm_of_mem _ _ _ mem_J5,
        subsystemSplit_symm_of_mem _ _ _ mem_J6]
      rfl
    rw [hval (y + aJ), hval y, h4, h5, h6, hdot, mul_left_comm, ← negOne_pow_val_add,
      phiJExp_gen]

end ShortenedAndRestrictedBases

section CodewordsAndEncoder

/-- Explicit orthonormal basis codewords `|Ψ₀⟩, |Ψ₁⟩` of `Q(S, exTwoChi)` (`arXiv.tex:319-336`). -/
noncomputable def exTwoPsi (v : Fin 1 → ZMod 2) : EuclideanSpace ℂ (Fin 7 → ZMod 2) :=
  WithLp.toLp 2 fun x ↦
    if x 0 = x 1 ∧ x 2 = x 3 then
      (4 * Real.sqrt 2 : ℂ)⁻¹ *
        (-1 : ℂ) ^ (x 4 * x 5 + (1 + v 0) * x 4 + v 0 * x 5 +
          (x 0 + x 2 + v 0) * x 6 + (x 0 + x 2) * (1 + v 0)).val
    else 0

/-- Definitional expansion of `exTwoPsi`. -/
theorem exTwoPsi_def :
    exTwoPsi = fun v : Fin 1 → ZMod 2 ↦
      WithLp.toLp 2 fun x : Fin 7 → ZMod 2 ↦
        if x 0 = x 1 ∧ x 2 = x 3 then
          (4 * Real.sqrt 2 : ℂ)⁻¹ *
            (-1 : ℂ) ^ (x 4 * x 5 + (1 + v 0) * x 4 + v 0 * x 5 +
              (x 0 + x 2 + v 0) * x 6 + (x 0 + x 2) * (1 + v 0)).val
        else 0 := by
  rfl

/-- Coordinatewise evaluation of `exTwoPsi`. -/
@[simp, grind =]
theorem exTwoPsi_apply (v : Fin 1 → ZMod 2) (x : Fin 7 → ZMod 2) :
    (exTwoPsi v).ofLp x =
      if x 0 = x 1 ∧ x 2 = x 3 then
        (4 * Real.sqrt 2 : ℂ)⁻¹ *
          (-1 : ℂ) ^ (x 4 * x 5 + (1 + v 0) * x 4 + v 0 * x 5 +
            (x 0 + x 2 + v 0) * x 6 + (x 0 + x 2) * (1 + v 0)).val
      else 0 := by
  rfl

/-- Tensor-product decomposition `|Ψᵥ⟩ = 1/√2 (|φ(0)⟩|ϕ(0,v)⟩ + |φ(1)⟩|ϕ(1,v)⟩)`
(`arXiv.tex:357-358`). -/
theorem exTwoPsi_eq_sum_tensor (v : Fin 1 → ZMod 2) :
    hilbertSplit (ZMod 2) exOneJ (exTwoPsi v) =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        ∑ u : Fin 1 → ZMod 2, ketTensor (exTwoPhiBar u) (exTwoPhiJ (u, v)) := by
  ext ⟨xA, xJ⟩
  simp only [hilbertSplit_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, ketTensor_apply, exTwoPsi_apply, exTwoPhiBar_eval,
    exTwoPhiJ_apply]
  have hsum : ∀ f : (Fin 1 → ZMod 2) → ℂ,
      ∑ u : Fin 1 → ZMod 2, f u = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
    intro f
    let e1 : ZMod 2 ≃ (Fin 1 → ZMod 2) :=
      ⟨fun c _ ↦ c, fun u ↦ u 0, fun _ ↦ rfl, fun u ↦ funext fun i ↦ by fin_cases i; rfl⟩
    rw [← e1.sum_comp]
    exact Fin.sum_univ_two (fun c : ZMod 2 ↦ f (e1 c))
  rw [hsum]
  simp only [subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc0),
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc1),
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc2),
    subsystemSplit_symm_of_not_mem _ _ _ (Finset.mem_compl.mp mem_Jc3),
    subsystemSplit_symm_of_mem _ _ _ mem_J4,
    subsystemSplit_symm_of_mem _ _ _ mem_J5,
    subsystemSplit_symm_of_mem _ _ _ mem_J6]
  by_cases hA : xA ⟨0, mem_Jc0⟩ = xA ⟨1, mem_Jc1⟩ ∧ xA ⟨2, mem_Jc2⟩ = xA ⟨3, mem_Jc3⟩
  · have hadd : xA ⟨0, mem_Jc0⟩ + xA ⟨2, mem_Jc2⟩ =
        if xA ⟨0, mem_Jc0⟩ = xA ⟨2, mem_Jc2⟩ then 0 else 1 := by
      rcases zmod2_eq_zero_or_one (xA ⟨0, mem_Jc0⟩) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (xA ⟨2, mem_Jc2⟩) with h2 | h2 <;> (rw [h0, h2]; decide)
    by_cases h02 : xA ⟨0, mem_Jc0⟩ = xA ⟨2, mem_Jc2⟩
    · have h02' : xA ⟨0, mem_Jc0⟩ + xA ⟨2, mem_Jc2⟩ = 0 := by rw [h02, zmod2_add_self]
      have h13 : xA ⟨1, mem_Jc1⟩ = xA ⟨3, mem_Jc3⟩ := hA.1.symm.trans (h02.trans hA.2)
      rw [h02']
      simp only [hA.1, hA.2, h13, ↓reduceIte, and_self, and_false, iff_self, one_ne_zero,
        iff_false, not_true_eq_false, zero_mul, add_zero, zero_add]
      rw [← inv_sqrt2_mul_inv_two_sqrt2]; ring
    · have h02' : xA ⟨0, mem_Jc0⟩ + xA ⟨2, mem_Jc2⟩ = 1 := by simp [hadd, h02]
      have h13 : xA ⟨1, mem_Jc1⟩ ≠ xA ⟨3, mem_Jc3⟩ := fun h ↦ h02 (hA.1.trans (h.trans hA.2.symm))
      rw [h02']
      simp only [hA.1, hA.2, h13, ↓reduceIte, and_self, and_false, not_true_eq_false, false_iff,
        one_ne_zero, iff_self, zero_mul, zero_add, one_mul]
      rw [← inv_sqrt2_mul_inv_two_sqrt2]; ring
  · by_cases h01 : xA ⟨0, mem_Jc0⟩ = xA ⟨1, mem_Jc1⟩
    · have h23 : xA ⟨2, mem_Jc2⟩ ≠ xA ⟨3, mem_Jc3⟩ := fun h ↦ hA ⟨h01, h⟩
      simp [h23]
    · simp [h01]

/-- `exTwoPsi` is an orthonormal pair in `EuclideanSpace ℂ (Fin 7 → ZMod 2)`. -/
theorem orthonormal_exTwoPsi : Orthonormal ℂ exTwoPsi := by
  rw [orthonormal_iff_ite]
  intro v₁ v₂
  rw [← (hilbertSplit (ZMod 2) exOneJ).inner_map_map, exTwoPsi_eq_sum_tensor,
    exTwoPsi_eq_sum_tensor, inner_smul_left, inner_smul_right, inner_sum]
  simp_rw [sum_inner, inner_ketTensor, orthonormal_iff_ite.mp orthonormal_exTwoPhiBar,
    orthonormal_iff_ite.mp orthonormal_exTwoPhiJ]
  have hsum : (∑ u₂ : Fin 1 → ZMod 2, ∑ u₁ : Fin 1 → ZMod 2,
      (if u₁ = u₂ then (1 : ℂ) else 0) * if (u₁, v₁) = (u₂, v₂) then 1 else 0) =
      if v₁ = v₂ then 2 else 0 := by
    by_cases hv : v₁ = v₂
    · subst hv; simp only [↓reduceIte]
      have hterm : ∀ u₂ : Fin 1 → ZMod 2,
          (∑ u₁ : Fin 1 → ZMod 2,
            (if u₁ = u₂ then (1 : ℂ) else 0) * if (u₁, v₁) = (u₂, v₁) then 1 else 0) = 1 :=
        fun u₂ ↦ by
          rw [Finset.sum_eq_single u₂]
          · simp
          · intro u₁ _ hu; simp [hu]
          · intro hm; exact absurd (Finset.mem_univ u₂) hm
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
      norm_num
    · simp only [hv, ↓reduceIte]
      refine Finset.sum_eq_zero fun u₂ _ ↦ Finset.sum_eq_zero fun u₁ _ ↦ ?_
      by_cases hu : u₁ = u₂ <;> simp [hu, hv]
  rw [hsum]
  by_cases hv : v₁ = v₂
  · simp only [hv, ↓reduceIte, starRingEnd_apply]
    rw [← mul_assoc, mul_comm (star ((Real.sqrt 2 : ℂ)⁻¹)), inv_sqrt2_mul_star]
    norm_num
  · simp [hv]

private def exTwoVecSymp : Fin 6 → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)
  | 0 => (![1, 1, 1, 1, 0, 0, 0], 0)
  | 1 => (0, ![1, 1, 0, 0, 0, 0, 0])
  | 2 => (0, ![0, 0, 1, 1, 0, 0, 0])
  | 3 => (![1, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 1])
  | 4 => (![0, 0, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 1])
  | 5 => (![0, 0, 0, 0, 0, 1, 1], ![0, 1, 1, 0, 1, 0, 0])

private lemma exOneVec_eq_exTwoVecSymp (i : Fin 6) : exOneVec i = exTwoVecSymp i := by
  fin_cases i <;> simp [exTwoVecSymp]

private lemma exTwoGen_action_exp (i : Fin 6) (v0 y0 y2 y4 y5 y6 : ZMod 2) :
    ((exTwoVecSymp i).2 ⬝ᵥ (![y0, y0, y2, y2, y4, y5, y6] + (exTwoVecSymp i).1)) +
        phiJExp ((y0 + (exTwoVecSymp i).1 0) + (y2 + (exTwoVecSymp i).1 2)) v0
          (y4 + (exTwoVecSymp i).1 4) (y5 + (exTwoVecSymp i).1 5) (y6 + (exTwoVecSymp i).1 6) =
      (if i = 4 then 1 else 0) + phiJExp (y0 + y2) v0 y4 y5 y6 := by
  revert i v0 y0 y2 y4 y5 y6; decide

private lemma exTwoGen_mem_eigenspace (v : Fin 1 → ZMod 2) (i : Fin 6) :
    Matrix.toEuclideanLin (pauliMat (exOneGen i)) (exTwoPsi v) =
      (exTwoChi ⟨exOneGen i, exOneGen_mem_exOneS i⟩ : ℂ) • exTwoPsi v := by
  rw [pauliMat_exOneGen, exTwoChi_gen, exOneVec_eq_exTwoVecSymp]
  ext y
  rw [pauliWord_toEuclideanLin_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, exTwoPsi_apply]
  have ha01 : (exTwoVecSymp i).1 0 = (exTwoVecSymp i).1 1 := by fin_cases i <;> decide
  have ha23 : (exTwoVecSymp i).1 2 = (exTwoVecSymp i).1 3 := by fin_cases i <;> decide
  have hcond :
      ((y + (exTwoVecSymp i).1) 0 = (y + (exTwoVecSymp i).1) 1 ∧
          (y + (exTwoVecSymp i).1) 2 = (y + (exTwoVecSymp i).1) 3) ↔
        (y 0 = y 1 ∧ y 2 = y 3) := by
    simp only [Pi.add_apply, ha01, ha23]; simp
  by_cases hy : y 0 = y 1 ∧ y 2 = y 3
  · have hy' : (y + (exTwoVecSymp i).1) 0 = (y + (exTwoVecSymp i).1) 1 ∧
        (y + (exTwoVecSymp i).1) 2 = (y + (exTwoVecSymp i).1) 3 := hcond.mpr hy
    rw [exTwoPsi_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy' h,
      ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    have hyVec : y = ![y 0, y 0, y 2, y 2, y 4, y 5, y 6] := by
      ext j; fin_cases j <;> simp [hy.1, hy.2]
    have hexp := exTwoGen_action_exp i (v 0) (y 0) (y 2) (y 4) (y 5) (y 6)
    have h0v : (0 : ZMod 2).val = 0 := rfl
    have h1v : (1 : ZMod 2).val = 1 := rfl
    have hRHS : ((if i = 4 then (-1 : ℂˣ) else 1 : ℂˣ) : ℂ) =
        (-1 : ℂ) ^ (if i = 4 then (1 : ZMod 2) else 0).val := by
      split_ifs <;> simp [h0v, h1v]
    rw [mul_left_comm, ← negOne_pow_val_add]
    nth_rw 1 [hyVec]
    change (4 * Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((exTwoVecSymp i).2 ⬝ᵥ
        (![y 0, y 0, y 2, y 2, y 4, y 5, y 6] + (exTwoVecSymp i).1) +
        phiJExp ((y 0 + (exTwoVecSymp i).1 0) + (y 2 + (exTwoVecSymp i).1 2)) (v 0)
          (y 4 + (exTwoVecSymp i).1 4) (y 5 + (exTwoVecSymp i).1 5)
          (y 6 + (exTwoVecSymp i).1 6)).val = _
    rw [hexp, negOne_pow_val_add, hRHS]
    change _ = _ * ((4 * Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (phiJExp (y 0 + y 2) (v 0) _ _ _).val)
    ring
  · have hny : ¬ ((y + (exTwoVecSymp i).1) 0 = (y + (exTwoVecSymp i).1) 1 ∧
        (y + (exTwoVecSymp i).1) 2 = (y + (exTwoVecSymp i).1) 3) := fun h ↦ hy (hcond.mp h)
    rw [exTwoPsi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hny,
      ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero, mul_zero]

/-- Every `exTwoPsi v` belongs to `stabilizerCodespace exOneS exTwoChi`. -/
theorem exTwoPsi_mem_codespace (v : Fin 1 → ZMod 2) :
    exTwoPsi v ∈ stabilizerCodespace exOneS exTwoChi := by
  rw [mem_stabilizerCodespace_iff]
  rintro ⟨g, hg⟩
  change Matrix.toEuclideanLin (pauliMat g) (exTwoPsi v) = (exTwoChi ⟨g, hg⟩ : ℂ) • exTwoPsi v
  rw [exOneS_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem y hy => rcases hy with ⟨i, rfl⟩; exact exTwoGen_mem_eigenspace v i
  | one =>
    have h1 : (⟨1, exOneS.one_mem⟩ : exOneS) = 1 := rfl
    rw [pauliMat_one, Matrix.toLpLin_one, h1, map_one, Units.val_one, one_smul]
    rfl
  | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    have hx₁' : x₁ ∈ exOneS := by rw [exOneS_def]; exact hx₁
    have hx₂' : x₂ ∈ exOneS := by rw [exOneS_def]; exact hx₂
    have hm : (⟨x₁ * x₂, exOneS.mul_mem hx₁' hx₂'⟩ : exOneS) =
        ⟨x₁, hx₁'⟩ * ⟨x₂, hx₂'⟩ := rfl
    rw [pauliMat_mul, Matrix.toLpLin_mul, hm, map_mul, Units.val_mul, mul_smul,
      LinearMap.comp_apply, ih₂ hx₂', map_smul, ih₁ hx₁', smul_comm]
  | inv x hx ih =>
    have hx' : x ∈ exOneS := by rw [exOneS_def]; exact hx
    have hi : (⟨x⁻¹, exOneS.inv_mem hx'⟩ : exOneS) = (⟨x, hx'⟩ : exOneS)⁻¹ := rfl
    rw [hi, map_inv, Units.val_inv_eq_inv_val]
    have hinv_mat : pauliMat x⁻¹ * pauliMat x = 1 := by
      rw [← pauliMat_mul, inv_mul_cancel, pauliMat_one]
    have hinv_id : Matrix.toEuclideanLin (pauliMat x⁻¹)
        (Matrix.toEuclideanLin (pauliMat x) (exTwoPsi v)) = exTwoPsi v := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hinv_mat, Matrix.toLpLin_one]; rfl
    have heig := congrArg (Matrix.toEuclideanLin (pauliMat x⁻¹)) (ih hx')
    rw [hinv_id, map_smul] at heig
    have hsm := congrArg ((exTwoChi ⟨x, hx'⟩ : ℂ)⁻¹ • ·) heig.symm
    rwa [smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul] at hsm

/-- Explicit stabilizer encoder matrix `E : Matrix (Fin 7 → ZMod 2) (Fin 1 → ZMod 2) ℂ`
whose columns are `exTwoPsi 0` and `exTwoPsi 1`. -/
noncomputable def exTwoEncoder : Matrix (Fin 7 → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
  Matrix.of fun x v ↦ (exTwoPsi v).ofLp x

/-- Definitional expansion of `exTwoEncoder`. -/
theorem exTwoEncoder_def :
    exTwoEncoder = Matrix.of fun x (v : Fin 1 → ZMod 2) ↦ (exTwoPsi v).ofLp x := by
  rfl

/-- Entrywise evaluation of `exTwoEncoder`. -/
@[simp]
theorem exTwoEncoder_apply (x : Fin 7 → ZMod 2) (v : Fin 1 → ZMod 2) :
    exTwoEncoder x v = (exTwoPsi v).ofLp x := by
  rfl

/-- Isometry condition `exTwoEncoderᴴ * exTwoEncoder = 1`. -/
theorem exTwoEncoder_conjTranspose_mul_self : exTwoEncoderᴴ * exTwoEncoder = 1 := by
  ext v₁ v₂
  have horth := (orthonormal_iff_ite.mp orthonormal_exTwoPsi) v₁ v₂
  simpa [exTwoEncoder, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, RCLike.inner_apply,
    mul_comm] using horth

/-- Projector identity `exTwoEncoder * exTwoEncoderᴴ = stabilizerProjector exOneS exTwoChi`. -/
theorem exTwoEncoder_mul_conjTranspose_self :
    exTwoEncoder * exTwoEncoderᴴ = stabilizerProjector exOneS exTwoChi := by
  classical
  let Q := stabilizerCodespace exOneS exTwoChi
  let v : (Fin 1 → ZMod 2) → Q := fun w ↦ ⟨exTwoPsi w, exTwoPsi_mem_codespace w⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro w₁ w₂
    simpa [v] using (orthonormal_iff_ite.mp orthonormal_exTwoPsi) w₁ w₂
  have hcard : Fintype.card (Fin 1 → ZMod 2) = Module.finrank ℂ Q := by
    rw [finrank_stabilizerCodespace exOne_isStabilizer exTwo_isCompatibleChar,
      exOne_finrank_code, Fintype.card_fun, Fintype.card_fin, ZMod.card 2]
    norm_num
  let b : OrthonormalBasis (Fin 1 → ZMod 2) ℂ Q :=
    (basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard).toOrthonormalBasis (by
      change Orthonormal ℂ
        (⇑(basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard))
      simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hv)
  have hb_apply : ∀ w : Fin 1 → ZMod 2,
      (b w : EuclideanSpace ℂ (Fin 7 → ZMod 2)) = exTwoPsi w := fun w ↦ by
    dsimp only [b]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  let P := stabilizerProjector exOneS exTwoChi
  have hP_herm : P.IsHermitian := stabilizerProjector_isHermitian exTwo_isCompatibleChar
  have hP_range : LinearMap.range P.toEuclideanLin = Q :=
    range_toEuclideanLin_stabilizerProjector exOne_isStabilizer exTwo_isCompatibleChar
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro ψ
  have hEE : (exTwoEncoder * exTwoEncoderᴴ).toEuclideanLin ψ =
      ∑ w : Fin 1 → ZMod 2,
        @inner ℂ _ _ (b w : EuclideanSpace ℂ _) ψ • (b w : EuclideanSpace ℂ _) := by
    apply PiLp.ext; intro x
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, exTwoEncoder_apply, hb_apply, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hEE]
  have hmemP : P.toEuclideanLin ψ ∈ Q := by rw [← hP_range]; exact LinearMap.mem_range_self _ _
  have hsub_ortho : ∀ w : Fin 1 → ZMod 2,
      @inner ℂ _ _ (b w : EuclideanSpace ℂ _) (ψ - P.toEuclideanLin ψ) = 0 := fun w ↦ by
    have hbw : (b w : EuclideanSpace ℂ _) ∈ LinearMap.range P.toEuclideanLin :=
      hP_range.symm ▸ (b w).2
    obtain ⟨φ, hφ⟩ := hbw
    have hP_self : P.toEuclideanLin (b w : EuclideanSpace ℂ _) = (b w : EuclideanSpace ℂ _) := by
      have hP2 : P * P = P :=
        stabilizerProjector_mul_self exOne_isStabilizer exTwo_isCompatibleChar
      calc P.toEuclideanLin (b w : EuclideanSpace ℂ _)
          = P.toEuclideanLin (P.toEuclideanLin φ) := by rw [hφ]
        _ = (P * P).toEuclideanLin φ := by
            ext z; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        _ = (b w : EuclideanSpace ℂ _) := by rw [hP2, hφ]
    calc @inner ℂ _ _ (b w : EuclideanSpace ℂ _) (ψ - P.toEuclideanLin ψ)
        = @inner ℂ _ _ (b w : EuclideanSpace ℂ _) ψ -
            @inner ℂ _ _ (b w : EuclideanSpace ℂ _) (P.toEuclideanLin ψ) :=
            inner_sub_right _ _ _
      _ = @inner ℂ _ _ (b w : EuclideanSpace ℂ _) ψ -
            @inner ℂ _ _ (P.toEuclideanLin (b w : EuclideanSpace ℂ _)) ψ := by
            congr 1; rw [toEuclideanLin_conjTranspose_inner, hP_herm.eq]
      _ = 0 := by rw [hP_self, sub_self]
  have hinner_eq : ∀ w : Fin 1 → ZMod 2,
      @inner ℂ _ _ (b w : EuclideanSpace ℂ _) ψ =
        @inner ℂ _ _ (b w : EuclideanSpace ℂ _) (P.toEuclideanLin ψ) := fun w ↦ by
    rw [← sub_eq_zero, ← inner_sub_right, hsub_ortho w]
  simp_rw [hinner_eq]
  apply PiLp.ext; intro x
  have hrepr := congrArg (fun z : Q ↦ (z : EuclideanSpace ℂ _).ofLp x)
    (b.sum_repr' ⟨P.toEuclideanLin ψ, hmemP⟩)
  simpa [Submodule.coe_sum, SetLike.val_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hrepr

/-- Exact logical qubit count `7 - dim f(exOneS) = 1`. -/
theorem exOne_k_eq :
    Fintype.card (Fin 7) -
      Module.finrank (ZMod 2) (stabilizerCode negOne_isPrimitiveRoot exOneS) = 1 := by
  rw [Fintype.card_fin, exOne_finrank_code]

/-- `exTwoEncoder` reindexed onto the dependent logical-qubit register `Fin (7 - dim f(S)) →
ZMod 2`. -/
noncomputable def exTwoEncoderK :
    Matrix (Fin 7 → ZMod 2)
      (Fin (Fintype.card (Fin 7) -
        Module.finrank (ZMod 2) (stabilizerCode negOne_isPrimitiveRoot exOneS)) → ZMod 2) ℂ :=
  exTwoEncoder.submatrix id (Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (finCongr exOne_k_eq))

/-- `exTwoEncoderK` is a valid stabilizer encoder for `(exOneS, exTwoChi)`. -/
theorem exTwo_isStabilizerEncoder : IsStabilizerEncoder exOneS exTwoChi exTwoEncoderK := by
  let eK :
      (Fin (Fintype.card (Fin 7) -
        Module.finrank (ZMod 2) (stabilizerCode negOne_isPrimitiveRoot exOneS)) → ZMod 2) ≃
        (Fin 1 → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (finCongr exOne_k_eq)
  rw [isStabilizerEncoder_def]
  constructor
  · ext v₁ v₂
    have h := congr_fun₂ exTwoEncoder_conjTranspose_mul_self (eK v₁) (eK v₂)
    simpa [exTwoEncoderK, eK, Matrix.mul_apply, Matrix.one_apply] using h
  · rw [← exTwoEncoder_mul_conjTranspose_self]
    ext x₁ x₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, exTwoEncoderK, Matrix.submatrix_apply,
      id_eq]
    exact Equiv.sum_comp eK fun v ↦ exTwoEncoder x₁ v * star (exTwoEncoder x₂ v)

end CodewordsAndEncoder

end Papers.arxiv_2502_06247
