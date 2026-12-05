module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13889.Splitting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Pauli Group, Clifford Hierarchy, and Single-Qubit Cliffords

Foundational definitions and algebraic lemmas for Section 1.1 (`eq:clifford-hierarchy`) and
Section 4.1 of Guyot–Jaques (`arXiv:2502.13889`): binary Pauli arithmetic over `ZMod 2`, the
`n`-qubit Pauli group `P_n` and Clifford hierarchy `C_n^r`, explicit single- and two-qubit
Clifford gates (`I, X, Z, P, H, PH, HP, PHP, CNOT, CZ, SWAP`), the 6-gate canonical set
`C_{P,H}`, its Pauli conjugation table (`main.tex:504-509`), and single-qubit Clifford
factorization.

## Main definitions

* `pauliGroup`, `cliffordHierarchy`: the `n`-qubit Pauli group `P_n` and Clifford hierarchy `C_n^r`.
* `gateI1`, `gateX1`, `gateZ1`, `gateP1`, `gateH1`, `gatePH1`, `gateHP1`, `gatePHP1`,
  `gateCNOT`, `gateCZ`, `gateSWAP`: explicit qubit Clifford gates.
* `SmallClifford`: the 6-element canonical single-qubit Clifford set `C_{P,H}`.

## Main results

* `zmod2_cases`, `single_ofLp_apply`, `stdQuditPauliUnitary_comp_zmod2`,
  `stdQuditPauliUnitary_conj_zmod2`,
  `smul_stdQuditPauliUnitary_injective`: binary Pauli algebra and linear independence.
* `cliffordHierarchy_mono`, `compUnitary_mem_clifford`, `symm_mem_clifford`: nesting of `C_n^r`
  and group closure of `C_n^2`.
* `SmallClifford.conj_X`, `SmallClifford.conj_Z`, `exists_smallClifford_mul_pauli`: exact Pauli
  conjugation table and canonical factorization of single-qubit Clifford unitaries.
-/

public section

namespace Papers.arxiv_2502_13889

open scoped InnerProductSpace Matrix BigOperators
open InformationTheory Coding TauCeti

/-! ### 1. Binary Pauli arithmetic (`ZMod 2`) -/

/-- Case split on elements of `ZMod 2`. -/
theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Coordinate evaluation of a standard basis vector `EuclideanSpace.single x c`. -/
theorem single_ofLp_apply {α : Type*} [DecidableEq α] (x y : α) (c : ℂ) :
    (EuclideanSpace.single x c).ofLp y = if y = x then c else 0 := by
  simp [EuclideanSpace.single]

/-- Standard basis vectors `EuclideanSpace.single x 1` have unit norm. -/
theorem norm_single_one {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    ‖(EuclideanSpace.single x (1 : ℂ) : EuclideanSpace ℂ α)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single x (1 : ℂ) : EuclideanSpace ℂ α)‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (EuclideanSpace.single x (1 : ℂ) : EuclideanSpace ℂ α)]

/-- The canonical nontrivial additive character on `ZMod 2` maps `1` to `-1`. -/
theorem primitiveChar_zmod2_one :
    AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) 1 = -1 := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
  have hsq : (ψ 1) ^ 2 = 1 := by
    rw [sq, ← ψ.map_add_eq_mul]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, ψ.map_zero_eq_one]
  have hne : ψ 1 ≠ 1 := by
    intro h1
    have hprim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (ZMod 2)
    have hne1 : ψ.mulShift (1 : ZMod 2) ≠ 1 := hprim one_ne_zero
    apply hne1
    ext x
    rcases zmod2_cases x with rfl | rfl
    · simp [ψ]
    · simp [ψ, h1]
  have hfac : (ψ 1 - 1) * (ψ 1 + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact eq_neg_of_add_eq_zero_left h

/-- Explicit evaluation of `primitiveChar_to_Complex (ZMod 2)` on `x : ZMod 2`. -/
theorem primitiveChar_zmod2_apply (x : ZMod 2) :
    AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) x = if x = 0 then 1 else -1 := by
  rcases zmod2_cases x with rfl | rfl
  · simp
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h10, primitiveChar_zmod2_one]

/-- Every value of `primitiveChar_to_Complex (ZMod 2)` has unit modulus. -/
theorem norm_primitiveChar_zmod2 (x : ZMod 2) :
    ‖AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) x‖ = 1 := by
  rw [primitiveChar_zmod2_apply]
  split_ifs <;> simp

section QubitPauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Composition law for binary `stdQuditPauliUnitary`:
`(Z^{b₁} X^{a₁})(Z^{b₂} X^{a₂}) = (-1)^{b₂ · a₁} Z^{b₁+b₂} X^{a₁+a₂}`. -/
theorem stdQuditPauliUnitary_comp_zmod2 (a₁ b₁ a₂ b₂ : ι → ZMod 2) :
    compUnitary (stdQuditPauliUnitary a₁ b₁) (stdQuditPauliUnitary a₂ b₂) =
      smulUnitary (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₂ ⬝ᵥ a₁))
        (norm_primitiveChar_zmod2 _) (stdQuditPauliUnitary (a₁ + a₂) (b₁ + b₂)) := by
  ext ψ x
  simp only [compUnitary_apply, smulUnitary_apply, PiLp.smul_apply, smul_eq_mul,
    stdQuditPauliUnitary_apply, stdQuditPauli_apply]
  have hsub : x - a₁ - a₂ = x - (a₁ + a₂) := by abel
  have hdot : b₁ ⬝ᵥ x + b₂ ⬝ᵥ (x - a₁) = b₂ ⬝ᵥ a₁ + (b₁ + b₂) ⬝ᵥ x := by
    rw [dotProduct_sub, add_dotProduct]
    have hneg : -(b₂ ⬝ᵥ a₁) = b₂ ⬝ᵥ a₁ := CharTwo.neg_eq _
    rw [sub_eq_add_neg, hneg]
    ring
  rw [hsub, ← mul_assoc, ← AddChar.map_add_eq_mul, hdot, AddChar.map_add_eq_mul, mul_assoc]

/-- The zero binary Pauli operator is the identity unitary. -/
@[simp]
theorem stdQuditPauliUnitary_zero :
    (stdQuditPauliUnitary (0 : ι → ZMod 2) 0 : UnitaryOp (ZMod 2) ι) =
      LinearIsometryEquiv.refl ℂ _ := by
  ext ψ x
  simp [stdQuditPauliUnitary_apply]

/-- Inverse of a binary `stdQuditPauliUnitary`: `(Z^b X^a)† = (-1)^{b · a} Z^b X^a`. -/
theorem stdQuditPauliUnitary_symm_zmod2 (a b : ι → ZMod 2) :
    (stdQuditPauliUnitary a b).symm =
      smulUnitary (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b ⬝ᵥ a))
        (norm_primitiveChar_zmod2 _) (stdQuditPauliUnitary a b) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (stdQuditPauliUnitary a b).injective
  rw [LinearIsometryEquiv.apply_symm_apply, smulUnitary_apply, map_smul]
  have hcomp := congrArg (fun (U : UnitaryOp (ZMod 2) ι) ↦ U ψ)
    (stdQuditPauliUnitary_comp_zmod2 a b a b)
  simp only [compUnitary_apply, smulUnitary_apply] at hcomp
  rw [hcomp, smul_smul, ← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero,
    AddChar.map_zero_eq_one, one_smul]
  have ha : a + a = 0 := by ext i; exact CharTwo.add_self_eq_zero _
  have hb : b + b = 0 := by ext i; exact CharTwo.add_self_eq_zero _
  rw [ha, hb, stdQuditPauliUnitary_zero]
  rfl

/-- Conjugation of one binary Pauli by another produces a `±1` sign determined by the symplectic
inner product `b₂ · a₁ + b₁ · a₂`. -/
theorem stdQuditPauliUnitary_conj_zmod2 (a₁ b₁ a₂ b₂ : ι → ZMod 2) :
    conjUnitary (stdQuditPauliUnitary a₁ b₁) (stdQuditPauliUnitary a₂ b₂) =
      smulUnitary (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₂ ⬝ᵥ a₁ + b₁ ⬝ᵥ a₂))
        (norm_primitiveChar_zmod2 _) (stdQuditPauliUnitary a₂ b₂) := by
  ext ψ x
  simp only [conjUnitary_apply, smulUnitary_apply, PiLp.smul_apply, smul_eq_mul,
    stdQuditPauliUnitary_symm_zmod2, stdQuditPauliUnitary_apply, stdQuditPauli_apply]
  have hx : x - a₁ - a₂ - a₁ = x - a₂ := by
    ext i
    change x i - a₁ i - a₂ i - a₁ i = x i - a₂ i
    have h2 : a₁ i + a₁ i = 0 := CharTwo.add_self_eq_zero _
    have hrew : x i - a₁ i - a₂ i - a₁ i = x i - a₂ i - (a₁ i + a₁ i) := by ring
    rw [hrew, h2, sub_zero]
  have hdot : b₁ ⬝ᵥ x + (b₂ ⬝ᵥ (x - a₁) + (b₁ ⬝ᵥ a₁ + b₁ ⬝ᵥ (x - a₁ - a₂))) =
      b₂ ⬝ᵥ a₁ + b₁ ⬝ᵥ a₂ + b₂ ⬝ᵥ x := by
    simp only [dotProduct_sub]
    have h1 : -(b₂ ⬝ᵥ a₁) = b₂ ⬝ᵥ a₁ := CharTwo.neg_eq _
    have h2 : -(b₁ ⬝ᵥ a₂) = b₁ ⬝ᵥ a₂ := CharTwo.neg_eq _
    have h3 : b₁ ⬝ᵥ x + b₁ ⬝ᵥ x = 0 := CharTwo.add_self_eq_zero _
    have h4 : b₁ ⬝ᵥ a₁ + -(b₁ ⬝ᵥ a₁) = 0 := add_neg_cancel _
    calc b₁ ⬝ᵥ x + (b₂ ⬝ᵥ x - b₂ ⬝ᵥ a₁ + (b₁ ⬝ᵥ a₁ + (b₁ ⬝ᵥ x - b₁ ⬝ᵥ a₁ - b₁ ⬝ᵥ a₂)))
        = (b₁ ⬝ᵥ x + b₁ ⬝ᵥ x) + (b₁ ⬝ᵥ a₁ + -(b₁ ⬝ᵥ a₁)) +
            (-(b₂ ⬝ᵥ a₁) + -(b₁ ⬝ᵥ a₂) + b₂ ⬝ᵥ x) := by ring
      _ = b₂ ⬝ᵥ a₁ + b₁ ⬝ᵥ a₂ + b₂ ⬝ᵥ x := by rw [h3, h4, h1, h2, zero_add, zero_add]
  rw [hx]
  have hmul :
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₁ ⬝ᵥ x) *
        (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₂ ⬝ᵥ (x - a₁)) *
          (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₁ ⬝ᵥ a₁) *
            (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₁ ⬝ᵥ (x - a₁ - a₂)) *
              ψ.ofLp (x - a₂)))) =
      (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₁ ⬝ᵥ x) *
        (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₂ ⬝ᵥ (x - a₁)) *
          (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₁ ⬝ᵥ a₁) *
            AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₁ ⬝ᵥ (x - a₁ - a₂))))) *
        ψ.ofLp (x - a₂) := by ring
  rw [hmul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    hdot, AddChar.map_add_eq_mul, mul_assoc]

/-- Scalar multiples of distinct binary Pauli operators are linearly independent; in particular,
equality determines the phase and both binary vectors uniquely. -/
theorem smul_stdQuditPauliUnitary_injective {c₁ c₂ : ℂ} {h₁ : ‖c₁‖ = 1} {h₂ : ‖c₂‖ = 1}
    {a₁ b₁ a₂ b₂ : ι → ZMod 2}
    (heq : smulUnitary c₁ h₁ (stdQuditPauliUnitary a₁ b₁) =
      smulUnitary c₂ h₂ (stdQuditPauliUnitary a₂ b₂)) :
    c₁ = c₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hc₁ : c₁ ≠ 0 := by intro h; rw [h, norm_zero] at h₁; norm_num at h₁
  have hneψ : ∀ t : ZMod 2, AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) t ≠ 0 := by
    intro t hz; have := norm_primitiveChar_zmod2 t; rw [hz, norm_zero] at this; norm_num at this
  have ha : a₁ = a₂ := by
    have h := congrArg (fun (U : UnitaryOp (ZMod 2) ι) ↦
      (U (EuclideanSpace.single (0 : ι → ZMod 2) 1)).ofLp a₁) heq
    simp only [smulUnitary_apply, PiLp.smul_apply, smul_eq_mul, stdQuditPauliUnitary_apply,
      stdQuditPauli_apply, sub_self, single_ofLp_apply, ↓reduceIte, mul_one] at h
    by_contra hne
    have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
    simp only [hsub, ↓reduceIte, mul_zero] at h
    exact mul_ne_zero hc₁ (hneψ _) h
  subst ha
  have hval : ∀ x : ι → ZMod 2,
      c₁ * AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₁ ⬝ᵥ x) =
      c₂ * AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b₂ ⬝ᵥ x) := by
    intro x
    have h := congrArg (fun (U : UnitaryOp (ZMod 2) ι) ↦
      (U (EuclideanSpace.single (x - a₁) 1)).ofLp x) heq
    simp only [smulUnitary_apply, PiLp.smul_apply, smul_eq_mul, stdQuditPauliUnitary_apply,
      stdQuditPauli_apply, single_ofLp_apply, ↓reduceIte, mul_one] at h
    exact h
  have hc : c₁ = c₂ := by
    have h0 := hval 0
    simp only [dotProduct_zero, AddChar.map_zero_eq_one, mul_one] at h0
    exact h0
  subst hc
  refine ⟨rfl, rfl, ?_⟩
  ext i
  have hi := mul_left_cancel₀ hc₁ (hval (Pi.single i 1))
  simp only [dotProduct_single, mul_one, primitiveChar_zmod2_apply] at hi
  rcases zmod2_cases (b₁ i) with h1 | h1 <;> rcases zmod2_cases (b₂ i) with h2 | h2
  · rw [h1, h2]
  · simp [h1, h2] at hi; norm_num at hi
  · simp [h1, h2] at hi; norm_num at hi
  · rw [h1, h2]

end QubitPauli

/-! ### 2. The Pauli group and Clifford hierarchy (`eq:clifford-hierarchy`) -/

/-- The `ι`-qubit Pauli group `P_n` (with arbitrary unit-modulus global phase). -/
@[expose] def pauliGroup (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (UnitaryOp (ZMod 2) ι) :=
  {P | ∃ (c : ℂ) (hc : ‖c‖ = 1) (a b : ι → ZMod 2),
    P = smulUnitary c hc (stdQuditPauliUnitary a b)}

/-- **Equation `eq:clifford-hierarchy`** (`main.tex:194-197`): the `r`-th level `C_n^r` of the
Clifford hierarchy (`C_n^0 = U(1)·I`, `C_n^1 = P_n`, `C_n^{r+1} = {U | U P_n U† ⊆ C_n^r}`). -/
@[expose] def cliffordHierarchy (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ℕ → Set (UnitaryOp (ZMod 2) ι)
  | 0 => {U | ∃ (c : ℂ) (hc : ‖c‖ = 1), U = smulUnitary c hc (LinearIsometryEquiv.refl ℂ _)}
  | 1 => pauliGroup ι
  | r + 2 => {U | ∀ P ∈ pauliGroup ι, conjUnitary U P ∈ cliffordHierarchy ι (r + 1)}

section CliffordHierarchyBasic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conjUnitary_eq_comp (U V : UnitaryOp (ZMod 2) ι) :
    conjUnitary U V = compUnitary U (compUnitary V U.symm) := by
  ext ψ; simp

@[simp]
theorem smulUnitary_one (U : UnitaryOp (ZMod 2) ι) :
    smulUnitary (1 : ℂ) norm_one U = U := by
  ext ψ; simp

theorem smulUnitary_smulUnitary (c₁ c₂ : ℂ) (h₁ : ‖c₁‖ = 1) (h₂ : ‖c₂‖ = 1)
    (U : UnitaryOp (ZMod 2) ι) :
    smulUnitary c₁ h₁ (smulUnitary c₂ h₂ U) =
      smulUnitary (c₁ * c₂) (by rw [norm_mul, h₁, h₂, mul_one]) U := by
  ext ψ; simp [mul_smul]

theorem compUnitary_smulUnitary_left (c : ℂ) (hc : ‖c‖ = 1) (U V : UnitaryOp (ZMod 2) ι) :
    compUnitary (smulUnitary c hc U) V = smulUnitary c hc (compUnitary U V) := by
  ext ψ; simp

theorem compUnitary_smulUnitary_right (c : ℂ) (hc : ‖c‖ = 1) (U V : UnitaryOp (ZMod 2) ι) :
    compUnitary U (smulUnitary c hc V) = smulUnitary c hc (compUnitary U V) := by
  ext ψ; simp [map_smul]

theorem smulUnitary_symm (c : ℂ) (hc : ‖c‖ = 1) (U : UnitaryOp (ZMod 2) ι) :
    (smulUnitary c hc U).symm =
      smulUnitary c⁻¹ (by rw [norm_inv, hc, inv_one]) U.symm := by
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; norm_num at hc
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (smulUnitary c hc U).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [smulUnitary_apply, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
    inv_mul_cancel₀ hc0, one_smul]

theorem conjUnitary_smulUnitary_left (c : ℂ) (hc : ‖c‖ = 1) (U V : UnitaryOp (ZMod 2) ι) :
    conjUnitary (smulUnitary c hc U) V = conjUnitary U V := by
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; norm_num at hc
  apply LinearIsometryEquiv.ext
  intro ψ
  simp only [conjUnitary_apply, smulUnitary_symm, smulUnitary_apply, map_smul, smul_smul,
    inv_mul_cancel₀ hc0, one_smul]

theorem conjUnitary_smulUnitary_right (c : ℂ) (hc : ‖c‖ = 1) (U V : UnitaryOp (ZMod 2) ι) :
    conjUnitary U (smulUnitary c hc V) = smulUnitary c hc (conjUnitary U V) := by
  ext ψ; simp [map_smul]

theorem conjUnitary_comp (U V W : UnitaryOp (ZMod 2) ι) :
    conjUnitary (compUnitary U V) W = conjUnitary U (conjUnitary V W) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  have hsymm : (compUnitary U V).symm ψ = V.symm (U.symm ψ) := by
    apply (compUnitary U V).injective
    simp
  simp [conjUnitary_apply, hsymm]

theorem conjUnitary_mul (U V W : UnitaryOp (ZMod 2) ι) :
    conjUnitary U (compUnitary V W) = compUnitary (conjUnitary U V) (conjUnitary U W) := by
  ext ψ; simp

@[simp]
theorem conjUnitary_refl_left (U : UnitaryOp (ZMod 2) ι) :
    conjUnitary (LinearIsometryEquiv.refl ℂ _) U = U := by
  apply LinearIsometryEquiv.ext; intro ψ
  rw [conjUnitary_apply]
  rfl

@[simp]
theorem conjUnitary_refl_right (U : UnitaryOp (ZMod 2) ι) :
    conjUnitary U (LinearIsometryEquiv.refl ℂ _) = LinearIsometryEquiv.refl ℂ _ := by
  ext ψ; simp

theorem stdQuditPauliUnitary_mem_pauliGroup (a b : ι → ZMod 2) :
    stdQuditPauliUnitary a b ∈ pauliGroup ι :=
  ⟨1, norm_one, a, b, (smulUnitary_one _).symm⟩

theorem smulUnitary_mem_pauliGroup {c : ℂ} (hc : ‖c‖ = 1) {P : UnitaryOp (ZMod 2) ι}
    (hP : P ∈ pauliGroup ι) : smulUnitary c hc P ∈ pauliGroup ι := by
  obtain ⟨c', hc', a, b, rfl⟩ := hP
  exact ⟨c * c', by rw [norm_mul, hc, hc', mul_one], a, b, smulUnitary_smulUnitary c c' hc hc' _⟩

theorem compUnitary_mem_pauliGroup {P Q : UnitaryOp (ZMod 2) ι}
    (hP : P ∈ pauliGroup ι) (hQ : Q ∈ pauliGroup ι) : compUnitary P Q ∈ pauliGroup ι := by
  obtain ⟨c₁, h₁, a₁, b₁, rfl⟩ := hP
  obtain ⟨c₂, h₂, a₂, b₂, rfl⟩ := hQ
  rw [compUnitary_smulUnitary_left, compUnitary_smulUnitary_right, stdQuditPauliUnitary_comp_zmod2]
  exact smulUnitary_mem_pauliGroup _ (smulUnitary_mem_pauliGroup _ (smulUnitary_mem_pauliGroup _
    (stdQuditPauliUnitary_mem_pauliGroup _ _)))

theorem symm_mem_pauliGroup {P : UnitaryOp (ZMod 2) ι} (hP : P ∈ pauliGroup ι) :
    P.symm ∈ pauliGroup ι := by
  obtain ⟨c, hc, a, b, rfl⟩ := hP
  rw [smulUnitary_symm, stdQuditPauliUnitary_symm_zmod2]
  exact smulUnitary_mem_pauliGroup _ (smulUnitary_mem_pauliGroup _
    (stdQuditPauliUnitary_mem_pauliGroup _ _))

theorem conjUnitary_mem_pauliGroup {P Q : UnitaryOp (ZMod 2) ι}
    (hP : P ∈ pauliGroup ι) (hQ : Q ∈ pauliGroup ι) : conjUnitary P Q ∈ pauliGroup ι := by
  rw [conjUnitary_eq_comp]
  exact compUnitary_mem_pauliGroup hP (compUnitary_mem_pauliGroup hQ (symm_mem_pauliGroup hP))

theorem smulUnitary_mem_cliffordHierarchy_iff (r : ℕ) (c : ℂ) (hc : ‖c‖ = 1)
    (U : UnitaryOp (ZMod 2) ι) :
    smulUnitary c hc U ∈ cliffordHierarchy ι r ↔ U ∈ cliffordHierarchy ι r := by
  match r with
  | 0 =>
    constructor
    · rintro ⟨c', hc', h⟩
      refine ⟨c⁻¹ * c', by rw [norm_mul, norm_inv, hc, hc', inv_one, mul_one], ?_⟩
      have hc0 : c ≠ 0 := by intro hz; rw [hz, norm_zero] at hc; norm_num at hc
      apply LinearIsometryEquiv.ext
      intro ψ
      rw [smulUnitary_apply]
      have := congrArg (fun (V : UnitaryOp (ZMod 2) ι) ↦ c⁻¹ • V ψ) h
      simp only [smulUnitary_apply, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
      exact this
    · rintro ⟨c', hc', rfl⟩
      exact ⟨c * c', by rw [norm_mul, hc, hc', mul_one], smulUnitary_smulUnitary _ _ _ _ _⟩
  | 1 =>
    constructor
    · intro h
      have hc0 : c ≠ 0 := by intro hz; rw [hz, norm_zero] at hc; norm_num at hc
      have h' : smulUnitary c⁻¹ (by rw [norm_inv, hc, inv_one]) (smulUnitary c hc U) ∈
          pauliGroup ι :=
        smulUnitary_mem_pauliGroup (c := c⁻¹) (by rw [norm_inv, hc, inv_one]) h
      rw [smulUnitary_smulUnitary] at h'
      have heq :
          smulUnitary (c⁻¹ * c) (by rw [norm_mul, norm_inv, hc, inv_one, mul_one]) U = U := by
        apply LinearIsometryEquiv.ext; intro ψ
        simp [inv_mul_cancel₀ hc0]
      rwa [heq] at h'
    · exact smulUnitary_mem_pauliGroup hc
  | r + 2 =>
    simp only [cliffordHierarchy, Set.mem_ofPred_eq, conjUnitary_smulUnitary_left]

theorem refl_mem_cliffordHierarchy (r : ℕ) :
    (LinearIsometryEquiv.refl ℂ _ : UnitaryOp (ZMod 2) ι) ∈ cliffordHierarchy ι r := by
  match r with
  | 0 => exact ⟨1, norm_one, (smulUnitary_one _).symm⟩
  | 1 => exact ⟨1, norm_one, 0, 0, by simp⟩
  | r + 2 =>
    intro P hP
    rw [conjUnitary_refl_left]
    exact cliffordHierarchy_mono_aux r hP
where
  cliffordHierarchy_mono_aux : ∀ k, pauliGroup ι ⊆ cliffordHierarchy ι (k + 1)
    | 0 => Set.Subset.rfl
    | k + 1 => fun P hP Q hQ ↦ cliffordHierarchy_mono_aux k (conjUnitary_mem_pauliGroup hP hQ)

/-- The Clifford hierarchy is nested: `C_n^{r₁} ⊆ C_n^{r₂}` whenever `r₁ ≤ r₂`. -/
theorem cliffordHierarchy_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    cliffordHierarchy ι r₁ ⊆ cliffordHierarchy ι r₂ := by
  have hstep : ∀ r, cliffordHierarchy ι r ⊆ cliffordHierarchy ι (r + 1) := by
    intro r
    induction r with
    | zero =>
      rintro U ⟨c, hc, rfl⟩
      exact ⟨c, hc, 0, 0, by simp⟩
    | succ r ih =>
      cases r with
      | zero =>
        intro P hP Q hQ
        exact conjUnitary_mem_pauliGroup hP hQ
      | succ r =>
        intro U hU P hP
        exact ih (hU P hP)
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (hstep _)

/-- The Clifford group `C_n^2` is closed under composition. -/
theorem compUnitary_mem_clifford {U V : UnitaryOp (ZMod 2) ι}
    (hU : U ∈ cliffordHierarchy ι 2) (hV : V ∈ cliffordHierarchy ι 2) :
    compUnitary U V ∈ cliffordHierarchy ι 2 := by
  intro P hP
  rw [conjUnitary_comp]
  exact hU _ (hV P hP)

/-- The Clifford group `C_n^2` is closed under inversion. -/
theorem symm_mem_clifford {U : UnitaryOp (ZMod 2) ι} (hU : U ∈ cliffordHierarchy ι 2) :
    U.symm ∈ cliffordHierarchy ι 2 := by
  have hbij : ∀ p : (ι → ZMod 2) × (ι → ZMod 2),
      ∃ q : (ι → ZMod 2) × (ι → ZMod 2), ∃ (c : ℂ) (hc : ‖c‖ = 1),
        conjUnitary U (stdQuditPauliUnitary q.1 q.2) =
          smulUnitary c hc (stdQuditPauliUnitary p.1 p.2) := by
    let f : (ι → ZMod 2) × (ι → ZMod 2) → (ι → ZMod 2) × (ι → ZMod 2) := fun q ↦
      let h := hU _ (stdQuditPauliUnitary_mem_pauliGroup q.1 q.2)
      (h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose)
    have hf_spec : ∀ q, ∃ (c : ℂ) (hc : ‖c‖ = 1),
        conjUnitary U (stdQuditPauliUnitary q.1 q.2) =
          smulUnitary c hc (stdQuditPauliUnitary (f q).1 (f q).2) := by
      intro q
      let h := hU _ (stdQuditPauliUnitary_mem_pauliGroup q.1 q.2)
      exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose_spec⟩
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hfq
      obtain ⟨c₁, h₁, heq₁⟩ := hf_spec q₁
      obtain ⟨c₂, h₂, heq₂⟩ := hf_spec q₂
      rw [hfq] at heq₁
      have hconj : conjUnitary U (stdQuditPauliUnitary q₁.1 q₁.2) =
          smulUnitary (c₁ * c₂⁻¹) (by rw [norm_mul, norm_inv, h₁, h₂, inv_one, mul_one])
            (conjUnitary U (stdQuditPauliUnitary q₂.1 q₂.2)) := by
        have hc₂ : c₂ ≠ 0 := by intro hz; rw [hz, norm_zero] at h₂; norm_num at h₂
        rw [heq₁, heq₂, smulUnitary_smulUnitary]
        have : c₁ * c₂⁻¹ * c₂ = c₁ := by field_simp [hc₂]
        apply LinearIsometryEquiv.ext; intro ψ; simp [this]
      have hconj' := congrArg (conjUnitary U.symm) hconj
      simp only [conjUnitary_smulUnitary_right, ← conjUnitary_comp, compUnitary_symm_left,
        conjUnitary_refl_left] at hconj'
      have heq0 : smulUnitary (1 : ℂ) norm_one (stdQuditPauliUnitary q₁.1 q₁.2) =
          smulUnitary (c₁ * c₂⁻¹) (by rw [norm_mul, norm_inv, h₁, h₂, inv_one, mul_one])
            (stdQuditPauliUnitary q₂.1 q₂.2) := by
        simpa using hconj'
      have ⟨_, ha, hb⟩ := smul_stdQuditPauliUnitary_injective heq0
      exact Prod.ext ha hb
    intro p
    obtain ⟨q, hq⟩ := Finite.surjective_of_injective hf_inj p
    obtain ⟨c, hc, heq⟩ := hf_spec q
    exact ⟨q, c, hc, hq ▸ heq⟩
  intro P hP
  obtain ⟨c₀, hc₀, a, b, rfl⟩ := hP
  obtain ⟨q, c, hc, hq⟩ := hbij (a, b)
  have h1 := congrArg (conjUnitary U.symm) hq
  simp only [← conjUnitary_comp, compUnitary_symm_left, conjUnitary_refl_left,
    conjUnitary_smulUnitary_right] at h1
  have hc_ne : c ≠ 0 := by intro hz; rw [hz, norm_zero] at hc; norm_num at hc
  have h2 : conjUnitary U.symm (stdQuditPauliUnitary a b) =
      smulUnitary c⁻¹ (by rw [norm_inv, hc, inv_one]) (stdQuditPauliUnitary q.1 q.2) := by
    apply LinearIsometryEquiv.ext; intro ψ
    rw [smulUnitary_apply]
    have := congrArg (fun (V : UnitaryOp (ZMod 2) ι) ↦ c⁻¹ • V ψ) h1
    simp only [smulUnitary_apply, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at this
    exact this.symm
  rw [conjUnitary_smulUnitary_right, h2]
  exact smulUnitary_mem_pauliGroup _ (smulUnitary_mem_pauliGroup _
    (stdQuditPauliUnitary_mem_pauliGroup _ _))

end CliffordHierarchyBasic

/-! ### 3. Explicit single- and two-qubit Clifford gates -/

/-- The single-qubit identity gate `I`. -/
noncomputable def gateI1 : UnitaryOp (ZMod 2) (Fin 1) :=
  LinearIsometryEquiv.refl ℂ _

/-- The single-qubit Pauli `X` gate. -/
noncomputable def gateX1 : UnitaryOp (ZMod 2) (Fin 1) :=
  stdQuditPauliUnitary (fun _ ↦ 1) (fun _ ↦ 0)

/-- The single-qubit Pauli `Z` gate. -/
noncomputable def gateZ1 : UnitaryOp (ZMod 2) (Fin 1) :=
  stdQuditPauliUnitary (fun _ ↦ 0) (fun _ ↦ 1)

theorem gateI1_eq : gateI1 = LinearIsometryEquiv.refl ℂ _ := by rfl

theorem gateX1_eq : gateX1 = stdQuditPauliUnitary (fun _ ↦ 1) (fun _ ↦ 0) := by rfl

theorem gateZ1_eq : gateZ1 = stdQuditPauliUnitary (fun _ ↦ 0) (fun _ ↦ 1) := by rfl

/-- The single-qubit phase gate `P = diag(1, i)`. -/
noncomputable def gateP1 : UnitaryOp (ZMod 2) (Fin 1) where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
        (if x 0 = 0 then (1 : ℂ) else Complex.I) * ψ.ofLp x)
      invFun := fun ψ ↦ WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
        (if x 0 = 0 then (1 : ℂ) else -Complex.I) * ψ.ofLp x)
      map_add' := fun u v ↦ by ext x; simp [mul_add]
      map_smul' := fun c u ↦ by
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      left_inv := fun ψ ↦ by
        ext x
        change (if x 0 = 0 then (1 : ℂ) else -Complex.I) *
          ((if x 0 = 0 then (1 : ℂ) else Complex.I) * ψ.ofLp x) = ψ.ofLp x
        split_ifs <;> simp [← mul_assoc]
      right_inv := fun ψ ↦ by
        ext x
        change (if x 0 = 0 then (1 : ℂ) else Complex.I) *
          ((if x 0 = 0 then (1 : ℂ) else -Complex.I) * ψ.ofLp x) = ψ.ofLp x
        split_ifs <;> simp [← mul_assoc] }
  norm_map' := fun ψ ↦ by
    change ‖WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
      (if x 0 = 0 then (1 : ℂ) else Complex.I) * ψ.ofLp x)‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
        (if x 0 = 0 then (1 : ℂ) else Complex.I) * ψ.ofLp x)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change ‖(if x 0 = 0 then (1 : ℂ) else Complex.I) * ψ.ofLp x‖ ^ 2 = ‖ψ.ofLp x‖ ^ 2
      rw [norm_mul]
      split_ifs <;> simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
      (if x 0 = 0 then (1 : ℂ) else Complex.I) * ψ.ofLp x)), norm_nonneg ψ]

theorem gateP1_apply (ψ : QuditSpace (ZMod 2) (Fin 1)) (x : Fin 1 → ZMod 2) :
    (gateP1 ψ).ofLp x = (if x 0 = 0 then (1 : ℂ) else Complex.I) * ψ.ofLp x := by rfl

theorem gateP1_symm_apply (ψ : QuditSpace (ZMod 2) (Fin 1)) (x : Fin 1 → ZMod 2) :
    (gateP1.symm ψ).ofLp x = (if x 0 = 0 then (1 : ℂ) else -Complex.I) * ψ.ofLp x := by rfl

private lemma hadamard_inv_sqrt2_sq :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma gateH1_invol (ψ : QuditSpace (ZMod 2) (Fin 1)) :
    WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        ((WithLp.toLp 2 (fun y : Fin 1 → ZMod 2 ↦
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (ψ.ofLp (fun _ ↦ 0) + (if y 0 = 0 then (1 : ℂ) else -1) * ψ.ofLp (fun _ ↦ 1)))).ofLp
              (fun _ ↦ 0) +
          (if x 0 = 0 then (1 : ℂ) else -1) *
            (WithLp.toLp 2 (fun y : Fin 1 → ZMod 2 ↦
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (ψ.ofLp (fun _ ↦ 0) + (if y 0 = 0 then (1 : ℂ) else -1) *
                  ψ.ofLp (fun _ ↦ 1)))).ofLp (fun _ ↦ 1))) = ψ := by
  ext x
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  change ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (fun _ ↦ 0) + 1 * ψ.ofLp (fun _ ↦ 1)) +
      (if x 0 = 0 then (1 : ℂ) else -1) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (fun _ ↦ 0) +
          (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) * ψ.ofLp (fun _ ↦ 1)))) = ψ.ofLp x
  simp only [h10, ↓reduceIte]
  rcases zmod2_cases (x 0) with hx | hx
  · have hx0 : x = fun _ ↦ 0 := by ext i; fin_cases i; exact hx
    subst hx0
    simp only [↓reduceIte]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (fun _ ↦ 0) + 1 * ψ.ofLp (fun _ ↦ 1)) +
            1 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (fun _ ↦ 0) + (-1) * ψ.ofLp (fun _ ↦ 1))))
        = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * 2 *
            ψ.ofLp (fun _ ↦ 0) := by ring
      _ = ψ.ofLp (fun _ ↦ 0) := by rw [hadamard_inv_sqrt2_sq]; ring
  · have hx1 : x = fun _ ↦ 1 := by ext i; fin_cases i; exact hx
    subst hx1
    simp only [h10, ↓reduceIte]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (fun _ ↦ 0) + 1 * ψ.ofLp (fun _ ↦ 1)) +
            (-1) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (ψ.ofLp (fun _ ↦ 0) + (-1) * ψ.ofLp (fun _ ↦ 1))))
        = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * 2 *
            ψ.ofLp (fun _ ↦ 1) := by ring
      _ = ψ.ofLp (fun _ ↦ 1) := by rw [hadamard_inv_sqrt2_sq]; ring

/-- The single-qubit Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def gateH1 : UnitaryOp (ZMod 2) (Fin 1) where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (ψ.ofLp (fun _ ↦ 0) + (if x 0 = 0 then (1 : ℂ) else -1) * ψ.ofLp (fun _ ↦ 1)))
      invFun := fun ψ ↦ WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (ψ.ofLp (fun _ ↦ 0) + (if x 0 = 0 then (1 : ℂ) else -1) * ψ.ofLp (fun _ ↦ 1)))
      map_add' := fun u v ↦ by
        ext x
        simp only [PiLp.add_apply]
        ring
      map_smul' := fun c u ↦ by
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      left_inv := gateH1_invol
      right_inv := gateH1_invol }
  norm_map' := fun ψ ↦ by
    change ‖WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (ψ.ofLp (fun _ ↦ 0) + (if x 0 = 0 then (1 : ℂ) else -1) * ψ.ofLp (fun _ ↦ 1)))‖ = ‖ψ‖
    have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases zmod2_cases (x 0) with hx | hx
      · left; ext i; fin_cases i; exact hx
      · right; ext i; fin_cases i; exact hx
    have hne : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ : Fin 1 ↦ (1 : ZMod 2)) := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have hsq : ‖WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (ψ.ofLp (fun _ ↦ 0) + (if x 0 = 0 then (1 : ℂ) else -1) * ψ.ofLp (fun _ ↦ 1)))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, huniv, Finset.sum_pair hne,
        Finset.sum_pair hne]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      change ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (fun _ ↦ 0) + 1 * ψ.ofLp (fun _ ↦ 1))‖ ^ 2 +
          ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (ψ.ofLp (fun _ ↦ 0) + (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) *
              ψ.ofLp (fun _ ↦ 1))‖ ^ 2 =
        ‖ψ.ofLp (fun _ ↦ 0)‖ ^ 2 + ‖ψ.ofLp (fun _ ↦ 1)‖ ^ 2
      simp only [h10, ↓reduceIte]
      have hnorm : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
          Real.sq_sqrt (by norm_num)]
      have hpar : ‖ψ.ofLp (fun _ ↦ 0) + ψ.ofLp (fun _ ↦ 1)‖ ^ 2 +
          ‖ψ.ofLp (fun _ ↦ 0) - ψ.ofLp (fun _ ↦ 1)‖ ^ 2 =
          2 * (‖ψ.ofLp (fun _ ↦ 0)‖ ^ 2 + ‖ψ.ofLp (fun _ ↦ 1)‖ ^ 2) := by
        have hp := parallelogram_law_with_norm ℂ (ψ.ofLp (fun _ ↦ 0)) (ψ.ofLp (fun _ ↦ 1))
        linarith [sq (‖ψ.ofLp (fun _ ↦ 0) + ψ.ofLp (fun _ ↦ 1)‖),
          sq (‖ψ.ofLp (fun _ ↦ 0) - ψ.ofLp (fun _ ↦ 1)‖),
          sq (‖ψ.ofLp (fun _ ↦ 0)‖), sq (‖ψ.ofLp (fun _ ↦ 1)‖)]
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, norm_mul, mul_pow, hnorm]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun x : Fin 1 → ZMod 2 ↦
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (ψ.ofLp (fun _ ↦ 0) + (if x 0 = 0 then (1 : ℂ) else -1) * ψ.ofLp (fun _ ↦ 1)))),
      norm_nonneg ψ]

theorem gateH1_apply (ψ : QuditSpace (ZMod 2) (Fin 1)) (x : Fin 1 → ZMod 2) :
    (gateH1 ψ).ofLp x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (ψ.ofLp (fun _ ↦ 0) + (if x 0 = 0 then (1 : ℂ) else -1) * ψ.ofLp (fun _ ↦ 1)) := by rfl

theorem gateH1_symm : gateH1.symm = gateH1 := by
  apply LinearIsometryEquiv.ext; intro ψ
  apply gateH1.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (gateH1_invol ψ).symm

/-- Single-qubit Clifford gate `PH = P ∘ H`. -/
noncomputable def gatePH1 : UnitaryOp (ZMod 2) (Fin 1) := compUnitary gateP1 gateH1

/-- Single-qubit Clifford gate `HP = H ∘ P`. -/
noncomputable def gateHP1 : UnitaryOp (ZMod 2) (Fin 1) := compUnitary gateH1 gateP1

/-- Single-qubit Clifford gate `PHP = P ∘ H ∘ P`. -/
noncomputable def gatePHP1 : UnitaryOp (ZMod 2) (Fin 1) := compUnitary gateP1 gateHP1

/-- The two-qubit `CNOT` gate (control qubit `0`, target qubit `1`). -/
noncomputable def gateCNOT : UnitaryOp (ZMod 2) (Fin 2) where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦
        ψ.ofLp (fun i ↦ if i = 0 then x 0 else x 1 + x 0))
      invFun := fun ψ ↦ WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦
        ψ.ofLp (fun i ↦ if i = 0 then x 0 else x 1 + x 0))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ψ ↦ by
        ext x; change ψ.ofLp _ = ψ.ofLp x
        exact congrArg ψ.ofLp (by
          ext i; fin_cases i
          · simp
          · simp [add_assoc, CharTwo.add_self_eq_zero])
      right_inv := fun ψ ↦ by
        ext x; change ψ.ofLp _ = ψ.ofLp x
        exact congrArg ψ.ofLp (by
          ext i; fin_cases i
          · simp
          · simp [add_assoc, CharTwo.add_self_eq_zero]) }
  norm_map' := fun ψ ↦ by
    let e : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2) :=
      { toFun := fun x i ↦ if i = 0 then x 0 else x 1 + x 0
        invFun := fun x i ↦ if i = 0 then x 0 else x 1 + x 0
        left_inv := fun x ↦ by
          ext i; fin_cases i <;> simp [add_assoc, CharTwo.add_self_eq_zero]
        right_inv := fun x ↦ by
          ext i; fin_cases i <;> simp [add_assoc, CharTwo.add_self_eq_zero] }
    change ‖WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦ ψ.ofLp (e x))‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦ ψ.ofLp (e x))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e (fun x ↦ ‖ψ.ofLp x‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦ ψ.ofLp (e x))),
      norm_nonneg ψ]

theorem gateCNOT_apply (ψ : QuditSpace (ZMod 2) (Fin 2)) (x : Fin 2 → ZMod 2) :
    (gateCNOT ψ).ofLp x = ψ.ofLp (fun i ↦ if i = 0 then x 0 else x 1 + x 0) := by rfl

/-- The two-qubit controlled-`Z` gate `CZ`. -/
noncomputable def gateCZ : UnitaryOp (ZMod 2) (Fin 2) where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦
        (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * ψ.ofLp x)
      invFun := fun ψ ↦ WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦
        (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * ψ.ofLp x)
      map_add' := fun _ _ ↦ by ext x; simp [mul_add]
      map_smul' := fun c u ↦ by
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      left_inv := fun ψ ↦ by
        ext x; change (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) *
          ((if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * ψ.ofLp x) = ψ.ofLp x
        split_ifs <;> simp
      right_inv := fun ψ ↦ by
        ext x; change (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) *
          ((if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * ψ.ofLp x) = ψ.ofLp x
        split_ifs <;> simp }
  norm_map' := fun ψ ↦ by
    change ‖WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦
      (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * ψ.ofLp x)‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦
        (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * ψ.ofLp x)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change ‖(if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * ψ.ofLp x‖ ^ 2 = ‖ψ.ofLp x‖ ^ 2
      rw [norm_mul]
      split_ifs <;> simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦
      (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * ψ.ofLp x)), norm_nonneg ψ]

theorem gateCZ_apply (ψ : QuditSpace (ZMod 2) (Fin 2)) (x : Fin 2 → ZMod 2) :
    (gateCZ ψ).ofLp x = (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * ψ.ofLp x := by rfl

/-- The two-qubit `SWAP` gate. -/
noncomputable def gateSWAP : UnitaryOp (ZMod 2) (Fin 2) where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦ ψ.ofLp (x ∘ Equiv.swap 0 1))
      invFun := fun ψ ↦ WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦ ψ.ofLp (x ∘ Equiv.swap 0 1))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ψ ↦ by
        ext x; change ψ.ofLp _ = ψ.ofLp x
        exact congrArg ψ.ofLp (by ext i; simp)
      right_inv := fun ψ ↦ by
        ext x; change ψ.ofLp _ = ψ.ofLp x
        exact congrArg ψ.ofLp (by ext i; simp) }
  norm_map' := fun ψ ↦ by
    let e : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2) :=
      Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (ZMod 2))
    change ‖WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦ ψ.ofLp (e x))‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦ ψ.ofLp (e x))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e (fun x ↦ ‖ψ.ofLp x‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun x : Fin 2 → ZMod 2 ↦ ψ.ofLp (e x))),
      norm_nonneg ψ]

theorem gateSWAP_apply (ψ : QuditSpace (ZMod 2) (Fin 2)) (x : Fin 2 → ZMod 2) :
    (gateSWAP ψ).ofLp x = ψ.ofLp (x ∘ Equiv.swap 0 1) := by rfl

/-! ### 4. Single-qubit Clifford conjugation table (`main.tex:504-509`) -/

theorem conj_gateP1_X :
    conjUnitary gateP1 gateX1 =
      smulUnitary (-Complex.I) (by simp) (stdQuditPauliUnitary (fun _ ↦ 1) (fun _ ↦ 1)) := by
  ext ψ x
  simp only [conjUnitary_apply, gateP1_apply, gateX1, stdQuditPauliUnitary_apply,
    stdQuditPauli_apply, gateP1_symm_apply, smulUnitary_apply, PiLp.smul_apply, smul_eq_mul,
    Pi.sub_apply]
  rcases zmod2_cases (x 0) with hx | hx
  · have hx0 : x = fun _ ↦ 0 := by ext i; fin_cases i; exact hx
    subst hx0
    have hdot0 : ((fun _ : Fin 1 ↦ (0 : ZMod 2)) ⬝ᵥ (fun _ ↦ 0)) = 0 := by decide
    have hdot1 : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 0)) = 0 := by decide
    simp [hdot0, hdot1]
  · have hx1 : x = fun _ ↦ 1 := by ext i; fin_cases i; exact hx
    subst hx1
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hdot0 : ((fun _ : Fin 1 ↦ (0 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1)) = 0 := by decide
    have hdot1 : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1)) = 1 := by decide
    simp [h10, hdot0, hdot1, primitiveChar_zmod2_one]

theorem conj_gateP1_Z : conjUnitary gateP1 gateZ1 = gateZ1 := by
  ext ψ x
  simp only [conjUnitary_apply, gateP1_apply, gateZ1, stdQuditPauliUnitary_apply,
    stdQuditPauli_apply, gateP1_symm_apply]
  rcases zmod2_cases (x 0) with hx | hx
  · simp [hx]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [Pi.sub_apply, sub_zero, hx, h10, ↓reduceIte]
    ring_nf
    simp

theorem conj_gateH1_X : conjUnitary gateH1 gateX1 = gateZ1 := by
  ext ψ x
  simp only [conjUnitary_apply, gateH1_apply, gateH1_symm, gateX1, gateZ1,
    stdQuditPauliUnitary_apply, stdQuditPauli_apply]
  have hsub0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) - (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext i; fin_cases i; decide
  have hsub1 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) - (fun _ ↦ 1) = fun _ ↦ 0 := by
    ext i; fin_cases i; decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hdot00 : ((fun _ : Fin 1 ↦ (0 : ZMod 2)) ⬝ᵥ (fun _ ↦ 0)) = 0 := by decide
  have hdot01 : ((fun _ : Fin 1 ↦ (0 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1)) = 0 := by decide
  rw [hsub0, hsub1, hdot00, hdot01]
  simp only [AddChar.map_zero_eq_one, one_mul, h10, ↓reduceIte]
  rcases zmod2_cases (x 0) with hx | hx
  · have hx0 : x = fun _ ↦ 0 := by ext i; fin_cases i; exact hx
    subst hx0
    have hdotz : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 0)) = 0 := by decide
    have hsubz : (fun _ : Fin 1 ↦ (0 : ZMod 2)) - (fun _ ↦ 0) = fun _ ↦ 0 := by ext; simp
    simp only [hdotz, hsubz, AddChar.map_zero_eq_one, one_mul, ↓reduceIte]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (fun _ ↦ 0) + (-1) * ψ.ofLp (fun _ ↦ 1)) +
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (fun _ ↦ 0) + ψ.ofLp (fun _ ↦ 1)))
        = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * 2 *
            ψ.ofLp (fun _ ↦ 0) := by ring
      _ = ψ.ofLp (fun _ ↦ 0) := by rw [hadamard_inv_sqrt2_sq]; ring
  · have hx1 : x = fun _ ↦ 1 := by ext i; fin_cases i; exact hx
    subst hx1
    have hdotz : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1)) = 1 := by decide
    have hsubz : (fun _ : Fin 1 ↦ (1 : ZMod 2)) - (fun _ ↦ 0) = fun _ ↦ 1 := by ext; simp
    simp only [hdotz, hsubz, primitiveChar_zmod2_one, h10, ↓reduceIte]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (fun _ ↦ 0) + (-1) * ψ.ofLp (fun _ ↦ 1)) +
            (-1) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (fun _ ↦ 0) + ψ.ofLp (fun _ ↦ 1))))
        = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * (-2) *
            ψ.ofLp (fun _ ↦ 1) := by ring
      _ = (-1) * ψ.ofLp (fun _ ↦ 1) := by rw [hadamard_inv_sqrt2_sq]; ring

theorem conj_gateH1_Z : conjUnitary gateH1 gateZ1 = gateX1 := by
  have h := congrArg (conjUnitary gateH1) conj_gateH1_X
  rw [← conjUnitary_comp] at h
  have hsq : compUnitary gateH1 gateH1 = LinearIsometryEquiv.refl ℂ _ := by
    nth_rw 2 [← gateH1_symm]
    exact compUnitary_symm_right gateH1
  rw [hsq, conjUnitary_refl_left] at h
  exact h.symm

/-- The 6-element canonical single-qubit Clifford set `C_{P,H} = {I, P, HP, PHP, PH, H}`
(`main.tex:484, 504-509`). -/
inductive SmallClifford : Type
  | I | P | HP | PHP | PH | H
  deriving DecidableEq

instance : Fintype SmallClifford where
  elems := {.I, .P, .HP, .PHP, .PH, .H}
  complete := fun x ↦ by cases x <;> simp

namespace SmallClifford

/-- The unitary operator corresponding to each element of `C_{P,H}`. -/
noncomputable def toUnitary : SmallClifford → UnitaryOp (ZMod 2) (Fin 1)
  | .I => gateI1
  | .P => gateP1
  | .HP => gateHP1
  | .PHP => gatePHP1
  | .PH => gatePH1
  | .H => gateH1

theorem toUnitary_I : SmallClifford.I.toUnitary = LinearIsometryEquiv.refl ℂ _ := by rfl

theorem toUnitary_P : SmallClifford.P.toUnitary = gateP1 := by rfl

theorem toUnitary_HP : SmallClifford.HP.toUnitary = gateHP1 := by rfl

theorem toUnitary_PHP : SmallClifford.PHP.toUnitary = gatePHP1 := by rfl

theorem toUnitary_PH : SmallClifford.PH.toUnitary = gatePH1 := by rfl

theorem toUnitary_H : SmallClifford.H.toUnitary = gateH1 := by rfl

/-- Image of single-qubit `X` under conjugation by `s ∈ C_{P,H}` (up to phase): `(aX, bX)`. -/
@[expose] def xAction : SmallClifford → ZMod 2 × ZMod 2
  | .I => (1, 0)
  | .P => (1, 1)
  | .HP => (1, 1)
  | .PHP => (1, 0)
  | .PH => (0, 1)
  | .H => (0, 1)

@[simp] theorem xAction_I : SmallClifford.I.xAction = (1, 0) := rfl
@[simp] theorem xAction_P : SmallClifford.P.xAction = (1, 1) := rfl
@[simp] theorem xAction_HP : SmallClifford.HP.xAction = (1, 1) := rfl
@[simp] theorem xAction_PHP : SmallClifford.PHP.xAction = (1, 0) := rfl
@[simp] theorem xAction_PH : SmallClifford.PH.xAction = (0, 1) := rfl
@[simp] theorem xAction_H : SmallClifford.H.xAction = (0, 1) := rfl

/-- Image of single-qubit `Z` under conjugation by `s ∈ C_{P,H}` (up to phase): `(aZ, bZ)`. -/
@[expose] def zAction : SmallClifford → ZMod 2 × ZMod 2
  | .I => (0, 1)
  | .P => (0, 1)
  | .HP => (1, 0)
  | .PHP => (1, 1)
  | .PH => (1, 1)
  | .H => (1, 0)

@[simp] theorem zAction_I : SmallClifford.I.zAction = (0, 1) := rfl
@[simp] theorem zAction_P : SmallClifford.P.zAction = (0, 1) := rfl
@[simp] theorem zAction_HP : SmallClifford.HP.zAction = (1, 0) := rfl
@[simp] theorem zAction_PHP : SmallClifford.PHP.zAction = (1, 1) := rfl
@[simp] theorem zAction_PH : SmallClifford.PH.zAction = (1, 1) := rfl
@[simp] theorem zAction_H : SmallClifford.H.zAction = (1, 0) := rfl

private lemma pauli_11_eq_ZX :
    stdQuditPauliUnitary (fun _ : Fin 1 ↦ (1 : ZMod 2)) (fun _ ↦ 1) =
      compUnitary gateZ1 gateX1 := by
  rw [gateZ1, gateX1, stdQuditPauliUnitary_comp_zmod2]
  have h0 : ((fun _ : Fin 1 ↦ (0 : ZMod 2)) ⬝ᵥ (fun _ ↦ 0)) = 0 := by decide
  have ha : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + (fun _ ↦ 1) = fun _ ↦ 1 := by ext; simp
  have hb : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 0) = fun _ ↦ 1 := by ext; simp
  apply LinearIsometryEquiv.ext; intro ψ
  simp [h0, ha, hb]

private lemma conj_gateHP1_X :
    conjUnitary gateHP1 gateX1 =
      smulUnitary Complex.I (by simp) (stdQuditPauliUnitary (fun _ ↦ 1) (fun _ ↦ 1)) := by
  rw [gateHP1, conjUnitary_comp, conj_gateP1_X, conjUnitary_smulUnitary_right, pauli_11_eq_ZX,
    conjUnitary_mul, conj_gateH1_Z, conj_gateH1_X, gateX1, gateZ1,
    stdQuditPauliUnitary_comp_zmod2, smulUnitary_smulUnitary]
  have h1 : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1)) = 1 := by decide
  have ha : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 0) = fun _ ↦ 1 := by ext; simp
  have hb : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + (fun _ ↦ 1) = fun _ ↦ 1 := by ext; simp
  apply LinearIsometryEquiv.ext; intro ψ
  simp [h1, ha, hb, primitiveChar_zmod2_one, pauli_11_eq_ZX, gateZ1, gateX1]

/-- Equations (`cliff:I`)–(`cliff:PHP`) (`main.tex:504-509`): conjugation of `X` by `s ∈ C_{P,H}`.
-/
theorem conj_X (s : SmallClifford) :
    ∃ (c : ℂ) (hc : ‖c‖ = 1),
      conjUnitary s.toUnitary gateX1 =
        smulUnitary c hc (stdQuditPauliUnitary (fun _ ↦ s.xAction.1) (fun _ ↦ s.xAction.2)) := by
  cases s with
  | I => exact ⟨1, norm_one, by simp [toUnitary, gateI1, gateX1, xAction]⟩
  | P => exact ⟨-Complex.I, by simp, conj_gateP1_X⟩
  | H => exact ⟨1, norm_one, by simpa [toUnitary, xAction, gateZ1] using conj_gateH1_X⟩
  | PH =>
    refine ⟨1, norm_one, ?_⟩
    rw [toUnitary, gatePH1, conjUnitary_comp, conj_gateH1_X, conj_gateP1_Z, smulUnitary_one]
    rfl
  | HP => exact ⟨Complex.I, by simp, conj_gateHP1_X⟩
  | PHP =>
    refine ⟨1, norm_one, ?_⟩
    rw [toUnitary, gatePHP1, conjUnitary_comp, conj_gateHP1_X, conjUnitary_smulUnitary_right,
      pauli_11_eq_ZX, conjUnitary_mul, conj_gateP1_Z, conj_gateP1_X, compUnitary_smulUnitary_right,
      smulUnitary_smulUnitary, gateZ1, stdQuditPauliUnitary_comp_zmod2, smulUnitary_smulUnitary]
    have h0 : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 0)) = 0 := by decide
    have ha : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + (fun _ ↦ 1) = fun _ ↦ 1 := by ext; simp
    have hb : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 1) = fun _ ↦ 0 := by
      ext i; exact CharTwo.add_self_eq_zero (1 : ZMod 2)
    apply LinearIsometryEquiv.ext; intro ψ
    simp [xAction, h0, ha, hb, mul_neg]

/-- Equations (`cliff:I`)–(`cliff:PHP`) (`main.tex:504-509`): conjugation of `Z` by `s ∈ C_{P,H}`.
-/
theorem conj_Z (s : SmallClifford) :
    ∃ (c : ℂ) (hc : ‖c‖ = 1),
      conjUnitary s.toUnitary gateZ1 =
        smulUnitary c hc (stdQuditPauliUnitary (fun _ ↦ s.zAction.1) (fun _ ↦ s.zAction.2)) := by
  cases s with
  | I => exact ⟨1, norm_one, by simp [toUnitary, gateI1, gateZ1, zAction]⟩
  | P => exact ⟨1, norm_one, by simpa [toUnitary, zAction, gateZ1] using conj_gateP1_Z⟩
  | H => exact ⟨1, norm_one, by simpa [toUnitary, zAction, gateX1] using conj_gateH1_Z⟩
  | HP =>
    refine ⟨1, norm_one, ?_⟩
    rw [toUnitary, gateHP1, conjUnitary_comp, conj_gateP1_Z, conj_gateH1_Z, smulUnitary_one]
    rfl
  | PH =>
    refine ⟨-Complex.I, by simp, ?_⟩
    rw [toUnitary, gatePH1, conjUnitary_comp, conj_gateH1_Z, conj_gateP1_X]
    rfl
  | PHP =>
    refine ⟨-Complex.I, by simp, ?_⟩
    rw [toUnitary, gatePHP1, gateHP1, conjUnitary_comp, conjUnitary_comp, conj_gateP1_Z,
      conj_gateH1_Z, conj_gateP1_X]
    rfl

/-- Every element of `C_{P,H}` is a single-qubit Clifford gate (`∈ C_1^2`). -/
theorem toUnitary_mem_clifford (s : SmallClifford) :
    s.toUnitary ∈ cliffordHierarchy (Fin 1) 2 := by
  intro P hP
  obtain ⟨c, hc, a, b, rfl⟩ := hP
  rw [conjUnitary_smulUnitary_right]
  refine smulUnitary_mem_pauliGroup hc ?_
  have hab : stdQuditPauliUnitary a b =
      compUnitary (if b 0 = 1 then gateZ1 else gateI1) (if a 0 = 1 then gateX1 else gateI1) := by
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases zmod2_cases (a 0) with ha | ha <;> rcases zmod2_cases (b 0) with hb | hb
    · have ha' : a = 0 := by ext i; fin_cases i; exact ha
      have hb' : b = 0 := by ext i; fin_cases i; exact hb
      subst ha'; subst hb'; simp [h01, gateI1]
    · have ha' : a = fun _ ↦ 0 := by ext i; fin_cases i; exact ha
      have hb' : b = fun _ ↦ 1 := by ext i; fin_cases i; exact hb
      subst ha'; subst hb'; simp [h01, gateI1, gateZ1]
    · have ha' : a = fun _ ↦ 1 := by ext i; fin_cases i; exact ha
      have hb' : b = fun _ ↦ 0 := by ext i; fin_cases i; exact hb
      subst ha'; subst hb'; simp [h01, gateI1, gateX1]
    · have ha' : a = fun _ ↦ 1 := by ext i; fin_cases i; exact ha
      have hb' : b = fun _ ↦ 1 := by ext i; fin_cases i; exact hb
      subst ha'; subst hb'
      simp only [↓reduceIte]
      exact pauli_11_eq_ZX
  rw [hab, conjUnitary_mul]
  refine compUnitary_mem_pauliGroup ?_ ?_
  · split_ifs
    · obtain ⟨cz, hcz, hz⟩ := s.conj_Z
      rw [hz]; exact smulUnitary_mem_pauliGroup hcz (stdQuditPauliUnitary_mem_pauliGroup _ _)
    · rw [gateI1, conjUnitary_refl_right]
      exact ⟨1, norm_one, 0, 0, by simp⟩
  · split_ifs
    · obtain ⟨cx, hcx, hx⟩ := s.conj_X
      rw [hx]; exact smulUnitary_mem_pauliGroup hcx (stdQuditPauliUnitary_mem_pauliGroup _ _)
    · rw [gateI1, conjUnitary_refl_right]
      exact ⟨1, norm_one, 0, 0, by simp⟩

end SmallClifford

private lemma single_qubit_comm_XZ_eq_smul (R : UnitaryOp (ZMod 2) (Fin 1))
    (hX : conjUnitary R gateX1 = gateX1) (hZ : conjUnitary R gateZ1 = gateZ1) :
    ∃ (c : ℂ) (hc : ‖c‖ = 1), R = smulUnitary c hc (LinearIsometryEquiv.refl ℂ _) := by
  let e0 : Fin 1 → ZMod 2 := fun _ ↦ 0
  let e1 : Fin 1 → ZMod 2 := fun _ ↦ 1
  have h0fun : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
  have hZR : compUnitary R gateZ1 = compUnitary gateZ1 R := by
    have := congrArg (fun V ↦ compUnitary V R) hZ
    rw [conjUnitary_eq_comp, compUnitary_assoc, compUnitary_assoc, compUnitary_symm_left,
      compUnitary_refl_right] at this
    exact this
  have hXR : compUnitary R gateX1 = compUnitary gateX1 R := by
    have := congrArg (fun V ↦ compUnitary V R) hX
    rw [conjUnitary_eq_comp, compUnitary_assoc, compUnitary_assoc, compUnitary_symm_left,
      compUnitary_refl_right] at this
    exact this
  have hdot0 : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ e0) = 0 := by decide
  have hdot1 : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ e1) = 1 := by decide
  have hZ_e0 : gateZ1 (EuclideanSpace.single e0 1) = EuclideanSpace.single e0 1 := by
    ext y
    simp only [gateZ1, stdQuditPauliUnitary_apply, stdQuditPauli_apply, h0fun, sub_zero,
      single_ofLp_apply]
    split_ifs with hy
    · subst hy; simp [hdot0]
    · simp
  have hZ_e1 : gateZ1 (EuclideanSpace.single e1 1) = (-1 : ℂ) • EuclideanSpace.single e1 1 := by
    ext y
    simp only [gateZ1, stdQuditPauliUnitary_apply, stdQuditPauli_apply, h0fun, sub_zero,
      PiLp.smul_apply, smul_eq_mul, single_ofLp_apply]
    split_ifs with hy
    · subst hy; simp [hdot1, primitiveChar_zmod2_one]
    · simp
  have hZ01 : (R (EuclideanSpace.single e0 1)).ofLp e1 = 0 := by
    have h := congrArg (fun (U : UnitaryOp (ZMod 2) (Fin 1)) ↦
      (U (EuclideanSpace.single e0 1)).ofLp e1) hZR
    simp only [compUnitary_apply] at h
    rw [hZ_e0] at h
    simp only [gateZ1, stdQuditPauliUnitary_apply, stdQuditPauli_apply, hdot1,
      primitiveChar_zmod2_one, h0fun, sub_zero, neg_one_mul] at h
    linear_combination (1 / 2 : ℂ) * h
  have hZ10 : (R (EuclideanSpace.single e1 1)).ofLp e0 = 0 := by
    have h := congrArg (fun (U : UnitaryOp (ZMod 2) (Fin 1)) ↦
      (U (EuclideanSpace.single e1 1)).ofLp e0) hZR
    simp only [compUnitary_apply] at h
    rw [hZ_e1, map_smul] at h
    simp only [PiLp.smul_apply, smul_eq_mul, neg_one_mul, gateZ1, stdQuditPauliUnitary_apply,
      stdQuditPauli_apply, hdot0, AddChar.map_zero_eq_one, h0fun, sub_zero, one_mul] at h
    linear_combination (-1 / 2 : ℂ) * h
  have hX_e0 : gateX1 (EuclideanSpace.single e0 1) = EuclideanSpace.single e1 1 := by
    ext y
    simp only [gateX1, stdQuditPauliUnitary_apply, stdQuditPauli_apply, h0fun, zero_dotProduct,
      AddChar.map_zero_eq_one, one_mul, single_ofLp_apply]
    have hiff : y - (fun _ ↦ 1) = e0 ↔ y = e1 := by
      constructor <;> intro hy <;> ext i <;> fin_cases i
      · have h0 := congrFun hy 0; change y 0 - 1 = (0 : ZMod 2) at h0
        rcases zmod2_cases (y 0) with hy0 | hy0
        · rw [hy0] at h0; exact absurd h0 (by decide)
        · exact hy0
      · have h0 := congrFun hy 0; change y 0 = (1 : ZMod 2) at h0
        change y 0 - 1 = (0 : ZMod 2); rw [h0]; decide
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hdiag : (R (EuclideanSpace.single e1 1)).ofLp e1 =
      (R (EuclideanSpace.single e0 1)).ofLp e0 := by
    have h := congrArg (fun (U : UnitaryOp (ZMod 2) (Fin 1)) ↦
      (U (EuclideanSpace.single e0 1)).ofLp e1) hXR
    have he10 : e1 - (fun _ ↦ 1) = e0 := by ext i; fin_cases i; decide
    simp only [compUnitary_apply] at h
    rw [hX_e0] at h
    simp only [gateX1, stdQuditPauliUnitary_apply, stdQuditPauli_apply, h0fun, zero_dotProduct,
      AddChar.map_zero_eq_one, one_mul, he10] at h
    exact h
  let c : ℂ := (R (EuclideanSpace.single e0 1)).ofLp e0
  have hne01 : e0 ≠ e1 := by intro h; exact absurd (congrFun h 0) (by decide)
  have hR_act : ∀ ψ : QuditSpace (ZMod 2) (Fin 1), R ψ = c • ψ := by
    intro ψ
    have hdecomp : ψ = ψ.ofLp e0 • EuclideanSpace.single e0 1 +
        ψ.ofLp e1 • EuclideanSpace.single e1 1 := by
      ext y
      rcases zmod2_cases (y 0) with hy | hy
      · have hy0 : y = e0 := by ext i; fin_cases i; exact hy
        subst hy0
        simp [hne01]
      · have hy1 : y = e1 := by ext i; fin_cases i; exact hy
        subst hy1
        simp [hne01.symm]
    rw [hdecomp, map_add, map_smul, map_smul]
    ext y
    rcases zmod2_cases (y 0) with hy | hy
    · have hy0 : y = e0 := by ext i; fin_cases i; exact hy
      subst hy0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hZ10, mul_zero, add_zero,
        single_ofLp_apply, ↓reduceIte, hne01, mul_one]
      ring
    · have hy1 : y = e1 := by ext i; fin_cases i; exact hy
      subst hy1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hZ01, hdiag, mul_zero, zero_add,
        single_ofLp_apply, ↓reduceIte, hne01.symm, mul_one]
      ring
  have hc : ‖c‖ = 1 := by
    have hnorm := R.norm_map (EuclideanSpace.single e0 (1 : ℂ))
    rw [hR_act, norm_smul, norm_single_one, mul_one] at hnorm
    exact hnorm
  refine ⟨c, hc, ?_⟩
  apply LinearIsometryEquiv.ext; intro ψ
  rw [smulUnitary_apply]
  exact hR_act ψ

/-- Every single-qubit Clifford unitary factors uniquely (for the `C_{P,H}` factor) as
`c • (s.toUnitary ∘ stdQuditPauliUnitary a b)` (`main.tex:487`). -/
theorem exists_smallClifford_mul_pauli {U : UnitaryOp (ZMod 2) (Fin 1)}
    (hU : U ∈ cliffordHierarchy (Fin 1) 2) :
    ∃ (s : SmallClifford) (c : ℂ) (hc : ‖c‖ = 1) (a b : Fin 1 → ZMod 2),
      U = smulUnitary c hc (compUnitary s.toUnitary (stdQuditPauliUnitary a b)) := by
  obtain ⟨cX, hcX, aX, bX, hUX⟩ := hU gateX1 (stdQuditPauliUnitary_mem_pauliGroup _ _)
  obtain ⟨cZ, hcZ, aZ, bZ, hUZ⟩ := hU gateZ1 (stdQuditPauliUnitary_mem_pauliGroup _ _)
  have hanti : bZ 0 * aX 0 + bX 0 * aZ 0 = 1 := by
    have hXZ : compUnitary gateX1 gateZ1 =
        smulUnitary (-1 : ℂ) (by simp) (compUnitary gateZ1 gateX1) := by
      rw [gateX1, gateZ1, stdQuditPauliUnitary_comp_zmod2, stdQuditPauliUnitary_comp_zmod2]
      have h1 : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1)) = 1 := by decide
      have h0 : ((fun _ : Fin 1 ↦ (0 : ZMod 2)) ⬝ᵥ (fun _ ↦ 0)) = 0 := by decide
      have ha : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 0) =
          (fun _ ↦ 0) + (fun _ ↦ 1) := by ext; simp
      have hb : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + (fun _ ↦ 1) =
          (fun _ ↦ 1) + (fun _ ↦ 0) := by ext; simp
      apply LinearIsometryEquiv.ext; intro ψ
      rw [smulUnitary_apply, smulUnitary_apply, smulUnitary_apply, h1, h0, primitiveChar_zmod2_one,
        AddChar.map_zero_eq_one, one_smul, ha, hb]
    have h1 := congrArg (conjUnitary U) hXZ
    rw [conjUnitary_mul, conjUnitary_smulUnitary_right, conjUnitary_mul, hUX, hUZ,
      compUnitary_smulUnitary_left, compUnitary_smulUnitary_right,
      compUnitary_smulUnitary_left, compUnitary_smulUnitary_right,
      stdQuditPauliUnitary_comp_zmod2, stdQuditPauliUnitary_comp_zmod2] at h1
    simp only [smulUnitary_smulUnitary] at h1
    rw [add_comm aZ aX, add_comm bZ bX] at h1
    have ⟨hc_eq, _, _⟩ := smul_stdQuditPauliUnitary_injective h1
    have hneX : cX ≠ 0 := by intro hz; rw [hz, norm_zero] at hcX; norm_num at hcX
    have hneZ : cZ ≠ 0 := by intro hz; rw [hz, norm_zero] at hcZ; norm_num at hcZ
    have hψ : AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (bZ ⬝ᵥ aX) =
        (-1 : ℂ) * AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (bX ⬝ᵥ aZ) := by
      apply mul_left_cancel₀ (mul_ne_zero hneX hneZ)
      linear_combination hc_eq
    have hd1 : bZ ⬝ᵥ aX = bZ 0 * aX 0 := by simp [dotProduct]
    have hd2 : bX ⬝ᵥ aZ = bX 0 * aZ 0 := by simp [dotProduct]
    rw [hd1, hd2, primitiveChar_zmod2_apply, primitiveChar_zmod2_apply] at hψ
    rcases zmod2_cases (bZ 0 * aX 0) with h1' | h1' <;>
      rcases zmod2_cases (bX 0 * aZ 0) with h2' | h2'
    · simp [h1', h2'] at hψ; norm_num at hψ
    · rw [h1', h2']; decide
    · rw [h1', h2']; decide
    · simp [h1', h2'] at hψ; norm_num at hψ
  have hs_ex : ∃ s : SmallClifford, s.xAction = (aX 0, bX 0) ∧ s.zAction = (aZ 0, bZ 0) := by
    rcases zmod2_cases (aX 0) with hax | hax <;> rcases zmod2_cases (bX 0) with hbx | hbx <;>
      rcases zmod2_cases (aZ 0) with haz | haz <;> rcases zmod2_cases (bZ 0) with hbz | hbz
    · simp [hax, hbx, haz, hbz] at hanti
    · simp [hax, hbx, haz, hbz] at hanti
    · simp [hax, hbx, haz, hbz] at hanti
    · simp [hax, hbx, haz, hbz] at hanti
    · simp [hax, hbx, haz, hbz] at hanti
    · simp [hax, hbx, haz, hbz] at hanti
    · exact ⟨.H, by simp [SmallClifford.xAction, hax, hbx],
        by simp [SmallClifford.zAction, haz, hbz]⟩
    · exact ⟨.PH, by simp [SmallClifford.xAction, hax, hbx],
        by simp [SmallClifford.zAction, haz, hbz]⟩
    · simp [hax, hbx, haz, hbz] at hanti
    · exact ⟨.I, by simp [SmallClifford.xAction, hax, hbx],
        by simp [SmallClifford.zAction, haz, hbz]⟩
    · simp [hax, hbx, haz, hbz] at hanti
    · exact ⟨.PHP, by simp [SmallClifford.xAction, hax, hbx],
        by simp [SmallClifford.zAction, haz, hbz]⟩
    · simp [hax, hbx, haz, hbz] at hanti
    · exact ⟨.P, by simp [SmallClifford.xAction, hax, hbx],
        by simp [SmallClifford.zAction, haz, hbz]⟩
    · exact ⟨.HP, by simp [SmallClifford.xAction, hax, hbx],
        by simp [SmallClifford.zAction, haz, hbz]⟩
    · simp [hax, hbx, haz, hbz] at hanti
  obtain ⟨s, hsX, hsZ⟩ := hs_ex
  let W : UnitaryOp (ZMod 2) (Fin 1) := compUnitary s.toUnitary.symm U
  have hWX : ∃ (μX : ℂ) (hμX : ‖μX‖ = 1), conjUnitary W gateX1 = smulUnitary μX hμX gateX1 := by
    obtain ⟨cs, hcs, hscX⟩ := s.conj_X
    have haX : aX = fun _ ↦ s.xAction.1 := by ext i; fin_cases i; exact (Prod.mk.inj hsX).1.symm
    have hbX : bX = fun _ ↦ s.xAction.2 := by ext i; fin_cases i; exact (Prod.mk.inj hsX).2.symm
    have hs_inv : conjUnitary s.toUnitary.symm (stdQuditPauliUnitary aX bX) =
        smulUnitary cs⁻¹ (by rw [norm_inv, hcs, inv_one]) gateX1 := by
      rw [haX, hbX]
      have h1 := congrArg (conjUnitary s.toUnitary.symm) hscX
      simp only [← conjUnitary_comp, compUnitary_symm_left, conjUnitary_refl_left,
        conjUnitary_smulUnitary_right] at h1
      have hcs0 : cs ≠ 0 := by intro hz; rw [hz, norm_zero] at hcs; norm_num at hcs
      apply LinearIsometryEquiv.ext; intro ψ
      rw [smulUnitary_apply]
      have := congrArg (fun (V : UnitaryOp (ZMod 2) (Fin 1)) ↦ cs⁻¹ • V ψ) h1
      simp only [smulUnitary_apply, smul_smul, inv_mul_cancel₀ hcs0, one_smul] at this
      exact this.symm
    refine ⟨cX * cs⁻¹, by rw [norm_mul, norm_inv, hcX, hcs, inv_one, mul_one], ?_⟩
    simp only [W, conjUnitary_comp, hUX, conjUnitary_smulUnitary_right, hs_inv,
      smulUnitary_smulUnitary]
  have hWZ : ∃ (μZ : ℂ) (hμZ : ‖μZ‖ = 1), conjUnitary W gateZ1 = smulUnitary μZ hμZ gateZ1 := by
    obtain ⟨cs, hcs, hscZ⟩ := s.conj_Z
    have haZ : aZ = fun _ ↦ s.zAction.1 := by ext i; fin_cases i; exact (Prod.mk.inj hsZ).1.symm
    have hbZ : bZ = fun _ ↦ s.zAction.2 := by ext i; fin_cases i; exact (Prod.mk.inj hsZ).2.symm
    have hs_inv : conjUnitary s.toUnitary.symm (stdQuditPauliUnitary aZ bZ) =
        smulUnitary cs⁻¹ (by rw [norm_inv, hcs, inv_one]) gateZ1 := by
      rw [haZ, hbZ]
      have h1 := congrArg (conjUnitary s.toUnitary.symm) hscZ
      simp only [← conjUnitary_comp, compUnitary_symm_left, conjUnitary_refl_left,
        conjUnitary_smulUnitary_right] at h1
      have hcs0 : cs ≠ 0 := by intro hz; rw [hz, norm_zero] at hcs; norm_num at hcs
      apply LinearIsometryEquiv.ext; intro ψ
      rw [smulUnitary_apply]
      have := congrArg (fun (V : UnitaryOp (ZMod 2) (Fin 1)) ↦ cs⁻¹ • V ψ) h1
      simp only [smulUnitary_apply, smul_smul, inv_mul_cancel₀ hcs0, one_smul] at this
      exact this.symm
    refine ⟨cZ * cs⁻¹, by rw [norm_mul, norm_inv, hcZ, hcs, inv_one, mul_one], ?_⟩
    simp only [W, conjUnitary_comp, hUZ, conjUnitary_smulUnitary_right, hs_inv,
      smulUnitary_smulUnitary]
  obtain ⟨μX, hμX, hWX⟩ := hWX
  obtain ⟨μZ, hμZ, hWZ⟩ := hWZ
  have hsign : ∀ (P : UnitaryOp (ZMod 2) (Fin 1)) (μ : ℂ) (hμ : ‖μ‖ = 1),
      compUnitary P P = LinearIsometryEquiv.refl ℂ _ →
      conjUnitary W P = smulUnitary μ hμ P →
      ∃ t : ZMod 2, AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) t = μ := by
    intro P μ hμ hP2 hWP
    have hsq : conjUnitary W (compUnitary P P) =
        smulUnitary (μ * μ) (by rw [norm_mul, hμ, mul_one]) (compUnitary P P) := by
      rw [conjUnitary_mul, hWP, compUnitary_smulUnitary_left, compUnitary_smulUnitary_right,
        smulUnitary_smulUnitary]
    rw [hP2, conjUnitary_refl_right] at hsq
    have h1 := congrArg (fun (V : UnitaryOp (ZMod 2) (Fin 1)) ↦
      (V (EuclideanSpace.single (fun _ ↦ 0) (1 : ℂ))).ofLp (fun _ ↦ 0)) hsq
    have hrefl : ((LinearIsometryEquiv.refl ℂ (QuditSpace (ZMod 2) (Fin 1)))
        (EuclideanSpace.single (fun _ ↦ 0) (1 : ℂ))).ofLp (fun _ ↦ 0) = 1 := by
      change (EuclideanSpace.single (fun _ : Fin 1 ↦ (0 : ZMod 2)) (1 : ℂ)).ofLp (fun _ ↦ 0) = 1
      simp
    simp only [smulUnitary_apply, PiLp.smul_apply, smul_eq_mul, hrefl, mul_one] at h1
    have hfac : (μ - 1) * (μ + 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp hfac with h | h
    · exact ⟨0, by simp [sub_eq_zero.mp h]⟩
    · exact ⟨1, by rw [primitiveChar_zmod2_one]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  have hX2 : compUnitary gateX1 gateX1 = LinearIsometryEquiv.refl ℂ _ := by
    rw [gateX1, stdQuditPauliUnitary_comp_zmod2]
    have h0 : ((fun _ : Fin 1 ↦ (0 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1)) = 0 := by decide
    have ha : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 1) = 0 := by
      ext; exact CharTwo.add_self_eq_zero (1 : ZMod 2)
    have hb : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + (fun _ ↦ 0) = 0 := by ext; simp
    apply LinearIsometryEquiv.ext; intro ψ
    simp [h0, ha, hb]
  have hZ2 : compUnitary gateZ1 gateZ1 = LinearIsometryEquiv.refl ℂ _ := by
    rw [gateZ1, stdQuditPauliUnitary_comp_zmod2]
    have h0 : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 0)) = 0 := by decide
    have ha : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + (fun _ ↦ 0) = 0 := by ext; simp
    have hb : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 1) = 0 := by
      ext; exact CharTwo.add_self_eq_zero (1 : ZMod 2)
    apply LinearIsometryEquiv.ext; intro ψ
    simp [h0, ha, hb]
  obtain ⟨tb, htb⟩ := hsign gateX1 μX hμX hX2 hWX
  obtain ⟨ta, hta⟩ := hsign gateZ1 μZ hμZ hZ2 hWZ
  let a : Fin 1 → ZMod 2 := fun _ ↦ ta
  let b : Fin 1 → ZMod 2 := fun _ ↦ tb
  let Q : UnitaryOp (ZMod 2) (Fin 1) := stdQuditPauliUnitary a b
  let R : UnitaryOp (ZMod 2) (Fin 1) := compUnitary W Q.symm
  have hQX : conjUnitary Q.symm gateX1 = smulUnitary μX hμX gateX1 := by
    rw [stdQuditPauliUnitary_symm_zmod2, conjUnitary_smulUnitary_left, gateX1,
      stdQuditPauliUnitary_conj_zmod2]
    have hd : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ⬝ᵥ a + b ⬝ᵥ (fun _ ↦ 1) = tb := by
      simp [dotProduct, b]
    apply LinearIsometryEquiv.ext; intro ψ
    rw [smulUnitary_apply, smulUnitary_apply, hd, htb]
  have hQZ : conjUnitary Q.symm gateZ1 = smulUnitary μZ hμZ gateZ1 := by
    rw [stdQuditPauliUnitary_symm_zmod2, conjUnitary_smulUnitary_left, gateZ1,
      stdQuditPauliUnitary_conj_zmod2]
    have hd : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ a + b ⬝ᵥ (fun _ ↦ 0) = ta := by
      simp [dotProduct, a]
    apply LinearIsometryEquiv.ext; intro ψ
    rw [smulUnitary_apply, smulUnitary_apply, hd, hta]
  have hμX2 : μX * μX = 1 := by
    rw [← htb, ← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  have hμZ2 : μZ * μZ = 1 := by
    rw [← hta, ← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  have hRX : conjUnitary R gateX1 = gateX1 := by
    simp only [R, conjUnitary_comp, hQX, conjUnitary_smulUnitary_right, hWX,
      smulUnitary_smulUnitary]
    apply LinearIsometryEquiv.ext; intro ψ; simp [hμX2]
  have hRZ : conjUnitary R gateZ1 = gateZ1 := by
    simp only [R, conjUnitary_comp, hQZ, conjUnitary_smulUnitary_right, hWZ,
      smulUnitary_smulUnitary]
    apply LinearIsometryEquiv.ext; intro ψ; simp [hμZ2]
  obtain ⟨c, hc, hR⟩ := single_qubit_comm_XZ_eq_smul R hRX hRZ
  refine ⟨s, c, hc, a, b, ?_⟩
  have hW : W = compUnitary R Q := by simp [R, compUnitary_assoc]
  have hUeq : U = compUnitary s.toUnitary W := by simp [W, ← compUnitary_assoc]
  rw [hUeq, hW, hR, compUnitary_smulUnitary_left, compUnitary_smulUnitary_right,
    compUnitary_refl_left]

end Papers.arxiv_2502_13889
