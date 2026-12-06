module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Binary Representation in Multicomplex and Clifford Algebras", arXiv:2509.23369 (v1),
   https://arxiv.org/abs/2509.23369. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Defs
public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.LinearAlgebra.Complex.Module
public import Papers.arxiv_2509_23369.MultIndex
public import TauCeti.Algebra.DualNumber.Basic

/-!
# Concrete Multiplier and Index Examples (Section 2.1)

Formalization of Section 2.1 (`main.tex:131-328`) of Derek Courchesne and Sébastien Tremblay,
*Binary Representation in Multicomplex and Clifford Algebras*, `arXiv:2509.23369v1`, realizing
the six concrete `ℝ`-algebras on canonical carriers with explicit `Module.Basis` and
`HasMultIndex` theorems:

1. **Complex numbers `ℂ` over `ℝ`** (`main.tex:136-160`): `complexBasis` (`![1, Complex.I]`),
   `complexMult p q = (-1 : ℝ) ^ bitInner 1 p q`, `complexIndex p q = bitXor 1 p q`.
2. **Split-complex numbers `SplitComplex ℝ` over `ℝ`** (`main.tex:161-178`):
   `splitComplexBasis` (`![1, QuadraticAlgebra.omega]`), `splitComplexMult p q = 1`,
   `splitComplexIndex p q = bitXor 1 p q`.
3. **Dual numbers `DualNumber ℝ` over `ℝ`** (`main.tex:180-197`): `dualNumberBasis`
   (`TauCeti.dualNumberBasis ℝ`), `dualNumberMult p q = 1 - (bitInner 1 p q : ℝ)`,
   `dualNumberIndex p q = bitXor 1 p q`.
4. **Quaternions `Quaternion ℝ` over `ℝ`** (`main.tex:199-261`): `quaternionBasis`
   (`![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]`), `quatMult` (and its closed-form
   Levi-Civita / Kronecker delta formulas `quatMult_eq_leviCivita` and
   `quatMult_eq_leviCivita_of_ne`), `quatIndex = bitXor 2`.
5. **Bicomplex numbers `Multicomplex ℝ 2` over `ℝ`** (`main.tex:263-290`): `bicomplexBasis`
   (`![1, unit ℝ 2 0, unit ℝ 2 1, unit ℝ 2 0 * unit ℝ 2 1]`),
   `bicomplexMult p q = (-1 : ℝ) ^ bitInner 2 p q`, `bicomplexIndex = bitXor 2`.
6. **Clifford algebra `CliffordAlgebra Q₁₁` over `ℝ`** (`main.tex:303-327`): `cl11Basis`
   (`![1, ι Q₁₁ ![1, 0], ι Q₁₁ ![0, 1], ι Q₁₁ ![1, 0] * ι Q₁₁ ![0, 1]]`), `cl11Mult`,
   `cl11Index = bitXor 2`.

## Source correspondence

- `main.tex:136-160` (Section 2.1 item 1, `ℂ`): `complexBasis`, `complexMult`, `complexIndex`,
  `complex_hasMultIndex`, `complex_hasMultIndex_formula`.
- `main.tex:161-178` (Section 2.1 item 2, split-complex): `splitComplexBasis`,
  `splitComplexMult`, `splitComplexIndex`, `splitComplexMult_table`, `splitComplex_hasMultIndex`,
  `splitComplex_hasMultIndex_formula`.
- `main.tex:180-197` (Section 2.1 item 3, dual numbers): `dualNumberBasis`, `dualNumberMult`,
  `dualNumberIndex`, `dualNumber_hasMultIndex`, `dualNumber_hasMultIndex_formula`.
- `main.tex:199-261` (Section 2.1 item 4, `ℍ`): `quaternionBasis`, `quatMult`, `quatIndex`,
  `quaternion_hasMultIndex`, `leviCivita3`, `quatMult_eq_leviCivita`,
  `quatMult_eq_leviCivita_of_ne`.
- `main.tex:263-290` (Section 2.1 item 5, bicomplex): `bicomplexBasis`, `bicomplexMult`,
  `bicomplexIndex`, `bicomplex_hasMultIndex`, `bicomplex_hasMultIndex_formula`.
- `main.tex:303-327` (Section 2.1 item 6, `Cl_{1,1}`): `Q₁₁`, `cl11Equiv`, `cl11Basis`,
  `cl11Mult`, `cl11Index`, `cl11_hasMultIndex`, `fourDim_distinct_multipliers`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_23369

section ComplexExample

/-- Standard `ℝ`-basis `(1, i)` of `ℂ`. -/
noncomputable def complexBasis : Module.Basis (Fin 2) ℝ ℂ :=
  Complex.basisOneI

theorem complexBasis_eq : ⇑complexBasis = ![1, Complex.I] :=
  Complex.coe_basisOneI

@[simp]
theorem complexBasis_zero : complexBasis 0 = 1 := by
  simp [complexBasis_eq]

@[simp]
theorem complexBasis_one : complexBasis 1 = Complex.I := by
  simp [complexBasis_eq]

/-- Multiplier function `s(p, q) = (-1)^{p ∧ q}` for `ℂ` over `ℝ`. -/
@[expose] def complexMult (p q : Fin 2) : ℝ :=
  (-1 : ℝ) ^ bitInner 1 p q

/-- Index function `r(p, q) = p ⊕ q` for `ℂ` over `ℝ`. -/
@[expose] def complexIndex (p q : Fin 2) : Fin 2 :=
  bitXor 1 p q

theorem complexMult_def (p q : Fin 2) : complexMult p q = (-1 : ℝ) ^ bitInner 1 p q :=
  rfl

theorem complexIndex_def (p q : Fin 2) : complexIndex p q = bitXor 1 p q :=
  rfl

/-- Explicit multiplier table for `ℂ`. -/
theorem complexMult_table :
    complexMult 0 0 = 1 ∧ complexMult 0 1 = 1 ∧
      complexMult 1 0 = 1 ∧ complexMult 1 1 = -1 := by
  have h00 : bitInner 1 0 0 = 0 := by decide
  have h01 : bitInner 1 0 1 = 0 := by decide
  have h10 : bitInner 1 1 0 = 0 := by decide
  have h11 : bitInner 1 1 1 = 1 := by decide
  norm_num [complexMult_def, h00, h01, h10, h11]

/-- Explicit index table for `ℂ`. -/
theorem complexIndex_table :
    complexIndex 0 0 = 0 ∧ complexIndex 0 1 = 1 ∧
      complexIndex 1 0 = 1 ∧ complexIndex 1 1 = 0 := by
  unfold complexIndex
  decide

/-- `ℂ` over `ℝ` has multiplier `(-1)^(bitInner 1 p q)` and index `bitXor 1 p q`. -/
theorem complex_hasMultIndex : HasMultIndex complexBasis complexMult complexIndex := by
  intro p q
  fin_cases p <;> fin_cases q <;>
    simp [complexBasis_zero, complexBasis_one, complexMult_table, complexIndex_table]

/-- Closed-form multiplier and index formula for `ℂ` over `ℝ`. -/
theorem complex_hasMultIndex_formula :
    HasMultIndex complexBasis (fun p q ↦ (-1 : ℝ) ^ bitInner 1 p q) (bitXor 1) :=
  complex_hasMultIndex

end ComplexExample

section SplitComplexExample

/-- Standard `ℝ`-basis `(1, j)` of the split-complex numbers `SplitComplex ℝ`
(`QuadraticAlgebra ℝ 1 0`). -/
noncomputable def splitComplexBasis : Module.Basis (Fin 2) ℝ (SplitComplex ℝ) :=
  QuadraticAlgebra.basis 1 0

@[simp]
theorem splitComplexBasis_zero : splitComplexBasis 0 = 1 :=
  QuadraticAlgebra.basis_apply_zero 1 0

@[simp]
theorem splitComplexBasis_one : splitComplexBasis 1 = QuadraticAlgebra.omega :=
  QuadraticAlgebra.basis_apply_one

theorem splitComplexBasis_eq : ⇑splitComplexBasis = ![1, QuadraticAlgebra.omega] := by
  funext p
  fin_cases p
  · exact splitComplexBasis_zero
  · exact splitComplexBasis_one

/-- Multiplier function `s(p, q) = 1` for the split-complex numbers over `ℝ`. -/
@[expose] def splitComplexMult : Fin 2 → Fin 2 → ℝ :=
  fun _ _ ↦ 1

/-- Index function `r(p, q) = p ⊕ q` for the split-complex numbers over `ℝ`. -/
@[expose] def splitComplexIndex (p q : Fin 2) : Fin 2 :=
  bitXor 1 p q

theorem splitComplexMult_def (p q : Fin 2) : splitComplexMult p q = 1 :=
  rfl

theorem splitComplexIndex_def (p q : Fin 2) : splitComplexIndex p q = bitXor 1 p q :=
  rfl

/-- Explicit multiplier table for the split-complex numbers. -/
theorem splitComplexMult_table :
    splitComplexMult 0 0 = 1 ∧ splitComplexMult 0 1 = 1 ∧
      splitComplexMult 1 0 = 1 ∧ splitComplexMult 1 1 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit index table for the split-complex numbers. -/
theorem splitComplexIndex_table :
    splitComplexIndex 0 0 = 0 ∧ splitComplexIndex 0 1 = 1 ∧
      splitComplexIndex 1 0 = 1 ∧ splitComplexIndex 1 1 = 0 := by
  unfold splitComplexIndex
  decide

/-- The split-complex numbers `SplitComplex ℝ` over `ℝ` have multiplier `1` and index
`bitXor 1 p q`. -/
theorem splitComplex_hasMultIndex :
    HasMultIndex splitComplexBasis splitComplexMult splitComplexIndex := by
  intro p q
  fin_cases p <;> fin_cases q <;>
    simp [splitComplexBasis_zero, splitComplexBasis_one, splitComplexMult_def,
      splitComplexIndex_table, SplitComplex.omega_mul_omega]

/-- Closed-form multiplier and index formula for the split-complex numbers over `ℝ`. -/
theorem splitComplex_hasMultIndex_formula :
    HasMultIndex splitComplexBasis (fun _ _ ↦ (1 : ℝ)) (bitXor 1) :=
  splitComplex_hasMultIndex

end SplitComplexExample

section DualNumberExample

/-- Standard `ℝ`-basis `(1, ε)` of the dual numbers `DualNumber ℝ`. -/
noncomputable def dualNumberBasis : Module.Basis (Fin 2) ℝ (DualNumber ℝ) :=
  TauCeti.dualNumberBasis ℝ

@[simp]
theorem dualNumberBasis_zero : dualNumberBasis 0 = 1 :=
  TauCeti.dualNumberBasis_zero ℝ

@[simp]
theorem dualNumberBasis_one : dualNumberBasis 1 = DualNumber.eps :=
  TauCeti.dualNumberBasis_one ℝ

theorem dualNumberBasis_eq : ⇑dualNumberBasis = ![1, DualNumber.eps] := by
  funext p
  fin_cases p
  · exact dualNumberBasis_zero
  · exact dualNumberBasis_one

/-- Multiplier function `s(p, q) = 1 - (p ∧ q)` for the dual numbers over `ℝ`. -/
@[expose] def dualNumberMult (p q : Fin 2) : ℝ :=
  1 - (bitInner 1 p q : ℝ)

/-- Index function `r(p, q) = p ⊕ q` for the dual numbers over `ℝ`. -/
@[expose] def dualNumberIndex (p q : Fin 2) : Fin 2 :=
  bitXor 1 p q

theorem dualNumberMult_def (p q : Fin 2) : dualNumberMult p q = 1 - (bitInner 1 p q : ℝ) :=
  rfl

theorem dualNumberIndex_def (p q : Fin 2) : dualNumberIndex p q = bitXor 1 p q :=
  rfl

/-- Explicit multiplier table for the dual numbers. -/
theorem dualNumberMult_table :
    dualNumberMult 0 0 = 1 ∧ dualNumberMult 0 1 = 1 ∧
      dualNumberMult 1 0 = 1 ∧ dualNumberMult 1 1 = 0 := by
  have h00 : bitInner 1 0 0 = 0 := by decide
  have h01 : bitInner 1 0 1 = 0 := by decide
  have h10 : bitInner 1 1 0 = 0 := by decide
  have h11 : bitInner 1 1 1 = 1 := by decide
  simp [dualNumberMult_def, h00, h01, h10, h11]

/-- Explicit index table for the dual numbers. -/
theorem dualNumberIndex_table :
    dualNumberIndex 0 0 = 0 ∧ dualNumberIndex 0 1 = 1 ∧
      dualNumberIndex 1 0 = 1 ∧ dualNumberIndex 1 1 = 0 := by
  unfold dualNumberIndex
  decide

/-- `DualNumber ℝ` over `ℝ` has multiplier `1 - (bitInner 1 p q : ℝ)` and index `bitXor 1 p q`. -/
theorem dualNumber_hasMultIndex :
    HasMultIndex dualNumberBasis dualNumberMult dualNumberIndex := by
  intro p q
  fin_cases p <;> fin_cases q <;>
    simp [dualNumberBasis_zero, dualNumberBasis_one, dualNumberMult_table, dualNumberIndex_table]

/-- Closed-form multiplier and index formula for `DualNumber ℝ` over `ℝ`. -/
theorem dualNumber_hasMultIndex_formula :
    HasMultIndex dualNumberBasis (fun p q ↦ 1 - (bitInner 1 p q : ℝ)) (bitXor 1) :=
  dualNumber_hasMultIndex

end DualNumberExample

section QuaternionExample

/-- Standard `ℝ`-basis `(1, i, j, k)` of the quaternions `Quaternion ℝ`. -/
noncomputable def quaternionBasis : Module.Basis (Fin 4) ℝ (Quaternion ℝ) :=
  QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1 : ℝ)

@[simp]
theorem quaternionBasis_zero : quaternionBasis 0 = 1 := by
  ext <;> simp [quaternionBasis, QuaternionAlgebra.basisOneIJK]

@[simp]
theorem quaternionBasis_one : quaternionBasis 1 = ⟨0, 1, 0, 0⟩ := by
  ext <;> simp [quaternionBasis, QuaternionAlgebra.basisOneIJK]

@[simp]
theorem quaternionBasis_two : quaternionBasis 2 = ⟨0, 0, 1, 0⟩ := by
  ext <;> simp [quaternionBasis, QuaternionAlgebra.basisOneIJK]

@[simp]
theorem quaternionBasis_three : quaternionBasis 3 = ⟨0, 0, 0, 1⟩ := by
  ext <;> simp [quaternionBasis, QuaternionAlgebra.basisOneIJK]

theorem quaternionBasis_eq :
    ⇑quaternionBasis = ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] := by
  funext p
  fin_cases p
  · exact quaternionBasis_zero
  · exact quaternionBasis_one
  · exact quaternionBasis_two
  · exact quaternionBasis_three

/-- Multiplier table `s(p, q)` for the quaternions `Quaternion ℝ` over `ℝ`. -/
def quatMult (p q : Fin 4) : ℝ :=
  match p.1, q.1 with
  | 1, 1 | 1, 3 | 2, 1 | 2, 2 | 3, 2 | 3, 3 => -1
  | _, _ => 1

/-- Index function `r(p, q) = bitXor 2 p q` for the quaternions over `ℝ`. -/
@[expose] def quatIndex (p q : Fin 4) : Fin 4 :=
  bitXor 2 p q

theorem quatIndex_def (p q : Fin 4) : quatIndex p q = bitXor 2 p q :=
  rfl

/-- Explicit index table for `bitXor 2`. -/
theorem bitXor2_eq (p q : Fin 4) :
    bitXor 2 p q =
      match p.1, q.1 with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 0
      | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 1
      | 0, 2 | 1, 3 | 2, 0 | 3, 1 => 2
      | _, _ => 3 := by
  fin_cases p <;> fin_cases q <;> decide

/-- Three-dimensional Levi-Civita symbol `ε_{a b c}` on `Fin 3`. -/
def leviCivita3 (a b c : Fin 3) : ℝ :=
  if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1
  else if (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) then -1
  else 0

/-- Closed-form expression for `quatMult` in terms of the summed Levi-Civita symbol and Kronecker
delta. -/
theorem quatMult_eq_leviCivita (p q : Fin 4) :
    quatMult p q =
      if hp : p = 0 then 1
      else if hq : q = 0 then 1
      else
        let a : Fin 3 := ⟨p.1 - 1, by omega⟩
        let b : Fin 3 := ⟨q.1 - 1, by omega⟩
        (∑ c : Fin 3, leviCivita3 a b c) - (if p = q then (1 : ℝ) else 0) := by
  fin_cases p <;> fin_cases q <;>
    simp [quatMult, leviCivita3]

/-- Closed-form expression `s(p, q) = ε_{p q l} - δ_{p q}` for nonzero quaternion basis indices
`p, q` and any third imaginary index `l` distinct from both. -/
theorem quatMult_eq_leviCivita_of_ne (p q : Fin 4) (hp : p ≠ 0) (hq : q ≠ 0) (l : Fin 3)
    (hlp : l ≠ ⟨p.1 - 1, by omega⟩) (hlq : l ≠ ⟨q.1 - 1, by omega⟩) :
    quatMult p q =
      leviCivita3 ⟨p.1 - 1, by omega⟩ ⟨q.1 - 1, by omega⟩ l -
        (if p = q then (1 : ℝ) else 0) := by
  fin_cases p <;> fin_cases q <;> fin_cases l <;>
    simp_all [quatMult, leviCivita3]

/-- `Quaternion ℝ` over `ℝ` has multiplier `quatMult` and index `bitXor 2 p q`. -/
theorem quaternion_hasMultIndex : HasMultIndex quaternionBasis quatMult (bitXor 2) := by
  intro p q
  rw [bitXor2_eq]
  fin_cases p <;> fin_cases q <;>
    · dsimp only [quatMult]
      simp only [quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two,
        quaternionBasis_three]
      ext <;> simp

end QuaternionExample

section BicomplexExample

/-- Equivalence between `Fin 4` and subsets of `Fin 2` via 2-bit binary representation. -/
def finFourEquivFinsetTwo : Fin 4 ≃ Finset (Fin 2) where
  toFun p := Finset.univ.filter fun j : Fin 2 ↦ bin 2 p j = 1
  invFun s := val 2 fun j : Fin 2 ↦ if j ∈ s then 1 else 0
  left_inv p := by
    fin_cases p <;> decide
  right_inv s := by
    ext j
    simp

/-- Standard `ℝ`-basis `(1, i_1, i_2, i_1 i_2)` of the bicomplex numbers `Multicomplex ℝ 2`,
indexed by `Fin 4`. -/
noncomputable def bicomplexBasis : Module.Basis (Fin 4) ℝ (Multicomplex ℝ 2) :=
  (Multicomplex.standardBasis ℝ 2).reindex finFourEquivFinsetTwo.symm

@[simp]
theorem bicomplexBasis_zero : bicomplexBasis 0 = 1 := by
  have h0 : finFourEquivFinsetTwo 0 = ∅ := by decide
  simp [bicomplexBasis, h0]

@[simp]
theorem bicomplexBasis_one : bicomplexBasis 1 = Multicomplex.unit ℝ 2 0 := by
  have h1 : finFourEquivFinsetTwo 1 = {0} := by decide
  simp [bicomplexBasis, h1]

@[simp]
theorem bicomplexBasis_two : bicomplexBasis 2 = Multicomplex.unit ℝ 2 1 := by
  have h2 : finFourEquivFinsetTwo 2 = {1} := by decide
  simp [bicomplexBasis, h2]

@[simp]
theorem bicomplexBasis_three :
    bicomplexBasis 3 = Multicomplex.unit ℝ 2 0 * Multicomplex.unit ℝ 2 1 := by
  have h3 : finFourEquivFinsetTwo 3 = {0, 1} := by decide
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simp [bicomplexBasis, h3, Multicomplex.prodUnit_def, Finset.prod_pair hne]

theorem bicomplexBasis_eq :
    ⇑bicomplexBasis =
      ![1, Multicomplex.unit ℝ 2 0, Multicomplex.unit ℝ 2 1,
        Multicomplex.unit ℝ 2 0 * Multicomplex.unit ℝ 2 1] := by
  funext p
  fin_cases p
  · exact bicomplexBasis_zero
  · exact bicomplexBasis_one
  · exact bicomplexBasis_two
  · exact bicomplexBasis_three

/-- Multiplier function `s(p, q) = (-1)^{⟨p, q⟩}` for the bicomplex numbers over `ℝ`. -/
@[expose] def bicomplexMult (p q : Fin 4) : ℝ :=
  (-1 : ℝ) ^ bitInner 2 p q

/-- Index function `r(p, q) = bitXor 2 p q` for the bicomplex numbers over `ℝ`. -/
@[expose] def bicomplexIndex (p q : Fin 4) : Fin 4 :=
  bitXor 2 p q

theorem bicomplexMult_def (p q : Fin 4) : bicomplexMult p q = (-1 : ℝ) ^ bitInner 2 p q :=
  rfl

theorem bicomplexIndex_def (p q : Fin 4) : bicomplexIndex p q = bitXor 2 p q :=
  rfl

/-- Explicit bit inner-product table on `Fin 4`. -/
theorem bitInner2_eq (p q : Fin 4) :
    bitInner 2 p q =
      match p.1, q.1 with
      | 3, 3 => 2
      | 1, 1 | 1, 3 | 2, 2 | 2, 3 | 3, 1 | 3, 2 => 1
      | _, _ => 0 := by
  fin_cases p <;> fin_cases q <;> decide

/-- Explicit multiplier table for the bicomplex numbers. -/
theorem bicomplexMult_eq (p q : Fin 4) :
    bicomplexMult p q =
      match p.1, q.1 with
      | 1, 1 | 1, 3 | 2, 2 | 2, 3 | 3, 1 | 3, 2 => -1
      | _, _ => 1 := by
  rw [bicomplexMult_def, bitInner2_eq]
  fin_cases p <;> fin_cases q <;> norm_num

/-- The bicomplex algebra `Multicomplex ℝ 2` over `ℝ` has multiplier `(-1)^(bitInner 2 p q)` and
index `bitXor 2 p q`. -/
theorem bicomplex_hasMultIndex :
    HasMultIndex bicomplexBasis bicomplexMult bicomplexIndex := by
  have hi0 : Multicomplex.unit ℝ 2 0 * Multicomplex.unit ℝ 2 0 = -1 :=
    Multicomplex.unit_mul_unit 2 0
  have hi1 : Multicomplex.unit ℝ 2 1 * Multicomplex.unit ℝ 2 1 = -1 :=
    Multicomplex.unit_mul_unit 2 1
  have hcomm : Multicomplex.unit ℝ 2 1 * Multicomplex.unit ℝ 2 0 =
      Multicomplex.unit ℝ 2 0 * Multicomplex.unit ℝ 2 1 :=
    Multicomplex.unit_comm 2 1 0
  intro p q
  rw [bicomplexIndex_def, bitXor2_eq, bicomplexMult_eq]
  fin_cases p <;> fin_cases q
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, bicomplexBasis_zero,
    bicomplexBasis_one, bicomplexBasis_two, bicomplexBasis_three, one_mul, mul_one,
    one_smul, neg_smul]
  all_goals try exact hcomm
  all_goals try rw [hi0]
  all_goals try rw [hi1]
  all_goals try (rw [← mul_assoc, hi0]; ring)
  all_goals try (rw [mul_assoc, hcomm, ← mul_assoc, hi0]; ring)
  all_goals try (rw [mul_left_comm, hi1]; ring)
  all_goals try (rw [mul_assoc, hi1]; ring)
  rw [mul_mul_mul_comm, hi0, hi1]
  ring

/-- Closed-form multiplier and index formula for the bicomplex numbers over `ℝ`. -/
theorem bicomplex_hasMultIndex_formula :
    HasMultIndex bicomplexBasis (fun p q ↦ (-1 : ℝ) ^ bitInner 2 p q) (bitXor 2) :=
  bicomplex_hasMultIndex

end BicomplexExample

section Clifford11Example

/-- Signature `(1, 1)` quadratic form `Q₁₁(v) = -v₀² + v₁²` on `Fin 2 → ℝ`. -/
noncomputable def Q₁₁ : QuadraticForm ℝ (Fin 2 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![-1, 1]

@[simp]
theorem Q₁₁_apply (v : Fin 2 → ℝ) : Q₁₁ v = -(v 0) ^ 2 + (v 1) ^ 2 := by
  simp [Q₁₁, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, sq]

/-- Forward `ℝ`-algebra homomorphism `CliffordAlgebra Q₁₁ →ₐ[ℝ] QuaternionAlgebra ℝ (-1) 0 1`
sending `ι Q₁₁ v` to `⟨0, v 0, v 1, 0⟩`. -/
noncomputable def cl11ToQuatAlg : CliffordAlgebra Q₁₁ →ₐ[ℝ] QuaternionAlgebra ℝ (-1) 0 1 :=
  CliffordAlgebra.lift Q₁₁
    ⟨{ toFun := fun v ↦ ⟨0, v 0, v 1, 0⟩
       map_add' := fun v w ↦ by ext <;> simp
       map_smul' := fun r v ↦ by ext <;> simp },
     fun v ↦ by
       ext <;> simp [QuaternionAlgebra.algebraMap_eq] <;> ring⟩

@[simp]
theorem cl11ToQuatAlg_ι (v : Fin 2 → ℝ) :
    cl11ToQuatAlg (CliffordAlgebra.ι Q₁₁ v) = ⟨0, v 0, v 1, 0⟩ :=
  CliffordAlgebra.lift_ι_apply _ _ v

/-- Quaternion-algebra generators `(i, j, ij)` inside `CliffordAlgebra Q₁₁`. -/
@[expose]
noncomputable def cl11QuatBasis : QuaternionAlgebra.Basis (CliffordAlgebra Q₁₁) (-1 : ℝ) 0 1 where
  i := CliffordAlgebra.ι Q₁₁ ![1, 0]
  j := CliffordAlgebra.ι Q₁₁ ![0, 1]
  k := CliffordAlgebra.ι Q₁₁ ![1, 0] * CliffordAlgebra.ι Q₁₁ ![0, 1]
  i_mul_i := by
    rw [CliffordAlgebra.ι_sq_scalar, Q₁₁_apply, ← Algebra.algebraMap_eq_smul_one]
    norm_num
  j_mul_j := by
    rw [CliffordAlgebra.ι_sq_scalar, Q₁₁_apply, ← Algebra.algebraMap_eq_smul_one]
    norm_num
  i_mul_j := rfl
  j_mul_i := by
    rw [zero_smul, zero_sub, eq_neg_iff_add_eq_zero, CliffordAlgebra.ι_mul_ι_add_swap,
      QuadraticMap.polar]
    have hq : Q₁₁ (![0, 1] + ![1, 0]) - Q₁₁ ![0, 1] - Q₁₁ ![1, 0] = 0 := by
      simp [Q₁₁_apply]
    rw [hq, map_zero]

/-- Inverse `ℝ`-algebra homomorphism `QuaternionAlgebra ℝ (-1) 0 1 →ₐ[ℝ] CliffordAlgebra Q₁₁`. -/
@[expose]
noncomputable def quatAlgToCl11 : QuaternionAlgebra ℝ (-1) 0 1 →ₐ[ℝ] CliffordAlgebra Q₁₁ :=
  cl11QuatBasis.liftHom

@[simp]
theorem quatAlgToCl11_mk (a b c d : ℝ) :
    quatAlgToCl11 (⟨a, b, c, d⟩ : QuaternionAlgebra ℝ (-1) 0 1) =
      algebraMap ℝ _ a + b • CliffordAlgebra.ι Q₁₁ ![1, 0] +
        c • CliffordAlgebra.ι Q₁₁ ![0, 1] +
        d • (CliffordAlgebra.ι Q₁₁ ![1, 0] * CliffordAlgebra.ι Q₁₁ ![0, 1]) :=
  rfl

/-- Canonical `ℝ`-algebra isomorphism `CliffordAlgebra Q₁₁ ≃ₐ[ℝ] QuaternionAlgebra ℝ (-1) 0 1`. -/
noncomputable def cl11Equiv : CliffordAlgebra Q₁₁ ≃ₐ[ℝ] QuaternionAlgebra ℝ (-1) 0 1 :=
  AlgEquiv.ofAlgHom cl11ToQuatAlg quatAlgToCl11
    (by
      apply AlgHom.ext
      intro q
      rcases q with ⟨a, b, c, d⟩
      simp [QuaternionAlgebra.algebraMap_eq])
    (by
      apply CliffordAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
        ext i
        fin_cases i <;> simp
      simp only [AlgHom.coe_comp, AlgHom.toLinearMap_apply, LinearMap.coe_comp,
        Function.comp_apply, AlgHom.id_apply, cl11ToQuatAlg_ι, quatAlgToCl11_mk, map_zero,
        zero_smul, add_zero, zero_add]
      conv_rhs => rw [hv, map_add, map_smul, map_smul])

/-- Standard `ℝ`-basis `(1, i, j, i j)` of `CliffordAlgebra Q₁₁`. -/
noncomputable def cl11Basis : Module.Basis (Fin 4) ℝ (CliffordAlgebra Q₁₁) :=
  (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (1 : ℝ)).map cl11Equiv.symm.toLinearEquiv

@[simp]
theorem cl11Basis_zero : cl11Basis 0 = 1 := by
  have h0 : QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (1 : ℝ) 0 = 1 := by
    ext <;> simp [QuaternionAlgebra.basisOneIJK]
  simp [cl11Basis, h0]

@[simp]
theorem cl11Basis_one : cl11Basis 1 = CliffordAlgebra.ι Q₁₁ ![1, 0] := by
  have h1 : QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (1 : ℝ) 1 = ⟨0, 1, 0, 0⟩ := by
    ext <;> simp [QuaternionAlgebra.basisOneIJK]
  change cl11Equiv.symm (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (1 : ℝ) 1) = _
  rw [h1]
  simp [cl11Equiv]

@[simp]
theorem cl11Basis_two : cl11Basis 2 = CliffordAlgebra.ι Q₁₁ ![0, 1] := by
  have h2 : QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (1 : ℝ) 2 = ⟨0, 0, 1, 0⟩ := by
    ext <;> simp [QuaternionAlgebra.basisOneIJK]
  change cl11Equiv.symm (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (1 : ℝ) 2) = _
  rw [h2]
  simp [cl11Equiv]

@[simp]
theorem cl11Basis_three :
    cl11Basis 3 = CliffordAlgebra.ι Q₁₁ ![1, 0] * CliffordAlgebra.ι Q₁₁ ![0, 1] := by
  have h3 : QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (1 : ℝ) 3 = ⟨0, 0, 0, 1⟩ := by
    ext <;> simp [QuaternionAlgebra.basisOneIJK]
  change cl11Equiv.symm (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (1 : ℝ) 3) = _
  rw [h3]
  simp [cl11Equiv]

theorem cl11Basis_eq :
    ⇑cl11Basis =
      ![1, CliffordAlgebra.ι Q₁₁ ![1, 0], CliffordAlgebra.ι Q₁₁ ![0, 1],
        CliffordAlgebra.ι Q₁₁ ![1, 0] * CliffordAlgebra.ι Q₁₁ ![0, 1]] := by
  funext p
  fin_cases p
  · exact cl11Basis_zero
  · exact cl11Basis_one
  · exact cl11Basis_two
  · exact cl11Basis_three

/-- Multiplier table `s(p, q)` for `CliffordAlgebra Q₁₁` over `ℝ`. -/
def cl11Mult (p q : Fin 4) : ℝ :=
  match p.1, q.1 with
  | 1, 1 | 1, 3 | 2, 1 | 2, 3 => -1
  | _, _ => 1

/-- Index function `r(p, q) = bitXor 2 p q` for `CliffordAlgebra Q₁₁` over `ℝ`. -/
@[expose] def cl11Index (p q : Fin 4) : Fin 4 :=
  bitXor 2 p q

theorem cl11Index_def (p q : Fin 4) : cl11Index p q = bitXor 2 p q :=
  rfl

/-- `CliffordAlgebra Q₁₁` over `ℝ` has multiplier `cl11Mult` and index `bitXor 2 p q`. -/
theorem cl11_hasMultIndex : HasMultIndex cl11Basis cl11Mult (bitXor 2) := by
  intro p q
  rw [bitXor2_eq]
  apply cl11Equiv.injective
  rw [map_mul, map_smul]
  fin_cases p <;> fin_cases q <;>
    · dsimp only [cl11Mult]
      simp only [cl11Basis_zero, cl11Basis_one, cl11Basis_two, cl11Basis_three,
        map_one, map_mul, cl11Equiv]
      ext <;> simp

/-- All three 4-dimensional algebras (`Quaternion ℝ`, `Multicomplex ℝ 2`, `CliffordAlgebra Q₁₁`)
share the bitwise XOR index function `bitXor 2` while having pairwise distinct multiplier
functions. -/
theorem fourDim_distinct_multipliers :
    quatMult ≠ bicomplexMult ∧ bicomplexMult ≠ cl11Mult ∧ quatMult ≠ cl11Mult := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h21 : quatMult 2 1 = bicomplexMult 2 1 := congrFun (congrFun h 2) 1
    have hq : quatMult 2 1 = -1 := rfl
    have hb : bicomplexMult 2 1 = 1 := bicomplexMult_eq 2 1
    linarith
  · intro h
    have h21 : bicomplexMult 2 1 = cl11Mult 2 1 := congrFun (congrFun h 2) 1
    have hb : bicomplexMult 2 1 = 1 := bicomplexMult_eq 2 1
    have hc : cl11Mult 2 1 = -1 := rfl
    linarith
  · intro h
    have h22 : quatMult 2 2 = cl11Mult 2 2 := congrFun (congrFun h 2) 2
    have hq : quatMult 2 2 = -1 := rfl
    have hc : cl11Mult 2 2 = 1 := rfl
    linarith

end Clifford11Example

end Papers.arxiv_2509_23369
