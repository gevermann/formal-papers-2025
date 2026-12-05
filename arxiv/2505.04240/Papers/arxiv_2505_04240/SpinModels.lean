module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A Lane, Dan E Browne, "Ordering
   Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas",
   arXiv:2505.04240, https://arxiv.org/abs/2505.04240. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04240.Defs
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Fintype.Sum

import Papers.arxiv_2505_04240.SuzukiTrees
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Spin-Chain Test Hamiltonians (Section 3.1)

Formalization of the three 1D `L`-qubit benchmark Hamiltonians from Section 3.1 (`main.tex:208-235`)
of Matthew A Lane and Dan E Browne, *Ordering Matters: Structure, Accuracy and Gate Cost in
Second-Order Suzuki Product Formulas* (`arXiv:2505.04240`), built directly on
`CslibFrontier.Foundations.Quantum.PauliTwirl` and `Cslib.Probability.PMF`.

## Main definitions

* `Papers.arxiv_2505_04240.siteX`, `siteY`, `siteZ`, `PauliAxis`, `sitePauli`: single-qubit
  Pauli operators `X_j`, `Y_j`, `Z_j` acting on site `j : Fin L` of an `L`-qubit chain.
* `Papers.arxiv_2505_04240.tfimTerms`, `tfimHamiltonian`, `tfimPeriodicTerms`,
  `tfimPeriodicHamiltonian`: 1D Transverse Field Ising Model (`main.tex:212-220`) and its periodic
  chain variant, plus `xMagnetization` (`main.tex:265`).
* `Papers.arxiv_2505_04240.xyzTerms`, `xyzHamiltonian`, `xyzPeriodicTerms`,
  `xyzPeriodicHamiltonian`: 1D Heisenberg XYZ Model (`main.tex:221-229`) and periodic variant.
* `Papers.arxiv_2505_04240.RandomPauliConfig`, `randomPauliConfigPMF`, `randomPauliTerms`,
  `randomPauliHamiltonian`: Random Pauli Hamiltonian ensemble (`main.tex:230-235`) with uniform
  `1/3` on-site and `1/9` nearest-neighbour probabilities.

## Main results

* Algebraic identities: Hermiticity, unitarity, involutivity, same-site anticommutation, and
  distinct-site commutation for `siteX`, `siteY`, `siteZ`.
* `Papers.arxiv_2505_04240.tfimTerms_isHermitian`, `tfimHamiltonian_isHermitian`,
  `tfim_noncommuting_terms`: Hermiticity, exact term count `2L - 1` (open) / `2L` (periodic),
  and genuine non-commutativity of adjacent TFIM terms for `L ≥ 2`, `J ≠ 0`, `h ≠ 0`.
* `Papers.arxiv_2505_04240.xyzTerms_isHermitian`, `xyzHamiltonian_isHermitian`,
  `xyz_same_bond_commute`, `xyz_adjacent_bonds_noncommute`: Hermiticity, exact term count
  `3(L - 1)` (open) / `3L` (periodic), same-bond commutativity, and overlapping-bond
  non-commutativity for `L ≥ 3`.
* `Papers.arxiv_2505_04240.randomPauliOnSite_prob`, `randomPauliPair_prob`,
  `randomPauliHamiltonian_isHermitian`: exact `1/3` and `1/9` marginal probabilities and
  Hermiticity of every random Pauli sample.
-/

public section

namespace Papers.arxiv_2505_04240

open Matrix Cslib.Quantum Cslib.BitString
open scoped Matrix.Norms.L2Operator

/-! ### Multi-Qubit Site Pauli Operators on `Fin L → Bool` -/

section SitePaulis

/-- Indicator bitstring having `true` exclusively at qubit `j`. -/
def siteBit {L : ℕ} (j : Fin L) : Fin L → Bool :=
  fun k ↦ decide (k = j)

private lemma siteBit_dotProduct_self {L : ℕ} (j : Fin L) :
    siteBit j ⬝ᵥ siteBit j = true := by
  classical
  simp only [dotProduct, siteBit]
  rw [Finset.sum_eq_single j]
  · simp; rfl
  · intro k _ hkj
    simp [hkj]; rfl
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma siteBit_dotProduct_ne {L : ℕ} {j k : Fin L} (hjk : j ≠ k) :
    siteBit j ⬝ᵥ siteBit k = false := by
  classical
  simp only [dotProduct, siteBit]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = j
  · subst hi
    simp [hjk]; rfl
  · simp only [hi, decide_false]
    cases decide (i = k) <;> rfl

/-- Single-qubit Pauli `X_j` acting on site `j` of an `L`-qubit chain. -/
noncomputable def siteX {L : ℕ} (j : Fin L) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  pauliXPow (siteBit j)

/-- Single-qubit Pauli `Z_j` acting on site `j` of an `L`-qubit chain. -/
noncomputable def siteZ {L : ℕ} (j : Fin L) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  pauliZPow (siteBit j)

/-- Single-qubit Pauli `Y_j = i X_j Z_j` acting on site `j` of an `L`-qubit chain. -/
noncomputable def siteY {L : ℕ} (j : Fin L) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  Complex.I • pauliString (siteBit j) (siteBit j)

theorem siteX_isHermitian {L : ℕ} (j : Fin L) : (siteX j).IsHermitian :=
  pauliXPow_isHermitian (siteBit j)

theorem siteZ_isHermitian {L : ℕ} (j : Fin L) : (siteZ j).IsHermitian :=
  pauliZPow_isHermitian (siteBit j)

theorem siteZ_mul_siteX_same {L : ℕ} (j : Fin L) :
    siteZ j * siteX j = -(siteX j * siteZ j) := by
  unfold siteX siteZ
  rw [pauliZPow_mul_pauliXPow, siteBit_dotProduct_self, signVal_true]
  simp

theorem siteZ_mul_siteX_ne {L : ℕ} {j k : Fin L} (hjk : j ≠ k) :
    siteZ k * siteX j = siteX j * siteZ k := by
  unfold siteX siteZ
  rw [pauliZPow_mul_pauliXPow, siteBit_dotProduct_ne hjk, signVal_false]
  simp

theorem siteX_mul_siteX {L : ℕ} (j k : Fin L) : siteX j * siteX k = siteX k * siteX j := by
  unfold siteX
  rw [pauliXPow_mul, pauliXPow_mul, add_comm]

theorem siteZ_mul_siteZ {L : ℕ} (j k : Fin L) : siteZ j * siteZ k = siteZ k * siteZ j := by
  unfold siteZ
  rw [pauliZPow_mul, pauliZPow_mul, add_comm]

theorem siteX_mul_self {L : ℕ} (j : Fin L) : siteX j * siteX j = 1 :=
  pauliXPow_mul_self (siteBit j)

theorem siteZ_mul_self {L : ℕ} (j : Fin L) : siteZ j * siteZ j = 1 :=
  pauliZPow_mul_self (siteBit j)

theorem siteY_eq {L : ℕ} (j : Fin L) : siteY j = Complex.I • (siteX j * siteZ j) := by
  rfl

theorem siteY_isHermitian {L : ℕ} (j : Fin L) : (siteY j).IsHermitian := by
  rw [Matrix.IsHermitian, siteY_eq, conjTranspose_smul, conjTranspose_mul,
    (siteZ_isHermitian j).eq, (siteX_isHermitian j).eq, siteZ_mul_siteX_same]
  simp only [Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]

theorem siteY_mul_self {L : ℕ} (j : Fin L) : siteY j * siteY j = 1 := by
  rw [siteY_eq, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
  calc
    -(siteX j * siteZ j * (siteX j * siteZ j))
      = -(siteX j * (siteZ j * siteX j) * siteZ j) := by simp only [mul_assoc]
    _ = -(siteX j * (-(siteX j * siteZ j)) * siteZ j) := by rw [siteZ_mul_siteX_same]
    _ = (siteX j * siteX j) * (siteZ j * siteZ j) := by simp only [mul_neg, neg_mul, neg_neg,
        mul_assoc]
    _ = 1 := by rw [siteX_mul_self, siteZ_mul_self, mul_one]

theorem siteX_mem_unitaryGroup {L : ℕ} (j : Fin L) :
    siteX j ∈ unitaryGroup (Fin L → Bool) ℂ :=
  pauliXPow_mem_unitaryGroup (siteBit j)

theorem siteZ_mem_unitaryGroup {L : ℕ} (j : Fin L) :
    siteZ j ∈ unitaryGroup (Fin L → Bool) ℂ :=
  pauliZPow_mem_unitaryGroup (siteBit j)

theorem siteY_mem_unitaryGroup {L : ℕ} (j : Fin L) :
    siteY j ∈ unitaryGroup (Fin L → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, (siteY_isHermitian j).eq]
  exact siteY_mul_self j

/-- Single-qubit Pauli axis label `{X, Y, Z}`. -/
inductive PauliAxis where
  | x
  | y
  | z
  deriving DecidableEq, Repr

/-- Equivalence between `PauliAxis` and `Fin 3`. -/
def pauliAxisEquivFin3 : PauliAxis ≃ Fin 3 where
  toFun
    | .x => 0
    | .y => 1
    | .z => 2
  invFun
    | ⟨0, _⟩ => .x
    | ⟨1, _⟩ => .y
    | ⟨2, _⟩ => .z
  left_inv
    | .x => rfl
    | .y => rfl
    | .z => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- `Fintype` instance for `PauliAxis` (cardinality `3`). -/
noncomputable instance instFintypePauliAxis : Fintype PauliAxis :=
  Fintype.ofEquiv (Fin 3) pauliAxisEquivFin3.symm

/-- `Nonempty` instance for `PauliAxis`. -/
instance instNonemptyPauliAxis : Nonempty PauliAxis := ⟨.x⟩

@[simp]
theorem card_pauliAxis : Fintype.card PauliAxis = 3 := by
  rw [Fintype.card_congr pauliAxisEquivFin3, Fintype.card_fin]

/-- Single-qubit Pauli operator `σ_j^α` (`α ∈ {X, Y, Z}`) on site `j` of an `L`-qubit chain. -/
noncomputable def sitePauli {L : ℕ} (j : Fin L) :
    PauliAxis → Matrix (Fin L → Bool) (Fin L → Bool) ℂ
  | .x => siteX j
  | .y => siteY j
  | .z => siteZ j

theorem sitePauli_isHermitian {L : ℕ} (j : Fin L) (a : PauliAxis) :
    (sitePauli j a).IsHermitian := by
  cases a with
  | x => exact siteX_isHermitian j
  | y => exact siteY_isHermitian j
  | z => exact siteZ_isHermitian j

theorem sitePauli_mul_self {L : ℕ} (j : Fin L) (a : PauliAxis) :
    sitePauli j a * sitePauli j a = 1 := by
  cases a with
  | x => exact siteX_mul_self j
  | y => exact siteY_mul_self j
  | z => exact siteZ_mul_self j

theorem sitePauli_mem_unitaryGroup {L : ℕ} (j : Fin L) (a : PauliAxis) :
    sitePauli j a ∈ unitaryGroup (Fin L → Bool) ℂ := by
  cases a with
  | x => exact siteX_mem_unitaryGroup j
  | y => exact siteY_mem_unitaryGroup j
  | z => exact siteZ_mem_unitaryGroup j

theorem norm_sitePauli {L : ℕ} (j : Fin L) (a : PauliAxis) :
    ‖sitePauli j a‖ = 1 := by
  have hu : sitePauli j a ∈ unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
    simpa [Matrix.mem_unitaryGroup_iff'] using sitePauli_mem_unitaryGroup j a
  exact CStarRing.norm_of_mem_unitary hu

/-- Pauli operators acting on distinct sites `j ≠ k` always commute. -/
theorem sitePauli_commute_of_ne {L : ℕ} {j k : Fin L} (hjk : j ≠ k) (a b : PauliAxis) :
    Commute (sitePauli j a) (sitePauli k b) := by
  have hZX : siteZ k * siteX j = siteX j * siteZ k := siteZ_mul_siteX_ne hjk
  have hXZ : siteZ j * siteX k = siteX k * siteZ j := siteZ_mul_siteX_ne hjk.symm
  cases a <;> cases b
  · exact siteX_mul_siteX j k
  · change siteX j * (Complex.I • (siteX k * siteZ k)) = Complex.I • (siteX k * siteZ k) * siteX j
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, siteX_mul_siteX j k, mul_assoc, ← hZX,
      mul_assoc]
  · exact hZX.symm
  · change Complex.I • (siteX j * siteZ j) * siteX k = siteX k * (Complex.I • (siteX j * siteZ j))
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc, hXZ, ← mul_assoc, siteX_mul_siteX j k, mul_assoc]
  · change Complex.I • (siteX j * siteZ j) * (Complex.I • (siteX k * siteZ k)) =
      Complex.I • (siteX k * siteZ k) * (Complex.I • (siteX j * siteZ j))
    rw [smul_mul_smul_comm, smul_mul_smul_comm]
    congr 1
    calc
      siteX j * siteZ j * (siteX k * siteZ k)
        = siteX j * (siteZ j * siteX k) * siteZ k := by simp only [mul_assoc]
      _ = (siteX j * siteX k) * (siteZ j * siteZ k) := by rw [hXZ]; simp only [mul_assoc]
      _ = (siteX k * siteX j) * (siteZ k * siteZ j) := by
          rw [siteX_mul_siteX j k, siteZ_mul_siteZ j k]
      _ = siteX k * (siteX j * siteZ k) * siteZ j := by simp only [mul_assoc]
      _ = siteX k * (siteZ k * siteX j) * siteZ j := by rw [← hZX]
      _ = siteX k * siteZ k * (siteX j * siteZ j) := by simp only [mul_assoc]
  · change Complex.I • (siteX j * siteZ j) * siteZ k = siteZ k * (Complex.I • (siteX j * siteZ j))
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc, siteZ_mul_siteZ j k, ← mul_assoc, ← hZX,
      mul_assoc]
  · exact hXZ
  · change siteZ j * (Complex.I • (siteX k * siteZ k)) = Complex.I • (siteX k * siteZ k) * siteZ j
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hXZ, mul_assoc, siteZ_mul_siteZ j k, mul_assoc]
  · exact siteZ_mul_siteZ j k

/-- Distinct Pauli operators on the same site `j` anticommute: `σ_j^a σ_j^b = - σ_j^b σ_j^a`. -/
theorem sitePauli_anticommute_of_ne {L : ℕ} (j : Fin L) {a b : PauliAxis} (hab : a ≠ b) :
    sitePauli j a * sitePauli j b = -(sitePauli j b * sitePauli j a) := by
  have hZX := siteZ_mul_siteX_same j
  cases a <;> cases b
  · exact absurd rfl hab
  · change siteX j * (Complex.I • (siteX j * siteZ j)) =
      -(Complex.I • (siteX j * siteZ j) * siteX j)
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, siteX_mul_self, one_mul, mul_assoc, hZX,
      mul_neg, ← mul_assoc, siteX_mul_self, one_mul, smul_neg, neg_neg]
  · exact (neg_eq_iff_eq_neg.mpr hZX).symm
  · change Complex.I • (siteX j * siteZ j) * siteX j =
      -(siteX j * (Complex.I • (siteX j * siteZ j)))
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc, hZX, mul_neg, ← mul_assoc, siteX_mul_self,
      one_mul, smul_neg]
  · exact absurd rfl hab
  · change Complex.I • (siteX j * siteZ j) * siteZ j =
      -(siteZ j * (Complex.I • (siteX j * siteZ j)))
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc, siteZ_mul_self, mul_one, ← mul_assoc, hZX,
      neg_mul, mul_assoc, siteZ_mul_self, mul_one, smul_neg, neg_neg]
  · exact hZX
  · change siteZ j * (Complex.I • (siteX j * siteZ j)) =
      -(Complex.I • (siteX j * siteZ j) * siteZ j)
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hZX, neg_mul, mul_assoc, siteZ_mul_self,
      mul_one, smul_neg]
  · exact absurd rfl hab

/-- Two-site Pauli product `σ_j^a σ_k^b` is Hermitian whenever `j ≠ k`. -/
theorem sitePauli_mul_isHermitian_of_ne {L : ℕ} {j k : Fin L} (hjk : j ≠ k)
    (a b : PauliAxis) : (sitePauli j a * sitePauli k b).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, (sitePauli_isHermitian k b).eq,
    (sitePauli_isHermitian j a).eq]
  exact (sitePauli_commute_of_ne hjk a b).symm

end SitePaulis

/-! ### 1D Transverse Field Ising Model (Section 3.1.1, `main.tex:212-220`) -/

section TFIM

/-- Individual Hamiltonian terms of the open-boundary 1D Transverse Field Ising Model on `L`
qubits (`main.tex:216`):
* `Sum.inl j` (`j : Fin (L - 1)`): `-J Z_j Z_{j+1}`
* `Sum.inr j` (`j : Fin L`): `-h X_j` -/
noncomputable def tfimTerms (L : ℕ) (J h : ℝ) :
    Fin (L - 1) ⊕ Fin L → Matrix (Fin L → Bool) (Fin L → Bool) ℂ
  | .inl j =>
    ((-J : ℝ) : ℂ) • (siteZ ⟨j.1, by omega⟩ * siteZ ⟨j.1 + 1, by omega⟩)
  | .inr j =>
    ((-h : ℝ) : ℂ) • siteX j

/-- Open-boundary 1D TFIM Hamiltonian `H_TFIM = -J ∑_{j=1}^{L-1} Z_j Z_{j+1} - h ∑_{j=1}^L X_j`
(`main.tex:216`). -/
noncomputable def tfimHamiltonian (L : ℕ) (J h : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ t : Fin (L - 1) ⊕ Fin L, tfimTerms L J h t

/-- Periodic-boundary 1D TFIM terms (`2L` terms for `L ≥ 2`, matching `m = 10` for `L = 5` and
`m = 14` for `L = 7` in `main.tex:259-260`). -/
noncomputable def tfimPeriodicTerms (L : ℕ) (hL : 0 < L) (J h : ℝ) :
    Fin L ⊕ Fin L → Matrix (Fin L → Bool) (Fin L → Bool) ℂ
  | .inl j =>
    ((-J : ℝ) : ℂ) • (siteZ j * siteZ ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩)
  | .inr j =>
    ((-h : ℝ) : ℂ) • siteX j

/-- Periodic-boundary 1D TFIM Hamiltonian. -/
noncomputable def tfimPeriodicHamiltonian (L : ℕ) (hL : 0 < L) (J h : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ t : Fin L ⊕ Fin L, tfimPeriodicTerms L hL J h t

/-- Total `X`-magnetization observable `M_x = ∑_{j=1}^L X_j` (`main.tex:265`). -/
noncomputable def xMagnetization (L : ℕ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ j : Fin L, siteX j

theorem tfimTerms_card (L : ℕ) (hL : 1 ≤ L) :
    Fintype.card (Fin (L - 1) ⊕ Fin L) = 2 * L - 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

theorem tfimPeriodicTerms_card (L : ℕ) :
    Fintype.card (Fin L ⊕ Fin L) = 2 * L := by
  rw [Fintype.card_sum, Fintype.card_fin]
  ring

private lemma real_smul_isHermitian {ι : Type*} {A : Matrix ι ι ℂ} (r : ℝ)
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

/-- Every term of the 1D TFIM Hamiltonian is Hermitian. -/
theorem tfimTerms_isHermitian (L : ℕ) (J h : ℝ) (t : Fin (L - 1) ⊕ Fin L) :
    (tfimTerms L J h t).IsHermitian := by
  cases t with
  | inl j =>
    apply real_smul_isHermitian
    have hne : (⟨j.1, by omega⟩ : Fin L) ≠ ⟨j.1 + 1, by omega⟩ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    exact sitePauli_mul_isHermitian_of_ne hne .z .z
  | inr j =>
    exact real_smul_isHermitian (-h) (siteX_isHermitian j)

/-- The 1D TFIM Hamiltonian is Hermitian (`main.tex:216`). -/
theorem tfimHamiltonian_isHermitian (L : ℕ) (J h : ℝ) :
    (tfimHamiltonian L J h).IsHermitian := by
  rw [tfimHamiltonian, Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun t _ ↦ (tfimTerms_isHermitian L J h t).eq

/-- The `X`-magnetization observable is Hermitian (`main.tex:265`). -/
theorem xMagnetization_isHermitian (L : ℕ) : (xMagnetization L).IsHermitian := by
  rw [xMagnetization, Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (siteX_isHermitian j).eq

/-- Genuine operator non-commutativity of the 1D TFIM (`main.tex:209`): for `L ≥ 2`, `J ≠ 0`, and
`h ≠ 0`, the nearest-neighbour term `-J Z_0 Z_1` and the transverse-field term `-h X_0` do not
commute. -/
theorem tfim_noncommuting_terms {L : ℕ} (hL : 2 ≤ L) {J h : ℝ} (hJ : J ≠ 0) (hh : h ≠ 0) :
    comm (tfimTerms L J h (.inl ⟨0, by omega⟩)) (tfimTerms L J h (.inr ⟨0, by omega⟩)) ≠ 0 := by
  let j0 : Fin L := ⟨0, by omega⟩
  let j1 : Fin L := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [j0, j1] at hval
    omega
  have hcomm_prod : (siteZ j0 * siteZ j1) * siteX j0 = -(siteX j0 * (siteZ j0 * siteZ j1)) := by
    calc
      (siteZ j0 * siteZ j1) * siteX j0
        = siteZ j0 * (siteZ j1 * siteX j0) := by rw [mul_assoc]
      _ = siteZ j0 * (siteX j0 * siteZ j1) := by rw [siteZ_mul_siteX_ne h01]
      _ = (siteZ j0 * siteX j0) * siteZ j1 := by rw [← mul_assoc]
      _ = -(siteX j0 * siteZ j0) * siteZ j1 := by rw [siteZ_mul_siteX_same]
      _ = -(siteX j0 * (siteZ j0 * siteZ j1)) := by rw [neg_mul, mul_assoc]
  have hterm : comm (tfimTerms L J h (.inl ⟨0, by omega⟩))
      (tfimTerms L J h (.inr ⟨0, by omega⟩)) =
      (((2 * J * h : ℝ) : ℂ)) • (siteZ j0 * siteZ j1 * siteX j0) := by
    change comm (((-J : ℝ) : ℂ) • (siteZ j0 * siteZ j1)) (((-h : ℝ) : ℂ) • siteX j0) = _
    rw [comm_smul_left, comm_smul_right, smul_smul, comm_eq]
    have hsub : siteZ j0 * siteZ j1 * siteX j0 - siteX j0 * (siteZ j0 * siteZ j1) =
        (2 : ℂ) • (siteZ j0 * siteZ j1 * siteX j0) := by
      have hneg : -(siteX j0 * (siteZ j0 * siteZ j1)) = siteZ j0 * siteZ j1 * siteX j0 :=
        hcomm_prod.symm
      rw [sub_eq_add_neg, hneg, two_smul]
    rw [hsub, smul_smul]
    congr 1
    push_cast
    ring
  rw [hterm]
  intro hzero
  have hnorm : ‖(((2 * J * h : ℝ) : ℂ)) • (siteZ j0 * siteZ j1 * siteX j0)‖ = 0 := by
    rw [hzero, norm_zero]
  have hu : siteZ j0 * siteZ j1 * siteX j0 ∈ unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
    have h1 : siteZ j0 ∈ unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
      simpa [Matrix.mem_unitaryGroup_iff'] using siteZ_mem_unitaryGroup j0
    have h2 : siteZ j1 ∈ unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
      simpa [Matrix.mem_unitaryGroup_iff'] using siteZ_mem_unitaryGroup j1
    have h3 : siteX j0 ∈ unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
      simpa [Matrix.mem_unitaryGroup_iff'] using siteX_mem_unitaryGroup j0
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 h2) h3
  rw [norm_smul, CStarRing.norm_of_mem_unitary hu, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_eq_zero] at hnorm
  have hne : 2 * J * h ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hJ) hh
  exact hne hnorm

end TFIM

/-! ### 1D Heisenberg XYZ Model (Section 3.1.2, `main.tex:221-229`) -/

section HeisenbergXYZ

/-- Coupling along axis `a ∈ {X, Y, Z}` for the Heisenberg XYZ model. -/
def xyzCoupling (Jx Jy Jz : ℝ) : PauliAxis → ℝ
  | .x => Jx
  | .y => Jy
  | .z => Jz

/-- Individual Hamiltonian terms of the open-boundary 1D Heisenberg XYZ model on `L` qubits
(`main.tex:224-225`): `(j, α) ↦ J_α σ_j^α σ_{j+1}^α`. -/
noncomputable def xyzTerms (L : ℕ) (Jx Jy Jz : ℝ) :
    Fin (L - 1) × PauliAxis → Matrix (Fin L → Bool) (Fin L → Bool) ℂ
  | (j, a) =>
    ((xyzCoupling Jx Jy Jz a : ℝ) : ℂ) •
      (sitePauli ⟨j.1, by omega⟩ a * sitePauli ⟨j.1 + 1, by omega⟩ a)

/-- Open-boundary 1D Heisenberg XYZ Hamiltonian (`main.tex:224-225`). -/
noncomputable def xyzHamiltonian (L : ℕ) (Jx Jy Jz : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ t : Fin (L - 1) × PauliAxis, xyzTerms L Jx Jy Jz t

/-- Periodic-boundary 1D Heisenberg XYZ terms (`3L` terms, matching `m = 15` and
`2^{15} - 1 = 32767` for `L = 5` in `main.tex:268`). -/
noncomputable def xyzPeriodicTerms (L : ℕ) (hL : 0 < L) (Jx Jy Jz : ℝ) :
    Fin L × PauliAxis → Matrix (Fin L → Bool) (Fin L → Bool) ℂ
  | (j, a) =>
    ((xyzCoupling Jx Jy Jz a : ℝ) : ℂ) •
      (sitePauli j a * sitePauli ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩ a)

/-- Periodic-boundary 1D Heisenberg XYZ Hamiltonian. -/
noncomputable def xyzPeriodicHamiltonian (L : ℕ) (hL : 0 < L) (Jx Jy Jz : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ t : Fin L × PauliAxis, xyzPeriodicTerms L hL Jx Jy Jz t

theorem xyzTerms_card (L : ℕ) :
    Fintype.card (Fin (L - 1) × PauliAxis) = 3 * (L - 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_pauliAxis, mul_comm]

theorem xyzPeriodicTerms_card (L : ℕ) :
    Fintype.card (Fin L × PauliAxis) = 3 * L := by
  rw [Fintype.card_prod, Fintype.card_fin, card_pauliAxis, mul_comm]

/-- Every term of the 1D Heisenberg XYZ Hamiltonian is Hermitian. -/
theorem xyzTerms_isHermitian (L : ℕ) (Jx Jy Jz : ℝ) (t : Fin (L - 1) × PauliAxis) :
    (xyzTerms L Jx Jy Jz t).IsHermitian := by
  rcases t with ⟨j, a⟩
  apply real_smul_isHermitian
  have hne : (⟨j.1, by omega⟩ : Fin L) ≠ ⟨j.1 + 1, by omega⟩ := by
    intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
  exact sitePauli_mul_isHermitian_of_ne hne a a

/-- The 1D Heisenberg XYZ Hamiltonian is Hermitian (`main.tex:224-225`). -/
theorem xyzHamiltonian_isHermitian (L : ℕ) (Jx Jy Jz : ℝ) :
    (xyzHamiltonian L Jx Jy Jz).IsHermitian := by
  rw [xyzHamiltonian, Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun t _ ↦ (xyzTerms_isHermitian L Jx Jy Jz t).eq

/-- Terms on the same bond `(j, j + 1)` of the Heisenberg XYZ model mutually commute:
`[σ_j^a σ_{j+1}^a, σ_j^b σ_{j+1}^b] = 0` because two single-site anticommutations cancel. -/
theorem xyz_same_bond_commute (L : ℕ) (Jx Jy Jz : ℝ) (j : Fin (L - 1)) (a b : PauliAxis) :
    Commute (xyzTerms L Jx Jy Jz (j, a)) (xyzTerms L Jx Jy Jz (j, b)) := by
  let j0 : Fin L := ⟨j.1, by omega⟩
  let j1 : Fin L := ⟨j.1 + 1, by omega⟩
  have h01 : j0 ≠ j1 := by
    intro heq; have hval := congrArg Fin.val heq; dsimp only [j0, j1] at hval; omega
  change Commute (((xyzCoupling Jx Jy Jz a : ℝ) : ℂ) • (sitePauli j0 a * sitePauli j1 a))
    (((xyzCoupling Jx Jy Jz b : ℝ) : ℂ) • (sitePauli j0 b * sitePauli j1 b))
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  by_cases hab : a = b
  · subst hab; exact Commute.refl _
  · change (sitePauli j0 a * sitePauli j1 a) * (sitePauli j0 b * sitePauli j1 b) =
      (sitePauli j0 b * sitePauli j1 b) * (sitePauli j0 a * sitePauli j1 a)
    have hc1 := sitePauli_commute_of_ne h01.symm a b
    have hc2 := sitePauli_commute_of_ne h01.symm b a
    have ha0 := sitePauli_anticommute_of_ne j0 hab
    have ha1 := sitePauli_anticommute_of_ne j1 hab
    calc
      (sitePauli j0 a * sitePauli j1 a) * (sitePauli j0 b * sitePauli j1 b)
        = sitePauli j0 a * (sitePauli j1 a * sitePauli j0 b) * sitePauli j1 b := by
          simp only [mul_assoc]
      _ = (sitePauli j0 a * sitePauli j0 b) * (sitePauli j1 a * sitePauli j1 b) := by
          rw [hc1.eq]; simp only [mul_assoc]
      _ = (-(sitePauli j0 b * sitePauli j0 a)) * (-(sitePauli j1 b * sitePauli j1 a)) := by
          rw [ha0, ha1]
      _ = sitePauli j0 b * (sitePauli j0 a * sitePauli j1 b) * sitePauli j1 a := by
          simp only [neg_mul_neg, mul_assoc]
      _ = sitePauli j0 b * (sitePauli j1 b * sitePauli j0 a) * sitePauli j1 a := by
          rw [← hc2.eq]
      _ = (sitePauli j0 b * sitePauli j1 b) * (sitePauli j0 a * sitePauli j1 a) := by
          simp only [mul_assoc]

/-- Terms on overlapping adjacent bonds `(0, 1)` and `(1, 2)` with distinct axes `a ≠ b` do not
commute whenever `J_a ≠ 0`, `J_b ≠ 0`, and `L ≥ 3` (`main.tex:209`, `224-225`). -/
theorem xyz_adjacent_bonds_noncommute {L : ℕ} (hL : 3 ≤ L) {Jx Jy Jz : ℝ}
    {a b : PauliAxis} (hab : a ≠ b)
    (ha : xyzCoupling Jx Jy Jz a ≠ 0) (hb : xyzCoupling Jx Jy Jz b ≠ 0) :
    comm (xyzTerms L Jx Jy Jz (⟨0, by omega⟩, a))
      (xyzTerms L Jx Jy Jz (⟨1, by omega⟩, b)) ≠ 0 := by
  let j0 : Fin L := ⟨0, by omega⟩
  let j1 : Fin L := ⟨1, by omega⟩
  let j2 : Fin L := ⟨2, by omega⟩
  have h01 : j0 ≠ j1 := by
    intro heq; have hval := congrArg Fin.val heq; dsimp only [j0, j1] at hval; omega
  have h02 : j0 ≠ j2 := by
    intro heq; have hval := congrArg Fin.val heq; dsimp only [j0, j2] at hval; omega
  have h12 : j1 ≠ j2 := by
    intro heq; have hval := congrArg Fin.val heq; dsimp only [j1, j2] at hval; omega
  have hanti : (sitePauli j0 a * sitePauli j1 a) * (sitePauli j1 b * sitePauli j2 b) =
      -((sitePauli j1 b * sitePauli j2 b) * (sitePauli j0 a * sitePauli j1 a)) := by
    have ha1 := sitePauli_anticommute_of_ne j1 hab
    have hc01 := (sitePauli_commute_of_ne h01 a b).eq
    have hc02 := (sitePauli_commute_of_ne h02 a b).eq
    have hc12 := (sitePauli_commute_of_ne h12 a b).eq
    calc
      (sitePauli j0 a * sitePauli j1 a) * (sitePauli j1 b * sitePauli j2 b)
        = sitePauli j0 a * (sitePauli j1 a * sitePauli j1 b) * sitePauli j2 b := by
          simp only [mul_assoc]
      _ = -(sitePauli j0 a * sitePauli j1 b * (sitePauli j1 a * sitePauli j2 b)) := by
          rw [ha1]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((sitePauli j1 b * sitePauli j0 a) * (sitePauli j2 b * sitePauli j1 a)) := by
          rw [hc01, hc12]
      _ = -(sitePauli j1 b * (sitePauli j0 a * sitePauli j2 b) * sitePauli j1 a) := by
          simp only [mul_assoc]
      _ = -((sitePauli j1 b * sitePauli j2 b) * (sitePauli j0 a * sitePauli j1 a)) := by
          rw [hc02]; simp only [mul_assoc]
  let P : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
    (sitePauli j0 a * sitePauli j1 a) * (sitePauli j1 b * sitePauli j2 b)
  have hcomm_eq : comm (xyzTerms L Jx Jy Jz (⟨0, by omega⟩, a))
      (xyzTerms L Jx Jy Jz (⟨1, by omega⟩, b)) =
      (((2 * xyzCoupling Jx Jy Jz a * xyzCoupling Jx Jy Jz b : ℝ) : ℂ)) • P := by
    change comm (((xyzCoupling Jx Jy Jz a : ℝ) : ℂ) • (sitePauli j0 a * sitePauli j1 a))
      (((xyzCoupling Jx Jy Jz b : ℝ) : ℂ) • (sitePauli j1 b * sitePauli j2 b)) = _
    rw [comm_smul_left, comm_smul_right, smul_smul, comm_eq]
    have hsub : P - (sitePauli j1 b * sitePauli j2 b) * (sitePauli j0 a * sitePauli j1 a) =
        (2 : ℂ) • P := by
      have hneg : -((sitePauli j1 b * sitePauli j2 b) * (sitePauli j0 a * sitePauli j1 a)) = P :=
        hanti.symm
      rw [sub_eq_add_neg, hneg, two_smul]
    rw [hsub, smul_smul]
    congr 1
    push_cast
    ring
  rw [hcomm_eq]
  intro hzero
  have hnorm : ‖(((2 * xyzCoupling Jx Jy Jz a * xyzCoupling Jx Jy Jz b : ℝ) : ℂ)) • P‖ = 0 := by
    rw [hzero, norm_zero]
  have hu : P ∈ unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
    have h1 : sitePauli j0 a ∈ unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
      simpa [Matrix.mem_unitaryGroup_iff'] using sitePauli_mem_unitaryGroup j0 a
    have h2 : sitePauli j1 a ∈ unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
      simpa [Matrix.mem_unitaryGroup_iff'] using sitePauli_mem_unitaryGroup j1 a
    have h3 : sitePauli j1 b ∈ unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
      simpa [Matrix.mem_unitaryGroup_iff'] using sitePauli_mem_unitaryGroup j1 b
    have h4 : sitePauli j2 b ∈ unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
      simpa [Matrix.mem_unitaryGroup_iff'] using sitePauli_mem_unitaryGroup j2 b
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 h2) (Submonoid.mul_mem _ h3 h4)
  rw [norm_smul, CStarRing.norm_of_mem_unitary hu, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_eq_zero] at hnorm
  exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hb hnorm

end HeisenbergXYZ

/-! ### Random Pauli Hamiltonian Ensemble (Section 3.1.3, `main.tex:230-235`) -/

section RandomPauli

/-- Configuration specifying one realization of the Random Pauli Hamiltonian on an `L`-qubit
chain (`main.tex:231-232`): an on-site Pauli axis at each qubit and a nearest-neighbour Pauli
pair on each adjacent bond `(j, j + 1)`. -/
@[ext]
structure RandomPauliConfig (L : ℕ) where
  /-- On-site Pauli operator chosen from `{X, Y, Z}` at each site `j : Fin L`. -/
  onSite : Fin L → PauliAxis
  /-- Nearest-neighbour Pauli pair chosen from `{X, Y, Z} × {X, Y, Z}` on bond `(j, j + 1)`. -/
  pair : Fin (L - 1) → PauliAxis × PauliAxis
  deriving DecidableEq

/-- Equivalence identifying `RandomPauliConfig L` with a finite product of function types. -/
def randomPauliConfigEquiv (L : ℕ) :
    RandomPauliConfig L ≃ (Fin L → PauliAxis) × (Fin (L - 1) → PauliAxis × PauliAxis) where
  toFun cfg := (cfg.onSite, cfg.pair)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance for `RandomPauliConfig L`. -/
noncomputable instance instFintypeRandomPauliConfig (L : ℕ) : Fintype (RandomPauliConfig L) :=
  Fintype.ofEquiv _ (randomPauliConfigEquiv L).symm

/-- `Nonempty` instance for `RandomPauliConfig L`. -/
instance instNonemptyRandomPauliConfig (L : ℕ) : Nonempty (RandomPauliConfig L) :=
  ⟨⟨fun _ ↦ .x, fun _ ↦ (.x, .z)⟩⟩

/-- Uniform single-site Pauli distribution assigning probability `1/3` to each of `{X, Y, Z}`
(`main.tex:232`). -/
noncomputable def randomPauliOnSitePMF : PMF PauliAxis :=
  Cslib.Probability.PMF.uniformOfFintype PauliAxis

/-- Uniform nearest-neighbour Pauli-pair distribution assigning probability `1/9` to each of the
`9` ordered pairs in `{X, Y, Z} × {X, Y, Z}` (`main.tex:232`). -/
noncomputable def randomPauliPairPMF : PMF (PauliAxis × PauliAxis) :=
  Cslib.Probability.PMF.uniformOfFintype (PauliAxis × PauliAxis)

/-- Uniform ensemble distribution over all `L`-qubit Random Pauli Hamiltonian configurations
(`main.tex:231-232`). -/
noncomputable def randomPauliConfigPMF (L : ℕ) : PMF (RandomPauliConfig L) :=
  Cslib.Probability.PMF.uniformOfFintype (RandomPauliConfig L)

/-- Each single-site Pauli axis has probability `1/3` (`main.tex:232`). -/
theorem randomPauliOnSite_prob (a : PauliAxis) :
    randomPauliOnSitePMF a = (3 : ENNReal)⁻¹ := by
  simp only [randomPauliOnSitePMF, Cslib.Probability.PMF.uniformOfFintype_apply, card_pauliAxis,
    Nat.cast_ofNat]

/-- Each nearest-neighbour Pauli pair has probability `1/9` (`main.tex:232`). -/
theorem randomPauliPair_prob (p : PauliAxis × PauliAxis) :
    randomPauliPairPMF p = (9 : ENNReal)⁻¹ := by
  simp only [randomPauliPairPMF, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
    card_pauliAxis]
  norm_num

/-- Individual unit-coefficient terms of a Random Pauli Hamiltonian sample (`main.tex:232`). -/
noncomputable def randomPauliTerms {L : ℕ} (cfg : RandomPauliConfig L) :
    Fin (L - 1) ⊕ Fin L → Matrix (Fin L → Bool) (Fin L → Bool) ℂ
  | .inl j =>
    sitePauli ⟨j.1, by omega⟩ (cfg.pair j).1 * sitePauli ⟨j.1 + 1, by omega⟩ (cfg.pair j).2
  | .inr j => sitePauli j (cfg.onSite j)

/-- Random Pauli Hamiltonian associated to a configuration `cfg` (`main.tex:231-232`). -/
noncomputable def randomPauliHamiltonian {L : ℕ} (cfg : RandomPauliConfig L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ t : Fin (L - 1) ⊕ Fin L, randomPauliTerms cfg t

/-- Every term of any Random Pauli Hamiltonian sample is Hermitian. -/
theorem randomPauliTerms_isHermitian {L : ℕ} (cfg : RandomPauliConfig L)
    (t : Fin (L - 1) ⊕ Fin L) : (randomPauliTerms cfg t).IsHermitian := by
  cases t with
  | inl j =>
    have hne : (⟨j.1, by omega⟩ : Fin L) ≠ ⟨j.1 + 1, by omega⟩ := by
      intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
    exact sitePauli_mul_isHermitian_of_ne hne (cfg.pair j).1 (cfg.pair j).2
  | inr j =>
    exact sitePauli_isHermitian j (cfg.onSite j)

/-- Every Random Pauli Hamiltonian realization is Hermitian. -/
theorem randomPauliHamiltonian_isHermitian {L : ℕ} (cfg : RandomPauliConfig L) :
    (randomPauliHamiltonian cfg).IsHermitian := by
  rw [randomPauliHamiltonian, Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun t _ ↦ (randomPauliTerms_isHermitian cfg t).eq

/-- Every term of any Random Pauli Hamiltonian realization has operator norm `1`. -/
theorem norm_randomPauliTerms {L : ℕ} (cfg : RandomPauliConfig L)
    (t : Fin (L - 1) ⊕ Fin L) : ‖randomPauliTerms cfg t‖ = 1 := by
  cases t with
  | inl j =>
    have h1 : sitePauli ⟨j.1, by omega⟩ (cfg.pair j).1 ∈
        unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
      simpa [Matrix.mem_unitaryGroup_iff'] using
        sitePauli_mem_unitaryGroup ⟨j.1, by omega⟩ (cfg.pair j).1
    have h2 : sitePauli ⟨j.1 + 1, by omega⟩ (cfg.pair j).2 ∈
        unitary (Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
      simpa [Matrix.mem_unitaryGroup_iff'] using
        sitePauli_mem_unitaryGroup ⟨j.1 + 1, by omega⟩ (cfg.pair j).2
    exact CStarRing.norm_of_mem_unitary (Submonoid.mul_mem _ h1 h2)
  | inr j =>
    exact norm_sitePauli j (cfg.onSite j)

end RandomPauli

end Papers.arxiv_2505_04240
