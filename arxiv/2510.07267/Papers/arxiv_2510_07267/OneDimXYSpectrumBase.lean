module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07267.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.NoncommProd
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Foundations for the 1D XY+Z Spin-Chain Spectrum and Cyclotomic Sine Independence

This base module provides the 1D periodic XY+Z Hamiltonian (`eq:1D XY+Z periodic boundary
condition`), Jordan--Wigner Majorana operators and canonical anticommutation relations, Fourier
Majorana modes, and odd-prime $\mathbb{Z}$-linear independence of `sin (2π k / p)` for
`arXiv:2510.07267v1`.

## Main declarations

- `Papers.arxiv_2510_07267.finSuccMod`: periodic cyclic successor on `Fin n`.
- `Papers.arxiv_2510_07267.oneDimXYZHamiltonian`: the 1D periodic XY+Z Hamiltonian
  $H = J \sum_{i} X_i Y_{i+1} + h \sum_{i} Z_i$.
- `Papers.arxiv_2510_07267.oneDimXYZHamiltonian_isHermitian`,
  `Papers.arxiv_2510_07267.not_oneDimXYZHamiltonian_isHermitian_one`: Hermiticity for `n ≠ 1`
  and non-Hermiticity witness at `n = 1`, `J ≠ 0`.
- `Papers.arxiv_2510_07267.keatingFreq`, `Papers.arxiv_2510_07267.keatingMode`:
  single-particle Fourier frequencies $\sin(2\pi k / n)$ and Bogoliubov mode energies.
- `Papers.arxiv_2510_07267.sin_two_pi_div_prime_zLinearIndependent`: $\mathbb{Z}$-linear
  independence of $\{\sin(2\pi k / p)\}_{k=1}^{(p-1)/2}$ for odd primes $p$.
- Jordan--Wigner and Fourier Majorana operators (`majA`, `majB`, `parityZ`, `flipAllX`, `gA`,
  `gB`, `oneDimXYZ_H_odd`) used by `Papers.arxiv_2510_07267.OneDimXYSpectrum`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2510_07267

section HamiltonianDefs

/-- Periodic cyclic successor `(i + 1) mod n` on `Fin n`. -/
def finSuccMod {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩

lemma finSuccMod_def {n : ℕ} (i : Fin n) :
    finSuccMod i = ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ := by
  rfl

@[simp]
lemma val_finSuccMod {n : ℕ} (i : Fin n) :
    (finSuccMod i).1 = (i.1 + 1) % n := by
  rfl

lemma finSuccMod_ne {n : ℕ} (hn1 : n ≠ 1) (i : Fin n) :
    finSuccMod i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_finSuccMod] at hv
  rcases n with _ | _ | m
  · exact Fin.elim0 i
  · exact hn1 rfl
  · by_cases hi : i.1 + 1 < m + 2
    · rw [Nat.mod_eq_of_lt hi] at hv; omega
    · have : i.1 + 1 = m + 2 := by omega
      rw [this, Nat.mod_self] at hv
      omega

/-- The 1D periodic XY+Z Hamiltonian
$H = J \sum_{i=0}^{n-1} X_i Y_{i+1 \bmod n} + h \sum_{i=0}^{n-1} Z_i$
(`eq:1D XY+Z periodic boundary condition`). -/
def oneDimXYZHamiltonian (n : ℕ) (J h : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  J • (∑ i : Fin n,
      (QuantumInformation.pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (QuantumInformation.pauliSiteY (finSuccMod i) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) +
    h • (∑ i : Fin n,
      (QuantumInformation.pauliSiteZ i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))

lemma oneDimXYZHamiltonian_def (n : ℕ) (J h : ℝ) :
    oneDimXYZHamiltonian n J h =
      J • (∑ i : Fin n,
          (QuantumInformation.pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (QuantumInformation.pauliSiteY (finSuccMod i) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) +
        h • (∑ i : Fin n,
          (QuantumInformation.pauliSiteZ i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  rfl

private lemma pauliNMat_zero_isHermitian {n : ℕ} (x z : Fin n → Bool) :
    (QuantumInformation.pauliNMat 0 x z).IsHermitian := by
  rw [Matrix.IsHermitian, QuantumInformation.pauliNMat_conjTranspose, neg_zero]

private lemma pauliNMat_zero_mul_self {n : ℕ} (x z : Fin n → Bool) :
    QuantumInformation.pauliNMat 0 x z * QuantumInformation.pauliNMat 0 x z = 1 := by
  have hu := (Matrix.mem_unitaryGroup_iff').mp
    (QuantumInformation.pauliNMat_mem_unitaryGroup 0 x z)
  rwa [Matrix.star_eq_conjTranspose, (pauliNMat_zero_isHermitian x z).eq] at hu

private lemma pauliNMat_commute_of_disjoint {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool)
    (hdisj : ∀ l : Fin n, (x₁ l = false ∧ z₁ l = false) ∨ (x₂ l = false ∧ z₂ l = false)) :
    Commute (QuantumInformation.pauliNMat 0 x₁ z₁) (QuantumInformation.pauliNMat 0 x₂ z₂) := by
  rw [commute_iff_eq, QuantumInformation.pauliNMat_mul, QuantumInformation.pauliNMat_mul]
  have h1 : ∀ l : Fin n,
      QuantumInformation.pauliMulPhase (x₁ l) (z₁ l) (x₂ l) (z₂ l) = 0 := fun l ↦ by
    rcases hdisj l with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;> simp [hx, hz]
  have h2 : ∀ l : Fin n,
      QuantumInformation.pauliMulPhase (x₂ l) (z₂ l) (x₁ l) (z₁ l) = 0 := fun l ↦ by
    rcases hdisj l with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;> simp [hx, hz]
  simp_rw [h1, h2]
  congr 1 <;> funext l <;> simp [Bool.xor_comm]

/-- For `n ≠ 1`, `oneDimXYZHamiltonian n J h` is Hermitian. -/
theorem oneDimXYZHamiltonian_isHermitian (n : ℕ) (hn1 : n ≠ 1) (J h : ℝ) :
    (oneDimXYZHamiltonian n J h).IsHermitian := by
  rw [oneDimXYZHamiltonian_def]
  have hXY : ∀ i : Fin n,
      ((QuantumInformation.pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (QuantumInformation.pauliSiteY (finSuccMod i) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).IsHermitian := by
    intro i
    rw [QuantumInformation.pauliSiteX_def, QuantumInformation.pauliSiteY_def,
      QuantumInformation.coe_pauliNUnitary, QuantumInformation.coe_pauliNUnitary]
    have hcomm := pauliNMat_commute_of_disjoint (Function.update (fun _ ↦ false) i true)
      (fun _ ↦ false) (Function.update (fun _ ↦ false) (finSuccMod i) true)
      (Function.update (fun _ ↦ false) (finSuccMod i) true) fun l ↦ by
        by_cases hli : l = i
        · right; simp [hli, (finSuccMod_ne hn1 i).symm]
        · left; simp [hli]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (pauliNMat_zero_isHermitian _ _).eq, (pauliNMat_zero_isHermitian _ _).eq, hcomm.eq]
  have hZ : ∀ i : Fin n,
      (QuantumInformation.pauliSiteZ i :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
    intro i
    rw [QuantumInformation.pauliSiteZ_def, QuantumInformation.coe_pauliNUnitary]
    exact pauliNMat_zero_isHermitian _ _
  have hsumXY : (∑ i : Fin n,
      (QuantumInformation.pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (QuantumInformation.pauliSiteY (finSuccMod i) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hXY i).eq
  have hsumZ : (∑ i : Fin n,
      (QuantumInformation.pauliSiteZ i :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hZ i).eq
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, star_trivial, star_trivial, hsumXY.eq, hsumZ.eq]

/-- At `n = 1`, `X₀ Y₀ = i Z₀` is skew-Hermitian, so `oneDimXYZHamiltonian 1 J h` is not
Hermitian when `J ≠ 0`. -/
theorem not_oneDimXYZHamiltonian_isHermitian_one {J : ℝ} (hJ : J ≠ 0) (h : ℝ) :
    ¬ (oneDimXYZHamiltonian 1 J h).IsHermitian := by
  intro hH
  let b0 : Fin 1 → Bool := fun _ ↦ false
  have h00 := congrFun (congrFun hH.eq b0) b0
  have him := congrArg Complex.im h00
  simp only [oneDimXYZHamiltonian_def, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, Fin.sum_univ_one, Fin.isValue, Complex.real_smul,
    Complex.star_def, Complex.conj_im] at him
  have hXY : ((QuantumInformation.pauliSiteX (0 : Fin 1) :
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (QuantumInformation.pauliSiteY (finSuccMod (0 : Fin 1)) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) b0 b0 = Complex.I := by
    rw [show finSuccMod (0 : Fin 1) = 0 from rfl,
      QuantumInformation.pauliSiteX_def, QuantumInformation.pauliSiteY_def,
      QuantumInformation.coe_pauliNUnitary, QuantumInformation.coe_pauliNUnitary,
      QuantumInformation.pauliNMat_mul]
    simp [QuantumInformation.pauliNMat_def, b0, finTwoEquiv]
  have hZ : (QuantumInformation.pauliSiteZ (0 : Fin 1) :
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b0 b0 = 1 := by
    rw [QuantumInformation.pauliSiteZ_def, QuantumInformation.coe_pauliNUnitary]
    simp [QuantumInformation.pauliNMat_def, b0, finTwoEquiv]
  rw [hXY, hZ] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, add_zero, mul_zero] at him
  exact hJ (by linarith)

/-- Single-particle Fourier frequency $\sin(2\pi k / n)$. -/
def keatingFreq (n : ℕ) (k : Fin n) : ℝ :=
  Real.sin (2 * Real.pi * (k.1 : ℝ) / n)

lemma keatingFreq_def (n : ℕ) (k : Fin n) :
    keatingFreq n k = Real.sin (2 * Real.pi * (k.1 : ℝ) / n) := by
  rfl

/-- Single-particle Bogoliubov mode energy
$J \sin(2\pi k / n) - \sqrt{(J \sin(2\pi k / n))^2 + 1}$. -/
def keatingMode (n : ℕ) (J : ℝ) (k : Fin n) : ℝ :=
  J * keatingFreq n k - Real.sqrt ((J * keatingFreq n k) ^ 2 + 1)

lemma keatingMode_def (n : ℕ) (J : ℝ) (k : Fin n) :
    keatingMode n J k = J * keatingFreq n k - Real.sqrt ((J * keatingFreq n k) ^ 2 + 1) := by
  rfl

private lemma complex_ofReal_sin (x : ℝ) :
    (Real.sin x : ℂ) =
      (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)) /
        (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [eq_div_iff h2I]
  ring_nf
  rw [Complex.I_sq]
  ring

end HamiltonianDefs

section MajoranaOperators

open QuantumInformation

/-- Complex matrices indexed by $n$-qubit computational basis strings `Fin n → Bool`. -/
abbrev Mat (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) ℂ

lemma pauliSiteZ_commute {n : ℕ} (i j : Fin n) :
    Commute (pauliSiteZ i : Mat n) (pauliSiteZ j : Mat n) := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [pauliSiteZ_def, pauliSiteZ_def, coe_pauliNUnitary, coe_pauliNUnitary]
    exact pauliNMat_commute_of_disjoint _ _ _ _ fun l ↦ by
      by_cases hli : l = i
      · right; simp [hli, hij]
      · left; simp [hli]

private lemma pauliSiteX_commute {n : ℕ} (i j : Fin n) :
    Commute (pauliSiteX i : Mat n) (pauliSiteX j : Mat n) := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [pauliSiteX_def, pauliSiteX_def, coe_pauliNUnitary, coe_pauliNUnitary]
    exact pauliNMat_commute_of_disjoint _ _ _ _ fun l ↦ by
      by_cases hli : l = i
      · right; simp [hli, hij]
      · left; simp [hli]

private lemma pauliSiteZ_pairwise {n : ℕ} (s : Finset (Fin n)) :
    (s : Set (Fin n)).Pairwise (Function.onFun Commute fun j ↦ (pauliSiteZ j : Mat n)) :=
  fun _ _ _ _ _ ↦ pauliSiteZ_commute _ _

private lemma pauliSiteX_pairwise {n : ℕ} (s : Finset (Fin n)) :
    (s : Set (Fin n)).Pairwise (Function.onFun Commute fun j ↦ (pauliSiteX j : Mat n)) :=
  fun _ _ _ _ _ ↦ pauliSiteX_commute _ _

/-- Jordan--Wigner $Z$-string prefix $\prod_{j < i} Z_j$ on `n` qubits. -/
def jwPrefix {n : ℕ} (i : Fin n) : Mat n :=
  (Finset.univ.filter (· < i)).noncommProd (fun j ↦ (pauliSiteZ j : Mat n))
    (pauliSiteZ_pairwise (Finset.univ.filter (· < i)))

/-- Jordan--Wigner Majorana operator $a_i = (\prod_{j < i} Z_j) X_i$. -/
def majA {n : ℕ} (i : Fin n) : Mat n :=
  jwPrefix i * (pauliSiteX i : Mat n)

/-- Jordan--Wigner Majorana operator $b_i = (\prod_{j < i} Z_j) Y_i$. -/
def majB {n : ℕ} (i : Fin n) : Mat n :=
  jwPrefix i * (pauliSiteY i : Mat n)

/-- Total $Z$-parity operator $\prod_{j=0}^{n-1} Z_j$ on `n` qubits. -/
def parityZ (n : ℕ) : Mat n :=
  (Finset.univ : Finset (Fin n)).noncommProd (fun j ↦ (pauliSiteZ j : Mat n))
    (pauliSiteZ_pairwise Finset.univ)

lemma parityZ_eq_noncommProd (n : ℕ)
    (hcomm : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (Function.onFun Commute fun j ↦ (pauliSiteZ j : Mat n))) :
    parityZ n =
      (Finset.univ : Finset (Fin n)).noncommProd
        (fun j ↦ (pauliSiteZ j : Mat n)) hcomm := by
  rw [parityZ, Finset.noncommProd_congr rfl (fun _ _ ↦ rfl)]

/-- Global spin-flip operator $\prod_{j=0}^{n-1} X_j$ on `n` qubits. -/
def flipAllX (n : ℕ) : Mat n :=
  (Finset.univ : Finset (Fin n)).noncommProd (fun j ↦ (pauliSiteX j : Mat n))
    (pauliSiteX_pairwise Finset.univ)

private lemma pauliMulPhase_false_x (z₁ z₂ : Bool) :
    pauliMulPhase false z₁ false z₂ = 0 := by
  cases z₁ <;> cases z₂ <;> rfl

private lemma pauliNMat_eq_smul {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z = pauliPhase k • pauliNMat 0 x z := by
  ext a b; simp [pauliNMat_def]

private lemma pauliNMat_zero_mul_eq {n : ℕ} {x₁ z₁ x₂ z₂ x₃ z₃ : Fin n → Bool} {k : ZMod 4}
    (hk : ∑ l : Fin n, pauliMulPhase (x₁ l) (z₁ l) (x₂ l) (z₂ l) = k)
    (hx : ∀ l, (x₁ l ^^ x₂ l) = x₃ l) (hz : ∀ l, (z₁ l ^^ z₂ l) = z₃ l) :
    pauliNMat 0 x₁ z₁ * pauliNMat 0 x₂ z₂ = pauliPhase k • pauliNMat 0 x₃ z₃ := by
  rw [pauliNMat_mul, zero_add, zero_add, hk, pauliNMat_eq_smul]
  congr 2
  · funext l; exact hx l
  · funext l; exact hz l

private lemma prod_pauliSiteZ {n : ℕ} (s : Finset (Fin n))
    (hcomm : (s : Set (Fin n)).Pairwise (Function.onFun Commute fun j ↦ (pauliSiteZ j : Mat n))) :
    s.noncommProd (fun j ↦ (pauliSiteZ j : Mat n)) hcomm =
      pauliNMat 0 (fun _ ↦ false) (fun j ↦ decide (j ∈ s)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; simp [pauliNMat_zero_false_false]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      ih (hcomm.mono fun _ ↦ Finset.mem_insert_of_mem), pauliSiteZ_def, coe_pauliNUnitary]
    have h : pauliNMat 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) a true) *
          pauliNMat 0 (fun _ ↦ false) (fun j ↦ decide (j ∈ s)) =
        pauliPhase (0 : ZMod 4) •
          pauliNMat 0 (fun _ ↦ false) (fun j ↦ decide (j ∈ insert a s)) :=
      pauliNMat_zero_mul_eq
        (Finset.sum_eq_zero fun l _ ↦ pauliMulPhase_false_x _ _)
        (fun _ ↦ rfl) (fun l ↦ by by_cases hl : l = a <;> simp [hl, ha])
    rwa [pauliPhase_zero, one_smul] at h

private lemma prod_pauliSiteX {n : ℕ} (s : Finset (Fin n))
    (hcomm : (s : Set (Fin n)).Pairwise (Function.onFun Commute fun j ↦ (pauliSiteX j : Mat n))) :
    s.noncommProd (fun j ↦ (pauliSiteX j : Mat n)) hcomm =
      pauliNMat 0 (fun j ↦ decide (j ∈ s)) (fun _ ↦ false) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; simp [pauliNMat_zero_false_false]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      ih (hcomm.mono fun _ ↦ Finset.mem_insert_of_mem), pauliSiteX_def, coe_pauliNUnitary]
    have h : pauliNMat 0 (Function.update (fun _ ↦ false) a true) (fun _ ↦ false) *
          pauliNMat 0 (fun j ↦ decide (j ∈ s)) (fun _ ↦ false) =
        pauliPhase (0 : ZMod 4) •
          pauliNMat 0 (fun j ↦ decide (j ∈ insert a s)) (fun _ ↦ false) :=
      pauliNMat_zero_mul_eq
        (Finset.sum_eq_zero fun l _ ↦ by by_cases hl : l = a <;> simp [hl, ha])
        (fun l ↦ by by_cases hl : l = a <;> simp [hl, ha]) (fun _ ↦ rfl)
    rwa [pauliPhase_zero, one_smul] at h

private lemma jwPrefix_eq_pauliNMat {n : ℕ} (i : Fin n) :
    jwPrefix i = pauliNMat 0 (fun _ ↦ false) (fun j ↦ decide (j < i)) := by
  simpa [jwPrefix] using prod_pauliSiteZ (Finset.univ.filter (· < i)) (pauliSiteZ_pairwise _)

lemma jwPrefix_mul_self {n : ℕ} (i : Fin n) :
    jwPrefix i * jwPrefix i = 1 := by
  rw [jwPrefix_eq_pauliNMat]; exact pauliNMat_zero_mul_self _ _

lemma pauliSiteX_eq_jwPrefix_mul_majA {n : ℕ} (i : Fin n) :
    (pauliSiteX i : Mat n) = jwPrefix i * majA i := by
  rw [majA, ← Matrix.mul_assoc, jwPrefix_mul_self, Matrix.one_mul]

lemma commute_jwPrefix_of_commute_pauliSiteZ {n : ℕ} (M : Mat n) (i : Fin n)
    (hZ : ∀ j : Fin n, Commute M (pauliSiteZ j : Mat n)) :
    Commute M (jwPrefix i) :=
  Finset.noncommProd_commute _ _ _ M fun j _ ↦ hZ j

lemma pauliSiteZ_apply {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    (pauliSiteZ i : Mat n) a b = if a = b then (bitSpin (a i) : ℂ) else 0 := by
  have h := congrFun (congrArg WithLp.ofLp
    (congrArg (· (ket b)) (toEuclideanLin_pauliSiteZ i))) a
  change ((pauliSiteZ i : Mat n) *ᵥ (ket b).ofLp) a = (pauliZOp i (ket b)).ofLp a at h
  have hl : ((pauliSiteZ i : Mat n) *ᵥ (ket b).ofLp) a = (pauliSiteZ i : Mat n) a b := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_eq_single b (fun x _ hx ↦ by simp [ket_apply, hx])
      (fun hm ↦ absurd (Finset.mem_univ b) hm)).trans (by simp [ket_apply])
  rw [hl, pauliZOp_apply, ket_apply] at h
  rw [h]; split_ifs <;> simp

lemma pauliSiteX_apply {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    (pauliSiteX i : Mat n) a b = if bitFlip i a = b then 1 else 0 := by
  have h := congrFun (congrArg WithLp.ofLp
    (congrArg (· (ket b)) (toEuclideanLin_pauliSiteX i))) a
  change ((pauliSiteX i : Mat n) *ᵥ (ket b).ofLp) a = (pauliXOp i (ket b)).ofLp a at h
  have hl : ((pauliSiteX i : Mat n) *ᵥ (ket b).ofLp) a = (pauliSiteX i : Mat n) a b := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_eq_single b (fun x _ hx ↦ by simp [ket_apply, hx])
      (fun hm ↦ absurd (Finset.mem_univ b) hm)).trans (by simp [ket_apply])
  rw [hl, pauliXOp_apply, ket_apply] at h
  exact h

private lemma majA_eq_pauliNMat {n : ℕ} (i : Fin n) :
    majA i = pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun j ↦ decide (j < i)) := by
  rw [majA, jwPrefix, prod_pauliSiteZ, pauliSiteX_def, coe_pauliNUnitary]
  have h : pauliNMat 0 (fun _ ↦ false) (fun j ↦ decide (j ∈ Finset.univ.filter (· < i))) *
        pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) =
      pauliPhase (0 : ZMod 4) •
        pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun j ↦ decide (j < i)) :=
    pauliNMat_zero_mul_eq
      (Finset.sum_eq_zero fun l _ ↦ by by_cases hl : l = i <;> simp [hl])
      (fun l ↦ by simp) (fun l ↦ by simp)
  rwa [pauliPhase_zero, one_smul] at h

private lemma majB_eq_pauliNMat {n : ℕ} (i : Fin n) :
    majB i = pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun j ↦ decide (j ≤ i)) := by
  rw [majB, jwPrefix, prod_pauliSiteZ, pauliSiteY_def, coe_pauliNUnitary]
  have h : pauliNMat 0 (fun _ ↦ false) (fun j ↦ decide (j ∈ Finset.univ.filter (· < i))) *
        pauliNMat 0 (Function.update (fun _ ↦ false) i true)
          (Function.update (fun _ ↦ false) i true) =
      pauliPhase (0 : ZMod 4) •
        pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun j ↦ decide (j ≤ i)) :=
    pauliNMat_zero_mul_eq
      (Finset.sum_eq_zero fun l _ ↦ by by_cases hl : l = i <;> simp [hl])
      (fun l ↦ by simp) (fun l ↦ by by_cases hl : l = i <;> simp [hl, le_iff_lt_or_eq])
  rwa [pauliPhase_zero, one_smul] at h

private lemma parityZ_eq_pauliNMat (n : ℕ) :
    parityZ n = pauliNMat 0 (fun _ ↦ false) (fun _ ↦ true) := by
  simpa [parityZ] using prod_pauliSiteZ (Finset.univ : Finset (Fin n)) (pauliSiteZ_pairwise _)

private lemma flipAllX_eq_pauliNMat (n : ℕ) :
    flipAllX n = pauliNMat 0 (fun _ ↦ true) (fun _ ↦ false) := by
  simpa [flipAllX] using prod_pauliSiteX (Finset.univ : Finset (Fin n)) (pauliSiteX_pairwise _)

lemma majA_isHermitian {n : ℕ} (i : Fin n) : (majA i).IsHermitian := by
  rw [majA_eq_pauliNMat]; exact pauliNMat_zero_isHermitian _ _

lemma majB_isHermitian {n : ℕ} (i : Fin n) : (majB i).IsHermitian := by
  rw [majB_eq_pauliNMat]; exact pauliNMat_zero_isHermitian _ _

lemma parityZ_isHermitian (n : ℕ) : (parityZ n).IsHermitian := by
  rw [parityZ_eq_pauliNMat]; exact pauliNMat_zero_isHermitian _ _

lemma flipAllX_isHermitian (n : ℕ) : (flipAllX n).IsHermitian := by
  rw [flipAllX_eq_pauliNMat]; exact pauliNMat_zero_isHermitian _ _

lemma majA_mul_self {n : ℕ} (i : Fin n) : majA i * majA i = 1 := by
  rw [majA_eq_pauliNMat]; exact pauliNMat_zero_mul_self _ _

lemma majB_mul_self {n : ℕ} (i : Fin n) : majB i * majB i = 1 := by
  rw [majB_eq_pauliNMat]; exact pauliNMat_zero_mul_self _ _

lemma parityZ_mul_self (n : ℕ) : parityZ n * parityZ n = 1 := by
  rw [parityZ_eq_pauliNMat]; exact pauliNMat_zero_mul_self _ _

lemma flipAllX_mul_self (n : ℕ) : flipAllX n * flipAllX n = 1 := by
  rw [flipAllX_eq_pauliNMat]; exact pauliNMat_zero_mul_self _ _

private lemma pauliMulPhase_anticomm (x₁ z₁ x₂ z₂ : Bool) :
    pauliMulPhase x₂ z₂ x₁ z₁ = -pauliMulPhase x₁ z₁ x₂ z₂ := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> rfl

private lemma pauliNMat_anticomm_single {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) (i₀ : Fin n)
    (hi0 : pauliMulPhase (x₁ i₀) (z₁ i₀) (x₂ i₀) (z₂ i₀) = 1 ∨
           pauliMulPhase (x₁ i₀) (z₁ i₀) (x₂ i₀) (z₂ i₀) = 3)
    (hother : ∀ l ≠ i₀, pauliMulPhase (x₁ l) (z₁ l) (x₂ l) (z₂ l) = 0) :
    pauliNMat 0 x₁ z₁ * pauliNMat 0 x₂ z₂ + pauliNMat 0 x₂ z₂ * pauliNMat 0 x₁ z₁ = 0 := by
  have hs1 : (∑ l : Fin n, pauliMulPhase (x₁ l) (z₁ l) (x₂ l) (z₂ l)) =
      pauliMulPhase (x₁ i₀) (z₁ i₀) (x₂ i₀) (z₂ i₀) :=
    Finset.sum_eq_single i₀ (fun l _ hl ↦ hother l hl) (fun h ↦ absurd (Finset.mem_univ i₀) h)
  have hs2 : (∑ l : Fin n, pauliMulPhase (x₂ l) (z₂ l) (x₁ l) (z₁ l)) =
      -pauliMulPhase (x₁ i₀) (z₁ i₀) (x₂ i₀) (z₂ i₀) := by
    rw [← hs1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ pauliMulPhase_anticomm _ _ _ _
  let x₃ : Fin n → Bool := fun l ↦ x₁ l ^^ x₂ l
  let z₃ : Fin n → Bool := fun l ↦ z₁ l ^^ z₂ l
  have h1 : pauliNMat 0 x₁ z₁ * pauliNMat 0 x₂ z₂ =
      pauliPhase (pauliMulPhase (x₁ i₀) (z₁ i₀) (x₂ i₀) (z₂ i₀)) • pauliNMat 0 x₃ z₃ :=
    pauliNMat_zero_mul_eq hs1 (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h2 : pauliNMat 0 x₂ z₂ * pauliNMat 0 x₁ z₁ =
      pauliPhase (-pauliMulPhase (x₁ i₀) (z₁ i₀) (x₂ i₀) (z₂ i₀)) • pauliNMat 0 x₃ z₃ :=
    pauliNMat_zero_mul_eq hs2 (fun l ↦ Bool.xor_comm _ _) (fun l ↦ Bool.xor_comm _ _)
  rw [h1, h2, ← add_smul]
  rcases hi0 with h | h <;> rw [h]
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp

lemma majA_anticomm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    majA i * majA j + majA j * majA i = 0 := by
  suffices ∀ {a b : Fin n}, a < b → majA a * majA b + majA b * majA a = 0 by
    rcases lt_or_gt_of_ne hij with h | h
    · exact this h
    · rw [add_comm]; exact this h
  intro a b hab
  rw [majA_eq_pauliNMat, majA_eq_pauliNMat]
  refine pauliNMat_anticomm_single _ _ _ _ a (by simp [hab, hab.ne]) fun l hl ↦ ?_
  by_cases hlb : l = b
  · subst hlb; simp [hl, hab.not_gt]
  · simp [hl, hlb, pauliMulPhase_false_x]

lemma majB_anticomm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    majB i * majB j + majB j * majB i = 0 := by
  suffices ∀ {a b : Fin n}, a < b → majB a * majB b + majB b * majB a = 0 by
    rcases lt_or_gt_of_ne hij with h | h
    · exact this h
    · rw [add_comm]; exact this h
  intro a b hab
  rw [majB_eq_pauliNMat, majB_eq_pauliNMat]
  refine pauliNMat_anticomm_single _ _ _ _ a (by simp [hab.le, hab.ne]) fun l hl ↦ ?_
  by_cases hlb : l = b
  · subst hlb; simp [hl, hab.not_ge]
  · simp [hl, hlb, pauliMulPhase_false_x]

lemma majA_majB_anticomm {n : ℕ} (i j : Fin n) :
    majA i * majB j + majB j * majA i = 0 := by
  rw [majA_eq_pauliNMat, majB_eq_pauliNMat]
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine pauliNMat_anticomm_single _ _ _ _ i (by simp [hij.le, hij.ne]) fun l hl ↦ ?_
    by_cases hlj : l = j
    · subst hlj; simp [hl, hij.not_gt]
    · simp [hl, hlj, pauliMulPhase_false_x]
  · refine pauliNMat_anticomm_single _ _ _ _ i (by simp) fun l hl ↦ by
      simp [hl, pauliMulPhase_false_x]
  · refine pauliNMat_anticomm_single _ _ _ _ j (by simp [hji, hji.ne]) fun l hl ↦ ?_
    by_cases hli : l = i
    · subst hli; simp [hl, hji.not_ge]
    · simp [hl, hli, pauliMulPhase_false_x]

lemma parityZ_anticomm_majA {n : ℕ} (i : Fin n) :
    parityZ n * majA i + majA i * parityZ n = 0 := by
  rw [parityZ_eq_pauliNMat, majA_eq_pauliNMat]
  exact pauliNMat_anticomm_single _ _ _ _ i (by simp) fun l hl ↦ by
    simp [hl, pauliMulPhase_false_x]

lemma parityZ_anticomm_majB {n : ℕ} (i : Fin n) :
    parityZ n * majB i + majB i * parityZ n = 0 := by
  rw [parityZ_eq_pauliNMat, majB_eq_pauliNMat]
  exact pauliNMat_anticomm_single _ _ _ _ i (by simp) fun l hl ↦ by
    simp [hl, pauliMulPhase_false_x]

private lemma flipAllX_anticomm_pauliSiteZ {n : ℕ} (i : Fin n) :
    flipAllX n * (pauliSiteZ i : Mat n) + (pauliSiteZ i : Mat n) * flipAllX n = 0 := by
  rw [flipAllX_eq_pauliNMat, pauliSiteZ_def, coe_pauliNUnitary]
  exact pauliNMat_anticomm_single _ _ _ _ i (by simp) fun l hl ↦ by simp [hl]

private lemma flipAllX_anticomm_pauliSiteY {n : ℕ} (i : Fin n) :
    flipAllX n * (pauliSiteY i : Mat n) + (pauliSiteY i : Mat n) * flipAllX n = 0 := by
  rw [flipAllX_eq_pauliNMat, pauliSiteY_def, coe_pauliNUnitary]
  exact pauliNMat_anticomm_single _ _ _ _ i (by simp) fun l hl ↦ by simp [hl]

private lemma parityZ_anticomm_pauliSiteX {n : ℕ} (i : Fin n) :
    parityZ n * (pauliSiteX i : Mat n) + (pauliSiteX i : Mat n) * parityZ n = 0 := by
  rw [parityZ_eq_pauliNMat, pauliSiteX_def, coe_pauliNUnitary]
  exact pauliNMat_anticomm_single _ _ _ _ i (by simp) fun l hl ↦ by simp [hl]

private lemma parityZ_anticomm_pauliSiteY {n : ℕ} (i : Fin n) :
    parityZ n * (pauliSiteY i : Mat n) + (pauliSiteY i : Mat n) * parityZ n = 0 := by
  rw [parityZ_eq_pauliNMat, pauliSiteY_def, coe_pauliNUnitary]
  exact pauliNMat_anticomm_single _ _ _ _ i (by simp) fun l hl ↦ by simp [hl]

lemma pauliSiteZ_eq_majA_mul_majB {n : ℕ} (i : Fin n) :
    (pauliSiteZ i : Mat n) = -Complex.I • (majA i * majB i) := by
  have hmul : majA i * majB i = Complex.I • (pauliSiteZ i : Mat n) := by
    rw [majA_eq_pauliNMat, majB_eq_pauliNMat, pauliSiteZ_def, coe_pauliNUnitary]
    have h : pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun j ↦ decide (j < i)) *
          pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun j ↦ decide (j ≤ i)) =
        pauliPhase (1 : ZMod 4) •
          pauliNMat 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
      pauliNMat_zero_mul_eq
        ((Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl, pauliMulPhase_false_x])
          (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by simp))
        (fun _ ↦ Bool.xor_self _) (fun l ↦ by
          by_cases hl : l = i
          · subst hl; simp
          · simp only [Function.update_of_ne hl]
            by_cases hlt : l < i
            · simp [hlt, hlt.le]
            · have hnl : ¬ l ≤ i := fun h ↦ hlt (lt_of_le_of_ne h hl)
              simp [hlt, hnl])
    simpa using h
  rw [hmul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private lemma pauliSiteX_mul_pauliSiteY_lt {n : ℕ} {i : Fin n} (hi : i.1 + 1 < n) :
    (pauliSiteX i : Mat n) * (pauliSiteY (finSuccMod i) : Mat n) =
      -Complex.I • (majB i * majB (finSuccMod i)) := by
  have hsucc : finSuccMod i = ⟨i.1 + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  have hine : i ≠ finSuccMod i := fun h ↦ by
    have := congrArg Fin.val h; rw [hsucc] at this; dsimp at this; omega
  have hXY : (pauliSiteX i : Mat n) * (pauliSiteY (finSuccMod i) : Mat n) =
      pauliNMat 0 (fun l ↦ decide (l = i ∨ l = finSuccMod i))
        (Function.update (fun _ ↦ false) (finSuccMod i) true) := by
    rw [pauliSiteX_def, pauliSiteY_def, coe_pauliNUnitary, coe_pauliNUnitary]
    have h : pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) *
          pauliNMat 0 (Function.update (fun _ ↦ false) (finSuccMod i) true)
            (Function.update (fun _ ↦ false) (finSuccMod i) true) =
        pauliPhase (0 : ZMod 4) •
          pauliNMat 0 (fun l ↦ decide (l = i ∨ l = finSuccMod i))
            (Function.update (fun _ ↦ false) (finSuccMod i) true) :=
      pauliNMat_zero_mul_eq
        (Finset.sum_eq_zero fun l _ ↦ by
          by_cases hli : l = i
          · subst hli; simp [hine]
          · simp [hli])
        (fun l ↦ by
          by_cases hli : l = i <;> by_cases hls : l = finSuccMod i <;>
            simp [hli, hls, hine, hine.symm])
        (fun _ ↦ by simp)
    simpa using h
  have hmul : majB i * majB (finSuccMod i) =
      Complex.I • ((pauliSiteX i : Mat n) * (pauliSiteY (finSuccMod i) : Mat n)) := by
    rw [majB_eq_pauliNMat, majB_eq_pauliNMat, hXY]
    have hle_i : i ≤ finSuccMod i := by rw [hsucc, Fin.le_def]; change i.1 ≤ i.1 + 1; omega
    have hnl_s : ¬ finSuccMod i ≤ i := by
      rw [hsucc, Fin.le_def]; change ¬ (i.1 + 1 ≤ i.1); omega
    have h : pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun j ↦ decide (j ≤ i)) *
          pauliNMat 0 (Function.update (fun _ ↦ false) (finSuccMod i) true)
            (fun j ↦ decide (j ≤ finSuccMod i)) =
        pauliPhase (1 : ZMod 4) •
          pauliNMat 0 (fun l ↦ decide (l = i ∨ l = finSuccMod i))
            (Function.update (fun _ ↦ false) (finSuccMod i) true) :=
      pauliNMat_zero_mul_eq
        ((Finset.sum_eq_single i (fun l _ hl ↦ by
          by_cases hls : l = finSuccMod i
          · subst hls; simp [hl, hnl_s]
          · simp [hl, hls, pauliMulPhase_false_x])
          (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by simp [hine, hle_i]))
        (fun l ↦ by
          by_cases hli : l = i <;> by_cases hls : l = finSuccMod i <;>
            simp [hli, hls, hine, hine.symm])
        (fun l ↦ by
          by_cases hli : l = i
          · subst hli; simp [hine, hle_i]
          · by_cases hls : l = finSuccMod i
            · subst hls; simp [hnl_s]
            · have hle : l ≤ i ↔ l ≤ finSuccMod i := by
                rw [hsucc, Fin.le_def, Fin.le_def]
                have hne' : l.1 ≠ i.1 + 1 := fun h ↦ hls (Fin.ext (by rw [hsucc]; exact h))
                change l.1 ≤ i.1 ↔ l.1 ≤ i.1 + 1; omega
              simp [hls, hle])
    simpa using h
  rw [hmul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private lemma pauliSiteX_mul_pauliSiteY_eq {n : ℕ} (hn1 : n ≠ 1) {i : Fin n} (hi : i.1 + 1 = n) :
    (pauliSiteX i : Mat n) * (pauliSiteY (finSuccMod i) : Mat n) =
      Complex.I • (parityZ n * majB i * majB (finSuccMod i)) := by
  have hsucc : finSuccMod i = ⟨0, i.pos⟩ := Fin.ext (by simp [hi])
  have h0i : (⟨0, i.pos⟩ : Fin n) < i := by
    rw [Fin.lt_def]; change 0 < i.1
    rcases n with _ | _ | m <;> [exact Fin.elim0 i; exact absurd rfl hn1; omega]
  have hine : finSuccMod i ≠ i := by rw [hsucc]; exact h0i.ne
  have hXY : (pauliSiteX i : Mat n) * (pauliSiteY (finSuccMod i) : Mat n) =
      pauliNMat 0 (fun l ↦ decide (l = i ∨ l = finSuccMod i))
        (Function.update (fun _ ↦ false) (finSuccMod i) true) := by
    rw [pauliSiteX_def, pauliSiteY_def, coe_pauliNUnitary, coe_pauliNUnitary]
    have h : pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) *
          pauliNMat 0 (Function.update (fun _ ↦ false) (finSuccMod i) true)
            (Function.update (fun _ ↦ false) (finSuccMod i) true) =
        pauliPhase (0 : ZMod 4) •
          pauliNMat 0 (fun l ↦ decide (l = i ∨ l = finSuccMod i))
            (Function.update (fun _ ↦ false) (finSuccMod i) true) :=
      pauliNMat_zero_mul_eq
        (Finset.sum_eq_zero fun l _ ↦ by
          by_cases hli : l = i
          · subst hli; simp [hine.symm]
          · simp [hli])
        (fun l ↦ by
          by_cases hli : l = i <;> by_cases hls : l = finSuccMod i <;>
            simp [hli, hls, hine, hine.symm])
        (fun _ ↦ by simp)
    simpa using h
  have hB0 : majB i * majB (finSuccMod i) =
      (-Complex.I) • pauliNMat 0 (fun l ↦ decide (l = i ∨ l = finSuccMod i))
        (fun l ↦ decide (l ≤ i) ^^ decide (l ≤ finSuccMod i)) := by
    rw [majB_eq_pauliNMat, majB_eq_pauliNMat]
    have hni : ¬ i ≤ finSuccMod i := by rw [hsucc]; exact not_le.mpr h0i
    have hsle : finSuccMod i ≤ i := by rw [hsucc]; exact h0i.le
    have h : pauliNMat 0 (Function.update (fun _ ↦ false) i true) (fun j ↦ decide (j ≤ i)) *
          pauliNMat 0 (Function.update (fun _ ↦ false) (finSuccMod i) true)
            (fun j ↦ decide (j ≤ finSuccMod i)) =
        pauliPhase (3 : ZMod 4) •
          pauliNMat 0 (fun l ↦ decide (l = i ∨ l = finSuccMod i))
            (fun l ↦ decide (l ≤ i) ^^ decide (l ≤ finSuccMod i)) :=
      pauliNMat_zero_mul_eq
        ((Finset.sum_eq_single (finSuccMod i) (fun l _ hl ↦ by
          by_cases hli : l = i
          · subst hli; simp [hine.symm, hni]
          · simp [hl, hli, pauliMulPhase_false_x])
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [hine, hsle]))
        (fun l ↦ by
          by_cases hli : l = i <;> by_cases hls : l = finSuccMod i <;>
            simp [hli, hls, hine, hine.symm])
        (fun _ ↦ rfl)
    simpa using h
  have hmul : parityZ n * majB i * majB (finSuccMod i) =
      -Complex.I • ((pauliSiteX i : Mat n) * (pauliSiteY (finSuccMod i) : Mat n)) := by
    rw [mul_assoc, hB0, Matrix.mul_smul, parityZ_eq_pauliNMat, hXY]
    have hsum : (∑ l : Fin n, pauliMulPhase false true
        (decide (l = i ∨ l = finSuccMod i))
        (decide (l ≤ i) ^^ decide (l ≤ finSuccMod i))) = 0 := by
      have hf : ∀ l : Fin n, pauliMulPhase false true (decide (l = i ∨ l = finSuccMod i))
          (decide (l ≤ i) ^^ decide (l ≤ finSuccMod i)) =
          if l = finSuccMod i then 1 else if l = i then 3 else 0 := fun l ↦ by
        by_cases hls : l = finSuccMod i
        · subst hls; simp [hsucc, h0i.le]
        · by_cases hli : l = i
          · subst hli; have : ¬ l ≤ finSuccMod l := by rw [hsucc]; exact not_le.mpr h0i
            simp [hls, this]
          · have hle : l ≤ i := Fin.le_def.mpr (by omega)
            have hnl : ¬ l ≤ finSuccMod i := by
              rw [hsucc]; exact not_le.mpr (by
                rw [Fin.lt_def]; change 0 < l.1; exact Nat.pos_of_ne_zero fun hz ↦
                  hls (Fin.ext (by rw [hsucc]; exact hz)))
            simp [hls, hli, hle, hnl]
      simp_rw [hf, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have h1 : (Finset.univ.filter (· = finSuccMod i)).card = 1 := by
        rw [Finset.filter_eq']; simp
      have h2 : ((Finset.univ.filter (fun l ↦ l ≠ finSuccMod i)).filter (· = i)).card = 1 :=
        Finset.card_eq_one.mpr ⟨i, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨by simp [hine.symm], fun x hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact hx.2⟩⟩
      simp only [Finset.sum_const, h1, h2, one_smul]; decide
    have h : pauliNMat 0 (fun _ ↦ false) (fun _ ↦ true) *
          pauliNMat 0 (fun l ↦ decide (l = i ∨ l = finSuccMod i))
            (fun l ↦ decide (l ≤ i) ^^ decide (l ≤ finSuccMod i)) =
        pauliPhase (0 : ZMod 4) •
          pauliNMat 0 (fun l ↦ decide (l = i ∨ l = finSuccMod i))
            (Function.update (fun _ ↦ false) (finSuccMod i) true) :=
      pauliNMat_zero_mul_eq hsum (fun _ ↦ by simp) (fun l ↦ by
        by_cases hls : l = finSuccMod i
        · subst hls; simp [hsucc, h0i.le]
        · by_cases hli : l = i
          · subst hli; have : ¬ l ≤ finSuccMod l := by rw [hsucc]; exact not_le.mpr h0i
            simp [hls, this]
          · have hle : l ≤ i := Fin.le_def.mpr (by omega)
            have hnl : ¬ l ≤ finSuccMod i := by
              rw [hsucc]; exact not_le.mpr (by
                rw [Fin.lt_def]; change 0 < l.1; exact Nat.pos_of_ne_zero fun hz ↦
                  hls (Fin.ext (by rw [hsucc]; exact hz)))
            simp [hls, hle, hnl])
    rw [pauliPhase_zero, one_smul] at h
    rw [h]
  rw [hmul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- Orthogonal projector `(1 - parityZ n) / 2` onto the odd-$Z$-parity sector. -/
def oddSectorProj (n : ℕ) : Mat n := (1 / 2 : ℂ) • (1 - parityZ n)

lemma oddSectorProj_def (n : ℕ) :
    oddSectorProj n = (1 / 2 : ℂ) • (1 - parityZ n) := by
  rfl

lemma parityZ_mul_oddSectorProj (n : ℕ) :
    parityZ n * oddSectorProj n = -oddSectorProj n := by
  rw [oddSectorProj, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, parityZ_mul_self,
    ← smul_neg, neg_sub]

/-- Odd-parity Majorana form of the 1D periodic XY+Z Hamiltonian at `h = 1`. -/
def oneDimXYZ_H_odd (n : ℕ) (J : ℝ) : Mat n :=
  (-Complex.I * (J : ℂ)) • (∑ i : Fin n, majB i * majB (finSuccMod i)) +
    (-Complex.I) • (∑ i : Fin n, majA i * majB i)

lemma oneDimXYZ_H_odd_def (n : ℕ) (J : ℝ) :
    oneDimXYZ_H_odd n J =
      (-Complex.I * (J : ℂ)) • (∑ i : Fin n, majB i * majB (finSuccMod i)) +
        (-Complex.I) • (∑ i : Fin n, majA i * majB i) := by
  rfl

lemma oneDimXYZ_mul_oddSectorProj (n : ℕ) (hn1 : n ≠ 1) (J : ℝ) :
    oneDimXYZHamiltonian n J 1 * oddSectorProj n = oneDimXYZ_H_odd n J * oddSectorProj n := by
  rw [oneDimXYZHamiltonian_def, oneDimXYZ_H_odd]
  simp_rw [← Complex.coe_smul]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul]
  congr 1
  · simp_rw [Finset.smul_sum]
    congr 1; funext i
    by_cases hi : i.1 + 1 < n
    · rw [pauliSiteX_mul_pauliSiteY_lt hi, Matrix.smul_mul, smul_smul,
        mul_comm (J : ℂ) (-Complex.I)]
    · have hc : Commute (parityZ n) (majB i * majB (finSuccMod i)) := by
        rw [commute_iff_eq, ← mul_assoc, eq_neg_of_add_eq_zero_left (parityZ_anticomm_majB i),
          neg_mul, mul_assoc, eq_neg_of_add_eq_zero_left (parityZ_anticomm_majB _), mul_neg,
          neg_neg, mul_assoc]
      rw [pauliSiteX_mul_pauliSiteY_eq hn1 (by omega), Matrix.smul_mul,
        Matrix.mul_assoc (parityZ n), hc.eq, Matrix.mul_assoc, parityZ_mul_oddSectorProj,
        Matrix.mul_neg]
      simp [smul_neg, smul_smul, Matrix.mul_assoc, mul_comm]
  · simp_rw [Complex.ofReal_one, one_smul, pauliSiteZ_eq_majA_mul_majB, Matrix.smul_mul,
      ← Finset.smul_sum]

lemma commute_oneDimXYZHamiltonian_parityZ (n : ℕ) (J h : ℝ) :
    Commute (oneDimXYZHamiltonian n J h) (parityZ n) := by
  rw [oneDimXYZHamiltonian_def]
  simp_rw [← Complex.coe_smul]
  refine (Commute.smul_left (Commute.sum_left _ _ _ fun i _ ↦ ?_) _).add_left
    (Commute.smul_left (Commute.sum_left _ _ _ fun i _ ↦ ?_) _)
  · rw [commute_iff_eq, mul_assoc,
      eq_neg_of_add_eq_zero_right (parityZ_anticomm_pauliSiteY (finSuccMod i)), mul_neg,
      ← mul_assoc, eq_neg_of_add_eq_zero_right (parityZ_anticomm_pauliSiteX i), neg_mul, neg_neg,
      mul_assoc]
  · rw [commute_iff_eq, parityZ_eq_pauliNMat, pauliSiteZ_def, coe_pauliNUnitary,
      pauliNMat_mul, pauliNMat_mul]
    simp_rw [pauliMulPhase_false_x]
    congr 1; funext l; simp [Bool.xor_comm]

lemma flipAllX_conj_parityZ {n : ℕ} (hn : Odd n) :
    flipAllX n * parityZ n * flipAllX n = -parityZ n := by
  rw [flipAllX_eq_pauliNMat, parityZ_eq_pauliNMat]
  have h1 : pauliNMat 0 (fun _ : Fin n ↦ true) (fun _ ↦ false) *
        pauliNMat 0 (fun _ ↦ false) (fun _ ↦ true) =
      pauliPhase ((n : ZMod 4) * 3) • pauliNMat 0 (fun _ ↦ true) (fun _ ↦ true) :=
    pauliNMat_zero_mul_eq (by simp [Finset.sum_const, nsmul_eq_mul]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h2 : pauliNMat 0 (fun _ : Fin n ↦ true) (fun _ ↦ true) *
        pauliNMat 0 (fun _ ↦ true) (fun _ ↦ false) =
      pauliPhase ((n : ZMod 4) * 3) • pauliNMat 0 (fun _ ↦ false) (fun _ ↦ true) :=
    pauliNMat_zero_mul_eq (by simp [Finset.sum_const, nsmul_eq_mul]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [h1, Matrix.smul_mul, h2, smul_smul, ← pauliPhase_add]
  obtain ⟨m, rfl⟩ := hn
  have hk : ((2 * m + 1 : ℕ) : ZMod 4) * 3 + ((2 * m + 1 : ℕ) : ZMod 4) * 3 = 2 := by
    push_cast; ring_nf
    have h4 : (4 : ZMod 4) = 0 := by decide
    calc (2 : ZMod 4) + (m : ZMod 4) * 12 = 2 + (m : ZMod 4) * (4 * 3) := by ring
      _ = 2 + (m : ZMod 4) * (0 * 3) := by rw [h4]
      _ = 2 := by ring
  rw [hk, pauliPhase_two, neg_one_smul]

lemma flipAllX_conj_oneDimXYZHamiltonian (n : ℕ) (J h : ℝ) :
    flipAllX n * oneDimXYZHamiltonian n J h * flipAllX n = -oneDimXYZHamiltonian n J h := by
  have hcX : ∀ i : Fin n, Commute (flipAllX n) (pauliSiteX i : Mat n) := fun i ↦ by
    rw [commute_iff_eq, flipAllX_eq_pauliNMat, pauliSiteX_def, coe_pauliNUnitary,
      pauliNMat_mul, pauliNMat_mul]
    have h0 : ∀ a b : Bool, pauliMulPhase a false b false = 0 := fun a b ↦ by
      cases a <;> cases b <;> rfl
    simp_rw [h0]; congr 1; funext l; exact Bool.xor_comm _ _
  have hfZ : ∀ i : Fin n, flipAllX n * (pauliSiteZ i : Mat n) * flipAllX n =
      -(pauliSiteZ i : Mat n) := fun i ↦ by
    rw [eq_neg_of_add_eq_zero_left (flipAllX_anticomm_pauliSiteZ i), neg_mul, mul_assoc,
      flipAllX_mul_self, mul_one]
  have hfY : ∀ i : Fin n, flipAllX n * (pauliSiteY i : Mat n) * flipAllX n =
      -(pauliSiteY i : Mat n) := fun i ↦ by
    rw [eq_neg_of_add_eq_zero_left (flipAllX_anticomm_pauliSiteY i), neg_mul, mul_assoc,
      flipAllX_mul_self, mul_one]
  rw [oneDimXYZHamiltonian_def]
  simp_rw [← Complex.coe_smul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, neg_add]
  congr 1
  · rw [← smul_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc flipAllX n * ((pauliSiteX i : Mat n) * (pauliSiteY (finSuccMod i) : Mat n)) *
            flipAllX n
        = (flipAllX n * (pauliSiteX i : Mat n)) *
            (pauliSiteY (finSuccMod i) : Mat n) * flipAllX n := by
          simp only [Matrix.mul_assoc]
      _ = ((pauliSiteX i : Mat n) * flipAllX n) *
            (pauliSiteY (finSuccMod i) : Mat n) * flipAllX n := by
          rw [(hcX i).eq]
      _ = (pauliSiteX i : Mat n) *
            (flipAllX n * (pauliSiteY (finSuccMod i) : Mat n) * flipAllX n) := by
          simp only [Matrix.mul_assoc]
      _ = -((pauliSiteX i : Mat n) * (pauliSiteY (finSuccMod i) : Mat n)) := by
          rw [hfY, Matrix.mul_neg]
  · rw [← smul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hfZ i

end MajoranaOperators

section CyclotomicSineIndependence

/-- For any odd prime $p$, the values $\{\sin(2\pi k / p)\}_{k=1}^{(p-1)/2}$ are
$\mathbb{Z}$-linearly independent in $\mathbb{R}$. -/
theorem sin_two_pi_div_prime_zLinearIndependent {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (a : Fin ((p - 1) / 2) → ℤ)
    (ha : ∑ k : Fin ((p - 1) / 2),
      (a k : ℝ) * Real.sin (2 * Real.pi * (k.1 + 1 : ℕ) / p) = 0) :
    ∀ k : Fin ((p - 1) / 2), a k = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    rcases Nat.eq_or_lt_of_le hp.two_le with rfl | h2
    · exact absurd hp_odd (by decide)
    · exact h2
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ_prim : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hsin : ∀ j : ℕ, j < p →
      (Real.sin (2 * Real.pi * (j : ℕ) / p) : ℂ) = (ζ ^ j - ζ ^ (p - j)) / (2 * Complex.I) := by
    intro j hj
    have hexp : Complex.exp ((2 * Real.pi * (j : ℕ) / p : ℝ) * Complex.I) = ζ ^ j := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hexp' : Complex.exp (-(2 * Real.pi * (j : ℕ) / p : ℝ) * Complex.I) = ζ ^ (p - j) := by
      have h1 : ζ ^ j * ζ ^ (p - j) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le hj.le, hζ_prim.pow_eq_one]
      have h2 : Complex.exp ((2 * Real.pi * (j : ℕ) / p : ℝ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * (j : ℕ) / p : ℝ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [hexp] at h2
      exact mul_left_cancel₀ (pow_ne_zero j (hζ_prim.ne_zero hp.ne_zero)) (h2.trans h1.symm)
    rw [complex_ofReal_sin]; push_cast at hexp hexp' ⊢; rw [hexp, hexp']
  have haC : ∑ k : Fin ((p - 1) / 2), (a k : ℂ) * (ζ ^ (k.1 + 1) - ζ ^ (p - (k.1 + 1))) = 0 := by
    have h0 := congrArg (· * (2 * Complex.I)) (congrArg Complex.ofReal ha)
    rw [Complex.ofReal_zero, zero_mul, Complex.ofReal_sum, Finset.sum_mul] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, hsin (k.1 + 1) (by omega)]
    field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]
  let P : Polynomial ℚ := ∑ k : Fin ((p - 1) / 2),
    Polynomial.C (a k : ℚ) * (Polynomial.X ^ (k.1 + 1) - Polynomial.X ^ (p - (k.1 + 1)))
  have hdvd : Polynomial.cyclotomic p ℚ ∣ P := by
    rw [hζ_prim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hp.pos)]
    refine minpoly.dvd ℚ ζ ?_
    simp only [P, map_sum, map_mul, map_sub, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    simpa only [map_intCast] using haC
  have hdegP : P.natDegree < p := by
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_).trans_lt
      (Nat.sub_lt hp.pos Nat.zero_lt_one)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans ?_)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
    exact max_le (by omega) (by omega)
  have hcoeff0 : P.coeff 0 = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hklt : k.1 + 1 < p := by have := k.isLt; omega
    have hne1 : (0 : ℕ) ≠ k.1 + 1 := by omega
    have hne2 : (0 : ℕ) ≠ p - (k.1 + 1) := by omega
    simp [Polynomial.coeff_X_pow, hne2]
  have hP_zero : P = 0 := by
    rcases hdvd with ⟨Q, hQ⟩
    by_cases hQ0 : Q = 0
    · rw [hQ, hQ0, mul_zero]
    · have hdeg_add : P.natDegree = (Polynomial.cyclotomic p ℚ).natDegree + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero p ℚ) hQ0]
      have hdeg_cyc : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
        rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (show Q.natDegree = 0 by omega)
      have hc0 : (Polynomial.cyclotomic p ℚ).coeff 0 * Q.coeff 0 = 0 := by
        rw [← Polynomial.mul_coeff_zero, ← hQ, hcoeff0]
      have hcyc0 : (Polynomial.cyclotomic p ℚ).coeff 0 = 1 := by
        rw [Polynomial.cyclotomic_prime, Polynomial.finsetSum_coeff]; simp [hp.pos]
      rw [hcyc0, one_mul, ← hc, Polynomial.coeff_C_zero] at hc0
      rw [← hc, hc0, map_zero, mul_zero] at hQ; exact hQ
  intro k
  have hk := congrArg (fun q : Polynomial ℚ ↦ q.coeff (k.1 + 1)) hP_zero
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hk
  have hsum_single : (∑ j : Fin ((p - 1) / 2), (Polynomial.C (a j : ℚ) *
      (Polynomial.X ^ (j.1 + 1) - Polynomial.X ^ (p - (j.1 + 1)))).coeff (k.1 + 1)) =
      (a k : ℚ) := by
    rw [Finset.sum_eq_single k]
    · have hklt : k.1 + 1 < p := by have := k.isLt; omega
      have hne : k.1 + 1 ≠ p - (k.1 + 1) := by omega
      simp [Polynomial.coeff_X_pow, hne]
    · intro j _ hjk
      have hjlt : j.1 + 1 < p := by have := j.isLt; omega
      have hklt : k.1 + 1 < p := by have := k.isLt; omega
      have hjk' : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      have hne2 : k.1 + 1 ≠ p - (j.1 + 1) := by omega
      simp [Polynomial.coeff_X_pow, hjk'.symm, hne2]
    · intro hkmem; exact absurd (Finset.mem_univ k) hkmem
  rw [hsum_single] at hk
  exact Int.cast_eq_zero.mp hk

end CyclotomicSineIndependence

section FourierMajoranas

open QuantumInformation

/-- Periodic modular negation `(-k) mod n` on `Fin n`. -/
def negMod {n : ℕ} (k : Fin n) : Fin n :=
  ⟨(n - k.1) % n, Nat.mod_lt _ k.pos⟩

@[simp]
lemma val_negMod {n : ℕ} (k : Fin n) : (negMod k).1 = (n - k.1) % n := by
  rfl

lemma negMod_negMod {n : ℕ} (k : Fin n) : negMod (negMod k) = k := by
  ext
  by_cases hk : k.1 = 0
  · simp [val_negMod, hk]
  · have hlt : k.1 < n := k.isLt
    have h1 : (n - k.1) % n = n - k.1 := Nat.mod_eq_of_lt (by omega)
    have h2 : n - (n - k.1) = k.1 := by omega
    simp [val_negMod, h1, h2, Nat.mod_eq_of_lt hlt]

lemma negMod_bijective (n : ℕ) : Function.Bijective (negMod (n := n)) :=
  Function.Involutive.bijective (f := negMod) negMod_negMod

lemma negMod_injective (n : ℕ) : Function.Injective (negMod (n := n)) :=
  (negMod_bijective n).1

private lemma negMod_add_dvd {n : ℕ} (k : Fin n) :
    (n : ℤ) ∣ ((negMod k).1 : ℤ) + (k.1 : ℤ) := by
  by_cases hk : k.1 = 0
  · simp [val_negMod, hk]
  · have hlt : k.1 < n := k.isLt
    have h1 : (negMod k).1 = n - k.1 := by rw [val_negMod, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Int.ofNat_sub hlt.le]
    refine ⟨1, by ring⟩

lemma keatingFreq_negMod {n : ℕ} (k : Fin n) :
    keatingFreq n (negMod k) = -keatingFreq n k := by
  by_cases hk : k.1 = 0
  · have hnk : (negMod k).1 = 0 := by simp [val_negMod, hk]
    rw [keatingFreq_def, keatingFreq_def, hk, hnk]
    simp
  · have hlt : k.1 < n := k.isLt
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (negMod k).1 = n - k.1 := by rw [val_negMod, Nat.mod_eq_of_lt (by omega)]
    rw [keatingFreq_def, keatingFreq_def, h1, Nat.cast_sub hlt.le]
    rw [show 2 * Real.pi * ((n : ℝ) - k.1) / n = 2 * Real.pi - 2 * Real.pi * k.1 / n by
      field_simp]
    exact Real.sin_two_pi_sub _

/-- Negative Bogoliubov mode energy `-J sin(2π k / n) - sqrt((J sin(2π k / n))^2 + 1)`. -/
def bogoliubovE (n : ℕ) (J : ℝ) (k : Fin n) : ℝ :=
  -J * keatingFreq n k - Real.sqrt ((J * keatingFreq n k) ^ 2 + 1)

lemma bogoliubovE_def (n : ℕ) (J : ℝ) (k : Fin n) :
    bogoliubovE n J k = -J * keatingFreq n k - Real.sqrt ((J * keatingFreq n k) ^ 2 + 1) := by
  rfl

lemma bogoliubovE_negMod (n : ℕ) (J : ℝ) (k : Fin n) :
    bogoliubovE n J (negMod k) = keatingMode n J k := by
  simp [bogoliubovE, keatingMode_def, keatingFreq_negMod]

lemma bogoliubovE_neg (n : ℕ) (J : ℝ) (k : Fin n) :
    bogoliubovE n J k < 0 := by
  rw [bogoliubovE]
  have hsq : Real.sqrt ((J * keatingFreq n k) ^ 2 + 1) ^ 2 = (J * keatingFreq n k) ^ 2 + 1 :=
    Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt ((J * keatingFreq n k) ^ 2 + 1) := Real.sqrt_nonneg _
  nlinarith

lemma bogoliubovE_ne_zero (n : ℕ) (J : ℝ) (k : Fin n) :
    bogoliubovE n J k ≠ 0 :=
  (bogoliubovE_neg n J k).ne

lemma bogoliubovE_mul_negMod (n : ℕ) (J : ℝ) (k : Fin n) :
    bogoliubovE n J k * bogoliubovE n J (negMod k) = 1 := by
  rw [bogoliubovE_negMod, bogoliubovE, keatingMode_def]
  have hsq : Real.sqrt ((J * keatingFreq n k) ^ 2 + 1) ^ 2 = (J * keatingFreq n k) ^ 2 + 1 :=
    Real.sq_sqrt (by positivity)
  nlinarith

lemma bogoliubovE_sub_negMod (n : ℕ) (J : ℝ) (k : Fin n) :
    bogoliubovE n J (negMod k) - bogoliubovE n J k = 2 * (J * keatingFreq n k) := by
  rw [bogoliubovE_negMod, bogoliubovE, keatingMode_def]
  ring

/-- Primitive $n$-th root-of-unity power $\exp(2\pi i m / n)$. -/
def zetaPow (n : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ))

lemma zetaPow_add (n : ℕ) (a b : ℤ) :
    zetaPow n (a + b) = zetaPow n a * zetaPow n b := by
  rw [zetaPow, zetaPow, zetaPow, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma star_zetaPow (n : ℕ) (a : ℤ) :
    star (zetaPow n a) = zetaPow n (-a) := by
  rw [zetaPow, zetaPow]
  change (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

private lemma zetaPow_mul_nat {n : ℕ} (hn0 : n ≠ 0) (q : ℤ) :
    zetaPow n (q * n) = 1 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [zetaPow, show 2 * ↑Real.pi * Complex.I * ((q * n : ℤ) : ℂ) / (n : ℂ) =
      ↑q * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp]
  exact Complex.exp_int_mul_two_pi_mul_I q

private lemma zetaPow_eq_one_iff {n : ℕ} (hn0 : n ≠ 0) (m : ℤ) :
    zetaPow n m = 1 ↔ (n : ℤ) ∣ m := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · intro h
    rw [zetaPow, Complex.exp_eq_one_iff] at h
    rcases h with ⟨q, hq⟩
    have hm : (m : ℂ) = ((n * q : ℤ) : ℂ) := by
      have h' := congrArg (· * (n : ℂ) / (2 * Real.pi * Complex.I)) hq
      have h1 : 2 * ↑Real.pi * Complex.I * (m : ℂ) / (n : ℂ) * (n : ℂ) /
          (2 * ↑Real.pi * Complex.I) = (m : ℂ) := by field_simp [hnC, h2piI]
      have h2 : (q : ℂ) * (2 * ↑Real.pi * Complex.I) * (n : ℂ) / (2 * ↑Real.pi * Complex.I) =
          ((n * q : ℤ) : ℂ) := by push_cast; field_simp [h2piI]
      rw [h1, h2] at h'
      exact h'
    exact ⟨q, Int.cast_injective hm⟩
  · rintro ⟨q, rfl⟩
    rw [mul_comm]
    exact zetaPow_mul_nat hn0 q

private lemma zetaPow_pow (n : ℕ) (m : ℤ) (j : ℕ) :
    zetaPow n m ^ j = zetaPow n (m * j) := by
  rw [zetaPow, zetaPow, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma sum_zetaPow_eq {n : ℕ} (hn0 : 0 < n) (m : ℤ) :
    (∑ j : Fin n, zetaPow n (m * j.1)) = if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  split_ifs with hm
  · have h1 : ∀ j : Fin n, zetaPow n (m * j.1) = 1 := fun j ↦ by
      rw [← zetaPow_pow, (zetaPow_eq_one_iff hn0.ne' m).mpr hm, one_pow]
    simp [h1]
  · have hw : zetaPow n m ≠ 1 := fun h ↦ hm ((zetaPow_eq_one_iff hn0.ne' m).mp h)
    have hgeom : (∑ j : Fin n, zetaPow n (m * j.1)) * (zetaPow n m - 1) = 0 := by
      simp_rw [← zetaPow_pow]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ zetaPow n m ^ j) n, geom_sum_mul, zetaPow_pow,
        zetaPow_mul_nat hn0.ne' m, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw)

private lemma zetaPow_congr {n : ℕ} (hn0 : n ≠ 0) {a b : ℤ} (h : (n : ℤ) ∣ a - b) :
    zetaPow n a = zetaPow n b := by
  rcases h with ⟨q, hq⟩
  have ha : a = b + q * n := by linarith
  rw [ha, zetaPow_add, zetaPow_mul_nat hn0, mul_one]

lemma zetaPow_negMod {n : ℕ} (hn0 : n ≠ 0) (k j : Fin n) :
    zetaPow n (-((negMod k).1 : ℤ) * j.1) = zetaPow n ((k.1 : ℤ) * j.1) := by
  refine zetaPow_congr hn0 ?_
  have hdvd : (n : ℤ) ∣ ((negMod k).1 : ℤ) + (k.1 : ℤ) := negMod_add_dvd k
  rcases hdvd with ⟨q, hq⟩
  refine ⟨-q * j.1, ?_⟩
  nlinarith

private lemma zetaPow_sub_neg_eq_sin {n : ℕ} (k : Fin n) :
    zetaPow n k.1 - zetaPow n (-(k.1 : ℤ)) = 2 * Complex.I * (keatingFreq n k : ℂ) := by
  rw [keatingFreq_def, complex_ofReal_sin]
  have h1 : zetaPow n k.1 = Complex.exp ((2 * Real.pi * (k.1 : ℝ) / n : ℝ) * Complex.I) := by
    rw [zetaPow]; congr 1; push_cast; ring
  have h2 : zetaPow n (-(k.1 : ℤ)) =
      Complex.exp (-(2 * Real.pi * (k.1 : ℝ) / n : ℝ) * Complex.I) := by
    rw [zetaPow]; congr 1; push_cast; ring
  rw [h1, h2]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [h2I]

private lemma invSqrtN_mul_self (n : ℕ) :
    ((Real.sqrt n : ℂ))⁻¹ * ((Real.sqrt n : ℂ))⁻¹ = (n : ℂ)⁻¹ := by
  have hsq : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [← mul_inv, hsq]

private lemma dvd_neg_sub_iff_eq_negMod {n : ℕ} (k l : Fin n) :
    (n : ℤ) ∣ (-(k.1 : ℤ) - l.1) ↔ k = negMod l := by
  constructor
  · rintro ⟨q, hq⟩
    have hn0 : (0 : ℤ) < n := Int.natCast_pos.mpr k.pos
    have hkn := k.isLt; have hln := l.isLt
    have hq_range : q = 0 ∨ q = -1 := by
      have h1 : q < 1 := by nlinarith
      have h2 : -2 < q := by nlinarith
      omega
    ext
    rcases hq_range with rfl | rfl
    · have hk0 : k.1 = 0 := by omega
      have hl0 : l.1 = 0 := by omega
      simp [val_negMod, hk0, hl0]
    · have hl0 : l.1 ≠ 0 := by omega
      have h1 : (negMod l).1 = n - l.1 := by rw [val_negMod, Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro rfl
    rcases negMod_add_dvd l with ⟨q, hq⟩
    refine ⟨-q, by linarith⟩

private lemma dvd_sub_fin_iff {n : ℕ} (j₁ j₂ : Fin n) :
    (n : ℤ) ∣ ((j₁.1 : ℤ) - j₂.1) ↔ j₁ = j₂ := by
  constructor
  · rintro ⟨q, hq⟩
    have hn0 : (0 : ℤ) < n := Int.natCast_pos.mpr j₁.pos
    have h1 := j₁.isLt; have h2 := j₂.isLt
    have hq0 : q = 0 := by
      have hlt : q < 1 := by nlinarith
      have hgt : -1 < q := by nlinarith
      omega
    subst hq0; simp at hq; ext; omega
  · rintro rfl; simp

private lemma dvd_one_add_sub_iff {n : ℕ} (j₁ j₂ : Fin n) :
    (n : ℤ) ∣ (1 + (j₁.1 : ℤ) - j₂.1) ↔ j₂ = finSuccMod j₁ := by
  constructor
  · rintro ⟨q, hq⟩
    have hn0 : (0 : ℤ) < n := Int.natCast_pos.mpr j₁.pos
    have h1 := j₁.isLt; have h2 := j₂.isLt
    have hq_range : q = 0 ∨ q = 1 := by
      have hgt : -1 < q := by nlinarith
      have hlt : q < 2 := by nlinarith
      omega
    ext; rw [val_finSuccMod]
    rcases hq_range with rfl | rfl
    · have hlt : j₁.1 + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : j₁.1 + 1 = n := by omega
      rw [heq, Nat.mod_self]; omega
  · rintro rfl
    rw [val_finSuccMod]
    by_cases hlt : j₁.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; exact ⟨0, by omega⟩
    · have heq : j₁.1 + 1 = n := by have := j₁.isLt; omega
      rw [heq, Nat.mod_self]; exact ⟨1, by omega⟩

/-- Fourier-transformed Majorana operator $\tilde{a}_k$. -/
def gA {n : ℕ} (k : Fin n) : Mat n :=
  ((Real.sqrt n : ℂ))⁻¹ • ∑ j : Fin n, zetaPow n (-(k.1 : ℤ) * j.1) • majA j

/-- Fourier-transformed Majorana operator $\tilde{b}_k$. -/
def gB {n : ℕ} (k : Fin n) : Mat n :=
  ((Real.sqrt n : ℂ))⁻¹ • ∑ j : Fin n, zetaPow n (-(k.1 : ℤ) * j.1) • majB j

private lemma fourier_conjTranspose {n : ℕ} (hn0 : 0 < n) (M : Fin n → Mat n)
    (hH : ∀ j, (M j).IsHermitian) (k : Fin n) :
    (((Real.sqrt n : ℂ))⁻¹ • ∑ j : Fin n, zetaPow n (-(k.1 : ℤ) * j.1) • M j)ᴴ =
      ((Real.sqrt n : ℂ))⁻¹ • ∑ j : Fin n, zetaPow n (-((negMod k).1 : ℤ) * j.1) • M j := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, (hH _).eq, star_zetaPow]
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_mul, neg_neg, zetaPow_negMod hn0.ne' k j]

lemma gA_conjTranspose {n : ℕ} (hn0 : 0 < n) (k : Fin n) :
    (gA k)ᴴ = gA (negMod k) :=
  fourier_conjTranspose hn0 majA majA_isHermitian k

lemma gB_conjTranspose {n : ℕ} (hn0 : 0 < n) (k : Fin n) :
    (gB k)ᴴ = gB (negMod k) :=
  fourier_conjTranspose hn0 majB majB_isHermitian k

private lemma fourier_anticomm {n : ℕ} (hn0 : 0 < n) (M : Fin n → Mat n)
    (hsq : ∀ j, M j * M j = 1) (hac : ∀ i j, i ≠ j → M i * M j + M j * M i = 0)
    (k l : Fin n) :
    (((Real.sqrt n : ℂ))⁻¹ • ∑ j : Fin n, zetaPow n (-(k.1 : ℤ) * j.1) • M j) *
      (((Real.sqrt n : ℂ))⁻¹ • ∑ j : Fin n, zetaPow n (-(l.1 : ℤ) * j.1) • M j) +
    (((Real.sqrt n : ℂ))⁻¹ • ∑ j : Fin n, zetaPow n (-(l.1 : ℤ) * j.1) • M j) *
      (((Real.sqrt n : ℂ))⁻¹ • ∑ j : Fin n, zetaPow n (-(k.1 : ℤ) * j.1) • M j) =
    if k = negMod l then (2 : ℂ) • 1 else 0 := by
  have h1 : ∀ k₁ l₁ : Fin n,
      (((Real.sqrt n : ℂ))⁻¹ • ∑ i : Fin n, zetaPow n (-(k₁.1 : ℤ) * i.1) • M i) *
      (((Real.sqrt n : ℂ))⁻¹ • ∑ j : Fin n, zetaPow n (-(l₁.1 : ℤ) * j.1) • M j) =
      (n : ℂ)⁻¹ • ∑ i : Fin n, ∑ j : Fin n,
        (zetaPow n (-(k₁.1 : ℤ) * i.1) * zetaPow n (-(l₁.1 : ℤ) * j.1)) • (M i * M j) := by
    intro k₁ l₁
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, invSqrtN_mul_self n]
    congr 1
    simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h1 k l, h1 l k, ← smul_add]
  have hswap : (∑ i : Fin n, ∑ j : Fin n,
        (zetaPow n (-(l.1 : ℤ) * i.1) * zetaPow n (-(k.1 : ℤ) * j.1)) • (M i * M j)) =
      ∑ i : Fin n, ∑ j : Fin n,
        (zetaPow n (-(k.1 : ℤ) * i.1) * zetaPow n (-(l.1 : ℤ) * j.1)) • (M j * M i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin n, ((∑ j : Fin n,
        (zetaPow n (-(k.1 : ℤ) * i.1) * zetaPow n (-(l.1 : ℤ) * j.1)) • (M i * M j)) +
      (∑ j : Fin n,
        (zetaPow n (-(k.1 : ℤ) * i.1) * zetaPow n (-(l.1 : ℤ) * j.1)) • (M j * M i)))) =
      ∑ i : Fin n, (2 * zetaPow n ((-(k.1 : ℤ) - l.1) * i.1)) • (1 : Mat n) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    · rw [← smul_add, add_comm (M i * M j), hac j i hji, smul_zero]
    · rw [hsq i, ← add_smul, ← two_mul, ← zetaPow_add]
      congr 2; ring
  rw [hdiag, ← Finset.sum_smul, ← Finset.mul_sum, sum_zetaPow_eq hn0]
  simp_rw [dvd_neg_sub_iff_eq_negMod]
  split_ifs with hkl
  · rw [smul_smul, mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0.ne'), mul_one]
  · simp

lemma gA_anticomm {n : ℕ} (hn0 : 0 < n) (k l : Fin n) :
    gA k * gA l + gA l * gA k = if k = negMod l then (2 : ℂ) • 1 else 0 :=
  fourier_anticomm hn0 majA majA_mul_self (fun _ _ h ↦ majA_anticomm h) k l

lemma gB_anticomm {n : ℕ} (hn0 : 0 < n) (k l : Fin n) :
    gB k * gB l + gB l * gB k = if k = negMod l then (2 : ℂ) • 1 else 0 :=
  fourier_anticomm hn0 majB majB_mul_self (fun _ _ h ↦ majB_anticomm h) k l

lemma gA_gB_anticomm {n : ℕ} (k l : Fin n) :
    gA k * gB l + gB l * gA k = 0 := by
  rw [gA, gB, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_smul, mul_comm ((Real.sqrt n : ℂ)⁻¹), ← smul_add]
  suffices h : (∑ i : Fin n, zetaPow n (-(k.1 : ℤ) * i.1) • majA i) *
      (∑ j : Fin n, zetaPow n (-(l.1 : ℤ) * j.1) • majB j) +
      (∑ j : Fin n, zetaPow n (-(l.1 : ℤ) * j.1) • majB j) *
      (∑ i : Fin n, zetaPow n (-(k.1 : ℤ) * i.1) • majA i) = 0 by
    rw [h, smul_zero]
  simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ (zetaPow n (-(l.1 : ℤ) * j.1) * zetaPow n (-(k.1 : ℤ) * i.1)) •
      (majB j * majA i))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [mul_comm (zetaPow n (-(l.1 : ℤ) * j.1)), ← smul_add, majA_majB_anticomm i j, smul_zero]

private lemma fourier_inv {n : ℕ} (hn0 : 0 < n) (M : Fin n → Mat n) (j : Fin n) :
    ((Real.sqrt n : ℂ))⁻¹ • ∑ k : Fin n, zetaPow n ((k.1 : ℤ) * j.1) •
      (((Real.sqrt n : ℂ))⁻¹ • ∑ i : Fin n, zetaPow n (-(k.1 : ℤ) * i.1) • M i) = M j := by
  have hterm : ∀ k : Fin n, zetaPow n ((k.1 : ℤ) * j.1) •
      (((Real.sqrt n : ℂ))⁻¹ • ∑ i : Fin n, zetaPow n (-(k.1 : ℤ) * i.1) • M i) =
      ((Real.sqrt n : ℂ))⁻¹ • ∑ i : Fin n,
        zetaPow n (((j.1 : ℤ) - i.1) * k.1) • M i := fun k ↦ by
    rw [smul_smul, mul_comm (zetaPow n _), ← smul_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← zetaPow_add]
    congr 2; ring
  simp_rw [hterm, ← Finset.smul_sum, smul_smul, invSqrtN_mul_self n]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine (Finset.sum_eq_single j (fun i _ hne ↦ ?_)
      (fun hm ↦ absurd (Finset.mem_univ j) hm)).trans ?_
  · rw [← Finset.sum_smul, sum_zetaPow_eq hn0]
    simp only [dvd_sub_fin_iff, hne.symm, ↓reduceIte, zero_smul, smul_zero]
  · rw [← Finset.sum_smul, sum_zetaPow_eq hn0]
    simp only [dvd_sub_fin_iff, ↓reduceIte, smul_smul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0.ne'), one_smul]

lemma majA_eq_sum_gA {n : ℕ} (hn0 : 0 < n) (j : Fin n) :
    majA j = ((Real.sqrt n : ℂ))⁻¹ • ∑ k : Fin n, zetaPow n ((k.1 : ℤ) * j.1) • gA k :=
  (fourier_inv hn0 majA j).symm

lemma majB_eq_sum_gB {n : ℕ} (hn0 : 0 < n) (j : Fin n) :
    majB j = ((Real.sqrt n : ℂ))⁻¹ • ∑ k : Fin n, zetaPow n ((k.1 : ℤ) * j.1) • gB k :=
  (fourier_inv hn0 majB j).symm

private lemma sum_gA_mul_gB {n : ℕ} (hn0 : 0 < n) :
    (∑ k : Fin n, gA (negMod k) * gB k) = ∑ j : Fin n, majA j * majB j := by
  have hterm : ∀ k : Fin n, gA (negMod k) * gB k =
      (n : ℂ)⁻¹ • ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        zetaPow n (((j₁.1 : ℤ) - j₂.1) * k.1) • (majA j₁ * majB j₂) := fun k ↦ by
    rw [gA, gB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, invSqrtN_mul_self n]
    congr 1
    simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [zetaPow_negMod hn0.ne' k j₁, ← zetaPow_add]
    congr 2; ring
  simp_rw [hterm, ← Finset.smul_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine (Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ j₁) hi)).trans ?_
  · rw [← Finset.sum_smul, sum_zetaPow_eq hn0]
    simp only [dvd_sub_fin_iff, hne.symm, ↓reduceIte, zero_smul, smul_zero]
  · rw [← Finset.sum_smul, sum_zetaPow_eq hn0]
    simp only [dvd_sub_fin_iff, ↓reduceIte, smul_smul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0.ne'), one_smul]

private lemma sum_zetaPow_gB_mul_gB {n : ℕ} (hn0 : 0 < n) :
    (∑ k : Fin n, zetaPow n (k.1 : ℤ) • (gB (negMod k) * gB k)) =
      ∑ j : Fin n, majB j * majB (finSuccMod j) := by
  have hterm : ∀ k : Fin n, zetaPow n (k.1 : ℤ) • (gB (negMod k) * gB k) =
      (n : ℂ)⁻¹ • ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        zetaPow n ((1 + (j₁.1 : ℤ) - j₂.1) * k.1) • (majB j₁ * majB j₂) := fun k ↦ by
    rw [gB, gB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc,
      invSqrtN_mul_self n, ← smul_smul, Finset.smul_sum]
    simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [zetaPow_negMod hn0.ne' k j₁, ← zetaPow_add, smul_smul, mul_assoc,
      mul_left_comm (zetaPow n _), ← zetaPow_add, ← smul_smul]
    congr 2; ring
  simp_rw [hterm, ← Finset.smul_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine (Finset.sum_eq_single (finSuccMod j₁) (fun j₂ _ hne ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ (finSuccMod j₁)) hi)).trans ?_
  · rw [← Finset.sum_smul, sum_zetaPow_eq hn0]
    simp only [dvd_one_add_sub_iff, hne, ↓reduceIte, zero_smul, smul_zero]
  · rw [← Finset.sum_smul, sum_zetaPow_eq hn0]
    simp only [dvd_one_add_sub_iff, ↓reduceIte, smul_smul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0.ne'), one_smul]

private lemma sum_zetaPow_gB_mul_gB_eq_sin {n : ℕ} (hn0 : 0 < n) (hn1 : n ≠ 1) :
    (∑ j : Fin n, majB j * majB (finSuccMod j)) =
      ∑ k : Fin n, (Complex.I * (keatingFreq n k : ℂ)) • (gB (negMod k) * gB k) := by
  let S : Mat n := ∑ k : Fin n, zetaPow n (k.1 : ℤ) • (gB (negMod k) * gB k)
  have hS1 : S = ∑ j : Fin n, majB j * majB (finSuccMod j) := sum_zetaPow_gB_mul_gB hn0
  have hS2 : S = ∑ k : Fin n, zetaPow n (-(k.1 : ℤ)) • ((2 : ℂ) • 1 - gB (negMod k) * gB k) := by
    dsimp only [S]
    rw [← Equiv.sum_comp (Equiv.ofBijective negMod (negMod_bijective n))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change zetaPow n ((negMod k).1 : ℤ) • (gB (negMod (negMod k)) * gB (negMod k)) = _
    rw [negMod_negMod]
    have hzeta : zetaPow n ((negMod k).1 : ℤ) = zetaPow n (-(k.1 : ℤ)) :=
      zetaPow_congr hn0.ne' (by
        rcases negMod_add_dvd k with ⟨q, hq⟩; exact ⟨q, by linarith⟩)
    have hanti := gB_anticomm hn0 k (negMod k)
    rw [negMod_negMod] at hanti
    simp only [↓reduceIte] at hanti
    have hswap : gB k * gB (negMod k) = (2 : ℂ) • 1 - gB (negMod k) * gB k :=
      eq_sub_of_add_eq hanti
    rw [hzeta, hswap]
  have h2S : (2 : ℂ) • S =
      ∑ k : Fin n, (2 * Complex.I * (keatingFreq n k : ℂ)) • (gB (negMod k) * gB k) := by
    calc (2 : ℂ) • S = S + S := two_smul ℂ S
      _ = (∑ k : Fin n, zetaPow n (k.1 : ℤ) • (gB (negMod k) * gB k)) +
          ∑ k : Fin n, zetaPow n (-(k.1 : ℤ)) • ((2 : ℂ) • 1 - gB (negMod k) * gB k) := by
            conv_lhs => rhs; rw [hS2]
      _ = ∑ k : Fin n, (zetaPow n (k.1 : ℤ) • (gB (negMod k) * gB k) +
            zetaPow n (-(k.1 : ℤ)) • ((2 : ℂ) • 1 - gB (negMod k) * gB k)) :=
          Finset.sum_add_distrib.symm
      _ = ∑ k : Fin n, ((zetaPow n (k.1 : ℤ) - zetaPow n (-(k.1 : ℤ))) •
            (gB (negMod k) * gB k) + zetaPow n (-(k.1 : ℤ)) • ((2 : ℂ) • 1)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_sub, sub_smul]; abel
      _ = (∑ k : Fin n, (zetaPow n (k.1 : ℤ) - zetaPow n (-(k.1 : ℤ))) •
            (gB (negMod k) * gB k)) +
          (∑ k : Fin n, zetaPow n (-(k.1 : ℤ))) • ((2 : ℂ) • 1) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_smul]
      _ = ∑ k : Fin n, (2 * Complex.I * (keatingFreq n k : ℂ)) • (gB (negMod k) * gB k) := by
          have hndvd : ¬ (n : ℤ) ∣ (-1 : ℤ) := fun ⟨q, hq⟩ ↦ by
            have hn2 : (2 : ℤ) ≤ n := by omega
            have hq_neg : q < 0 := by nlinarith
            nlinarith
          have hzero : (∑ k : Fin n, zetaPow n (-(k.1 : ℤ))) = 0 := by
            have heq : (∑ k : Fin n, zetaPow n (-(k.1 : ℤ))) =
                ∑ k : Fin n, zetaPow n ((-1 : ℤ) * k.1) := by
              refine Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
            rw [heq, sum_zetaPow_eq hn0]
            simp [hndvd]
          rw [hzero, zero_smul, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [zetaPow_sub_neg_eq_sin k]
  rw [← hS1]
  have hhalf := congrArg ((2 : ℂ)⁻¹ • ·) h2S
  simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul, Finset.smul_sum] at hhalf
  rw [hhalf]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; ring

lemma oneDimXYZ_H_odd_eq_fourier {n : ℕ} (hn0 : 0 < n) (hn1 : n ≠ 1) (J : ℝ) :
    oneDimXYZ_H_odd n J =
      ∑ k : Fin n, (((J * keatingFreq n k : ℝ) : ℂ) • (gB (negMod k) * gB k) -
        Complex.I • (gA (negMod k) * gB k)) := by
  rw [oneDimXYZ_H_odd, sum_zetaPow_gB_mul_gB_eq_sin hn0 hn1, ← sum_gA_mul_gB hn0,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  push_cast
  calc (-Complex.I * (J : ℂ)) * (Complex.I * (keatingFreq n k : ℂ))
      = (- (Complex.I * Complex.I)) * ((J : ℂ) * (keatingFreq n k : ℂ)) := by ring
    _ = (J : ℂ) * (keatingFreq n k : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]

end FourierMajoranas

end Papers.arxiv_2510_07267
