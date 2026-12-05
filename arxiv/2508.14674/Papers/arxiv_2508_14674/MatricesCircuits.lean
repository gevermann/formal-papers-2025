module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linh Dinh, Neil J. Ross, "Contributions to
   the Theory of Clifford-Cyclotomic Circuits", arXiv:2508.14674,
   https://arxiv.org/abs/2508.14674, DOI: https://doi.org/10.4204/EPTCS.426.9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14674.Rings
public import Papers.arxiv_2508_14674.DeterminantsCatalytic
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Matrices, One- and Two-Level Operators, and Clifford-Cyclotomic Circuits

This module formalizes Section 1.1 (`\mathcal{G}_n`), Section 3 (`sec:mats`: one- and two-level
operators), and the exact circuit-representation framework with ancillas built directly on
`Cslib.Quantum.Circuit` from `CslibFrontier.Computability.Circuit.Quantum.Basic` for
Linh Dinh & Neil J. Ross, *Contributions to the Theory of Clifford-Cyclotomic Circuits*
(`arXiv:2508.14674`).

## Main definitions

* `Papers.arxiv_2508_14674.oneLevelOp`: the `m × m` one-level operator `c_{[j]}`.
* `Papers.arxiv_2508_14674.twoLevelOp`: the `m × m` two-level operator `M_{[j, j']}`.
* `Papers.arxiv_2508_14674.matX`, `matH`, `matH'`: the `2 × 2` matrices `X`, `H`, and
  `H' = ζ_8 H`.
* `Papers.arxiv_2508_14674.bitsEquivFin`: big-endian equivalence `(Fin m → Bool) ≃ Fin (2 ^ m)`.
* `Papers.arxiv_2508_14674.gateH`, `gateS`, `gateCX`, `gateT`, `cliffordCyclotomicGateSet`:
  the Clifford-cyclotomic gate set `𝒢_n` on `Cslib.Quantum.Gate`.
* `Papers.arxiv_2508_14674.ExactRepWithAncillas`, `ExactRep`: exact representation of a
  `2^m × 2^m` matrix by an `(m + a)`-qubit circuit over `𝒢_n`.

## Main results

* `oneLevelOp_mem_unitaryGroup`, `twoLevelOp_mem_unitaryGroup`: unitarity of one- and two-level
  operators.
* `exactRep_mem_unitaryMatrices`: soundness — every matrix represented by a circuit over `𝒢_n`
  (`8 ∣ n`, `n ≠ 0`) lies in `U_{2^m}(ℛ_n)`.
* `exactRepWithAncillas_mul`, `exactRepWithAncillas_mono`, `exactRepWithAncillas_of_dvd`:
  composition, ancilla padding, and gate-set inclusion (`d ∣ n`).
* `exactRep_of_catalytic`: catalytic circuit-lifting lemma (increasing ancillas by `1`).
-/

public section

namespace Papers.arxiv_2508_14674

open Matrix Cslib.Quantum

/-! ### One- and two-level operators (Section 3, lines 446–478) -/

/-- The `m × m` one-level operator `c_{[j]}` scaling the `j`-th component by `c` and leaving
all other components unchanged (Section 3, line 448). -/
@[expose] def oneLevelOp {m : ℕ} (c : ℂ) (j : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun r s =>
    if r = s then (if r = j then c else 1) else 0

/-- The `m × m` two-level operator `M_{[j, j']}` acting as `M ∈ M_2(ℂ)` on coordinates `j` and
`j'` (`j ≠ j'`) and as the identity on all other coordinates (Section 3, line 460). -/
@[expose] def twoLevelOp {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) (j j' : Fin m) (_ : j ≠ j') :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun r s =>
    if r = j ∧ s = j then M 0 0
    else if r = j ∧ s = j' then M 0 1
    else if r = j' ∧ s = j then M 1 0
    else if r = j' ∧ s = j' then M 1 1
    else if r = s ∧ r ≠ j ∧ r ≠ j' then 1
    else 0

/-- Entrywise formula for `oneLevelOp c j`. -/
theorem oneLevelOp_apply {m : ℕ} (c : ℂ) (j r s : Fin m) :
    oneLevelOp c j r s = if r = s then (if r = j then c else 1) else 0 := rfl

/-- Entrywise formula for `twoLevelOp M j j' hne`. -/
theorem twoLevelOp_apply {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) {j j' : Fin m} (hne : j ≠ j')
    (r s : Fin m) :
    twoLevelOp M j j' hne r s =
      if r = j ∧ s = j then M 0 0
      else if r = j ∧ s = j' then M 0 1
      else if r = j' ∧ s = j then M 1 0
      else if r = j' ∧ s = j' then M 1 1
      else if r = s ∧ r ≠ j ∧ r ≠ j' then 1
      else 0 := rfl

/-- Action of `oneLevelOp c j` on a vector `u`. -/
theorem oneLevelOp_mulVec {m : ℕ} (c : ℂ) (j : Fin m) (u : Fin m → ℂ) (r : Fin m) :
    (oneLevelOp c j *ᵥ u) r = if r = j then c * u j else u r := by
  simp only [Matrix.mulVec, dotProduct, oneLevelOp, Matrix.of_apply]
  rw [Finset.sum_eq_single r]
  · by_cases hr : r = j <;> simp [hr]
  · intro s _ hsr
    simp [Ne.symm hsr]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Action of `twoLevelOp M j j' hne` on a vector `u`. -/
theorem twoLevelOp_mulVec {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) {j j' : Fin m} (hne : j ≠ j')
    (u : Fin m → ℂ) (r : Fin m) :
    (twoLevelOp M j j' hne *ᵥ u) r =
      if r = j then M 0 0 * u j + M 0 1 * u j'
      else if r = j' then M 1 0 * u j + M 1 1 * u j'
      else u r := by
  simp only [Matrix.mulVec, dotProduct, twoLevelOp, Matrix.of_apply]
  by_cases hrj : r = j
  · subst hrj
    rw [← Finset.sum_subset (Finset.subset_univ ({r, j'} : Finset (Fin m))), Finset.sum_pair hne]
    · simp [hne.symm]
    · intro s _ hs
      have hsr : s ≠ r := fun h => hs (by simp [h])
      have hsj' : s ≠ j' := fun h => hs (by simp [h])
      simp [hsr, hsj']
  · by_cases hrj' : r = j'
    · subst hrj'
      rw [← Finset.sum_subset (Finset.subset_univ ({j, r} : Finset (Fin m))), Finset.sum_pair hne]
      · simp [hne, hne.symm]
      · intro s _ hs
        have hsj : s ≠ j := fun h => hs (by simp [h])
        have hsr : s ≠ r := fun h => hs (by simp [h])
        simp [hsj, hsr, hrj]
    · simp only [hrj, hrj', ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [hrj, hrj']
      · intro s _ hsr; simp [hrj, hrj', Ne.symm hsr]
      · intro h; exact absurd (Finset.mem_univ r) h

/-- If `‖c‖ = 1`, then `oneLevelOp c j` is unitary (Section 3, line 477). -/
theorem oneLevelOp_mem_unitaryGroup {m : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (j : Fin m) :
    oneLevelOp c j ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  have hcc : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff]
  ext r s
  simp only [Matrix.mul_apply, Matrix.star_apply, oneLevelOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single r]
  · by_cases hrs : r = s
    · subst hrs
      by_cases hrj : r = j <;> simp [hrj, hcc]
    · simp [hrs, Ne.symm hrs]
  · intro k _ hkr
    simp [Ne.symm hkr]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Conjugate transpose of `oneLevelOp c j` is `oneLevelOp (star c) j`. -/
theorem oneLevelOp_conjTranspose {m : ℕ} (c : ℂ) (j : Fin m) :
    (oneLevelOp c j)ᴴ = oneLevelOp (star c) j := by
  ext r s
  by_cases hrs : r = s
  · subst hrs; by_cases hrj : r = j <;> simp [oneLevelOp, hrj]
  · simp [oneLevelOp, hrs, Ne.symm hrs]

/-- Multiplicativity of `oneLevelOp` on the same coordinate. -/
theorem oneLevelOp_mul {m : ℕ} (c₁ c₂ : ℂ) (j : Fin m) :
    oneLevelOp c₁ j * oneLevelOp c₂ j = oneLevelOp (c₁ * c₂) j := by
  ext r s
  simp only [Matrix.mul_apply, oneLevelOp, Matrix.of_apply]
  rw [Finset.sum_eq_single r]
  · by_cases hrs : r = s
    · subst hrs; by_cases hrj : r = j <;> simp [hrj]
    · simp [hrs]
  · intro k _ hkr; simp [Ne.symm hkr]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- `oneLevelOp c j` raised to a power `k` is `oneLevelOp (c ^ k) j`. -/
theorem oneLevelOp_pow {m : ℕ} (c : ℂ) (j : Fin m) (k : ℕ) :
    oneLevelOp c j ^ k = oneLevelOp (c ^ k) j := by
  induction k with
  | zero =>
    ext r s; by_cases hrs : r = s <;> simp [oneLevelOp, hrs]
  | succ k ih =>
    rw [pow_succ, ih, oneLevelOp_mul, pow_succ]

/-- Determinant of `oneLevelOp c j` is `c`. -/
theorem oneLevelOp_det {m : ℕ} (c : ℂ) (j : Fin m) : (oneLevelOp c j).det = c := by
  have hdiag : oneLevelOp c j = Matrix.diagonal (fun r : Fin m => if r = j then c else 1) := by
    ext r s; by_cases hrs : r = s <;> simp [oneLevelOp, Matrix.diagonal, hrs]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_single j]
  · simp
  · intro r _ hrj; simp [hrj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Conjugate transpose of `twoLevelOp M j j' hne` is `twoLevelOp Mᴴ j j' hne`. -/
theorem twoLevelOp_conjTranspose {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    {j j' : Fin m} (hne : j ≠ j') :
    (twoLevelOp M j j' hne)ᴴ = twoLevelOp Mᴴ j j' hne := by
  ext r s
  simp only [Matrix.conjTranspose_apply, twoLevelOp, Matrix.of_apply]
  by_cases hrs : r = s
  · subst hrs
    by_cases hrj : r = j
    · rw [hrj]; simp
    · by_cases hrj' : r = j'
      · rw [hrj']; simp [hne.symm]
      · simp [hrj, hrj']
  · by_cases hrj : r = j
    · rw [hrj]
      by_cases hsj' : s = j'
      · rw [hsj']; simp [hne, hne.symm]
      · have hsj : s ≠ j := fun h => hrs (hrj.trans h.symm)
        simp [hsj, hsj', Ne.symm hsj]
    · by_cases hrj' : r = j'
      · rw [hrj']
        by_cases hsj : s = j
        · rw [hsj]; simp [hne, hne.symm]
        · have hsj' : s ≠ j' := fun h => hrs (hrj'.trans h.symm)
          simp [hsj, hsj', hne.symm, Ne.symm hsj']
      · simp [hrj, hrj', hrs, Ne.symm hrs]

/-- Multiplicativity of `twoLevelOp` on the same coordinate pair `(j, j')`. -/
theorem twoLevelOp_mul {m : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℂ) {j j' : Fin m} (hne : j ≠ j') :
    twoLevelOp M j j' hne * twoLevelOp N j j' hne = twoLevelOp (M * N) j j' hne := by
  ext r s
  have hmul : (twoLevelOp M j j' hne * twoLevelOp N j j' hne) r s =
      ((twoLevelOp M j j' hne) *ᵥ (fun k => twoLevelOp N j j' hne k s)) r := rfl
  rw [hmul, twoLevelOp_mulVec]
  by_cases hrj : r = j
  · rw [hrj]
    by_cases hsj : s = j
    · rw [hsj]; simp [twoLevelOp, hne, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hsj' : s = j'
      · rw [hsj']; simp [twoLevelOp, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [twoLevelOp, hsj, hsj', Ne.symm hsj, Ne.symm hsj']
  · by_cases hrj' : r = j'
    · rw [hrj']
      by_cases hsj : s = j
      · rw [hsj]; simp [twoLevelOp, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hsj' : s = j'
        · rw [hsj']; simp [twoLevelOp, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [twoLevelOp, hsj, hsj', Ne.symm hsj, Ne.symm hsj']
    · by_cases hrs : r = s
      · rw [hrs]; simp [twoLevelOp, hrs ▸ hrj, hrs ▸ hrj']
      · simp [twoLevelOp, hrj, hrj', hrs]

/-- `twoLevelOp 1 j j' hne = 1`. -/
theorem twoLevelOp_one {m : ℕ} {j j' : Fin m} (hne : j ≠ j') :
    twoLevelOp (1 : Matrix (Fin 2) (Fin 2) ℂ) j j' hne = 1 := by
  ext r s
  by_cases hrs : r = s
  · subst hrs
    by_cases hrj : r = j
    · rw [hrj]; simp [twoLevelOp]
    · by_cases hrj' : r = j'
      · rw [hrj']; simp [twoLevelOp, hne.symm]
      · simp [twoLevelOp, hrj, hrj']
  · by_cases hrj : r = j
    · rw [hrj]
      have hsj : s ≠ j := fun h => hrs (hrj.trans h.symm)
      by_cases hsj' : s = j'
      · rw [hsj']; simp [twoLevelOp, hne, hne.symm]
      · simp [twoLevelOp, hsj, hsj', Ne.symm hsj]
    · by_cases hrj' : r = j'
      · rw [hrj']
        have hsj' : s ≠ j' := fun h => hrs (hrj'.trans h.symm)
        by_cases hsj : s = j
        · rw [hsj]; simp [twoLevelOp, hne, hne.symm]
        · simp [twoLevelOp, hsj, hsj', Ne.symm hsj']
      · simp [twoLevelOp, hrj, hrj', hrs]

/-- If `M ∈ U_2(ℂ)`, then `twoLevelOp M j j' hne ∈ U_m(ℂ)` (Section 3, line 478). -/
theorem twoLevelOp_mem_unitaryGroup {m : ℕ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) {j j' : Fin m} (hne : j ≠ j') :
    twoLevelOp M j j' hne ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, twoLevelOp_conjTranspose, twoLevelOp_mul]
  have h1 : M * Mᴴ = 1 := by simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hM
  rw [h1, twoLevelOp_one]

/-- Entries of `oneLevelOp c j` lie in `R` whenever `c ∈ R`. -/
theorem oneLevelOp_entries_mem {m : ℕ} {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) (j : Fin m)
    (r s : Fin m) : oneLevelOp c j r s ∈ R := by
  simp only [oneLevelOp, Matrix.of_apply]
  split_ifs
  · exact hc
  · exact one_mem R
  · exact zero_mem R

/-- Entries of `twoLevelOp M j j' hne` lie in `R` whenever all entries of `M` lie in `R`. -/
theorem twoLevelOp_entries_mem {m : ℕ} {R : Subring ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ a b, M a b ∈ R) {j j' : Fin m} (hne : j ≠ j') (r s : Fin m) :
    twoLevelOp M j j' hne r s ∈ R := by
  simp only [twoLevelOp, Matrix.of_apply]
  split_ifs
  · exact hM 0 0
  · exact hM 0 1
  · exact hM 1 0
  · exact hM 1 1
  · exact one_mem R
  · exact zero_mem R

/-! ### Standard `2 × 2` matrices `X`, `H`, and `H' = ζ_8 H` -/

/-- The Pauli `X` matrix `[[0, 1], [1, 0]]`. -/
@[expose] def matX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- The Hadamard matrix `H = (1/√2)[[1, 1], [1, -1]]` (Section 1.1, line 141). -/
@[expose] noncomputable def matH : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 1 ∧ j = 1 then -1 else 1

/-- The matrix `H' = ζ_8 H = (δ/2)[[1, 1], [1, -1]]` (Section 7.1, line 913). -/
@[expose] noncomputable def matH' : Matrix (Fin 2) (Fin 2) ℂ :=
  zeta 8 • matH

/-- Entrywise formula for `matX`. -/
theorem matX_apply (i j : Fin 2) : matX i j = if i = j then 0 else 1 := rfl

/-- Entrywise formula for `matH`. -/
theorem matH_apply (i j : Fin 2) :
    matH i j = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 1 ∧ j = 1 then -1 else 1 := rfl

/-- Entrywise formula for `matH' = ζ_8 • H`. -/
theorem matH'_apply_smul (i j : Fin 2) : matH' i j = zeta 8 * matH i j := rfl

/-- `matX ∈ U_2(ℂ)`. -/
theorem matX_mem_unitaryGroup : matX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matX, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matH ∈ U_2(ℂ)`. -/
theorem matH_mem_unitaryGroup : matH ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination 2 * h2

/-- `matH' ∈ U_2(ℂ)`. -/
theorem matH'_mem_unitaryGroup : matH' ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, matH', star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hzz : zeta 8 * star (zeta 8) = 1 := by
    rw [conj_zeta_eq_inv (by norm_num), mul_inv_cancel₀ (zeta_ne_zero 8)]
  rw [hzz, one_smul]
  exact Matrix.mem_unitaryGroup_iff.mp matH_mem_unitaryGroup

/-- `zeta 8 * (1/√2) = (1 + i) / 2` (connecting `H' = ζ_8 H` with `(δ/2)[[1,1],[1,-1]]`). -/
theorem zeta_eight_mul_inv_sqrt_two :
    zeta 8 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 + Complex.I) / 2 := by
  have h8 : zeta 8 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← pow_one (zeta 8), zeta_pow_eq_exp]; congr 1; push_cast; ring
  have h1 : Complex.cos (Real.pi / 4 : ℝ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have h2 : Complex.sin (Real.pi / 4 : ℝ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  have hmul : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    simp
  rw [h8, Complex.exp_mul_I, h1, h2]
  push_cast
  linear_combination ((1 + Complex.I) / 2) * hmul

/-- Decomposition of `twoLevelOp matH' j j' hne` as `(ζ_8)_{[j]} (ζ_8)_{[j']} H_{[j, j']}`. -/
theorem twoLevelOp_matH'_eq {m : ℕ} {j j' : Fin m} (hne : j ≠ j') :
    twoLevelOp matH' j j' hne =
      oneLevelOp (zeta 8) j * oneLevelOp (zeta 8) j' * twoLevelOp matH j j' hne := by
  have hfactor : matH' = Matrix.diagonal ![zeta 8, zeta 8] * matH := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matH', Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : twoLevelOp (Matrix.diagonal ![zeta 8, zeta 8]) j j' hne =
      oneLevelOp (zeta 8) j * oneLevelOp (zeta 8) j' := by
    ext r s
    simp only [Matrix.mul_apply, oneLevelOp, twoLevelOp, Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · by_cases hrs : r = s
      · subst hrs
        by_cases hrj : r = j
        · rw [hrj]; simp [hne]
        · by_cases hrj' : r = j'
          · rw [hrj']; simp [hne.symm]
          · simp [hrj, hrj']
      · by_cases hrj : r = j
        · rw [hrj]
          have hsj : s ≠ j := fun h => hrs (hrj.trans h.symm)
          by_cases hsj' : s = j'
          · rw [hsj']; simp [hne, hne.symm]
          · simp [hsj, hsj', Ne.symm hsj]
        · by_cases hrj' : r = j'
          · rw [hrj']
            have hsj' : s ≠ j' := fun h => hrs (hrj'.trans h.symm)
            by_cases hsj : s = j
            · rw [hsj]; simp [hne, hne.symm]
            · simp [hsj, hsj', Ne.symm hsj']
          · simp [hrs, hrj, hrj']
    · intro k _ hkr; simp [Ne.symm hkr]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hfactor, ← twoLevelOp_mul, h1]

/-! ### Big-endian binary encoding `(Fin m → Bool) ≃ Fin (2 ^ m)` -/

/-- Big-endian natural value of a bitstring `b : Fin m → Bool`:
`b 0` is the most significant bit and `b (m - 1)` is the least significant bit. -/
def bitsToNat : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, b => 2 * bitsToNat (Fin.init b) + if b (Fin.last m) then 1 else 0

/-- `bitsToNat b < 2 ^ m`. -/
theorem bitsToNat_lt : ∀ {m : ℕ} (b : Fin m → Bool), bitsToNat b < 2 ^ m
  | 0, _ => by simp [bitsToNat]
  | m + 1, b => by
    have ih := bitsToNat_lt (Fin.init b)
    simp only [bitsToNat, pow_succ]
    split_ifs <;> omega

/-- Inverse of `bitsToNat`: convert `k < 2 ^ m` into its `m`-bit big-endian bitstring. -/
def natToBits : ∀ (m : ℕ), ℕ → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, k => Fin.snoc (natToBits m (k / 2)) (decide (k % 2 = 1))

/-- `natToBits m (bitsToNat b) = b`. -/
theorem natToBits_bitsToNat : ∀ {m : ℕ} (b : Fin m → Bool), natToBits m (bitsToNat b) = b
  | 0, b => funext fun i => i.elim0
  | m + 1, b => by
    have hdiv : bitsToNat b / 2 = bitsToNat (Fin.init b) := by
      simp only [bitsToNat]; split_ifs <;> omega
    have hmod : decide (bitsToNat b % 2 = 1) = b (Fin.last m) := by
      simp only [bitsToNat]
      by_cases hb : b (Fin.last m) = true <;> simp [hb]
    rw [natToBits, hdiv, hmod, natToBits_bitsToNat (Fin.init b), Fin.snoc_init_self]

/-- `bitsToNat (natToBits m k) = k` for `k < 2 ^ m`. -/
theorem bitsToNat_natToBits : ∀ (m k : ℕ), k < 2 ^ m → bitsToNat (natToBits m k) = k
  | 0, k, hk => by simp [bitsToNat]; omega
  | m + 1, k, hk => by
    simp only [natToBits, bitsToNat, Fin.init_snoc, Fin.snoc_last]
    have hlt : k / 2 < 2 ^ m := by rw [pow_succ] at hk; omega
    rw [bitsToNat_natToBits m (k / 2) hlt]
    have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hcases with h | h <;> simp [h] <;> omega

/-- Canonical big-endian equivalence `(Fin m → Bool) ≃ Fin (2 ^ m)`. -/
def bitsEquivFin (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun b := ⟨bitsToNat b, bitsToNat_lt b⟩
  invFun i := natToBits m i.val
  left_inv b := natToBits_bitsToNat b
  right_inv i := Fin.ext (bitsToNat_natToBits m i.val i.isLt)

/-- `bitsToNat` of the all-false bitstring is `0`. -/
theorem bitsToNat_false : ∀ (m : ℕ), bitsToNat (fun _ : Fin m => false) = 0
  | 0 => rfl
  | m + 1 => by
    change 2 * bitsToNat (fun _ : Fin m => false) + 0 = 0
    rw [bitsToNat_false m]

/-- `bitsToNat (Fin.append x y) = bitsToNat x * 2 ^ a + bitsToNat y`. -/
theorem bitsToNat_append : ∀ {m a : ℕ} (x : Fin m → Bool) (y : Fin a → Bool),
    bitsToNat (Fin.append x y) = bitsToNat x * 2 ^ a + bitsToNat y
  | m, 0, x, y => by
    have happ : Fin.append x y = x := funext fun i => by
      simpa using Fin.append_left x y i
    have hval : bitsToNat (Fin.append x y) = bitsToNat x := congrArg bitsToNat happ
    rw [hval, pow_zero, mul_one, bitsToNat, add_zero]
  | m, a + 1, x, y => by
    let xy : Fin ((m + a) + 1) → Bool := Fin.append (m := m) (n := a + 1) x y
    have hinit : Fin.init xy = Fin.append x (Fin.init y) := by
      funext i
      by_cases hi : i.val < m
      · have hi1 : i = Fin.castAdd a ⟨i.val, hi⟩ := Fin.ext rfl
        have hi2 : i.castSucc = Fin.castAdd (a + 1) ⟨i.val, hi⟩ := Fin.ext rfl
        change xy i.castSucc = Fin.append x (Fin.init y) i
        rw [show xy i.castSucc = Fin.append x y (Fin.castAdd (a + 1) ⟨i.val, hi⟩)
          from congrArg xy hi2, Fin.append_left]
        conv_rhs => rw [hi1]
        rw [Fin.append_left]
      · have hi1 : i = Fin.natAdd m ⟨i.val - m, by omega⟩ := Fin.ext (by simp; omega)
        have hi2 : i.castSucc = Fin.natAdd m (Fin.castSucc ⟨i.val - m, by omega⟩) :=
          Fin.ext (by simp; omega)
        change xy i.castSucc = Fin.append x (Fin.init y) i
        rw [show xy i.castSucc =
          Fin.append x y (Fin.natAdd m (Fin.castSucc ⟨i.val - m, by omega⟩))
          from congrArg xy hi2, Fin.append_right]
        conv_rhs => rw [hi1]
        rw [Fin.append_right, Fin.init_def]
    have hlast : xy (Fin.last (m + a)) = y (Fin.last a) := by
      have hfl : Fin.last (m + a) = Fin.natAdd m (Fin.last a) := Fin.ext rfl
      rw [show xy (Fin.last (m + a)) = Fin.append x y (Fin.natAdd m (Fin.last a))
        from congrArg xy hfl, Fin.append_right]
    change 2 * bitsToNat (Fin.init xy) + (if xy (Fin.last (m + a)) then 1 else 0) =
      bitsToNat x * 2 ^ (a + 1) + (2 * bitsToNat (Fin.init y) + if y (Fin.last a) then 1 else 0)
    rw [hinit, hlast, bitsToNat_append x (Fin.init y), pow_succ]
    ring

/-- Compatibility of `bitsEquivFin` with `Fin.append` and `finProdFinEquiv`. -/
theorem bitsEquivFin_append {m a : ℕ} (x : Fin m → Bool) (y : Fin a → Bool) :
    (bitsEquivFin (m + a) (Fin.append x y)).val =
      (finProdFinEquiv (bitsEquivFin m x, bitsEquivFin a y)).val := by
  have hfp : ∀ p : Fin (2 ^ m) × Fin (2 ^ a), (finProdFinEquiv p).val = p.1.val * 2 ^ a + p.2.val :=
    fun p => by simp [finProdFinEquiv, mul_comm, add_comm]
  rw [hfp]
  exact bitsToNat_append x y

/-- `bitsEquivFin 1` maps `b` to `0` if `b 0 = false` and `1` if `b 0 = true`. -/
theorem bitsEquivFin_one (b : Fin 1 → Bool) :
    (bitsEquivFin 1 b).val = if b 0 then 1 else 0 := by
  simp [bitsEquivFin, bitsToNat]

/-! ### Clifford-cyclotomic gate set `𝒢_n` on `Cslib.Quantum.Gate` (Section 1.1) -/

/-- The Hadamard gate `H ∈ 𝒢_n` (`Cslib.Quantum.Gate.hadamard`). -/
noncomputable abbrev gateH : Gate 1 := Gate.hadamard

/-- The phase gate `S = diag(1, i) ∈ 𝒢_n` (Section 1.1, line 146). -/
noncomputable def gateS : Gate 1 :=
  ⟨Matrix.of fun y x => if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    have hsum : ∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.I else 1) else 0) *
        star (if x 0 = z 0 then (if z 0 then Complex.I else 1) else 0) =
        ∑ b : Bool,
        (if y 0 = b then (if b then Complex.I else 1) else 0) *
        star (if x 0 = b then (if b then Complex.I else 1) else 0) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ => rfl
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [hsum, Fintype.sum_bool]
    have hyx : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hyx rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [RCLike.star_def]⟩

/-- Entry formula for `gateS`. -/
theorem gateS_apply (y x : Fin 1 → Bool) :
    (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by
  simp [gateS]

/-- The controlled-NOT gate `CX ∈ 𝒢_n` (`Cslib.Quantum.Gate.cnot`). -/
noncomputable abbrev gateCX : Gate 2 := Gate.cnot

/-- The `z`-rotation gate `T_n = diag(1, ζ_n) ∈ 𝒢_n` of order `n` (Section 1.1, line 162). -/
noncomputable def gateT (n : ℕ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (if x 0 then (if n = 0 then 1 else zeta n) else 1) else 0, by
    have hzz : (if n = 0 then (1 : ℂ) else zeta n) *
        star (if n = 0 then (1 : ℂ) else zeta n) = 1 := by
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        rw [conj_zeta_eq_inv hn, mul_inv_cancel₀ (zeta_ne_zero n)]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    have hsum : ∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then (if n = 0 then 1 else zeta n) else 1) else 0) *
        star (if x 0 = z 0 then
          (if z 0 then (if n = 0 then 1 else zeta n) else 1) else 0) =
        ∑ b : Bool,
        (if y 0 = b then (if b then (if n = 0 then 1 else zeta n) else 1) else 0) *
        star (if x 0 = b then
          (if b then (if n = 0 then 1 else zeta n) else 1) else 0) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ => rfl
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [hsum, Fintype.sum_bool]
    have hyx : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hyx rfl rfl]
    cases y 0 <;> cases x 0
    · simp
    · simp
    · simp
    · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero]
      exact hzz⟩

/-- Entry formula for `gateT n` when `n ≠ 0`. -/
theorem gateT_apply {n : ℕ} (hn : n ≠ 0) (y x : Fin 1 → Bool) :
    (gateT n : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then zeta n else 1) else 0 := by
  simp [gateT, hn]

/-- `gateT 8 = Cslib.Quantum.Gate.phaseT`. -/
theorem gateT_eight_eq_phaseT : gateT 8 = Gate.phaseT := by
  apply Subtype.ext
  ext y x
  rw [gateT_apply (by norm_num), Gate.phaseT_apply]
  have h : zeta 8 = Complex.exp (Complex.I * (Real.pi / 4)) := by
    rw [← pow_one (zeta 8), zeta_pow_eq_exp]; congr 1; push_cast; ring
  rw [h]

/-- Entry formula for `(gateT n ^ r : Matrix _ _ ℂ)` when `n ≠ 0`. -/
theorem gateT_pow_apply {n : ℕ} (hn : n ≠ 0) (r : ℕ) (y x : Fin 1 → Bool) :
    ((gateT n ^ r : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then zeta n ^ r else 1) else 0 := by
  induction r generalizing y x with
  | zero =>
    have hyx : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    simp [Matrix.one_apply, hyx]
  | succ r ih =>
    rw [pow_succ, Submonoid.coe_mul, Matrix.mul_apply]
    have hsum := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
      (fun z => ((gateT n ^ r : Gate 1) : Matrix _ _ ℂ) y z * (gateT n : Matrix _ _ ℂ) z x)
      (fun b => (if y 0 = b then (if b then zeta n ^ r else 1) else 0) *
        (if b = x 0 then (if x 0 then zeta n else 1) else 0))
      (fun z => by rw [ih y z, gateT_apply hn z x]; rfl)
    rw [hsum, Fintype.sum_bool]
    cases y 0 <;> cases x 0 <;> simp [pow_succ]

/-- `gateT (d * k) ^ k = gateT d` for `d ≠ 0` and `k ≠ 0`. -/
theorem gateT_mul_pow {d k : ℕ} (hd : d ≠ 0) (hk : k ≠ 0) :
    gateT (d * k) ^ k = gateT d := by
  apply Subtype.ext
  ext y x
  rw [gateT_pow_apply (mul_ne_zero hd hk) k y x, gateT_apply hd y x, zeta_mul_pow_right hk]

/-- The Clifford-cyclotomic gate set `𝒢_n = {H, S, CX, T_n}` (Section 1.1, lines 138–166). -/
@[expose] noncomputable def cliffordCyclotomicGateSet (n : ℕ) : Set (Σ k, Gate k) :=
  {⟨1, gateH⟩, ⟨1, gateS⟩, ⟨2, gateCX⟩, ⟨1, gateT n⟩}

/-! ### Exact circuit representation with ancillas -/

/-- The `2^N × 2^N` matrix of an `N`-qubit `Cslib.Quantum.Circuit` indexed by `Fin (2 ^ N)` via
`bitsEquivFin N`. -/
@[expose] noncomputable def circuitMatFin {N : ℕ} (C : Circuit N) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  Matrix.reindex (bitsEquivFin N) (bitsEquivFin N) (C.matrix : Matrix (Fin N → Bool) _ ℂ)

/-- Entrywise formula for `circuitMatFin C`. -/
theorem circuitMatFin_apply {N : ℕ} (C : Circuit N) (i j : Fin (2 ^ N)) :
    circuitMatFin C i j =
      (C.matrix : Matrix (Fin N → Bool) _ ℂ) ((bitsEquivFin N).symm i) ((bitsEquivFin N).symm j) :=
  rfl

/-- The first standard basis vector `e_0 ∈ ℂ^d` (for `d ≥ 1`). -/
def basisZeroVec (d : ℕ) : Fin d → ℂ := fun i => if i.val = 0 then 1 else 0

/-- An `(m + a)`-qubit circuit `C` over `𝒢_n` **exactly represents** a `2^m × 2^m` matrix `U`
using `a` ancillas initialized in `|0⟩^{⊗ a}` iff `C` uses only gates from `𝒢_n` and
`C (u ⊗ e_0) = (U u) ⊗ e_0` for every `u ∈ ℂ^{2^m}` (Section 6, lines 824–835). -/
def ExactRepWithAncillas (n m a : ℕ) (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (C : Circuit (m + a)) : Prop :=
  C.IsOver (cliffordCyclotomicGateSet n) ∧
  ∀ u : Fin (2 ^ m) → ℂ,
    (Matrix.reindex (finCongr (pow_add 2 m a)) (finCongr (pow_add 2 m a)) (circuitMatFin C)) *ᵥ
        vecKron u (basisZeroVec (2 ^ a)) =
      vecKron (U *ᵥ u) (basisZeroVec (2 ^ a))

/-- `U` can be exactly represented by an `m`-qubit circuit over `𝒢_n` using `a` ancillas. -/
@[expose] def HasExactRepWithAncillas (n m a : ℕ)
    (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : Prop :=
  ∃ C : Circuit (m + a), ExactRepWithAncillas n m a U C

/-- `U` can be exactly represented by an `m`-qubit circuit over `𝒢_n` (with some number of
ancillas). -/
@[expose] def HasExactRep (n m : ℕ) (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : Prop :=
  ∃ a : ℕ, HasExactRepWithAncillas n m a U

/-- Entrywise characterization of `ExactRepWithAncillas`: `C` acts on `|x, 0^a⟩` as
`∑ y, U(y, x) |y, 0^a⟩`. -/
theorem exactRepWithAncillas_iff_entries {n m a : ℕ}
    {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} {C : Circuit (m + a)} :
    ExactRepWithAncillas n m a U C ↔
      C.IsOver (cliffordCyclotomicGateSet n) ∧
      ∀ (y x : Fin m → Bool) (z : Fin a → Bool),
        (C.matrix : Matrix (Fin (m + a) → Bool) (Fin (m + a) → Bool) ℂ)
            (Fin.append y z) (Fin.append x (fun _ => false)) =
          if z = fun _ => false then U (bitsEquivFin m y) (bitsEquivFin m x) else 0 := by
  have hidx : ∀ (y : Fin m → Bool) (z : Fin a → Bool),
      finProdFinEquiv (bitsEquivFin m y, bitsEquivFin a z) =
      finCongr (pow_add 2 m a) (bitsEquivFin (m + a) (Fin.append y z)) := by
    intro y z
    ext
    exact (bitsEquivFin_append y z).symm
  have hzero_iff : ∀ z : Fin a → Bool,
      (bitsEquivFin a z).val = 0 ↔ z = fun _ => false := by
    intro z
    constructor
    · intro h0
      apply (bitsEquivFin a).injective
      ext
      simpa [bitsEquivFin, bitsToNat_false] using h0
    · rintro rfl
      simp [bitsEquivFin, bitsToNat_false]
  constructor
  · rintro ⟨hover, hvec⟩
    refine ⟨hover, fun y x z => ?_⟩
    let u : Fin (2 ^ m) → ℂ := fun i => if i = bitsEquivFin m x then 1 else 0
    have hact := congrFun (hvec u) (finProdFinEquiv (bitsEquivFin m y, bitsEquivFin a z))
    have hlhs : ((Matrix.reindex (finCongr (pow_add 2 m a)) (finCongr (pow_add 2 m a))
          (circuitMatFin C)) *ᵥ vecKron u (basisZeroVec (2 ^ a)))
          (finProdFinEquiv (bitsEquivFin m y, bitsEquivFin a z)) =
        (C.matrix : Matrix (Fin (m + a) → Bool) (Fin (m + a) → Bool) ℂ)
          (Fin.append y z) (Fin.append x (fun _ => false)) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single
          (finProdFinEquiv (bitsEquivFin m x, bitsEquivFin a (fun _ => false)))]
      · have h1 := hidx y z
        have h2 := hidx x (fun _ => false)
        have h0 : (bitsEquivFin a (fun _ => false)).val = 0 := (hzero_iff _).mpr rfl
        rw [vecKron_apply, Equiv.symm_apply_apply]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, circuitMatFin,
          basisZeroVec, u, h0, ↓reduceIte, mul_one, h1, h2, Equiv.symm_apply_apply]
      · intro k _ hk
        set p := finProdFinEquiv.symm k
        have hne : p.1 ≠ bitsEquivFin m x ∨ p.2 ≠ bitsEquivFin a (fun _ => false) := by
          by_contra hall
          push Not at hall
          apply hk
          rw [← finProdFinEquiv.apply_symm_apply k]
          exact congrArg finProdFinEquiv (Prod.ext hall.1 hall.2)
        rw [vecKron_apply]
        rcases hne with h1 | h2
        · change _ * (u p.1 * basisZeroVec (2 ^ a) p.2) = 0
          simp [u, h1]
        · have hnz : p.2.val ≠ 0 := fun hz => h2 (Fin.ext (by
            simpa [bitsEquivFin, bitsToNat_false] using hz))
          change _ * (u p.1 * basisZeroVec (2 ^ a) p.2) = 0
          simp [basisZeroVec, hnz]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : vecKron (U *ᵥ u) (basisZeroVec (2 ^ a))
          (finProdFinEquiv (bitsEquivFin m y, bitsEquivFin a z)) =
        if z = fun _ => false then U (bitsEquivFin m y) (bitsEquivFin m x) else 0 := by
      simp only [vecKron_apply, Equiv.symm_apply_apply, basisZeroVec, Matrix.mulVec, dotProduct, u]
      rw [Finset.sum_eq_single (bitsEquivFin m x)]
      · simp only [↓reduceIte, mul_one, mul_ite, mul_zero]
        rw [if_congr (hzero_iff z) rfl rfl]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hlhs, ← hrhs]
    exact hact
  · rintro ⟨hover, hent⟩
    refine ⟨hover, fun u => ?_⟩
    ext idx
    set p := finProdFinEquiv.symm idx
    set y := (bitsEquivFin m).symm p.1
    set z := (bitsEquivFin a).symm p.2
    have hp : idx = finProdFinEquiv (bitsEquivFin m y, bitsEquivFin a z) := by
      rw [show bitsEquivFin m y = p.1 from (bitsEquivFin m).apply_symm_apply p.1,
        show bitsEquivFin a z = p.2 from (bitsEquivFin a).apply_symm_apply p.2]
      exact (finProdFinEquiv.apply_symm_apply idx).symm
    rw [hp]
    simp only [Matrix.mulVec, dotProduct, vecKron_apply, Equiv.symm_apply_apply, basisZeroVec]
    rw [Fintype.sum_equiv finProdFinEquiv.symm
      (fun k => (Matrix.reindex (finCongr (pow_add 2 m a)) (finCongr (pow_add 2 m a))
          (circuitMatFin C)) (finProdFinEquiv (bitsEquivFin m y, bitsEquivFin a z)) k *
        (u (finProdFinEquiv.symm k).1 *
          if (finProdFinEquiv.symm k).2.val = 0 then 1 else 0))
      (fun q => (Matrix.reindex (finCongr (pow_add 2 m a)) (finCongr (pow_add 2 m a))
          (circuitMatFin C)) (finProdFinEquiv (bitsEquivFin m y, bitsEquivFin a z))
          (finProdFinEquiv q) *
        (u q.1 * if q.2.val = 0 then 1 else 0))
      (fun k => by rw [finProdFinEquiv.apply_symm_apply])]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin (2 ^ m),
        (∑ j : Fin (2 ^ a),
          (Matrix.reindex (finCongr (pow_add 2 m a)) (finCongr (pow_add 2 m a))
            (circuitMatFin C)) (finProdFinEquiv (bitsEquivFin m y, bitsEquivFin a z))
            (finProdFinEquiv (i, j)) *
          (u i * if j.val = 0 then 1 else 0)) =
        (if z = fun _ => false then U (bitsEquivFin m y) i else 0) * u i := by
      intro i
      rw [Finset.sum_eq_single (bitsEquivFin a (fun _ => false))]
      · have h0 : (bitsEquivFin a (fun _ => false)).val = 0 := (hzero_iff _).mpr rfl
        have hi : i = bitsEquivFin m ((bitsEquivFin m).symm i) :=
          ((bitsEquivFin m).apply_symm_apply i).symm
        conv_lhs => rw [hi]
        rw [hidx y z, hidx ((bitsEquivFin m).symm i) (fun _ => false)]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, circuitMatFin,
          Equiv.symm_apply_apply, h0, ↓reduceIte, mul_one]
        rw [hent y ((bitsEquivFin m).symm i) z, ← hi]
      · intro j _ hj
        have hnz : j.val ≠ 0 := fun h0 => hj (Fin.ext (by
          simpa [bitsEquivFin, bitsToNat_false] using h0))
        simp [hnz]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    by_cases hz : z = fun _ => false
    · have h0 : (bitsEquivFin a z).val = 0 := (hzero_iff z).mpr hz
      rw [h0]
      simp [hz]
    · have hnz : (bitsEquivFin a z).val ≠ 0 := mt (hzero_iff z).mp hz
      simp [hz, hnz]

/-- Ancilla-free specialization (`a = 0`): `C` represents `U` with `0` ancillas iff
`C.IsOver (cliffordCyclotomicGateSet n)` and `circuitMatFin C = U`. -/
theorem exactRepWithAncillas_zero_iff {n m : ℕ}
    {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} {C : Circuit m} :
    ExactRepWithAncillas n m 0 U C ↔
      C.IsOver (cliffordCyclotomicGateSet n) ∧ circuitMatFin C = U := by
  rw [exactRepWithAncillas_iff_entries]
  have happ : ∀ b : Fin m → Bool, Fin.append b (fun _ : Fin 0 => false) = b := fun b =>
    funext fun idx => by simpa using Fin.append_left b (fun _ : Fin 0 => false) idx
  constructor
  · rintro ⟨hover, hent⟩
    refine ⟨hover, ?_⟩
    ext i j
    have h := hent ((bitsEquivFin m).symm i) ((bitsEquivFin m).symm j) (fun _ => false)
    rw [happ, happ] at h
    simpa [circuitMatFin] using h
  · rintro ⟨hover, hmat⟩
    refine ⟨hover, fun y x z => ?_⟩
    have hz : z = fun _ => false := funext fun k => k.elim0
    rw [hz]
    simp only [↓reduceIte]
    rw [happ y, happ x, ← hmat]
    simp [circuitMatFin]

/-! ### Soundness, composition, ancilla padding, gate-set inclusion, and catalytic lifting -/

/-- Every placed gate in `𝒢_n` (`8 ∣ n`, `n ≠ 0`) has matrix entries in `ℛ_n`. -/
theorem placedGate_entries_mem_ringR {n N : ℕ} (h8 : 8 ∣ n) (hn : n ≠ 0)
    {g : PlacedGate N} (hg : ⟨g.arity, g.gate⟩ ∈ cliffordCyclotomicGateSet n)
    (y x : Fin N → Bool) :
    (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x ∈ ringR n := by
  rcases g with ⟨arity, gate, wires⟩
  rw [PlacedGate.matrix_apply]
  split_ifs
  · rcases hg with h | h | h | h
    · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
      rw [eq_of_heq hgate, Gate.hadamard_apply]
      split_ifs
      · exact mul_mem (neg_mem (one_mem _)) (inv_sqrt_two_mem_ringR_of_eight_dvd h8 hn)
      · exact mul_mem (one_mem _) (inv_sqrt_two_mem_ringR_of_eight_dvd h8 hn)
    · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
      rw [eq_of_heq hgate, gateS_apply]
      split_ifs
      · exact I_mem_ringR_of_eight_dvd h8 hn
      · exact one_mem _
      · exact zero_mem _
    · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
      rw [eq_of_heq hgate, Gate.cnot_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
      rw [eq_of_heq hgate, gateT_apply hn]
      split_ifs
      · exact zeta_mem_ringR n
      · exact one_mem _
      · exact zero_mem _
  · exact zero_mem _

/-- Every circuit over `𝒢_n` (`8 ∣ n`, `n ≠ 0`) has matrix entries in `ℛ_n` (Section 2.1,
lines 299–301). -/
theorem circuit_entries_mem_ringR {n N : ℕ} (h8 : 8 ∣ n) (hn : n ≠ 0)
    {C : Circuit N} (hC : C.IsOver (cliffordCyclotomicGateSet n))
    (y x : Fin N → Bool) :
    (C.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x ∈ ringR n := by
  induction C generalizing y x with
  | nil =>
    simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    split_ifs <;> [exact one_mem _; exact zero_mem _]
  | cons g C ih =>
    have hg : ⟨g.arity, g.gate⟩ ∈ cliffordCyclotomicGateSet n := hC g List.mem_cons_self
    have hC' : Circuit.IsOver (cliffordCyclotomicGateSet n) C := fun g' hg' =>
      hC g' (List.mem_cons_of_mem g hg')
    simp only [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    exact sum_mem fun z _ => mul_mem (ih hC' y z) (placedGate_entries_mem_ringR h8 hn hg z x)

/-- Soundness: if `8 ∣ n`, `n ≠ 0`, and `U` is exactly represented by an `m`-qubit circuit over
`𝒢_n` (with any number of ancillas), then `U ∈ U_{2^m}(ℛ_n)`. -/
theorem exactRep_mem_unitaryMatrices {n m : ℕ} (h8 : 8 ∣ n) (hn : n ≠ 0)
    {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hU : HasExactRep n m U) :
    U ∈ unitaryMatrices (ringR n) (2 ^ m) := by
  rcases hU with ⟨a, C, hrep⟩
  rcases exactRepWithAncillas_iff_entries.mp hrep with ⟨hover, hent⟩
  rw [mem_unitaryMatrices_iff]
  refine ⟨?_, ?_⟩
  · -- `U` is unitary because `C.matrix` is unitary and maps `|x, 0^a⟩` to `(U |x⟩) ⊗ |0^a⟩`.
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have hCunit : (C.matrix : Matrix (Fin (m + a) → Bool) (Fin (m + a) → Bool) ℂ)ᴴ *
        (C.matrix : Matrix (Fin (m + a) → Bool) (Fin (m + a) → Bool) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C.matrix.2
    have hcol := congrFun (congrFun hCunit
      (Fin.append ((bitsEquivFin m).symm i) (fun _ => false)))
      (Fin.append ((bitsEquivFin m).symm j) (fun _ => false))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hcol
    -- Split sum over `Fin (m + a) → Bool` into `(Fin m → Bool) × (Fin a → Bool)`.
    let split : (Fin m → Bool) × (Fin a → Bool) ≃ (Fin (m + a) → Bool) :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun f => (fun k => f (Fin.castAdd a k), fun k => f (Fin.natAdd m k))
        left_inv := fun p => Prod.ext
          (funext fun k => Fin.append_left p.1 p.2 k)
          (funext fun k => Fin.append_right p.1 p.2 k)
        right_inv := fun f => by
          funext idx
          dsimp only
          by_cases h : idx.val < m
          · have hidx : idx = Fin.castAdd a ⟨idx.val, h⟩ := Fin.ext rfl
            conv_lhs => rw [hidx]
            rw [Fin.append_left, ← hidx]
          · have hidx : idx = Fin.natAdd m ⟨idx.val - m, by omega⟩ :=
              Fin.ext (by change idx.val = m + (idx.val - m); omega)
            conv_lhs => rw [hidx]
            rw [Fin.append_right, ← hidx] }
    rw [← Fintype.sum_equiv split _ _ (fun _ => rfl), Fintype.sum_prod_type] at hcol
    have hzero_term : ∀ y : Fin m → Bool,
        (∑ z : Fin a → Bool,
          star ((C.matrix : Matrix (Fin (m + a) → Bool) (Fin (m + a) → Bool) ℂ) (Fin.append y z)
            (Fin.append ((bitsEquivFin m).symm i) (fun _ => false))) *
          (C.matrix : Matrix (Fin (m + a) → Bool) (Fin (m + a) → Bool) ℂ) (Fin.append y z)
            (Fin.append ((bitsEquivFin m).symm j) (fun _ => false))) =
        star (U (bitsEquivFin m y) i) * U (bitsEquivFin m y) j := by
      intro y
      rw [Finset.sum_eq_single (fun _ => false)]
      · rw [hent y ((bitsEquivFin m).symm i) _, hent y ((bitsEquivFin m).symm j) _]
        simp
      · intro z _ hz
        rw [hent y ((bitsEquivFin m).symm i) z]
        simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [split, Equiv.coe_fn_mk, hzero_term] at hcol
    have hsum_eq : ∑ y : Fin m → Bool, star (U (bitsEquivFin m y) i) * U (bitsEquivFin m y) j =
        ∑ k : Fin (2 ^ m), star (U k i) * U k j :=
      Fintype.sum_equiv (bitsEquivFin m) _ _ fun _ => rfl
    rw [hsum_eq] at hcol
    have hij_iff : (Fin.append ((bitsEquivFin m).symm i) (fun _ : Fin a => false) =
        Fin.append ((bitsEquivFin m).symm j) (fun _ : Fin a => false)) ↔ i = j := by
      constructor
      · intro h
        apply (bitsEquivFin m).symm.injective
        funext k
        have hk := congrFun h (Fin.castAdd a k)
        simpa [Fin.append, Fin.addCases] using hk
      · rintro rfl; rfl
    rw [if_congr hij_iff rfl rfl] at hcol
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hcol
  · intro i j
    have h := hent ((bitsEquivFin m).symm i) ((bitsEquivFin m).symm j) (fun _ => false)
    simp only [↓reduceIte, Equiv.apply_symm_apply] at h
    rw [← h]
    exact circuit_entries_mem_ringR h8 hn hover _ _

/-- Identity matrix `1` is represented by the empty circuit `[]` with any number of ancillas. -/
theorem exactRepWithAncillas_one (n m a : ℕ) :
    ExactRepWithAncillas n m a 1 ([] : Circuit (m + a)) := by
  refine ⟨fun g hg => absurd hg (List.not_mem_nil), fun u => ?_⟩
  ext idx
  simp [circuitMatFin]

/-- Composition of circuits reusing the same `a` clean ancillas: if `C₁` represents `U₁` and
`C₂` represents `U₂` with `a` ancillas, then `C₁ ++ C₂` represents `U₂ * U₁` with `a` ancillas. -/
theorem exactRepWithAncillas_mul {n m a : ℕ}
    {U₁ U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} {C₁ C₂ : Circuit (m + a)}
    (h₁ : ExactRepWithAncillas n m a U₁ C₁) (h₂ : ExactRepWithAncillas n m a U₂ C₂) :
    ExactRepWithAncillas n m a (U₂ * U₁) (C₁ ++ C₂) := by
  refine ⟨fun g hg => ?_, fun u => ?_⟩
  · rcases List.mem_append.mp hg with hg₁ | hg₂
    · exact h₁.1 g hg₁
    · exact h₂.1 g hg₂
  · have hmat : Matrix.reindex (finCongr (pow_add 2 m a)) (finCongr (pow_add 2 m a))
        (circuitMatFin (C₁ ++ C₂)) =
      Matrix.reindex (finCongr (pow_add 2 m a)) (finCongr (pow_add 2 m a)) (circuitMatFin C₂) *
      Matrix.reindex (finCongr (pow_add 2 m a)) (finCongr (pow_add 2 m a)) (circuitMatFin C₁) := by
      simp only [circuitMatFin, Circuit.matrix_append, Submonoid.coe_mul, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv]
    rw [hmat, ← Matrix.mulVec_mulVec, h₁.2 u, h₂.2 (U₁ *ᵥ u), Matrix.mulVec_mulVec]

/-- Composition of `HasExactRepWithAncillas` with the same ancilla count `a`. -/
theorem hasExactRepWithAncillas_mul {n m a : ℕ}
    {U₁ U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (h₁ : HasExactRepWithAncillas n m a U₁) (h₂ : HasExactRepWithAncillas n m a U₂) :
    HasExactRepWithAncillas n m a (U₂ * U₁) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  rcases h₂ with ⟨C₂, hC₂⟩
  exact ⟨C₁ ++ C₂, exactRepWithAncillas_mul hC₁ hC₂⟩

/-- Ancilla monotonicity: if `a ≤ b` and `U` is represented with `a` ancillas, then `U` is
represented with `b` ancillas. -/
theorem hasExactRepWithAncillas_mono {n m a b : ℕ} (hab : a ≤ b)
    {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (h : HasExactRepWithAncillas n m a U) :
    HasExactRepWithAncillas n m b U := by
  rcases h with ⟨C, hC⟩
  rcases exactRepWithAncillas_iff_entries.mp hC with ⟨hover, hent⟩
  let e : Fin (m + a) ↪ Fin (m + b) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩
  refine ⟨Circuit.mapWires e C, exactRepWithAncillas_iff_entries.mpr ⟨?_, ?_⟩⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hover g₀ hg₀
  · intro y x z
    rw [Circuit.matrix_mapWires]
    have hcomp_false : (Fin.append x (fun _ : Fin b => false)) ∘ e =
        Fin.append x (fun _ : Fin a => false) := by
      funext i
      by_cases hi : i.val < m
      · have hi1 : e i = Fin.castAdd b ⟨i.val, hi⟩ := Fin.ext rfl
        have hi2 : i = Fin.castAdd a ⟨i.val, hi⟩ := Fin.ext rfl
        rw [Function.comp_apply, hi1, Fin.append_left]
        conv_rhs => rw [hi2]
        rw [Fin.append_left]
      · have hi1 : e i = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
          Fin.ext (by change i.val = m + (i.val - m); omega)
        have hi2 : i = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
          Fin.ext (by change i.val = m + (i.val - m); omega)
        rw [Function.comp_apply, hi1, Fin.append_right]
        conv_rhs => rw [hi2]
        rw [Fin.append_right]
    have hcomp_yz : (Fin.append y z) ∘ e =
        Fin.append y (fun k : Fin a => z ⟨k.val, by omega⟩) := by
      funext i
      by_cases hi : i.val < m
      · have hi1 : e i = Fin.castAdd b ⟨i.val, hi⟩ := Fin.ext rfl
        have hi2 : i = Fin.castAdd a ⟨i.val, hi⟩ := Fin.ext rfl
        rw [Function.comp_apply, hi1, Fin.append_left]
        conv_rhs => rw [hi2]
        rw [Fin.append_left]
      · have hi1 : e i = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
          Fin.ext (by change i.val = m + (i.val - m); omega)
        have hi2 : i = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
          Fin.ext (by change i.val = m + (i.val - m); omega)
        rw [Function.comp_apply, hi1, Fin.append_right]
        conv_rhs => rw [hi2]
        rw [Fin.append_right]
    rw [hcomp_false, hcomp_yz]
    have hagree : AgreeOff e (Fin.append y z) (Fin.append x (fun _ : Fin b => false)) ↔
        ∀ k : Fin b, a ≤ k.val → z k = false := by
      constructor
      · intro hag k hk
        have hnot : ∀ i : Fin (m + a), e i ≠ Fin.natAdd m k := fun i hi => by
          have hv : i.val = m + k.val := congrArg Fin.val hi
          omega
        have := hag (Fin.natAdd m k) hnot
        simpa [Fin.append_right] using this
      · intro hz j hj
        have hge : m + a ≤ j.val := by
          by_contra hlt
          exact hj ⟨j.val, by omega⟩ (Fin.ext rfl)
        have hj' : j = Fin.natAdd m ⟨j.val - m, by omega⟩ :=
          Fin.ext (by change j.val = m + (j.val - m); omega)
        have hsub_ge : a ≤ (⟨j.val - m, by omega⟩ : Fin b).val := by simp; omega
        rw [hj', Fin.append_right, Fin.append_right]
        exact hz ⟨j.val - m, by omega⟩ hsub_ge
    by_cases hz_all : z = fun _ => false
    · subst hz_all
      have hag : AgreeOff e (Fin.append y (fun _ => false))
          (Fin.append x (fun _ => false)) := hagree.mpr fun _ _ => rfl
      simp only [hag, ↓reduceIte]
      simpa using hent y x (fun _ => false)
    · simp only [hz_all, ↓reduceIte]
      split_ifs with hag
      · have hsub_ne : (fun k : Fin a => z ⟨k.val, by omega⟩) ≠ fun _ => false := by
          intro hsub
          apply hz_all
          funext k
          by_cases hk : k.val < a
          · exact congrFun hsub ⟨k.val, hk⟩
          · exact hagree.mp hag k (by omega)
        rw [hent y x _]
        simp [hsub_ne]
      · rfl

/-- Gate-set inclusion: if `d ∣ n`, `n ≠ 0`, and `U` is represented over `𝒢_d` with `a` ancillas,
then `U` is represented over `𝒢_n` with `a` ancillas. -/
theorem hasExactRepWithAncillas_of_dvd {d n m a : ℕ} (hdn : d ∣ n) (hn : n ≠ 0)
    {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (h : HasExactRepWithAncillas d m a U) :
    HasExactRepWithAncillas n m a U := by
  classical
  rcases hdn with ⟨k, rfl⟩
  have hd : d ≠ 0 := left_ne_zero_of_mul hn
  have hk : k ≠ 0 := right_ne_zero_of_mul hn
  rcases h with ⟨C, hC⟩
  have hexpand : ∀ (L : Circuit (m + a)), Circuit.IsOver (cliffordCyclotomicGateSet d) L →
      ∃ L' : Circuit (m + a), Circuit.IsOver (cliffordCyclotomicGateSet (d * k)) L' ∧
        L'.matrix = L.matrix := by
    intro L hL
    induction L with
    | nil => exact ⟨[], fun g hg => absurd hg List.not_mem_nil, rfl⟩
    | cons g L ih =>
      rcases ih (fun g' hg' => hL g' (List.mem_cons_of_mem g hg')) with ⟨L', hL'_over, hL'_mat⟩
      have hg := hL g List.mem_cons_self
      have hg_rep : ∃ G : Circuit (m + a), Circuit.IsOver (cliffordCyclotomicGateSet (d * k)) G ∧
          G.matrix = g.matrix := by
        rcases g with ⟨arity, gate, wires⟩
        rcases hg with h | h | h | h
        · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
          have hgate' : gate = gateH := eq_of_heq hgate
          subst hgate'
          exact ⟨[⟨1, gateH, wires⟩], fun g' hg' => by
              rw [List.mem_singleton.mp hg']; exact Or.inl rfl, by simp⟩
        · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
          have hgate' : gate = gateS := eq_of_heq hgate
          subst hgate'
          exact ⟨[⟨1, gateS, wires⟩], fun g' hg' => by
              rw [List.mem_singleton.mp hg']; exact Or.inr (Or.inl rfl), by simp⟩
        · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
          have hgate' : gate = gateCX := eq_of_heq hgate
          subst hgate'
          exact ⟨[⟨2, gateCX, wires⟩], fun g' hg' => by
              rw [List.mem_singleton.mp hg']; exact Or.inr (Or.inr (Or.inl rfl)), by simp⟩
        · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
          have hgate' : gate = gateT d := eq_of_heq hgate
          subst hgate'
          refine ⟨List.replicate k ⟨1, gateT (d * k), wires⟩, ?_, ?_⟩
          · intro g' hg'
            rw [(List.mem_replicate.mp hg').2]
            exact Or.inr (Or.inr (Or.inr rfl))
          · have hrep_mat : ∀ r : ℕ, Circuit.matrix (List.replicate r
                (⟨1, gateT (d * k), wires⟩ : PlacedGate (m + a))) =
                place wires (gateT (d * k) ^ r) := by
              intro r
              induction r with
              | zero => simp
              | succ r ihr =>
                rw [List.replicate_succ, Circuit.matrix_cons, ihr, PlacedGate.matrix,
                  ← map_mul, pow_succ]
            rw [hrep_mat k, gateT_mul_pow hd hk]
            rfl
      rcases hg_rep with ⟨G, hG_over, hG_mat⟩
      refine ⟨G ++ L', fun g' hg' => ?_, ?_⟩
      · rcases List.mem_append.mp hg' with h1 | h2
        · exact hG_over g' h1
        · exact hL'_over g' h2
      · rw [Circuit.matrix_append, hL'_mat, hG_mat, Circuit.matrix_cons]
  rcases hexpand C hC.1 with ⟨C', hC'_over, hC'_mat⟩
  refine ⟨C', exactRepWithAncillas_iff_entries.mpr ⟨hC'_over, ?_⟩⟩
  rw [hC'_mat]
  exact (exactRepWithAncillas_iff_entries.mp hC).2

/-- Catalytic circuit-lifting lemma (used in `thm:sixteenth`, `cor:16catemb`, `thm:24th`, and
`cor:24catemb`): if `V` is a `2^m × 2^m` matrix, `W` is a `2^(m+1) × 2^(m+1)` matrix satisfying
`W (u ⊗ c) = (V u) ⊗ c` for the catalyst `c = (1/√2)[1, ζ_n]ᵀ = T_n H |0⟩`, and `W` is exactly
represented over `𝒢_n` (`n ≠ 0`) with `a` ancillas, then `V` is exactly represented over `𝒢_n`
with `a + 1` ancillas. -/
theorem exactRep_of_catalytic {n m a : ℕ} (hn : n ≠ 0)
    {V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    {W : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ}
    (hc : ∀ u : Fin (2 ^ m) → ℂ,
      (Matrix.reindex (finCongr (pow_succ 2 m)) (finCongr (pow_succ 2 m)) W) *ᵥ
        vecKron u (fun i : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta n) =
      vecKron (V *ᵥ u)
        (fun i : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta n))
    (hW : HasExactRepWithAncillas n (m + 1) a W) :
    HasExactRepWithAncillas n m (a + 1) V := by
  rcases hW with ⟨C, hC⟩
  -- Reindex `C : Circuit ((m + 1) + a)` to `Circuit (m + (a + 1))` by mapping qubit `m` to
  -- the first ancilla qubit `m` (same wire index!) and ancillas `m+1..m+a` to `m+1..m+a`.
  have hdim : (m + 1) + a = m + (a + 1) := by omega
  let eC : Fin ((m + 1) + a) ↪ Fin (m + (a + 1)) := (finCongr hdim).toEmbedding
  let C' : Circuit (m + (a + 1)) := Circuit.mapWires eC C
  -- Single-qubit wire embedding selecting the catalyst ancilla wire `m : Fin (m + (a + 1))`.
  let wCat : Fin 1 ↪ Fin (m + (a + 1)) :=
    ⟨fun _ => ⟨m, by omega⟩, fun i j _ => Fin.ext (by omega)⟩
  let prepH : PlacedGate (m + (a + 1)) := ⟨1, gateH, wCat⟩
  let prepT : PlacedGate (m + (a + 1)) := ⟨1, gateT n, wCat⟩
  -- Inverse `T_n† = T_n^(n - 1)` on wire `wCat`.
  let unprepT : Circuit (m + (a + 1)) := List.replicate (n - 1) prepT
  let D : Circuit (m + (a + 1)) := [prepH, prepT] ++ C' ++ unprepT ++ [prepH]
  have hD_over : Circuit.IsOver (cliffordCyclotomicGateSet n) D := by
    intro g hg
    simp only [D, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (((h | h) | hC') | hrep) | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr (Or.inr (Or.inr rfl))
    · rcases List.mem_map.mp hC' with ⟨g₀, hg₀, rfl⟩
      exact hC.1 g₀ hg₀
    · rw [(List.mem_replicate.mp hrep).2]
      exact Or.inr (Or.inr (Or.inr rfl))
    · rw [h]; exact Or.inl rfl
  -- Compute matrix of `unprepT ++ [prepH]` and `[prepH, prepT]`.
  have hT_pow : ∀ r : ℕ, Circuit.matrix (List.replicate r prepT) = place wCat (gateT n ^ r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.replicate_succ, Circuit.matrix_cons, ih, PlacedGate.matrix, ← map_mul, pow_succ]
  have hT_inv : gateT n ^ (n - 1) = star (gateT n) := by
    apply Subtype.ext
    ext y x
    have hpow := gateT_pow_apply hn (n - 1) y x
    have hstar : ((star (gateT n) : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
        star ((gateT n : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) x y) := rfl
    rw [hpow, hstar, gateT_apply hn x y]
    have hzn : zeta n ^ (n - 1) = star (zeta n) := by
      rw [conj_zeta_eq_inv hn]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), zeta_pow_self hn]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hzn]
  -- Verify `D` acts on `|x, 0^(a+1)⟩` via `exactRepWithAncillas_iff_entries`.
  refine ⟨D, exactRepWithAncillas_iff_entries.mpr ⟨hD_over, fun y x z => ?_⟩⟩
  have hprep_mat : Circuit.matrix ([prepH, prepT] : Circuit (m + (a + 1))) =
      place wCat (gateT n * gateH) := by
    simp [prepH, prepT, PlacedGate.matrix, map_mul]
  have hunprep_mat : Circuit.matrix (unprepT ++ [prepH] : Circuit (m + (a + 1))) =
      place wCat (gateH * star (gateT n)) := by
    rw [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      hT_pow (n - 1), hT_inv]
    simp [prepH, PlacedGate.matrix, map_mul]
  let Mat := Matrix (Fin (m + (a + 1)) → Bool) (Fin (m + (a + 1)) → Bool) ℂ
  let P_unprep : Mat := place wCat (gateH * star (gateT n))
  let P_prep : Mat := place wCat (gateT n * gateH)
  let C'M : Mat := C'.matrix
  have hD_mat : (D.matrix : Mat) = P_unprep * C'M * P_prep := by
    have hassoc : D = ([prepH, prepT] ++ C') ++ (unprepT ++ [prepH]) := by
      simp [D, List.append_assoc]
    rw [hassoc, Circuit.matrix_append, hunprep_mat, Circuit.matrix_append, hprep_mat,
      Submonoid.coe_mul, Submonoid.coe_mul, mul_assoc]
  -- Compute `(place wCat (T_n * H)) *ᵥ |x, 0, 0^a⟩` explicitly:
  let cVec : Bool → ℂ := fun b =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if b then zeta n else 1
  have hTH_entry : ∀ b₁ b₂ : Bool,
      ((gateT n * gateH : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ => b₁) (fun _ => b₂) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if b₁ then zeta n else 1) *
        (if b₁ && b₂ then -1 else 1) := by
    intro b₁ b₂
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    have hsum := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
      (fun w => (gateT n : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b₁) w *
        (gateH : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) w (fun _ => b₂))
      (fun b => (if b₁ = b then (if b then zeta n else 1) else 0) *
        ((if b && b₂ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))
      (fun w => by
        rw [gateT_apply hn, Gate.hadamard_apply]
        rfl)
    rw [hsum, Fintype.sum_bool]
    cases b₁ <;> cases b₂ <;> simp <;> ring
  have hHTstar_entry : ∀ b₁ b₂ : Bool,
      ((gateH * star (gateT n) : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ => b₁) (fun _ => b₂) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if b₁ && b₂ then -1 else 1) *
        (if b₂ then star (zeta n) else 1) := by
    intro b₁ b₂
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    have hstarT : ((star (gateT n) : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        (gateT n : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ := rfl
    have hsum := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
      (fun w => (gateH : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b₁) w *
        ((star (gateT n) : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) w (fun _ => b₂))
      (fun b => ((if b₁ && b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        star (if b₂ = b then (if b then zeta n else 1) else 0))
      (fun w => by
        rw [hstarT, Matrix.conjTranspose_apply, gateT_apply hn, Gate.hadamard_apply]
        rfl)
    rw [hsum, Fintype.sum_bool]
    cases b₁ <;> cases b₂ <;> simp
  -- Helper: relate `Fin.append` on `m + (a + 1)` vs `(m + 1) + a`.
  let app1 (u : Fin m → Bool) (b : Bool) (r : Fin a → Bool) : Fin (m + (a + 1)) → Bool :=
    Fin.append u (Fin.cons b r)
  let app2 (u : Fin m → Bool) (b : Bool) (r : Fin a → Bool) : Fin ((m + 1) + a) → Bool :=
    Fin.append (Fin.snoc u b) r
  have happ_eC : ∀ (u : Fin m → Bool) (b : Bool) (r : Fin a → Bool),
      app1 u b r ∘ eC = app2 u b r := by
    intro u b r
    funext i
    simp only [Function.comp_apply, app1, app2]
    by_cases him : i.val < m
    · have hi1 : eC i = Fin.castAdd (a + 1) ⟨i.val, him⟩ := Fin.ext rfl
      have hi2 : i = Fin.castAdd a ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hi1, Fin.append_left]
      conv_rhs => rw [hi2]
      rw [Fin.append_left]
      simp [Fin.snoc, him]
    · by_cases him1 : i.val < m + 1
      · have hi1 : eC i = Fin.natAdd m (0 : Fin (a + 1)) := Fin.ext (by simp [eC]; omega)
        have hi2 : i = Fin.castAdd a (Fin.last m) := Fin.ext (by simp; omega)
        rw [hi1, Fin.append_right, Fin.cons_zero]
        conv_rhs => rw [hi2]
        rw [Fin.append_left, Fin.snoc_last]
      · have hi1 : eC i = Fin.natAdd m (Fin.succ ⟨i.val - (m + 1), by omega⟩) :=
          Fin.ext (by simp [eC]; omega)
        have hi2 : i = Fin.natAdd (m + 1) ⟨i.val - (m + 1), by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hi1, Fin.append_right, Fin.cons_succ]
        conv_rhs => rw [hi2]
        rw [Fin.append_right]
  have hbit : ∀ (u : Fin m → Bool) (b : Bool) (r : Fin a → Bool),
      app1 u b r ⟨m, by omega⟩ = b := by
    intro u b r
    have hm : (⟨m, by omega⟩ : Fin (m + (a + 1))) = Fin.natAdd m (0 : Fin (a + 1)) :=
      Fin.ext (by simp)
    dsimp only [app1]
    rw [hm, Fin.append_right, Fin.cons_zero]
  have hdiff_eq : ∀ (u : Fin m → Bool) (b₁ b₂ : Bool) (r : Fin a → Bool)
      (j : Fin (m + (a + 1))), j ≠ ⟨m, by omega⟩ → app1 u b₁ r j = app1 u b₂ r j := by
    intro u b₁ b₂ r j hjm
    dsimp only [app1]
    by_cases hj : j.val < m
    · have hj1 : j = Fin.castAdd (a + 1) ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hj1, Fin.append_left, Fin.append_left]
    · have hjne : j.val ≠ m := fun h => hjm (Fin.ext h)
      have hj1 : j = Fin.natAdd m (Fin.succ ⟨j.val - m - 1, by omega⟩) :=
        Fin.ext (by simp; omega)
      rw [hj1, Fin.append_right, Fin.append_right, Fin.cons_succ, Fin.cons_succ]
  have hagree_iff : ∀ (u : Fin m → Bool) (b : Bool) (r : Fin a → Bool)
      (w : Fin (m + (a + 1)) → Bool),
      (∀ j : Fin (m + (a + 1)), (¬ ∃ i, wCat i = j) → w j = app1 u b r j) ↔
        w = app1 u (w ⟨m, by omega⟩) r := by
    intro u b r w
    constructor
    · intro hall
      funext j
      by_cases hjm : j = ⟨m, by omega⟩
      · subst hjm; exact (hbit u (w ⟨m, by omega⟩) r).symm
      · exact (hall j (fun ⟨_, hi⟩ => hjm hi.symm)).trans (hdiff_eq u b (w ⟨m, by omega⟩) r j hjm)
    · intro hweq j hj
      rw [hweq]
      exact hdiff_eq u (w ⟨m, by omega⟩) b r j (fun h => hj ⟨0, h.symm⟩)
  have hC'_entry : ∀ (y' : Fin m → Bool) (b' : Bool) (r' : Fin a → Bool) (b : Bool),
      C'M (app1 y' b' r') (app1 x b (fun _ => false)) =
      if r' = fun _ => false then
        W (bitsEquivFin (m + 1) (Fin.snoc y' b')) (bitsEquivFin (m + 1) (Fin.snoc x b))
      else 0 := by
    intro y' b' r' b
    change (C'.matrix : Mat) _ _ = _
    rw [Circuit.matrix_mapWires]
    have hagree : AgreeOff eC (app1 y' b' r') (app1 x b (fun _ => false)) := by
      intro j hj; exact absurd (hj ((finCongr hdim).symm j) (by simp [eC])) id
    simp only [hagree, ↓reduceIte, happ_eC]
    exact (exactRepWithAncillas_iff_entries.mp hC).2 (Fin.snoc y' b') (Fin.snoc x b) r'
  set z₀ : Bool := z 0
  set zr : Fin a → Bool := fun k => z k.succ
  have hz_eq : z = Fin.cons z₀ zr := funext fun k => Fin.cases rfl (fun _ => rfl) k
  have hfalse_eq : (fun _ : Fin (a + 1) => false) = Fin.cons false (fun _ : Fin a => false) :=
    funext fun k => Fin.cases rfl (fun _ => rfl) k
  rw [hz_eq, hfalse_eq, hD_mat, Matrix.mul_apply]
  have hright_only : ∀ w : Fin (m + (a + 1)) → Bool,
      P_prep w (app1 x false (fun _ => false)) =
      if w = app1 x (w ⟨m, by omega⟩) (fun _ => false) then cVec (w ⟨m, by omega⟩) else 0 := by
    intro w
    change (place wCat (gateT n * gateH) : Mat) _ _ = _
    rw [place_apply, if_congr (hagree_iff x false (fun _ => false) w) rfl rfl]
    by_cases hw : w = app1 x (w ⟨m, by omega⟩) (fun _ => false)
    · rw [ite_eq_left_iff.mpr fun h => absurd hw h, ite_eq_left_iff.mpr fun h => absurd hw h]
      have hc1 : (w ∘ wCat) = fun _ => w ⟨m, by omega⟩ := rfl
      have hc2 : (app1 x false (fun _ => false) ∘ wCat) = fun _ => false :=
        funext fun _ => hbit x false (fun _ => false)
      rw [hc1, hc2, hTH_entry]; simp [cVec]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hw, ite_eq_right_iff.mpr fun h => absurd h hw]
  have hleft_only : ∀ w : Fin (m + (a + 1)) → Bool,
      P_unprep (app1 y z₀ zr) w =
      if w = app1 y (w ⟨m, by omega⟩) zr then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if z₀ && w ⟨m, by omega⟩ then -1 else 1) *
          (if w ⟨m, by omega⟩ then star (zeta n) else 1)
      else 0 := by
    intro w
    change (place wCat (gateH * star (gateT n)) : Mat) _ _ = _
    rw [place_apply]
    have hiff : (∀ j : Fin (m + (a + 1)), (¬ ∃ i, wCat i = j) → app1 y z₀ zr j = w j) ↔
        w = app1 y (w ⟨m, by omega⟩) zr :=
      (forall_congr' fun _ => imp_congr_right fun _ => eq_comm).trans (hagree_iff y z₀ zr w)
    rw [if_congr hiff rfl rfl]
    by_cases hw : w = app1 y (w ⟨m, by omega⟩) zr
    · rw [ite_eq_left_iff.mpr fun h => absurd hw h, ite_eq_left_iff.mpr fun h => absurd hw h]
      have hc1 : (app1 y z₀ zr ∘ wCat) = fun _ => z₀ := funext fun _ => hbit y z₀ zr
      have hc2 : (w ∘ wCat) = fun _ => w ⟨m, by omega⟩ := rfl
      rw [hc1, hc2, hHTstar_entry]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hw, ite_eq_right_iff.mpr fun h => absurd h hw]
  have hsum_collapse :
      ∑ w₁ : Fin (m + (a + 1)) → Bool,
        ((P_unprep * C'M) (app1 y z₀ zr) w₁) * P_prep w₁ (app1 x false (fun _ => false)) =
      ∑ b' : Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if z₀ && b' then -1 else 1) *
          (if b' then star (zeta n) else 1) *
        ∑ b : Bool, C'M (app1 y b' zr) (app1 x b (fun _ => false)) * cVec b := by
    have hsum_pair : ∀ (v : Fin m → Bool) (s : Fin a → Bool)
        (g : (Fin (m + (a + 1)) → Bool) → ℂ),
        (∀ w, w ≠ app1 v (w ⟨m, by omega⟩) s → g w = 0) →
        ∑ w, g w = ∑ b : Bool, g (app1 v b s) := by
      intro v s g hg
      have hne : app1 v false s ≠ app1 v true s := fun h => by
        have := congrFun h ⟨m, by omega⟩; simp [hbit] at this
      rw [← Finset.sum_subset (Finset.subset_univ ({app1 v false s, app1 v true s} : Finset _))]
      · rw [Finset.sum_pair hne, Fintype.sum_bool, add_comm]
      · intro w _ hw
        apply hg
        intro heq; cases hb : w ⟨m, by omega⟩ <;> rw [hb] at heq <;> exact hw (by simp [heq])
    have hsum1 : ∀ f : (Fin (m + (a + 1)) → Bool) → ℂ,
        (∑ w, f w * P_prep w (app1 x false (fun _ => false))) =
        ∑ b : Bool, f (app1 x b (fun _ => false)) * cVec b := fun f => by
      simp_rw [hright_only]
      rw [hsum_pair x (fun _ => false) _ (fun w hw => by simp [hw])]
      refine Finset.sum_congr rfl fun b _ => by simp [hbit]
    rw [hsum1]
    have hsum2 : ∀ b : Bool,
        (P_unprep * C'M) (app1 y z₀ zr) (app1 x b (fun _ => false)) =
        ∑ b' : Bool,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if z₀ && b' then -1 else 1) *
            (if b' then star (zeta n) else 1) * C'M (app1 y b' zr) (app1 x b (fun _ => false)) :=
      fun b => by
        rw [Matrix.mul_apply]; simp_rw [hleft_only]
        rw [hsum_pair y zr _ (fun w hw => by simp [hw])]
        refine Finset.sum_congr rfl fun b' _ => by simp [hbit]
    simp_rw [hsum2, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => by ring
  change ∑ w₁, _ = _
  rw [hsum_collapse]
  simp_rw [hC'_entry]
  -- Evaluate the inner sum using the catalytic equation `hc` on the standard basis vector `e_x`!
  by_cases hzr : zr = fun _ => false
  · rw [hzr]
    simp only [↓reduceIte]
    -- Cleanly derive `hinner_cat` directly from `hc`.
    have hinner_cat : ∀ b' : Bool,
        ∑ b : Bool, W (bitsEquivFin (m + 1) (Fin.snoc y b'))
            (bitsEquivFin (m + 1) (Fin.snoc x b)) * cVec b =
        V (bitsEquivFin m y) (bitsEquivFin m x) * cVec b' := by
      intro b'
      let u : Fin (2 ^ m) → ℂ := fun i => if i = bitsEquivFin m x then 1 else 0
      let bFin (b : Bool) : Fin 2 := if b then 1 else 0
      have hsnoc_idx : ∀ (v : Fin m → Bool) (b : Bool),
          finProdFinEquiv (bitsEquivFin m v, bFin b) =
          finCongr (pow_succ 2 m) (bitsEquivFin (m + 1) (Fin.snoc v b)) := by
        intro v b
        ext
        simp only [finCongr_apply, Fin.val_cast, bitsEquivFin, Equiv.coe_fn_mk, bitsToNat,
          Fin.init_snoc, Fin.snoc_last]
        cases b <;> simp [bFin, add_comm]
      have hact := congrFun (hc u) (finProdFinEquiv (bitsEquivFin m y, bFin b'))
      -- Simplify RHS of `hact`:
      have hrhs : vecKron (V *ᵥ u)
          (fun i : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta n)
          (finProdFinEquiv (bitsEquivFin m y, bFin b')) =
          V (bitsEquivFin m y) (bitsEquivFin m x) * cVec b' := by
        simp only [vecKron_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, u]
        rw [Finset.sum_eq_single (bitsEquivFin m x)]
        · cases b' <;> simp [bFin, cVec]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Simplify LHS of `hact`:
      have hlhs : ((Matrix.reindex (finCongr (pow_succ 2 m)) (finCongr (pow_succ 2 m)) W) *ᵥ
          vecKron u (fun i : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta n))
          (finProdFinEquiv (bitsEquivFin m y, bFin b')) =
          ∑ b : Bool, W (bitsEquivFin (m + 1) (Fin.snoc y b'))
            (bitsEquivFin (m + 1) (Fin.snoc x b)) * cVec b := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Fintype.sum_equiv finProdFinEquiv.symm
          (fun k => (Matrix.reindex (finCongr (pow_succ 2 m)) (finCongr (pow_succ 2 m)) W)
              (finProdFinEquiv (bitsEquivFin m y, bFin b')) k *
            vecKron u (fun i : Fin 2 =>
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta n) k)
          (fun p : Fin (2 ^ m) × Fin 2 =>
            (Matrix.reindex (finCongr (pow_succ 2 m)) (finCongr (pow_succ 2 m)) W)
              (finProdFinEquiv (bitsEquivFin m y, bFin b')) (finProdFinEquiv p) *
            (u p.1 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if p.2 = 0 then 1 else zeta n)))
          (fun k => by rw [vecKron_apply, finProdFinEquiv.apply_symm_apply])]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (bitsEquivFin m x)]
        · rw [Fin.sum_univ_two, Fintype.sum_bool]
          have h0 : (0 : Fin 2) = bFin false := rfl
          have h1 : (1 : Fin 2) = bFin true := rfl
          rw [h0, h1, hsnoc_idx y b', hsnoc_idx x false, hsnoc_idx x true]
          simp [u, bFin, cVec, add_comm]
        · intro i _ hi; simp [u, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hlhs, ← hrhs]
      exact hact
    simp_rw [hinner_cat]
    have hinv_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hzz : star (zeta n) * zeta n = 1 := by
      rw [conj_zeta_eq_inv hn, inv_mul_cancel₀ (zeta_ne_zero n)]
    have hcons_iff : (Fin.cons (α := fun _ => Bool) z₀ (fun _ : Fin a => false) =
        Fin.cons (α := fun _ => Bool) false (fun _ : Fin a => false)) ↔ z₀ = false := by
      constructor
      · intro h; simpa using congrFun h 0
      · intro h; rw [h]
    rw [if_congr hcons_iff rfl rfl, Fintype.sum_bool]
    cases z₀
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, cVec, mul_one]
      have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (zeta n) *
          (V (bitsEquivFin m y) (bitsEquivFin m x) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * zeta n)) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (V (bitsEquivFin m y) (bitsEquivFin m x) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
          V (bitsEquivFin m y) (bitsEquivFin m x) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (star (zeta n) * zeta n + 1) := by ring
      rw [h1, hinv_sq, hzz]; ring
    · simp only [Bool.true_and, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, cVec, mul_one]
      have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -1 * star (zeta n) *
          (V (bitsEquivFin m y) (bitsEquivFin m x) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * zeta n)) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (V (bitsEquivFin m y) (bitsEquivFin m x) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
          V (bitsEquivFin m y) (bitsEquivFin m x) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (1 - star (zeta n) * zeta n) := by ring
      rw [h2, hzz]; ring
  · have hcons_ne : Fin.cons (α := fun _ => Bool) z₀ zr ≠
        Fin.cons (α := fun _ => Bool) false (fun _ : Fin a => false) := fun h =>
      hzr (funext fun k => by simpa only [Fin.cons_succ] using congrFun h k.succ)
    simp [hzr, hcons_ne]

end Papers.arxiv_2508_14674

end
