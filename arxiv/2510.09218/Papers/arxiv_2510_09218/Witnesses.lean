module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic J. Williamson, "Partial
   Self-Correction in Layer Codes", arXiv:2510.09218, https://arxiv.org/abs/2510.09218. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09218.MainResults

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.StabilizerCode.Basic

/-!
# Concrete Non-Vacuity Witnesses and Formalization-Note Counterexamples

This module provides concrete, non-degenerate witnesses demonstrating joint satisfiability of
every structure and main theorem in `Papers.arxiv_2510_09218`, together with compiling
counterexample witnesses for the source discrepancies documented in `README.md`
`## Formalization Notes`:

1. **The `[[4, 2, 2]]` Layer Code (`arXiv:2510.09218`, Figs. 1–2)**: concrete instantiation of
   `layerCode`, `LayerCoords`, `cmdPauliDecoder`, exact `k_LC = 2`, check weight `≤ 6`, degree
   `≤ 4`, and Remark 2 (`cmdXDecoder_stage3_valid_syndrome`).
2. **Concrete Quantum Glauber `DaviesBath` and Code-Space Density Matrix**: explicit
   single-qubit Pauli-$X$/$Z$ Glauber thermal bath (`arXiv:2510.09218`, L427) with exact KMS
   detailed balance `h(α, -ω) = e^{-β ω} h(α, ω)` and canonical code-space density matrix
   `ρ₀ = Π₀ / 2^k` (`IsDensityMatrix ρ₀`, `Π₀ ρ₀ Π₀ = ρ₀`, `ρ₀ ≠ 0`) for any CSS code.
3. **Non-Degenerate `m = 1, f = 1` Instantiation of `bravyi_haah_chernoff_memory_error_bound`**:
   a duplicate-free `[[7, 2, 2]]` CSS code (6-qubit code with weight-4 checks of degree 2 plus
   a stabilized ancilla qubit) admitting a Glauber `DaviesBath` (`s₀ = 1, f = 1, hMax = 1`) and
   a decoder with `HasEnergyBarrier 1 2` (`m = 1 ≥ 1`).
4. **Non-Vacuity of `GoodQuantumTannerFamily` and Theorem 1 / Corollary Parameter Regimes**:
   concrete instantiation of `GoodQuantumTannerFamily` on the `[[7, 1, 3]]` Steane CSS code
   (`k = 1`, `d = 3`, `HasDistance 2`, `HasLinearXConfinement` with `γ = 1, d₀ = 1`) and joint
   satisfiability of all scaling inequalities in Theorem 1 and the memory-time corollaries.
5. **Formalization Notes Witnesses**: concrete sign witness for `main.tex:407` on `[[4, 2, 2]]`,
   concrete syndrome-inflation witness for `main.tex:366`, and concrete entropy-direction witness
   for `main.tex:183`.

## Main definitions

* `Papers.arxiv_2510_09218.fourTwoTwoCoords`, `Papers.arxiv_2510_09218.fourTwoTwoDecoder`,
  `Papers.arxiv_2510_09218.fourTwoTwoGlauberBath`,
  `Papers.arxiv_2510_09218.codeSpaceMixedState`: concrete `[[4, 2, 2]]` Layer Code, Glauber
  bath, and code-space state witnesses.
* `Papers.arxiv_2510_09218.barrierTwoCode`, `Papers.arxiv_2510_09218.barrierTwoBath`:
  `[[7, 2, 2]]` CSS code with `HasEnergyBarrier 1 2` (`m = 1, f = 1`).
* `Papers.arxiv_2510_09218.steaneCSSCode`, `Papers.arxiv_2510_09218.steaneFamily`:
  concrete `[[7, 1, 3]]` Steane CSS code inhabiting `GoodQuantumTannerFamily`.

## Main results

* `fourTwoTwo_layerCode_witness`: `k_LC = 2`, LDPC bounds, and Remark 2 on `[[4, 2, 2]]`.
* `codeSpaceMixedState_witness`: canonical code-space density matrix for any CSS code.
* `barrierTwo_chernoff_bound_witness`: nontrivial `m = 1, f = 1` instantiation of
  `bravyi_haah_chernoff_memory_error_bound`.
* `fourTwoTwo_hamiltonian_sign_witness`: concrete sign witness for `main.tex:407`.
* `syndrome_inflation_witness`: concrete witness showing `ε' > (w w' / 4) ε` for `main.tex:366`.
* `entropy_bound_direction_witness`: concrete witness for `main.tex:183`.
* `scaling_regimes_jointly_satisfiable`: joint satisfiability of the Theorem 1 and Corollary
  asymptotic parameter regimes.
-/

public section

namespace Papers.arxiv_2510_09218

open Finset Matrix InformationTheory.Coding
open scoped ComplexOrder Matrix.Norms.L2Operator

private lemma mulVec_single_one {r c : Type*} [Fintype c] [DecidableEq c]
    (M : Matrix r c (ZMod 2)) (q : c) (i : r) : (M *ᵥ Pi.single q 1) i = M i q := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma hammingNorm_single_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι) :
    hammingNorm (Pi.single q (1 : ZMod 2) : ι → ZMod 2) ≤ 1 := by
  have hsub : (Finset.univ.filter fun j : ι ↦
      (Pi.single q (1 : ZMod 2) : ι → ZMod 2) j ≠ 0) ⊆ {q} := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_singleton]
    by_contra hne
    exact hj.2 (Pi.single_eq_of_ne hne 1)
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-! ### 1. Exact `[[4, 2, 2]]` Layer Code, Quantum Glauber Bath & Code-Space State Witnesses -/

section FourTwoTwoWitness

/-- Concrete coordinate embedding of `CSSCode.fourTwoTwo` into a `4 × 4 × 4` Layer Code grid
(`arXiv:2510.09218`, Fig. 1). -/
noncomputable def fourTwoTwoCoords : LayerCoords (Fin 1) (Fin 4) (Fin 1) 4 4 4 :=
  LayerCoords.ofCardLe (by simp) (by simp) (by simp)

/-- Exact minimum-weight $X$-decoder on any binary CSS code `C`. -/
noncomputable def minWeightXDecoder {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
    [DecidableEq Q] (C : CSSCode rowX rowZ Q) :
    CSSXDecoder C where
  decode s := minWeightPreimage C.hZ s
  decode_zero := minWeightPreimage_zero C.hZ
  syndrome_decode e := mulVec_minWeightPreimage C.hZ ⟨e, rfl⟩

/-- Exact minimum-weight Pauli decoder on any binary CSS code `C`. -/
noncomputable def minWeightPauliDecoder {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ]
    [Fintype Q] [DecidableEq Q] (C : CSSCode rowX rowZ Q) :
    CSSPauliDecoder C where
  xDec := minWeightXDecoder C
  zDec := minWeightXDecoder C.swapXZ

/-- Concrete Pauli decoder on `CSSCode.fourTwoTwo`. -/
noncomputable def fourTwoTwoDecoder : CSSPauliDecoder CSSCode.fourTwoTwo :=
  minWeightPauliDecoder CSSCode.fourTwoTwo

/-- Joint witness on the `[[4, 2, 2]]` Layer Code (`arXiv:2510.09218`, Figs. 1–2): it encodes
exactly `2` logical qubits, has check weight `≤ 6` and qubit degree `≤ 4`, and Algorithm 1
preserves valid Stage-3 input syndromes for every error `e`. -/
theorem fourTwoTwo_layerCode_witness :
    (layerCode CSSCode.fourTwoTwo fourTwoTwoCoords).toStabilizerCode.numLogicalQubits = 2 ∧
    (∀ i, hammingNorm ((layerCode CSSCode.fourTwoTwo fourTwoTwoCoords).hX.row i) ≤ 6) ∧
    (∀ i, hammingNorm ((layerCode CSSCode.fourTwoTwo fourTwoTwoCoords).hZ.row i) ≤ 6) ∧
    (∀ j, hammingNorm ((layerCode CSSCode.fourTwoTwo fourTwoTwoCoords).hX.col j) ≤ 4) ∧
    (∀ j, hammingNorm ((layerCode CSSCode.fourTwoTwo fourTwoTwoCoords).hZ.col j) ≤ 4) ∧
    (∀ e, ∃ e_in : Fin 4 → ZMod 2,
      CSSCode.fourTwoTwo.hZ *ᵥ e_in =
        cmdStage3Parity CSSCode.fourTwoTwo fourTwoTwoCoords
          ((layerCode CSSCode.fourTwoTwo fourTwoTwoCoords).hZ *ᵥ e)) :=
  ⟨by rw [layerCode_numLogicalQubits, CSSCode.numLogicalQubits_fourTwoTwo],
    layerCode_xCheckWeight_le_six _ _,
    layerCode_zCheckWeight_le_six _ _,
    layerCode_xCheckDegree_le_four _ _,
    layerCode_zCheckDegree_le_four _ _,
    fun e ↦ ⟨cmdEffectiveInputError CSSCode.fourTwoTwo fourTwoTwoCoords e,
      (cmdXDecoder_stage3_valid_syndrome CSSCode.fourTwoTwo fourTwoTwoCoords e).symm⟩⟩

/-- Single-qubit Pauli-$X$ operator on qubit `q`. -/
@[expose] def singlePauliX {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) : PauliOp Q :=
  PauliOp.ofLocalFactors 0 (fun j ↦ (if j = q then 1 else 0, 0))

/-- Single-qubit Pauli-$Z$ operator on qubit `q`. -/
@[expose] def singlePauliZ {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) : PauliOp Q :=
  PauliOp.ofLocalFactors 0 (fun j ↦ (0, if j = q then 1 else 0))

private lemma singlePauliX_weight {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) :
    (singlePauliX q).weight = 1 := by
  classical
  have hsupp : (singlePauliX q).support = {q} := by
    rw [PauliOp.support_def]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      singlePauliX, PauliOp.ofLocalFactors_def]
    by_cases h : j = q <;> simp [h]
  rw [PauliOp.weight_def, hsupp, Finset.card_singleton]

private lemma singlePauliZ_weight {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) :
    (singlePauliZ q).weight = 1 := by
  classical
  have hsupp : (singlePauliZ q).support = {q} := by
    rw [PauliOp.support_def]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      singlePauliZ, PauliOp.ofLocalFactors_def]
    by_cases h : j = q <;> simp [h]
  rw [PauliOp.weight_def, hsupp, Finset.card_singleton]

private lemma pauliOp_toMatrix_norm_le_one {Q : Type*} [Fintype Q] [DecidableEq Q] (P : PauliOp Q) :
    ‖P.toMatrix‖ ≤ 1 := by
  have hsq : ‖P.toMatrix‖ * ‖P.toMatrix‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, PauliOp.toMatrix_conjTranspose_mul_self,
      Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg P.toMatrix]

/-- Quantum Glauber transition rate `h(ω) = (1 + e^{-β ω})⁻¹` satisfying `0 ≤ h(ω) ≤ 1` and
exact KMS detailed balance `h(-ω) = e^{-β ω} h(ω)`. -/
@[expose] noncomputable def glauberRate (β : ℝ) (ω : ℤ) : ℝ :=
  (1 + Real.exp (-β * (ω : ℝ)))⁻¹

private lemma glauberRate_nonneg (β : ℝ) (ω : ℤ) : 0 ≤ glauberRate β ω :=
  inv_nonneg.mpr (by positivity)

private lemma glauberRate_le_one (β : ℝ) (ω : ℤ) : glauberRate β ω ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-β * (ω : ℝ))])

private lemma glauberRate_detailed_balance (β : ℝ) (ω : ℤ) :
    glauberRate β (-ω) = Real.exp (-β * (ω : ℝ)) * glauberRate β ω := by
  simp only [glauberRate]
  have hpos : 0 < 1 + Real.exp (-β * (ω : ℝ)) := by positivity
  have hneg : (-β * ((-ω : ℤ) : ℝ)) = β * (ω : ℝ) := by push_cast; ring
  have hpos' : 0 < 1 + Real.exp (β * (ω : ℝ)) := by positivity
  rw [hneg]
  have hexp : Real.exp (-(β * (ω : ℝ))) * Real.exp (β * (ω : ℝ)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [neg_mul] at hpos ⊢
  field_simp [hpos.ne', hpos'.ne']
  linarith

/-- Concrete single-qubit Pauli-$X$/$Z$ quantum Glauber `DaviesBath` on `CSSCode.fourTwoTwo`
(`arXiv:2510.09218`, L427) with `s₀ = 1`, `f = 1`, `hMax = 1`, and `|α| = 8`. -/
noncomputable def fourTwoTwoGlauberBath (β : ℝ) :
    DaviesBath CSSCode.fourTwoTwo β 1 1 1 (Fin 4 ⊕ Fin 4) where
  jumpOp a := Sum.elim (fun q ↦ (singlePauliX q).toMatrix) (fun q ↦ (singlePauliZ q).toMatrix) a
  jumpOp_isHermitian a := by
    cases a with
    | inl q =>
      exact pauliOp_toMatrix_conjTranspose_of_mul_self (PauliOp.ofLocalFactors_zero_mul_self _)
    | inr q =>
      exact pauliOp_toMatrix_conjTranspose_of_mul_self (PauliOp.ofLocalFactors_zero_mul_self _)
  jumpOp_norm_le a := by
    cases a with
    | inl q => exact pauliOp_toMatrix_norm_le_one _
    | inr q => exact pauliOp_toMatrix_norm_le_one _
  pauliSupport a := Sum.elim (fun q ↦ {singlePauliX q}) (fun q ↦ {singlePauliZ q}) a
  pauliCoeff _ _ := 1
  jumpOp_eq_pauliSum a := by cases a <;> simp
  pauli_weight_le a P hP := by
    cases a with
    | inl q =>
      simp only [Sum.elim_inl, Finset.mem_singleton] at hP
      subst hP; exact (singlePauliX_weight q).le
    | inr q =>
      simp only [Sum.elim_inr, Finset.mem_singleton] at hP
      subst hP; exact (singlePauliZ_weight q).le
  pauli_energy_le a P hP := by
    cases a with
    | inl q =>
      simp only [Sum.elim_inl, Finset.mem_singleton] at hP
      subst hP
      have h1 : hammingNorm (CSSCode.fourTwoTwo.hZ *ᵥ (singlePauliX q).xVec) ≤ 1 :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      have h2 : hammingNorm (CSSCode.fourTwoTwo.hX *ᵥ (singlePauliX q).zVec) = 0 := by
        have hz : (singlePauliX q).zVec = 0 := by
          funext j; simp [singlePauliX, PauliOp.ofLocalFactors_def]
        rw [hz, Matrix.mulVec_zero, hammingNorm_zero]
      change hammingNorm _ + hammingNorm _ ≤ 1; omega
    | inr q =>
      simp only [Sum.elim_inr, Finset.mem_singleton] at hP
      subst hP
      have h1 : hammingNorm (CSSCode.fourTwoTwo.hZ *ᵥ (singlePauliZ q).xVec) = 0 := by
        have hx : (singlePauliZ q).xVec = 0 := by
          funext j; simp [singlePauliZ, PauliOp.ofLocalFactors_def]
        rw [hx, Matrix.mulVec_zero, hammingNorm_zero]
      have h2 : hammingNorm (CSSCode.fourTwoTwo.hX *ᵥ (singlePauliZ q).zVec) ≤ 1 :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      change hammingNorm _ + hammingNorm _ ≤ 1; omega
  rate _ ω := glauberRate β ω
  rate_nonneg _ ω := glauberRate_nonneg β ω
  rate_le _ ω := glauberRate_le_one β ω
  detailed_balance _ ω := glauberRate_detailed_balance β ω

/-- Canonical maximally mixed code-space density matrix `ρ₀ = 2^{-k} Π₀` of any binary CSS code. -/
noncomputable def codeSpaceMixedState {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ]
    [Fintype Q] [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q] (C : CSSCode rowX rowZ Q) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  ((((2 : ℝ) ^ C.toStabilizerCode.numLogicalQubits)⁻¹ : ℝ) : ℂ) • syndromeProj C (0, 0)

/-- For any CSS code `C`, `codeSpaceMixedState C` is a genuine nonzero code-space density matrix
(`Cslib.Quantum.IsDensityMatrix`, `Π₀ ρ₀ Π₀ = ρ₀`, `ρ₀ ≠ 0`). -/
theorem codeSpaceMixedState_witness {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ]
    [Fintype Q] [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q] (C : CSSCode rowX rowZ Q) :
    Cslib.Quantum.IsDensityMatrix (codeSpaceMixedState C) ∧
    syndromeProj C (0, 0) * codeSpaceMixedState C * syndromeProj C (0, 0) =
      codeSpaceMixedState C ∧
    codeSpaceMixedState C ≠ 0 := by
  have hposR : (0 : ℝ) < (2 : ℝ) ^ C.toStabilizerCode.numLogicalQubits := by positivity
  have hdm : Cslib.Quantum.IsDensityMatrix (codeSpaceMixedState C) := by
    refine ⟨?_, ?_⟩
    · exact (syndromeProj_posSemidef C (0, 0)).smul
        (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hposR.le, rfl⟩)
    · rw [codeSpaceMixedState, Matrix.trace_smul, smul_eq_mul, trace_syndromeProj_zero]
      have hcast : ((2 : ℂ) ^ C.toStabilizerCode.numLogicalQubits) =
          (((2 : ℝ) ^ C.toStabilizerCode.numLogicalQubits : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_mul, inv_mul_cancel₀ hposR.ne', Complex.ofReal_one]
  have hcode : syndromeProj C (0, 0) * codeSpaceMixedState C * syndromeProj C (0, 0) =
      codeSpaceMixedState C := by
    simp only [codeSpaceMixedState, Matrix.mul_smul, Matrix.smul_mul]
    rw [syndromeProj_mul]; simp only [↓reduceIte, syndromeProj_mul]
  have hne0 : codeSpaceMixedState C ≠ 0 := by
    intro h0
    have htr := hdm.trace_eq_one
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  exact ⟨hdm, hcode, hne0⟩

end FourTwoTwoWitness

/-! ### 2. Non-Degenerate `m = 1, f = 1` Witness for `bravyi_haah_chernoff_memory_error_bound` -/

section BarrierTwoWitness

private lemma hammingNorm_ge_two_of_ne {m : ℕ} (u : Fin m → ZMod 2) {i j : Fin m}
    (hij : i ≠ j) (hi : u i ≠ 0) (hj : u j ≠ 0) : 2 ≤ hammingNorm u := by
  have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter fun k ↦ u k ≠ 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_pair hij] at hcard

private lemma eq_single_of_hammingNorm_le_one {m : ℕ} {p : Fin m → ZMod 2}
    (hp : hammingNorm p ≤ 1) {q : Fin m} (hq : p q ≠ 0) : p = Pi.single q 1 := by
  funext j
  by_cases hj : j = q
  · subst hj
    simp only [Pi.single_eq_same]
    have hcases : p j = 0 ∨ p j = 1 := by generalize p j = x; revert x; decide
    exact hcases.resolve_left hq
  · simp only [Pi.single_eq_of_ne hj]
    by_contra hjne
    have := hammingNorm_ge_two_of_ne p (Ne.symm hj) hq hjne
    omega

/-- $X$-parity-check matrix of the duplicate-free `[[7, 2, 2]]` barrier-2 witness code. -/
@[expose] def barrierTwoHX : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 => 1
    | 1, 2 | 1, 3 | 1, 4 | 1, 5 => 1
    | 2, 0 | 2, 1 | 2, 4 | 2, 5 => 1
    | _, _ => 0

/-- $Z$-parity-check matrix of the duplicate-free `[[7, 2, 2]]` barrier-2 witness code. -/
@[expose] def barrierTwoHZ : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 => 1
    | 1, 2 | 1, 3 | 1, 4 | 1, 5 => 1
    | 2, 0 | 2, 1 | 2, 4 | 2, 5 => 1
    | 3, 6 => 1
    | _, _ => 0

/-- Duplicate-free `[[7, 2, 2]]` CSS code (6-qubit code with weight-4 checks of degree 2 plus
a `Z`-stabilized ancilla qubit) admitting a `1`-local barrier `2 = m + f` (`m = 1, f = 1`). -/
@[expose] def barrierTwoCode : CSSCode (Fin 3) (Fin 4) (Fin 7) where
  hX := barrierTwoHX
  hZ := barrierTwoHZ
  orth := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_seven]
    fin_cases i <;> fin_cases j <;>
      simp only [barrierTwoHX, barrierTwoHZ, Matrix.of_apply] <;> decide

private lemma barrierTwoHZ_mulVec_single6 :
    barrierTwoHZ *ᵥ Pi.single (6 : Fin 7) (1 : ZMod 2) = Pi.single 3 1 := by
  ext i
  rw [mulVec_single_one]
  fin_cases i <;> simp [barrierTwoHZ]

private lemma barrierTwoHX_mulVec_single6 :
    barrierTwoHX *ᵥ Pi.single (6 : Fin 7) (1 : ZMod 2) = 0 := by
  ext i
  rw [mulVec_single_one]
  fin_cases i <;> simp [barrierTwoHX]

/-- Glauber Davies bath on `barrierTwoCode` coupling to single-qubit `X_6` and `Z_6` on the
ancilla qubit (`s₀ = 1, f = 1, hMax = 1`). -/
noncomputable def barrierTwoBath (β : ℝ) : DaviesBath barrierTwoCode β 1 1 1 (Fin 2) where
  jumpOp a := if a = 0 then (singlePauliX (6 : Fin 7)).toMatrix
    else (singlePauliZ (6 : Fin 7)).toMatrix
  jumpOp_isHermitian a := by
    by_cases h : a = 0 <;> simp only [h, ↓reduceIte] <;>
      exact pauliOp_toMatrix_conjTranspose_of_mul_self (PauliOp.ofLocalFactors_zero_mul_self _)
  jumpOp_norm_le a := by
    by_cases h : a = 0 <;> simp only [h, ↓reduceIte] <;> exact pauliOp_toMatrix_norm_le_one _
  pauliSupport a := if a = 0 then {singlePauliX (6 : Fin 7)} else {singlePauliZ (6 : Fin 7)}
  pauliCoeff _ _ := 1
  jumpOp_eq_pauliSum a := by by_cases h : a = 0 <;> simp [h]
  pauli_weight_le a P hP := by
    by_cases h : a = 0
    · simp only [h, ↓reduceIte, Finset.mem_singleton] at hP
      subst hP; exact (singlePauliX_weight (6 : Fin 7)).le
    · simp only [h, ↓reduceIte, Finset.mem_singleton] at hP
      subst hP; exact (singlePauliZ_weight (6 : Fin 7)).le
  pauli_energy_le a P hP := by
    by_cases h : a = 0
    · simp only [h, ↓reduceIte, Finset.mem_singleton] at hP
      subst hP
      have hx : (singlePauliX (6 : Fin 7)).xVec = Pi.single 6 1 := by
        funext j; simp [singlePauliX, PauliOp.ofLocalFactors_def, Pi.single_apply]
      have hz : (singlePauliX (6 : Fin 7)).zVec = 0 := by
        funext j; simp [singlePauliX, PauliOp.ofLocalFactors_def]
      change hammingNorm (barrierTwoHZ *ᵥ (singlePauliX (6 : Fin 7)).xVec) +
        hammingNorm (barrierTwoHX *ᵥ (singlePauliX (6 : Fin 7)).zVec) ≤ 1
      rw [hx, hz, Matrix.mulVec_zero, hammingNorm_zero, add_zero, barrierTwoHZ_mulVec_single6]
      exact hammingNorm_single_le_one (3 : Fin 4)
    · simp only [h, ↓reduceIte, Finset.mem_singleton] at hP
      subst hP
      have hx : (singlePauliZ (6 : Fin 7)).xVec = 0 := by
        funext j; simp [singlePauliZ, PauliOp.ofLocalFactors_def]
      have hz : (singlePauliZ (6 : Fin 7)).zVec = Pi.single 6 1 := by
        funext j; simp [singlePauliZ, PauliOp.ofLocalFactors_def, Pi.single_apply]
      change hammingNorm (barrierTwoHZ *ᵥ (singlePauliZ (6 : Fin 7)).xVec) +
        hammingNorm (barrierTwoHX *ᵥ (singlePauliZ (6 : Fin 7)).zVec) ≤ 1
      rw [hx, hz, Matrix.mulVec_zero, hammingNorm_zero, zero_add, barrierTwoHX_mulVec_single6,
        hammingNorm_zero]
      omega
  rate _ ω := glauberRate β ω
  rate_nonneg _ ω := glauberRate_nonneg β ω
  rate_le _ ω := glauberRate_le_one β ω
  detailed_balance _ ω := glauberRate_detailed_balance β ω

private lemma barrierTwo_mulVec_of_ancilla {m : ℕ} (M : Matrix (Fin m) (Fin 7) (ZMod 2))
    (i : Fin m) (hi6 : M i 6 = 0) {v : Fin 7 → ZMod 2} (h0 : ∀ q : Fin 7, q ≠ 6 → v q = 0)
    (q : Fin 7) : (M *ᵥ (v + Pi.single q 1)) i = M i q := by
  rw [Matrix.mulVec_add, Pi.add_apply]
  have hv : (M *ᵥ v) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = 6
    · subst hj; rw [hi6, zero_mul]
    · rw [h0 j hj, mul_zero]
  rw [hv, mulVec_single_one, zero_add]

private lemma barrierTwo_step_zero_of_lt_two (v : Fin 7 → ZMod 2)
    (h0 : ∀ q : Fin 7, q ≠ 6 → v q = 0) (p : Fin 7 → ZMod 2) (hp : hammingNorm p ≤ 1)
    (he : xEnergyPenalty barrierTwoCode (v + p) < 2) :
    ∀ q : Fin 7, q ≠ 6 → (v + p) q = 0 := by
  have hp6 : ∀ q : Fin 7, q ≠ 6 → p q = 0 := by
    intro q hq
    by_contra hne
    have hp_eq := eq_single_of_hammingNorm_le_one hp hne
    have hrow : ∀ i : Fin 4, barrierTwoHZ i 6 = 0 →
        (barrierTwoHZ *ᵥ (v + p)) i = barrierTwoHZ i q := fun i hi6 ↦ by
      rw [hp_eq]; exact barrierTwo_mulVec_of_ancilla barrierTwoHZ i hi6 h0 q
    have hge : 2 ≤ hammingNorm (barrierTwoHZ *ᵥ (v + p)) := by
      fin_cases q
      · exact hammingNorm_ge_two_of_ne _ (by decide : (0 : Fin 4) ≠ 2)
          (by rw [hrow 0 (by decide)]; decide) (by rw [hrow 2 (by decide)]; decide)
      · exact hammingNorm_ge_two_of_ne _ (by decide : (0 : Fin 4) ≠ 2)
          (by rw [hrow 0 (by decide)]; decide) (by rw [hrow 2 (by decide)]; decide)
      · exact hammingNorm_ge_two_of_ne _ (by decide : (0 : Fin 4) ≠ 1)
          (by rw [hrow 0 (by decide)]; decide) (by rw [hrow 1 (by decide)]; decide)
      · exact hammingNorm_ge_two_of_ne _ (by decide : (0 : Fin 4) ≠ 1)
          (by rw [hrow 0 (by decide)]; decide) (by rw [hrow 1 (by decide)]; decide)
      · exact hammingNorm_ge_two_of_ne _ (by decide : (1 : Fin 4) ≠ 2)
          (by rw [hrow 1 (by decide)]; decide) (by rw [hrow 2 (by decide)]; decide)
      · exact hammingNorm_ge_two_of_ne _ (by decide : (1 : Fin 4) ≠ 2)
          (by rw [hrow 1 (by decide)]; decide) (by rw [hrow 2 (by decide)]; decide)
      · exact absurd rfl hq
    change hammingNorm (barrierTwoHZ *ᵥ (v + p)) < 2 at he
    omega
  intro q hq
  simp [Pi.add_apply, h0 q hq, hp6 q hq]

private lemma barrierTwo_zStep_zero_of_lt_two (v : Fin 7 → ZMod 2)
    (h0 : ∀ q : Fin 7, q ≠ 6 → v q = 0) (p : Fin 7 → ZMod 2) (hp : hammingNorm p ≤ 1)
    (he : xEnergyPenalty barrierTwoCode.swapXZ (v + p) < 2) :
    ∀ q : Fin 7, q ≠ 6 → (v + p) q = 0 := by
  have hp6 : ∀ q : Fin 7, q ≠ 6 → p q = 0 := by
    intro q hq
    by_contra hne
    have hp_eq := eq_single_of_hammingNorm_le_one hp hne
    have hrow : ∀ i : Fin 3, barrierTwoHX i 6 = 0 →
        (barrierTwoHX *ᵥ (v + p)) i = barrierTwoHX i q := fun i hi6 ↦ by
      rw [hp_eq]; exact barrierTwo_mulVec_of_ancilla barrierTwoHX i hi6 h0 q
    have hge : 2 ≤ hammingNorm (barrierTwoHX *ᵥ (v + p)) := by
      fin_cases q
      · exact hammingNorm_ge_two_of_ne _ (by decide : (0 : Fin 3) ≠ 2)
          (by rw [hrow 0 (by decide)]; decide) (by rw [hrow 2 (by decide)]; decide)
      · exact hammingNorm_ge_two_of_ne _ (by decide : (0 : Fin 3) ≠ 2)
          (by rw [hrow 0 (by decide)]; decide) (by rw [hrow 2 (by decide)]; decide)
      · exact hammingNorm_ge_two_of_ne _ (by decide : (0 : Fin 3) ≠ 1)
          (by rw [hrow 0 (by decide)]; decide) (by rw [hrow 1 (by decide)]; decide)
      · exact hammingNorm_ge_two_of_ne _ (by decide : (0 : Fin 3) ≠ 1)
          (by rw [hrow 0 (by decide)]; decide) (by rw [hrow 1 (by decide)]; decide)
      · exact hammingNorm_ge_two_of_ne _ (by decide : (1 : Fin 3) ≠ 2)
          (by rw [hrow 1 (by decide)]; decide) (by rw [hrow 2 (by decide)]; decide)
      · exact hammingNorm_ge_two_of_ne _ (by decide : (1 : Fin 3) ≠ 2)
          (by rw [hrow 1 (by decide)]; decide) (by rw [hrow 2 (by decide)]; decide)
      · exact absurd rfl hq
    rw [xEnergyPenalty_eq, CSSCode.hZ_swapXZ] at he
    change hammingNorm (barrierTwoHX *ᵥ (v + p)) < 2 at he
    omega
  intro q hq
  simp [Pi.add_apply, h0 q hq, hp6 q hq]

/-- `minWeightPauliDecoder barrierTwoCode` achieves `1`-local Pauli energy barrier `2 = 1 + 1`. -/
theorem barrierTwo_hasEnergyBarrier_two :
    (minWeightPauliDecoder barrierTwoCode).HasEnergyBarrier 1 (1 + 1) := by
  refine CSSPauliDecoder.hasEnergyBarrier_of_xz ?_ ?_
  · intro steps hloc hpen
    have hinv : ∀ j ≤ steps.length, ∀ q : Fin 7, q ≠ 6 → xPartialSum steps j q = 0 := by
      intro j hj
      induction j with
      | zero => intro q _; simp
      | succ k ih =>
        have hstep := hpen (k + 1) hj
        rw [xPartialSum_succ hj] at hstep ⊢
        exact barrierTwo_step_zero_of_lt_two _ (ih (Nat.le_of_succ_le hj)) _
          (hloc _ (List.getElem_mem hj)) hstep
    have hsum0 := hinv steps.length le_rfl
    have hsum_eq : xPartialSum steps steps.length = steps.sum := xPartialSum_length steps
    rw [hsum_eq] at hsum0
    by_cases h6 : steps.sum 6 = 0
    · have hz : steps.sum = 0 := funext fun q ↦ by
        by_cases hq : q = 6
        · rw [hq, h6]; rfl
        · exact hsum0 q hq
      rw [hz, CSSXDecoder.decodes_iff, Matrix.mulVec_zero,
        (minWeightPauliDecoder barrierTwoCode).xDec.decode_zero, add_zero]
      exact barrierTwoCode.hX.generatedBy.zero_mem
    · have heq : steps.sum = Pi.single 6 1 := funext fun q ↦ by
        by_cases hq : q = 6
        · subst hq
          simp only [Pi.single_eq_same]
          have hc : steps.sum 6 = 0 ∨ steps.sum 6 = 1 := by
            generalize steps.sum 6 = x; revert x; decide
          exact hc.resolve_left h6
        · simp only [Pi.single_eq_of_ne hq]; exact hsum0 q hq
      rw [heq, CSSXDecoder.decodes_iff]
      have hdec_eq : (minWeightPauliDecoder barrierTwoCode).xDec.decode
          (barrierTwoCode.hZ *ᵥ Pi.single 6 1) = Pi.single 6 1 := by
        let s6 : Fin 7 → ZMod 2 := Pi.single (6 : Fin 7) (1 : ZMod 2)
        let u := minWeightPreimage barrierTwoCode.hZ (barrierTwoCode.hZ *ᵥ s6)
        have hle : hammingNorm u ≤ 1 := by
          have h1 : hammingNorm u ≤ hammingNorm s6 :=
            hammingNorm_minWeightPreimage_le barrierTwoCode.hZ
          exact le_trans h1 (hammingNorm_single_le_one (6 : Fin 7))
        have hsyn : barrierTwoHZ *ᵥ u = Pi.single 3 1 :=
          (mulVec_minWeightPreimage barrierTwoCode.hZ ⟨s6, rfl⟩).trans
            barrierTwoHZ_mulVec_single6
        have hne0 : ∃ q : Fin 7, u q ≠ 0 := by
          by_contra hall
          push Not at hall
          have hu0 : u = 0 := funext hall
          rw [hu0, Matrix.mulVec_zero] at hsyn
          exact (by decide : (0 : ZMod 2) ≠ 1) (by simpa using congrFun hsyn 3)
        obtain ⟨q, hq⟩ := hne0
        have hu_eq : u = Pi.single q 1 := eq_single_of_hammingNorm_le_one hle hq
        have hq6 : q = 6 := by
          have h3 := congrFun hsyn 3
          rw [hu_eq, mulVec_single_one] at h3
          fin_cases q <;> first | rfl | exact absurd h3 (by decide)
        exact hu_eq.trans (by rw [hq6])
      rw [hdec_eq]
      have hzero : (Pi.single (6 : Fin 7) (1 : ZMod 2) : Fin 7 → ZMod 2) +
          Pi.single (6 : Fin 7) (1 : ZMod 2) = 0 := by
        funext j
        simp only [Pi.add_apply, Pi.zero_apply]
        generalize (Pi.single (6 : Fin 7) (1 : ZMod 2) : Fin 7 → ZMod 2) j = x
        revert x; decide
      rw [hzero]
      exact barrierTwoCode.hX.generatedBy.zero_mem
  · intro steps hloc hpen
    have hinv : ∀ j ≤ steps.length, ∀ q : Fin 7, q ≠ 6 → xPartialSum steps j q = 0 := by
      intro j hj
      induction j with
      | zero => intro q _; simp
      | succ k ih =>
        have hstep := hpen (k + 1) hj
        rw [xPartialSum_succ hj] at hstep ⊢
        exact barrierTwo_zStep_zero_of_lt_two _ (ih (Nat.le_of_succ_le hj)) _
          (hloc _ (List.getElem_mem hj)) hstep
    have hsum0 := hinv steps.length le_rfl
    have hsum_eq : xPartialSum steps steps.length = steps.sum := xPartialSum_length steps
    rw [hsum_eq] at hsum0
    by_cases h6 : steps.sum 6 = 0
    · have hz : steps.sum = 0 := funext fun q ↦ by
        by_cases hq : q = 6
        · rw [hq, h6]; rfl
        · exact hsum0 q hq
      rw [hz, CSSXDecoder.decodes_iff, Matrix.mulVec_zero,
        (minWeightPauliDecoder barrierTwoCode).zDec.decode_zero, add_zero]
      exact barrierTwoCode.swapXZ.hX.generatedBy.zero_mem
    · have heq : steps.sum = Pi.single 6 1 := funext fun q ↦ by
        by_cases hq : q = 6
        · subst hq
          simp only [Pi.single_eq_same]
          have hc : steps.sum 6 = 0 ∨ steps.sum 6 = 1 := by
            generalize steps.sum 6 = x; revert x; decide
          exact hc.resolve_left h6
        · simp only [Pi.single_eq_of_ne hq]; exact hsum0 q hq
      rw [heq, CSSXDecoder.decodes_iff]
      have hsyn0 : barrierTwoCode.swapXZ.hZ *ᵥ Pi.single (6 : Fin 7) (1 : ZMod 2) = 0 := by
        rw [CSSCode.hZ_swapXZ]; exact barrierTwoHX_mulVec_single6
      rw [hsyn0, (minWeightPauliDecoder barrierTwoCode).zDec.decode_zero, add_zero,
        Matrix.mem_generatedBy_iff]
      refine ⟨Pi.single 3 1, ?_⟩
      rw [CSSCode.hX_swapXZ]
      ext j
      simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, barrierTwoCode]
      fin_cases j <;> simp [barrierTwoHZ]

/-- Nontrivial `m = 1, f = 1` instantiation of `bravyi_haah_chernoff_memory_error_bound` on
`barrierTwoCode` with `barrierTwoBath β` and `codeSpaceMixedState barrierTwoCode`. -/
theorem barrierTwo_chernoff_bound_witness {β a t : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (codeSpaceMixedState barrierTwoCode -
      recoveryMap barrierTwoCode (minWeightPauliDecoder barrierTwoCode)
        (evolveState (barrierTwoBath β) (codeSpaceMixedState barrierTwoCode) t)).traceNorm ≤
      4 * ((2 * 1 + 1 : ℕ) : ℝ) * 1 * (Fintype.card (Fin 2) : ℝ) * t *
        ((2 : ℝ) ^ barrierTwoCode.toStabilizerCode.numLogicalQubits * Real.exp (-a * β * (1 : ℕ)) *
          (1 + Real.exp (-(1 - a) * β)) ^ (Fintype.card (Fin 4) + Fintype.card (Fin 3))) :=
  have hw := codeSpaceMixedState_witness barrierTwoCode
  bravyi_haah_chernoff_memory_error_bound (barrierTwoBath β)
    (minWeightPauliDecoder barrierTwoCode) barrierTwo_hasEnergyBarrier_two hβ ha hw.1 hw.2.1 ht
    zero_le_one

end BarrierTwoWitness

/-! ### 3. Non-Vacuity of `GoodQuantumTannerFamily` (`[[7, 1, 3]]` Steane Code) & Regimes -/

section SteaneFamilyWitness

/-- `[7, 4, 3]` Hamming parity-check matrix used for the `[[7, 1, 3]]` Steane CSS code. -/
@[expose] def steaneH : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ ((((j.1 + 1) / 2 ^ i.1) % 2 : ℕ) : ZMod 2)

/-- The `[[7, 1, 3]]` Steane CSS code (`hX = hZ = [7, 4, 3]` Hamming parity-check matrix). -/
@[expose] def steaneCSSCode : CSSCode (Fin 3) (Fin 3) (Fin 7) where
  hX := steaneH
  hZ := steaneH
  orth := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_seven]
    fin_cases i <;> fin_cases j <;> simp only [steaneH, Matrix.of_apply] <;> decide

private lemma steane_xCheckWeight_le :
    ∀ a : Fin 3, hammingNorm (steaneCSSCode.hX.row a) ≤ 4 := by
  intro a
  rw [hammingNorm, Finset.card_filter, Fin.sum_univ_seven]
  fin_cases a <;> simp only [steaneCSSCode, Matrix.row_apply, steaneH, Matrix.of_apply] <;> decide

private lemma steane_xCheckDegree_le :
    ∀ q : Fin 7, hammingNorm (steaneCSSCode.hX.col q) ≤ 3 := fun q ↦
  le_trans (Finset.card_filter_le _ _) (by simp)

private lemma steane_bit_val (q : Fin 7) (i : Fin 3) :
    (steaneH i q).val = ((q.1 + 1) / 2 ^ i.1) % 2 := by
  simp only [steaneH, Matrix.of_apply, ZMod.val_natCast]
  exact Nat.mod_mod _ 2

private lemma steane_col_ne_zero (q : Fin 7) : steaneH *ᵥ Pi.single q 1 ≠ 0 := by
  intro h
  have hi : ∀ i : Fin 3, ((q.1 + 1) / 2 ^ i.1) % 2 = 0 := fun i ↦ by
    have h1 := congrFun h i
    rw [mulVec_single_one] at h1
    have h2 := congrArg ZMod.val h1
    rw [steane_bit_val] at h2
    exact h2
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Nat.div_one] at h0 h1 h2
  have hlt := q.2
  omega

private lemma steane_col_inj {q₁ q₂ : Fin 7}
    (h : steaneH *ᵥ Pi.single q₁ 1 = steaneH *ᵥ Pi.single q₂ 1) : q₁ = q₂ := by
  have hi : ∀ i : Fin 3, ((q₁.1 + 1) / 2 ^ i.1) % 2 = ((q₂.1 + 1) / 2 ^ i.1) % 2 := fun i ↦ by
    have h1 := congrFun h i
    rw [mulVec_single_one, mulVec_single_one] at h1
    have h2 := congrArg ZMod.val h1
    rwa [steane_bit_val, steane_bit_val] at h2
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Nat.div_one] at h0 h1 h2
  exact Fin.ext (by omega)

private lemma steane_hasDistance_two :
    (minWeightXDecoder steaneCSSCode).HasDistance 2 := by
  intro e he
  let u := minWeightPreimage steaneCSSCode.hZ (steaneCSSCode.hZ *ᵥ e)
  have hle : hammingNorm u ≤ hammingNorm e := hammingNorm_minWeightPreimage_le steaneCSSCode.hZ
  have hsyn : steaneH *ᵥ u = steaneH *ᵥ e := mulVec_minWeightPreimage steaneCSSCode.hZ ⟨e, rfl⟩
  have heq : u = e := by
    by_cases he0 : e = 0
    · subst he0; simp [u, minWeightPreimage_zero]
    · obtain ⟨q, hq⟩ : ∃ q : Fin 7, e q ≠ 0 := by
        by_contra hall; push Not at hall; exact he0 (funext hall)
      have he_eq : e = Pi.single q 1 := eq_single_of_hammingNorm_le_one (by omega) hq
      have hu_ne : ∃ q' : Fin 7, u q' ≠ 0 := by
        by_contra hall; push Not at hall
        have hu0 : u = 0 := funext hall
        rw [hu0, Matrix.mulVec_zero, he_eq] at hsyn
        exact steane_col_ne_zero q hsyn.symm
      obtain ⟨q', hq'⟩ := hu_ne
      have hu_eq : u = Pi.single q' 1 := eq_single_of_hammingNorm_le_one (by omega) hq'
      have hqq' : q' = q := steane_col_inj (by rw [← hu_eq, ← he_eq]; exact hsyn)
      rw [← hqq'] at he_eq
      exact hu_eq.trans he_eq.symm
  rw [CSSXDecoder.decodes_iff]
  change e + u ∈ steaneCSSCode.hX.generatedBy
  rw [heq]
  have h0 : e + e = 0 := funext fun q ↦ by
    have hx : ∀ x : ZMod 2, x + x = 0 := by decide
    exact hx (e q)
  rw [h0]
  exact steaneCSSCode.hX.generatedBy.zero_mem

private lemma steane_hasLinearXConfinement :
    HasLinearXConfinement steaneCSSCode 1 1 := by
  intro e ⟨s, hs, hwt⟩
  refine ⟨s, hs, ?_⟩
  have horth : steaneCSSCode.hZ * steaneCSSCode.hXᵀ = 0 := steaneCSSCode.orth
  have hsZ : steaneCSSCode.hZ *ᵥ s = 0 :=
    Matrix.mem_checkedBy_iff.mp ((Matrix.generatedBy_le_checkedBy_iff.mpr horth) hs)
  have hsyn : steaneH *ᵥ (e + s) = steaneCSSCode.hZ *ᵥ e := by
    change steaneCSSCode.hZ *ᵥ (e + s) = steaneCSSCode.hZ *ᵥ e
    rw [Matrix.mulVec_add, hsZ, add_zero]
  have hnat : hammingNorm (e + s) ≤ xEnergyPenalty steaneCSSCode e := by
    rw [xEnergyPenalty_eq, ← hsyn]
    by_cases hv0 : e + s = 0
    · rw [hv0, hammingNorm_zero]; exact Nat.zero_le _
    · obtain ⟨q, hq⟩ : ∃ q : Fin 7, (e + s) q ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      have hv_eq := eq_single_of_hammingNorm_le_one hwt hq
      have hne : steaneH *ᵥ (e + s) ≠ 0 := by rw [hv_eq]; exact steane_col_ne_zero q
      have hpos : 0 < hammingNorm (steaneH *ᵥ (e + s)) := by
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, (steaneH *ᵥ (e + s)) i ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      omega
  simpa using (show (hammingNorm (e + s) : ℝ) ≤ (xEnergyPenalty steaneCSSCode e : ℝ) by
    exact_mod_cast hnat)

private lemma steane_numLogicalQubits :
    steaneCSSCode.toStabilizerCode.numLogicalQubits = 1 := by
  rw [CSSCode.numLogicalQubits_toStabilizerCode]
  have hrank : steaneH.rank = 3 := by
    have hle : steaneH.rank ≤ 3 := by
      simpa using Matrix.rank_le_card_height steaneH
    have hge : 3 ≤ steaneH.rank := by
      have hsurj : Function.Surjective (Matrix.mulVecLin steaneH) := by
        intro s
        refine ⟨fun q ↦ if q = 0 then s 0 else if q = 1 then s 1 else if q = 3 then s 2 else 0,
          ?_⟩
        ext i
        have h2 : (2 : ZMod 2) = 0 := rfl
        have h11 : (1 + 1 : ZMod 2) = 0 := rfl
        have h31 : (3 + 1 : ZMod 2) = 0 := rfl
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, steaneH, Fin.sum_univ_seven, h2, h11, h31]
      have htop : LinearMap.range (Matrix.mulVecLin steaneH) = ⊤ :=
        LinearMap.range_eq_top.mpr hsurj
      have hfr := congrArg (fun S : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦
        Module.finrank (ZMod 2) S) htop
      rw [finrank_top, Module.finrank_pi] at hfr
      change Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin steaneH)) = 3 at hfr
      rw [Matrix.rank, hfr]
    omega
  change Fintype.card (Fin 7) - steaneH.rank - steaneH.rank = 1
  simp [hrank]

/-- Concrete non-degenerate inhabitant of `GoodQuantumTannerFamily` constructed from the
`[[7, 1, 3]]` Steane CSS code (`k = 1`, `d = 3`, `HasDistance 2`, linear confinement `γ = 1`). -/
noncomputable def steaneFamily :
    GoodQuantumTannerFamily (fun _ : Unit ↦ Fin 3) (fun _ : Unit ↦ Fin 3) (fun _ : Unit ↦ Fin 7)
    where
  L _ := 7
  L_pos _ := by norm_num
  code _ := steaneCSSCode
  coords _ := LayerCoords.ofCardLe (by simp) (by simp) (by simp)
  w := 4
  w' := 3
  xCheckWeight_le _ := steane_xCheckWeight_le
  zCheckWeight_le _ := steane_xCheckWeight_le
  xCheckDegree_le _ := steane_xCheckDegree_le
  zCheckDegree_le _ := steane_xCheckDegree_le
  rateLower := 1 / 7
  rateLower_pos := by norm_num
  numLogicalQubits_ge _ := by rw [steane_numLogicalQubits]; norm_num
  confSlope := 1
  confSlope_pos := zero_lt_one
  confRange := 1 / 7
  confRange_pos := by norm_num
  dConf _ := 1
  dConf_ge _ := by norm_num
  xConfinement _ := steane_hasLinearXConfinement
  zConfinement _ := by
    simpa [hasLinearXConfinement_iff, xEnergyPenalty_eq, CSSCode.hX_swapXZ, CSSCode.hZ_swapXZ,
      steaneCSSCode] using steane_hasLinearXConfinement
  qtcd _ := minWeightPauliDecoder steaneCSSCode
  decDistConst := 2 / 7
  decDistConst_pos := by norm_num
  dDec _ := 2
  dDec_ge _ := by norm_num
  qtcd_xDistance _ := steane_hasDistance_two
  qtcd_zDistance _ := by
    simpa [minWeightPauliDecoder, minWeightXDecoder, CSSXDecoder.hasDistance_iff,
      CSSXDecoder.decodes_iff, CSSCode.hX_swapXZ, CSSCode.hZ_swapXZ, steaneCSSCode] using
      steane_hasDistance_two

/-- **Joint satisfiability of the Theorem 1 and Corollary parameter regimes**: for any positive
constants `c, v > 0`, threshold `L₀ : ℕ`, `0 < a < 1`, and `0 < κ₁ < κ₂`, there exist arbitrarily
large inverse temperatures `β ≥ β_min` and integer system sizes `L ≥ L₀` simultaneously
satisfying both the conservative regime `κ₁ e^{(1-a)β/3} ≤ L ≤ κ₂ e^{(1-a)β/3}` and the looser
regime `κ₁ √(a c β / v) e^{(1-a)β/2} ≤ L ≤ κ₂ √(a c β / v) e^{(1-a)β/2}`. -/
theorem scaling_regimes_jointly_satisfiable {c v a κ₁ κ₂ β_min : ℝ} (hc : 0 < c) (hv : 0 < v)
    (ha0 : 0 < a) (ha1 : a < 1) (hκ₁ : 0 < κ₁) (hκ12 : κ₁ < κ₂) (L₀ : ℕ) :
    (∃ β ≥ β_min, ∃ L : ℕ, L₀ ≤ L ∧
      κ₁ * Real.exp ((1 - a) * β / 3) ≤ (L : ℝ) ∧
      (L : ℝ) ≤ κ₂ * Real.exp ((1 - a) * β / 3)) ∧
    (∃ β ≥ β_min, ∃ L : ℕ, L₀ ≤ L ∧
      κ₁ * Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2) ≤ (L : ℝ) ∧
      (L : ℝ) ≤ κ₂ * Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hdiff : 0 < κ₂ - κ₁ := sub_pos.mpr hκ12
  constructor
  · let M := max 1 (max (1 / (κ₂ - κ₁)) ((L₀ : ℝ) / κ₁))
    let β := max β_min ((3 / (1 - a)) * Real.log M)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hexp_ge : M ≤ Real.exp ((1 - a) * β / 3) := by
      have h1 : Real.log M ≤ (1 - a) * β / 3 := by
        have hβ : (3 / (1 - a)) * Real.log M ≤ β := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ (1 - a) / 3)
        have hcancel : (1 - a) / 3 * ((3 / (1 - a)) * Real.log M) = Real.log M := by
          field_simp [h1a.ne']
        linarith
      rw [← Real.exp_log hM_pos]
      exact Real.exp_le_exp.mpr h1
    let L := ⌈κ₁ * Real.exp ((1 - a) * β / 3)⌉₊
    refine ⟨β, le_max_left _ _, L, ?_, Nat.le_ceil _, ?_⟩
    · have hL0 : (L₀ : ℝ) ≤ κ₁ * Real.exp ((1 - a) * β / 3) := by
        calc
          (L₀ : ℝ) = κ₁ * ((L₀ : ℝ) / κ₁) := by field_simp [hκ₁.ne']
          _ ≤ κ₁ * M := mul_le_mul_of_nonneg_left
              (le_trans (le_max_right _ _) (le_max_right _ _)) hκ₁.le
          _ ≤ κ₁ * Real.exp ((1 - a) * β / 3) := mul_le_mul_of_nonneg_left hexp_ge hκ₁.le
      exact_mod_cast le_trans hL0 (Nat.le_ceil _)
    · have hgap : 1 ≤ (κ₂ - κ₁) * Real.exp ((1 - a) * β / 3) := by
        calc
          1 = (κ₂ - κ₁) * (1 / (κ₂ - κ₁)) := by field_simp [hdiff.ne']
          _ ≤ (κ₂ - κ₁) * M := mul_le_mul_of_nonneg_left
              (le_trans (le_max_left _ _) (le_max_right _ _)) hdiff.le
          _ ≤ (κ₂ - κ₁) * Real.exp ((1 - a) * β / 3) := mul_le_mul_of_nonneg_left hexp_ge hdiff.le
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ κ₁ * Real.exp ((1 - a) * β / 3))
      linarith
  · let M := max 1 (max (1 / (κ₂ - κ₁)) ((L₀ : ℝ) / κ₁))
    let β := max (max β_min (v / (a * c))) ((2 / (1 - a)) * Real.log M)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hβ_sqrt : v / (a * c) ≤ β := le_trans (le_max_right _ _) (le_max_left _ _)
    have hsqrt_ge : 1 ≤ Real.sqrt (a * c * β / v) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
      have h1 := (div_le_iff₀ (mul_pos ha0 hc)).mp hβ_sqrt
      exact (one_le_div hv).mpr (by linarith)
    have hexp_ge : M ≤ Real.exp ((1 - a) * β / 2) := by
      have h1 : Real.log M ≤ (1 - a) * β / 2 := by
        have hβ : (2 / (1 - a)) * Real.log M ≤ β := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ (1 - a) / 2)
        have hcancel : (1 - a) / 2 * ((2 / (1 - a)) * Real.log M) = Real.log M := by
          field_simp [h1a.ne']
        linarith
      rw [← Real.exp_log hM_pos]
      exact Real.exp_le_exp.mpr h1
    have hS_ge : M ≤ Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2) := by
      calc
        M = 1 * M := (one_mul M).symm
        _ ≤ Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2) :=
            mul_le_mul hsqrt_ge hexp_ge hM_pos.le (by positivity)
    let L := ⌈κ₁ * Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2)⌉₊
    refine ⟨β, le_trans (le_max_left _ _) (le_max_left _ _), L, ?_, Nat.le_ceil _, ?_⟩
    · have hL0 : (L₀ : ℝ) ≤ κ₁ * Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2) := by
        calc
          (L₀ : ℝ) = κ₁ * ((L₀ : ℝ) / κ₁) := by field_simp [hκ₁.ne']
          _ ≤ κ₁ * M := mul_le_mul_of_nonneg_left
              (le_trans (le_max_right _ _) (le_max_right _ _)) hκ₁.le
          _ ≤ κ₁ * (Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2)) :=
              mul_le_mul_of_nonneg_left hS_ge hκ₁.le
          _ = κ₁ * Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2) := by ring
      exact_mod_cast le_trans hL0 (Nat.le_ceil _)
    · have hgap : 1 ≤ (κ₂ - κ₁) * (Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2)) := by
        calc
          1 = (κ₂ - κ₁) * (1 / (κ₂ - κ₁)) := by field_simp [hdiff.ne']
          _ ≤ (κ₂ - κ₁) * M := mul_le_mul_of_nonneg_left
              (le_trans (le_max_left _ _) (le_max_right _ _)) hdiff.le
          _ ≤ (κ₂ - κ₁) * (Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2)) :=
              mul_le_mul_of_nonneg_left hS_ge hdiff.le
      have hlt := Nat.ceil_lt_add_one
        (by positivity : 0 ≤ κ₁ * Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2))
      linarith

end SteaneFamilyWitness

/-! ### 4. Formalization Notes Counterexample Witnesses -/

section FormalizationNotesWitnesses

/-- Exposed `[[4, 2, 2]]` CSS code (`hX = hZ = [1, 1, 1, 1]`) for explicit syndrome-energy
evaluation in `fourTwoTwo_hamiltonian_sign_witness`. -/
@[expose] def fourTwoTwoExposed : CSSCode (Fin 1) (Fin 1) (Fin 4) where
  hX := Matrix.of fun _ _ ↦ 1
  hZ := Matrix.of fun _ _ ↦ 1
  orth := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one,
      Matrix.zero_apply, Fin.sum_univ_four]
    decide

/-- **Formalization Note 1 witness (`main.tex:407` vs L410–411)**: on the `[[4, 2, 2]]` CSS code,
the single-qubit error `X_0` has valid syndrome `s = (1, 0)` of energy `+1`, so `cssHamiltonian`
assigns eigenvalue `+1 > 0` while the negated sign formula `-cssHamiltonian` from `main.tex:407`
assigns `-1 < 0` (below the zero-energy ground space). -/
theorem fourTwoTwo_hamiltonian_sign_witness :
    let s : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) :=
      pauliSyndrome fourTwoTwoExposed (singlePauliX 0)
    syndromeProj fourTwoTwoExposed s ≠ 0 ∧
    cssHamiltonian fourTwoTwoExposed * syndromeProj fourTwoTwoExposed s =
      (1 : ℂ) • syndromeProj fourTwoTwoExposed s ∧
    (-cssHamiltonian fourTwoTwoExposed) * syndromeProj fourTwoTwoExposed s =
      (-1 : ℂ) • syndromeProj fourTwoTwoExposed s := by
  intro s
  have hval : ∃ P : PauliOp (Fin 4), pauliSyndrome fourTwoTwoExposed P = s :=
    ⟨singlePauliX 0, rfl⟩
  have hs_eq : s = (fun _ ↦ 1, 0) := by
    ext i
    · change (fourTwoTwoExposed.hZ *ᵥ (singlePauliX (0 : Fin 4)).xVec) i = 1
      have hx : (singlePauliX (0 : Fin 4)).xVec = Pi.single 0 1 := by
        funext j; simp [singlePauliX, PauliOp.ofLocalFactors_def, Pi.single_apply]
      rw [hx, mulVec_single_one]; rfl
    · change (fourTwoTwoExposed.hX *ᵥ (singlePauliX (0 : Fin 4)).zVec) i = 0
      have hz : (singlePauliX (0 : Fin 4)).zVec = 0 := by
        funext j; simp [singlePauliX, PauliOp.ofLocalFactors_def]
      rw [hz, Matrix.mulVec_zero]; rfl
  have hE : syndromeEnergy s = 1 := by
    rw [hs_eq, syndromeEnergy_mk, hammingNorm_zero, add_zero]
    simp [hammingNorm]
  have hne : syndromeProj fourTwoTwoExposed s ≠ 0 := by
    intro h0
    have htr := trace_syndromeProj_of_valid fourTwoTwoExposed hval
    rw [h0, Matrix.trace_zero] at htr
    have hpos : ((2 : ℂ) ^ fourTwoTwoExposed.toStabilizerCode.numLogicalQubits) ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    exact hpos htr.symm
  have hpos_eig : cssHamiltonian fourTwoTwoExposed * syndromeProj fourTwoTwoExposed s =
      (1 : ℂ) • syndromeProj fourTwoTwoExposed s := by
    simpa [hE] using cssHamiltonian_mul_syndromeProj fourTwoTwoExposed s
  have hneg_eig : (-cssHamiltonian fourTwoTwoExposed) * syndromeProj fourTwoTwoExposed s =
      (-1 : ℂ) • syndromeProj fourTwoTwoExposed s := by
    rw [Matrix.neg_mul, hpos_eig, neg_smul, one_smul]
  exact ⟨hne, hpos_eig, hneg_eig⟩

/-- **Formalization Note 2 witness (`main.tex:366`)**: on a Layer Code whose input code has check
weight `w = 2` and qubit degree `w' = 1` (so `w w' / 4 = 1 / 2`), a single-qubit grey-layer error
has Layer Code syndrome weight `ε = 1` while inducing effective input syndrome weight
`ε' = 1 > (w w' / 4) ε = 1 / 2`. -/
theorem syndrome_inflation_witness :
    let C : CSSCode (Fin 0) (Fin 1) (Fin 2) :=
      { hX := Matrix.of fun i _ ↦ Fin.elim0 i
        hZ := Matrix.of fun _ _ ↦ (1 : ZMod 2)
        orth := by ext i; exact Fin.elim0 i }
    let coords : LayerCoords (Fin 0) (Fin 2) (Fin 1) 0 1 1 :=
      LayerCoords.ofCardLe (by simp) (by simp) (by simp)
    (∀ a : Fin 0, hammingNorm (C.hX.row a) ≤ 2) ∧
    (∀ b : Fin 1, hammingNorm (C.hZ.row b) ≤ 2) ∧
    (∀ q : Fin 2, hammingNorm (C.hX.col q) ≤ 1) ∧
    (∀ q : Fin 2, hammingNorm (C.hZ.col q) ≤ 1) ∧
    ∃ e : LayerQubit (Fin 0) (Fin 2) (Fin 1) 0 1 1 → ZMod 2,
      xEnergyPenalty (layerCode C coords) e = 1 ∧
      hammingNorm (cmdStage3Parity C coords ((layerCode C coords).hZ *ᵥ e)) = 1 ∧
      ((2 : ℝ) * 1 / 4) * (xEnergyPenalty (layerCode C coords) e : ℝ) <
        (hammingNorm (cmdStage3Parity C coords ((layerCode C coords).hZ *ᵥ e)) : ℝ) := by
  intro C coords
  refine ⟨fun a ↦ Fin.elim0 a,
    fun b ↦ le_trans (Finset.card_filter_le _ _) (by simp),
    fun q ↦ le_trans (Finset.card_filter_le _ _) (by simp),
    fun q ↦ le_trans (Finset.card_filter_le _ _) (by simp), ?_⟩
  let q0 : Fin 2 := 0
  let p0 : GreyQubit 0 1 := Sum.inl ((0 : Fin 1), (0 : Fin 2))
  let e : LayerQubit (Fin 0) (Fin 2) (Fin 1) 0 1 1 → ZMod 2 :=
    mkThree 0 (Pi.single (q0, p0) 1) 0
  let r0 : RedZCheck 1 1 := (coords.yGrey q0, (0 : Fin 2))
  have hsyn : (layerCode C coords).hZ *ᵥ e =
      mkThree 0 0 (Pi.single ((0 : Fin 1), r0) (1 : ZMod 2)) := by
    ext idx
    rcases idx with ⟨a, _⟩ | ⟨q, c⟩ | ⟨b, y, z⟩
    · exact Fin.elim0 a
    · exact Fin.elim0 c.1
    · rw [layerHZ_mulVec_red]
      have hzero_red : (fun j : RedQubit 1 1 ↦ redPart e (b, j)) = 0 := by
        funext j; simp [e, redPart_mkThree]
      rw [hzero_red, Matrix.mulVec_zero]
      simp only [e, mkThree_red, bluePart_mkThree, greyPart_mkThree, Matrix.mulVec_zero,
        Pi.zero_apply, zero_add, add_zero]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, p0, layerBRG_apply_inl]
      have hb0 : b = 0 := Subsingleton.elim b 0
      subst hb0
      have hx0 : coords.xRed 0 = 0 := Fin.ext (Nat.lt_one_iff.mp (coords.xRed 0).2)
      have hC1 : C.hZ 0 q0 = 1 := rfl
      rw [hx0, hC1]
      by_cases hy : y = coords.yGrey q0 <;> by_cases hz : z = (0 : Fin 2) <;> simp [r0, hy, hz]
  have hpen : xEnergyPenalty (layerCode C coords) e = 1 := by
    rw [xEnergyPenalty_eq, hsyn]
    have hfilt : (Finset.univ.filter fun idx : LayerZCheck (Fin 0) (Fin 2) (Fin 1) 0 1 1 ↦
        mkThree (0 : Fin 0 × BlueZCheck 0 1 → ZMod 2) (0 : Fin 2 × GreyZCheck 0 1 → ZMod 2)
          (Pi.single ((0 : Fin 1), r0) (1 : ZMod 2)) idx ≠ 0) =
        {ThreeSector.red ((0 : Fin 1), r0)} := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases idx with ⟨a, _⟩ | ⟨q, c⟩ | r
      · exact Fin.elim0 a
      · exact Fin.elim0 c.1
      · simp only [mkThree_red, Pi.single_apply, ThreeSector.red.injEq]
        by_cases h : r = ((0 : Fin 1), r0) <;> simp [h]
    rw [hammingNorm, hfilt, Finset.card_singleton]
  have hzero3 : mkThree (0 : Fin 0 × BlueQubit 0 1 → ZMod 2)
      (0 : Fin 2 × GreyQubit 0 1 → ZMod 2) (0 : Fin 1 × RedQubit 1 1 → ZMod 2) = 0 := by
    funext x; rcases x with _ | _ | _ <;> rfl
  have hst1 : cmdStage1Blue ((layerCode C coords).hZ *ᵥ e) = 0 := by
    funext ⟨a, _⟩; exact Fin.elim0 a
  have hsyn1 : cmdSyndrome1 C coords ((layerCode C coords).hZ *ᵥ e) =
      (layerCode C coords).hZ *ᵥ e := by
    rw [cmdSyndrome1_eq, hst1, hzero3, Matrix.mulVec_zero, add_zero]
  have hst2 : cmdStage2Grey C coords ((layerCode C coords).hZ *ᵥ e) = 0 := by
    funext ⟨q, p⟩
    have h0 : (fun c : GreyZCheck 0 1 ↦
        greyPart (cmdSyndrome1 C coords ((layerCode C coords).hZ *ᵥ e)) (q, c)) = 0 := by
      funext c; exact Fin.elim0 c.1
    rw [cmdStage2Grey_apply, h0, mwpmGrey_zero]; rfl
  have hsyn2 : cmdSyndrome2 C coords ((layerCode C coords).hZ *ᵥ e) =
      (layerCode C coords).hZ *ᵥ e := by
    rw [cmdSyndrome2_eq, hst2, hsyn1, hzero3, Matrix.mulVec_zero, add_zero]
  have hpar : cmdStage3Parity C coords ((layerCode C coords).hZ *ᵥ e) = fun _ ↦ 1 := by
    funext b
    have hb0 : b = 0 := Subsingleton.elim b 0
    subst hb0
    rw [cmdStage3Parity_apply, hsyn2, hsyn]
    simp only [redPart_mkThree]
    rw [Finset.sum_eq_single r0]
    · simp
    · intro p _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpar_wt : hammingNorm (cmdStage3Parity C coords ((layerCode C coords).hZ *ᵥ e)) = 1 := by
    rw [hpar]; simp [hammingNorm]
  refine ⟨e, hpen, hpar_wt, ?_⟩
  rw [hpen, hpar_wt]; norm_num

/-- **Formalization Note 3 witness (`main.tex:183`)**: the lower-bound inequality `r L ≤ k` does
not imply the entropy upper bound `2^k ≤ 2^{r L}` used in the Theorem 1 proof
(e.g., `r = 1, L = 1, k = 2`). -/
theorem entropy_bound_direction_witness :
    ∃ r : ℝ, ∃ L k : ℕ, 0 < r ∧ r * (L : ℝ) ≤ (k : ℝ) ∧
      ¬ ((2 : ℝ) ^ k ≤ Real.exp (r * Real.log 2 * L)) := by
  refine ⟨1, 1, 2, zero_lt_one, by norm_num, ?_⟩
  have h : Real.exp (1 * Real.log 2 * (1 : ℕ)) = 2 := by
    rw [Nat.cast_one, one_mul, mul_one, Real.exp_log (by norm_num)]
  rw [h]; norm_num

end FormalizationNotesWitnesses

end Papers.arxiv_2510_09218
