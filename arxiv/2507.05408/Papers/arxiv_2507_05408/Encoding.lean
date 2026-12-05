module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barizien, Hugo Jacinto, Nicolas
   Sangouard, "Accessible Quantum Gates on Classical Stabilizer Codes", arXiv:2507.05408,
   https://arxiv.org/abs/2507.05408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05408.PauliSupport
public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Classical Stabilizer Codes, Encoding Isometries, and End Matter A–B

This module formalizes classical bit-flip stabilizer codes, orthogonal codespace projectors,
encoding isometries, logical gate intertwining, Eq. (1) (`eq:Xrule`), and End Matter A–B
(standard-form generator/parity-check orthogonality Eq. (6), codeword encoding Eqs. (7)–(8),
canonical isometry Eq. (9), change of basis Eq. (10), and canonical logical Pauli `Z`/`X`
implementations) of Barizien, Jacinto, and Sangouard (`arXiv:2507.05408`).

## Main definitions

* `Papers.arxiv_2507_05408.codeProj`: orthogonal projector onto `C.codeSubspace`.
* `Papers.arxiv_2507_05408.EncodingIsometry`: encoding isometry `S : E → C` with `Sᴴ * S = 1`
  and `S * Sᴴ = codeProj C`.
* `Papers.arxiv_2507_05408.MapsCode`, `Papers.arxiv_2507_05408.PreservesCode`,
  `Papers.arxiv_2507_05408.logicalOp`, `Papers.arxiv_2507_05408.logicalOpBetween`.
* `Papers.arxiv_2507_05408.classicalCSSCode`,
  `Papers.arxiv_2507_05408.classicalStabilizerCode`,
  `Papers.arxiv_2507_05408.blockClassicalCode`,
  `Papers.arxiv_2507_05408.heteroClassicalCode`.
* `Papers.arxiv_2507_05408.encodeWord` and `Papers.arxiv_2507_05408.canonicalIsometry`.

## Main results

* `Papers.arxiv_2507_05408.conj_logicalOpBetween`: intertwining
  `S₂ᴴ (U A Uᴴ) S₂ = U_L (S₁ᴴ A S₁) U_Lᴴ`.
* `Papers.arxiv_2507_05408.generatorMatrix_mul_parityCheckMatrix_transpose` (Eq. 6).
* `Papers.arxiv_2507_05408.canonicalIsometry` and
  `Papers.arxiv_2507_05408.encodingIsometry_changeOfBasis` (Eqs. 9–10).
* `Papers.arxiv_2507_05408.canonicalIsometry_conj_singlePauliZ`,
  `Papers.arxiv_2507_05408.canonicalIsometry_conj_singlePauliZ_physical`, and
  `Papers.arxiv_2507_05408.canonicalIsometry_conj_logicalX` (End Matter B).
* `Papers.arxiv_2507_05408.pauliX_subset_sandwich_eq_zero` (Eq. 1) and
  `Papers.arxiv_2507_05408.pauli_sandwich_eq_zero_of_block_support_lt`.
-/

public section

noncomputable section

open Complex Finset Matrix InformationTheory.Coding TauCeti
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2507_05408

/-! ### 1. Orthogonal codespace projector and encoding isometries -/

section CodeProj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal projection matrix `Π_C = |S|⁻¹ ∑_{P ∈ S} P` onto `C.codeSubspace` for any
stabilizer code `C : StabilizerCode ι`. -/
def codeProj (C : StabilizerCode ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  let _ : Fintype C.stabilizer := Fintype.ofFinite C.stabilizer
  ((Nat.card C.stabilizer : ℂ)⁻¹) • ∑ P : C.stabilizer, P.1.toMatrix

omit [DecidableEq ι] in
private lemma pauli_toMatrix_conjTranspose_eq_inv_aux (P : PauliOp ι) :
    P.toMatrixᴴ = (P⁻¹).toMatrix := by
  classical
  calc P.toMatrixᴴ
      = P.toMatrixᴴ * (P * P⁻¹).toMatrix := by simp
    _ = (P.toMatrixᴴ * P.toMatrix) * (P⁻¹).toMatrix := by
          rw [PauliOp.toMatrix_mul, Matrix.mul_assoc]
    _ = (P⁻¹).toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]

private lemma natCard_stabilizer_ne_zero (C : StabilizerCode ι) :
    (Nat.card C.stabilizer : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero, C.natCard_stabilizer]
  exact pow_ne_zero _ (by decide)

theorem pauli_mul_codeProj {C : StabilizerCode ι} {P : PauliOp ι} (hP : P ∈ C.stabilizer) :
    P.toMatrix * codeProj C = codeProj C := by
  let _ : Fintype C.stabilizer := Fintype.ofFinite C.stabilizer
  change P.toMatrix * (((Nat.card C.stabilizer : ℂ)⁻¹) •
    ∑ Q : C.stabilizer, Q.1.toMatrix) =
    ((Nat.card C.stabilizer : ℂ)⁻¹) • ∑ Q : C.stabilizer, Q.1.toMatrix
  rw [Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨P, hP⟩ : C.stabilizer)) _ _ fun Q ↦ ?_
  simp [PauliOp.toMatrix_mul]

theorem codeProj_mul_pauli {C : StabilizerCode ι} {P : PauliOp ι} (hP : P ∈ C.stabilizer) :
    codeProj C * P.toMatrix = codeProj C := by
  let _ : Fintype C.stabilizer := Fintype.ofFinite C.stabilizer
  change (((Nat.card C.stabilizer : ℂ)⁻¹) •
    ∑ Q : C.stabilizer, Q.1.toMatrix) * P.toMatrix =
    ((Nat.card C.stabilizer : ℂ)⁻¹) • ∑ Q : C.stabilizer, Q.1.toMatrix
  rw [Matrix.smul_mul, Matrix.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (⟨P, hP⟩ : C.stabilizer)) _ _ fun Q ↦ ?_
  simp [PauliOp.toMatrix_mul]

theorem codeProj_isHermitian (C : StabilizerCode ι) : (codeProj C).IsHermitian := by
  let _ : Fintype C.stabilizer := Fintype.ofFinite C.stabilizer
  change (codeProj C)ᴴ = codeProj C
  simp only [codeProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hreal : star ((Nat.card C.stabilizer : ℂ)⁻¹) = ((Nat.card C.stabilizer : ℂ)⁻¹) := by
    simp
  rw [hreal]
  congr 1
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [pauli_toMatrix_conjTranspose_eq_inv_aux, C.inv_eq_self P.2]

@[simp] theorem codeProj_conjTranspose (C : StabilizerCode ι) :
    (codeProj C)ᴴ = codeProj C :=
  codeProj_isHermitian C

@[simp] theorem codeProj_mul_self (C : StabilizerCode ι) :
    codeProj C * codeProj C = codeProj C := by
  let _ : Fintype C.stabilizer := Fintype.ofFinite C.stabilizer
  have hne : (Nat.card C.stabilizer : ℂ) ≠ 0 := natCard_stabilizer_ne_zero C
  conv_lhs => arg 1; rw [codeProj]
  rw [Matrix.smul_mul, Matrix.sum_mul]
  have hsum : (∑ P : C.stabilizer, P.1.toMatrix * codeProj C) =
      (Nat.card C.stabilizer : ℂ) • codeProj C := by
    rw [Finset.sum_congr rfl fun P _ ↦ pauli_mul_codeProj P.2, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsum, smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem toEuclideanLin_codeProj_mem (C : StabilizerCode ι) (ψ : QubitHilbert ι) :
    Matrix.toEuclideanLin (codeProj C) ψ ∈ C.codeSubspace := by
  rw [StabilizerCode.mem_codeSubspace_iff]
  intro P hP
  have hcomp : P.toLin ∘ₗ Matrix.toEuclideanLin (codeProj C) =
      Matrix.toEuclideanLin (P.toMatrix * codeProj C) := by
    let b := (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis
    have heq :=
      Matrix.toEuclideanLin_eq_toLin_orthonormal (𝕜 := ℂ) (m := ι → ZMod 2) (n := ι → ZMod 2)
    rw [PauliOp.toLin_def]
    simp only [heq]
    exact (Matrix.toLin_mul b b b P.toMatrix (codeProj C)).symm
  change (P.toLin ∘ₗ Matrix.toEuclideanLin (codeProj C)) ψ = Matrix.toEuclideanLin (codeProj C) ψ
  rw [hcomp, pauli_mul_codeProj hP]

theorem toEuclideanLin_codeProj_eq_self {C : StabilizerCode ι} {ψ : QubitHilbert ι}
    (hψ : ψ ∈ C.codeSubspace) :
    Matrix.toEuclideanLin (codeProj C) ψ = ψ := by
  let _ : Fintype C.stabilizer := Fintype.ofFinite C.stabilizer
  have hne : (Nat.card C.stabilizer : ℂ) ≠ 0 := natCard_stabilizer_ne_zero C
  rw [codeProj, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ P : C.stabilizer, Matrix.toEuclideanLin P.1.toMatrix ψ = ψ := fun P ↦ by
    rw [← PauliOp.toLin_def]
    exact (StabilizerCode.mem_codeSubspace_iff.mp hψ) P.1 P.2
  rw [Finset.sum_congr rfl fun P _ ↦ hterm P, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hne]

theorem mem_codeSubspace_iff_toEuclideanLin_codeProj {C : StabilizerCode ι}
    {ψ : QubitHilbert ι} :
    ψ ∈ C.codeSubspace ↔ Matrix.toEuclideanLin (codeProj C) ψ = ψ :=
  ⟨toEuclideanLin_codeProj_eq_self, fun h ↦ h ▸ toEuclideanLin_codeProj_mem C ψ⟩

/-- An encoding isometry `S : E → C` from logical space `QubitHilbert κ` onto the codespace of
`C : StabilizerCode ι`, characterized by `Sᴴ * S = 1` and `S * Sᴴ = codeProj C`
(`main.tex` lines 86–88 and 293–297). -/
@[ext]
structure EncodingIsometry {κ : Type*} [Fintype κ] [DecidableEq κ] (C : StabilizerCode ι) where
  /-- Matrix representation `S` in the computational bases. -/
  mat : Matrix (ι → ZMod 2) (κ → ZMod 2) ℂ
  /-- Isometry condition `Sᴴ S = I_E`. -/
  isometry : matᴴ * mat = 1
  /-- Range-projector condition `S Sᴴ = Π_C`. -/
  proj : mat * matᴴ = codeProj C

/-- A physical operator `U` maps the codespace of `C₁` into the codespace of `C₂`
(`main.tex` lines 131–132). -/
def MapsCode (C₁ C₂ : StabilizerCode ι) (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Prop :=
  ∀ ψ ∈ C₁.codeSubspace, Matrix.toEuclideanLin U ψ ∈ C₂.codeSubspace

/-- A physical operator `U` preserves the codespace `C.codeSubspace` (`main.tex` line 86). -/
def PreservesCode (C : StabilizerCode ι) (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Prop :=
  MapsCode C C U

/-- Logical operator `U_L = S₂ᴴ U S₁` induced by a code-switching physical operation `U`
(`main.tex` line 132). -/
def logicalOpBetween {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C₁ C₂ : StabilizerCode ι} (S₁ : EncodingIsometry (κ := κ) C₁)
    (S₂ : EncodingIsometry (κ := κ) C₂) (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  S₂.matᴴ * U * S₁.mat

/-- Logical operator `U_L = Sᴴ U S` induced by a codespace-preserving physical operation `U`
(`main.tex` line 87). -/
def logicalOp {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  logicalOpBetween S S U

theorem logicalOp_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    logicalOp S U = S.matᴴ * U * S.mat := by rfl

private lemma toEuclideanLin_mul_eq (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  let b := (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis
  have heq :=
    Matrix.toEuclideanLin_eq_toLin_orthonormal (𝕜 := ℂ) (m := ι → ZMod 2) (n := ι → ZMod 2)
  simp only [heq]
  exact Matrix.toLin_mul b b b A B

theorem mapsCode_iff_codeProj_mul {C₁ C₂ : StabilizerCode ι}
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} :
    MapsCode C₁ C₂ U ↔ codeProj C₂ * U * codeProj C₁ = U * codeProj C₁ := by
  constructor
  · intro hU
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro ψ
    rw [Matrix.mul_assoc, toEuclideanLin_mul_eq, toEuclideanLin_mul_eq,
      LinearMap.comp_apply, LinearMap.comp_apply]
    exact toEuclideanLin_codeProj_eq_self (hU _ (toEuclideanLin_codeProj_mem C₁ ψ))
  · intro h ψ hψ
    rw [mem_codeSubspace_iff_toEuclideanLin_codeProj]
    have hψ' := toEuclideanLin_codeProj_eq_self hψ
    have hlin := congrArg (fun M ↦ Matrix.toEuclideanLin M ψ) h
    rw [Matrix.mul_assoc, toEuclideanLin_mul_eq, toEuclideanLin_mul_eq,
      LinearMap.comp_apply, LinearMap.comp_apply, hψ'] at hlin
    exact hlin

theorem preservesCode_iff_codeProj_mul {C : StabilizerCode ι}
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} :
    PreservesCode C U ↔ codeProj C * U * codeProj C = U * codeProj C :=
  mapsCode_iff_codeProj_mul

/-- Trace of the codespace projector equals `2 ^ C.numLogicalQubits` for any stabilizer code. -/
theorem trace_codeProj (C : StabilizerCode ι) :
    (codeProj C).trace = (2 ^ C.numLogicalQubits : ℂ) := by
  let _ : Fintype C.stabilizer := Fintype.ofFinite C.stabilizer
  have hsum : (∑ P : C.stabilizer, P.1.toMatrix.trace) = (2 ^ Fintype.card ι : ℂ) := by
    rw [Finset.sum_eq_single (1 : C.stabilizer)]
    · change (1 : PauliOp ι).toMatrix.trace = (2 ^ Fintype.card ι : ℂ)
      rw [PauliOp.toMatrix_one]
      simp [Matrix.trace]
    · intro P _ hPne
      rw [PauliOp.trace_toMatrix]
      have hnt : ¬ (P.1.xVec = 0 ∧ P.1.zVec = 0) := by
        rintro ⟨hx, hz⟩
        apply hPne
        apply Subtype.ext
        have hph : P.1.phase = 0 := by
          have hP2 : P.1 * P.1 = 1 := by
            nth_rw 2 [← C.inv_eq_self P.2]
            exact mul_inv_cancel _
          have hph2 : (P.1 * P.1).phase = 0 := by rw [hP2]; simp
          simp only [PauliOp.phase_mul, hx, hz, Pi.zero_apply, Finset.sum_const_zero,
            ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at hph2
          have hcases : P.1.phase = 0 ∨ P.1.phase = 2 := by
            have : ∀ a : ZMod 4, a + a = 0 → a = 0 ∨ a = 2 := by decide
            exact this P.1.phase hph2
          rcases hcases with h0 | h2
          · exact h0
          · exfalso
            have hneg : P.1 = PauliOp.negOne := by
              ext q
              · rw [h2, PauliOp.phase_negOne]
              · rw [hx, PauliOp.xVec_negOne]
              · rw [hz, PauliOp.zVec_negOne]
            exact C.negOne_notMem (hneg ▸ P.2)
        ext q
        · simp [hph]
        · simp [hx]
        · simp [hz]
      simp [hnt]
    · intro hmem; exact (hmem (mem_univ _)).elim
  have htr : (codeProj C).trace =
      ((Nat.card C.stabilizer : ℂ)⁻¹) * (2 ^ Fintype.card ι : ℂ) := by
    change (((Nat.card C.stabilizer : ℂ)⁻¹) • ∑ P : C.stabilizer, P.1.toMatrix).trace = _
    rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, hsum]
  rw [htr, C.natCard_stabilizer]
  have hle : Module.finrank (ZMod 2) C.symplecticSubspace ≤ Fintype.card ι :=
    C.finrank_symplecticSubspace_le_card
  rw [C.numLogicalQubits_def]
  have hpow : (2 : ℂ) ^ Module.finrank (ZMod 2) C.symplecticSubspace *
      (2 : ℂ) ^ (Fintype.card ι - Module.finrank (ZMod 2) C.symplecticSubspace) =
      (2 : ℂ) ^ Fintype.card ι := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hne' : (2 : ℂ) ^ Module.finrank (ZMod 2) C.symplecticSubspace ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  push_cast
  rw [← hpow, ← mul_assoc, inv_mul_cancel₀ hne', one_mul]

/-- An isometric matrix `Smat` whose columns are stabilized by every `P ∈ C.stabilizer` and whose
domain has `Fintype.card κ = C.numLogicalQubits` satisfies `Smat * Smatᴴ = codeProj C`. -/
theorem encodingIsometry_proj_of_stabilized {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : StabilizerCode ι} (Smat : Matrix (ι → ZMod 2) (κ → ZMod 2) ℂ)
    (hiso : Smatᴴ * Smat = 1)
    (hstab : ∀ P ∈ C.stabilizer, P.toMatrix * Smat = Smat)
    (hk : C.numLogicalQubits = Fintype.card κ) :
    Smat * Smatᴴ = codeProj C := by
  let _ : Fintype C.stabilizer := Fintype.ofFinite C.stabilizer
  have hne : (Nat.card C.stabilizer : ℂ) ≠ 0 := natCard_stabilizer_ne_zero C
  have hPS : codeProj C * Smat = Smat := by
    change (((Nat.card C.stabilizer : ℂ)⁻¹) • ∑ P : C.stabilizer, P.1.toMatrix) * Smat = Smat
    rw [Matrix.smul_mul, Matrix.sum_mul]
    have hsum : (∑ P : C.stabilizer, P.1.toMatrix * Smat) = (Nat.card C.stabilizer : ℂ) • Smat := by
      rw [Finset.sum_congr rfl fun P _ ↦ hstab P.1 P.2, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hP_SS : codeProj C * (Smat * Smatᴴ) = Smat * Smatᴴ := by
    rw [← Matrix.mul_assoc, hPS]
  have hSS_P : (Smat * Smatᴴ) * codeProj C = Smat * Smatᴴ := by
    have h := congrArg Matrix.conjTranspose hP_SS
    simpa [Matrix.conjTranspose_mul, codeProj_conjTranspose] using h
  have hSS_idem : (Smat * Smatᴴ) * (Smat * Smatᴴ) = Smat * Smatᴴ := by
    calc (Smat * Smatᴴ) * (Smat * Smatᴴ)
        = Smat * (Smatᴴ * Smat) * Smatᴴ := by simp only [Matrix.mul_assoc]
      _ = Smat * Smatᴴ := by rw [hiso, Matrix.mul_one]
  let D := codeProj C - Smat * Smatᴴ
  have hDherm : Dᴴ = D := by
    simp [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, codeProj_conjTranspose]
  have hDidem : D * D = D := by
    simp only [D, sub_mul, mul_sub, codeProj_mul_self, hP_SS, hSS_P, hSS_idem]
    abel
  have hDtr : D.trace = 0 := by
    simp only [D, Matrix.trace_sub, trace_codeProj, hk]
    rw [Matrix.trace_mul_comm, hiso]
    simp [Matrix.trace]
  have hDD_tr : (Dᴴ * D).trace = 0 := by rw [hDherm, hDidem, hDtr]
  have hnorm_sum : ∑ u : ι → ZMod 2, ∑ v : ι → ZMod 2, Complex.normSq (D v u) = 0 := by
    have hre := congrArg Complex.re hDD_tr
    rw [Matrix.trace] at hre
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.zero_re] at hre
    have hterm : ∀ u v : ι → ZMod 2,
        (star (D v u) * D v u).re = Complex.normSq (D v u) := fun u v ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp
    simpa only [hterm] using hre
  have hD0 : D = 0 := by
    ext v u
    have hu0 : (∑ v' : ι → ZMod 2, Complex.normSq (D v' u)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg
        fun _ _ ↦ Complex.normSq_nonneg _)).mp hnorm_sum u (mem_univ u)
    have hv0 : Complex.normSq (D v u) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)).mp hu0 v (mem_univ v)
    exact Complex.normSq_eq_zero.mp hv0
  exact (sub_eq_zero.mp hD0).symm

/-- If a unitary `U` maps `C₁` into `C₂` and both admit encoding isometries from the same logical
space `κ`, then `U` intertwines the codespace projectors: `U * Π₁ = Π₂ * U`. -/
theorem mapsCode_intertwine_codeProj {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C₁ C₂ : StabilizerCode ι} (S₁ : EncodingIsometry (κ := κ) C₁)
    (S₂ : EncodingIsometry (κ := κ) C₂)
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (hmaps : MapsCode C₁ C₂ U) :
    U * codeProj C₁ = codeProj C₂ * U := by
  have hleft : codeProj C₂ * U * codeProj C₁ = U * codeProj C₁ :=
    mapsCode_iff_codeProj_mul.mp hmaps
  let U_L := S₂.matᴴ * U * S₁.mat
  have hS1 : codeProj C₁ * S₁.mat = S₁.mat := by
    rw [← S₁.proj, Matrix.mul_assoc, S₁.isometry, Matrix.mul_one]
  have hUL_unit_left : U_Lᴴ * U_L = 1 := by
    calc U_Lᴴ * U_L
        = S₁.matᴴ * Uᴴ * (S₂.mat * S₂.matᴴ) * U * S₁.mat := by
            simp only [U_L, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = S₁.matᴴ * Uᴴ * (codeProj C₂ * U * codeProj C₁) * S₁.mat := by
            rw [S₂.proj]; simp only [Matrix.mul_assoc, hS1]
      _ = S₁.matᴴ * (Uᴴ * U) * (codeProj C₁ * S₁.mat) := by
            rw [hleft]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU,
              Matrix.mul_one, hS1, S₁.isometry]
  have hUL_unit_right : U_L * U_Lᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hUL_unit_left)
  have hUS1 : U * S₁.mat = S₂.mat * U_L := by
    calc U * S₁.mat
        = U * (codeProj C₁ * S₁.mat) := by rw [hS1]
      _ = (codeProj C₂ * U * codeProj C₁) * S₁.mat := by
            rw [← Matrix.mul_assoc, hleft]
      _ = S₂.mat * (S₂.matᴴ * U * S₁.mat) := by
            rw [← S₂.proj, Matrix.mul_assoc, Matrix.mul_assoc, hS1]
            simp only [Matrix.mul_assoc]
  calc U * codeProj C₁
      = (U * S₁.mat) * S₁.matᴴ := by rw [← S₁.proj, Matrix.mul_assoc]
    _ = (S₂.mat * U_L) * S₁.matᴴ := by rw [hUS1]
    _ = S₂.mat * (U_L * U_Lᴴ) * (S₂.matᴴ * U) := by
          have h1 : S₁.matᴴ = U_Lᴴ * S₂.matᴴ * U := by
            calc S₁.matᴴ
                = (S₁.matᴴ * Uᴴ) * U := by
                    rw [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
                      Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.mul_one]
              _ = (U * S₁.mat)ᴴ * U := by rw [Matrix.conjTranspose_mul]
              _ = (S₂.mat * U_L)ᴴ * U := by rw [hUS1]
              _ = U_Lᴴ * S₂.matᴴ * U := by
                    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [h1]; simp only [Matrix.mul_assoc]
    _ = codeProj C₂ * U := by
          rw [hUL_unit_right, Matrix.mul_one, ← Matrix.mul_assoc, S₂.proj]

theorem logicalOpBetween_intertwine_left {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C₁ C₂ : StabilizerCode ι} (S₁ : EncodingIsometry (κ := κ) C₁)
    (S₂ : EncodingIsometry (κ := κ) C₂)
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (hmaps : MapsCode C₁ C₂ U) :
    S₂.matᴴ * U = logicalOpBetween S₁ S₂ U * S₁.matᴴ := by
  calc S₂.matᴴ * U
      = (S₂.matᴴ * S₂.mat) * S₂.matᴴ * U := by rw [S₂.isometry, Matrix.one_mul]
    _ = S₂.matᴴ * (codeProj C₂ * U) := by
          rw [← S₂.proj]; simp only [Matrix.mul_assoc]
    _ = S₂.matᴴ * (U * codeProj C₁) := by rw [mapsCode_intertwine_codeProj S₁ S₂ hU hmaps]
    _ = logicalOpBetween S₁ S₂ U * S₁.matᴴ := by
          rw [← S₁.proj, logicalOpBetween]; simp only [Matrix.mul_assoc]

theorem logicalOpBetween_intertwine_right {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C₁ C₂ : StabilizerCode ι} (S₁ : EncodingIsometry (κ := κ) C₁)
    (S₂ : EncodingIsometry (κ := κ) C₂)
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (hmaps : MapsCode C₁ C₂ U) :
    U * S₁.mat = S₂.mat * logicalOpBetween S₁ S₂ U := by
  calc U * S₁.mat
      = U * S₁.mat * (S₁.matᴴ * S₁.mat) := by rw [S₁.isometry, Matrix.mul_one]
    _ = (U * codeProj C₁) * S₁.mat := by
          rw [← S₁.proj]; simp only [Matrix.mul_assoc]
    _ = (codeProj C₂ * U) * S₁.mat := by rw [mapsCode_intertwine_codeProj S₁ S₂ hU hmaps]
    _ = S₂.mat * logicalOpBetween S₁ S₂ U := by
          rw [← S₂.proj, logicalOpBetween]; simp only [Matrix.mul_assoc]

theorem logicalOpBetween_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C₁ C₂ : StabilizerCode ι} (S₁ : EncodingIsometry (κ := κ) C₁)
    (S₂ : EncodingIsometry (κ := κ) C₂)
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (hmaps : MapsCode C₁ C₂ U) :
    logicalOpBetween S₁ S₂ U ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hr := logicalOpBetween_intertwine_right S₁ S₂ hU hmaps
  calc (logicalOpBetween S₁ S₂ U)ᴴ * logicalOpBetween S₁ S₂ U
      = (logicalOpBetween S₁ S₂ U)ᴴ * (S₂.matᴴ * S₂.mat) * logicalOpBetween S₁ S₂ U := by
          rw [S₂.isometry, Matrix.mul_one]
    _ = (S₂.mat * logicalOpBetween S₁ S₂ U)ᴴ * (S₂.mat * logicalOpBetween S₁ S₂ U) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (U * S₁.mat)ᴴ * (U * S₁.mat) := by rw [← hr]
    _ = S₁.matᴴ * (Uᴴ * U) * S₁.mat := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU,
            Matrix.mul_one, S₁.isometry]

/-- Intertwining identity (`main.tex` lines 123 and 132):
`S₂ᴴ (U A Uᴴ) S₂ = U_L (S₁ᴴ A S₁) U_Lᴴ`. -/
theorem conj_logicalOpBetween {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C₁ C₂ : StabilizerCode ι} (S₁ : EncodingIsometry (κ := κ) C₁)
    (S₂ : EncodingIsometry (κ := κ) C₂)
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (hmaps : MapsCode C₁ C₂ U)
    (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    S₂.matᴴ * (U * A * Uᴴ) * S₂.mat =
      logicalOpBetween S₁ S₂ U * (S₁.matᴴ * A * S₁.mat) * (logicalOpBetween S₁ S₂ U)ᴴ := by
  have hl := logicalOpBetween_intertwine_left S₁ S₂ hU hmaps
  have hdag : Uᴴ * S₂.mat = S₁.mat * (logicalOpBetween S₁ S₂ U)ᴴ := by
    have := congrArg Matrix.conjTranspose hl
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using this
  calc S₂.matᴴ * (U * A * Uᴴ) * S₂.mat
      = (S₂.matᴴ * U) * A * (Uᴴ * S₂.mat) := by simp only [Matrix.mul_assoc]
    _ = (logicalOpBetween S₁ S₂ U * S₁.matᴴ) * A * (S₁.mat * (logicalOpBetween S₁ S₂ U)ᴴ) := by
          rw [hl, hdag]
    _ = logicalOpBetween S₁ S₂ U * (S₁.matᴴ * A * S₁.mat) * (logicalOpBetween S₁ S₂ U)ᴴ := by
          simp only [Matrix.mul_assoc]

theorem logicalOp_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (hpres : PreservesCode C U) :
    logicalOp S U ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ :=
  logicalOpBetween_mem_unitaryGroup S S hU hpres

theorem conj_logicalOp {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (hpres : PreservesCode C U)
    (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    S.matᴴ * (U * A * Uᴴ) * S.mat =
      logicalOp S U * (S.matᴴ * A * S.mat) * (logicalOp S U)ᴴ :=
  conj_logicalOpBetween S S hU hpres A

/-- **End Matter A, Eq. (10)** (`eq:changeofbasis`, `main.tex` lines 301–306): any physical basis
change `V` preserving `C` together with a logical unitary `W` produces an encoding isometry
`S' = V S Wᴴ` that equals `S W̃ᴴ` for the unitary logical change of basis `W̃ = W (Sᴴ Vᴴ S)`. -/
theorem encodingIsometry_changeOfBasis {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    {V : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (hVpres : PreservesCode C V)
    {W : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ) :
    ∃ (S' : EncodingIsometry (κ := κ) C)
      (Wtilde : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ),
      S'.mat = V * S.mat * Wᴴ ∧
      Wtilde ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ ∧
      Wtilde = W * (S.matᴴ * Vᴴ * S.mat) ∧
      S'.mat = S.mat * Wtildeᴴ := by
  have hint := mapsCode_intertwine_codeProj S S hV hVpres
  have hS'_iso : (V * S.mat * Wᴴ)ᴴ * (V * S.mat * Wᴴ) = 1 := by
    calc (V * S.mat * Wᴴ)ᴴ * (V * S.mat * Wᴴ)
        = W * S.matᴴ * (Vᴴ * V) * S.mat * Wᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = W * (S.matᴴ * S.mat) * Wᴴ := by
            rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hV, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [S.isometry, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
              Matrix.mem_unitaryGroup_iff.mp hW]
  have hS'_proj : (V * S.mat * Wᴴ) * (V * S.mat * Wᴴ)ᴴ = codeProj C := by
    calc (V * S.mat * Wᴴ) * (V * S.mat * Wᴴ)ᴴ
        = V * S.mat * (Wᴴ * W) * S.matᴴ * Vᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = V * (S.mat * S.matᴴ) * Vᴴ := by
            rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hW, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (V * codeProj C) * Vᴴ := by rw [S.proj]
      _ = codeProj C * (V * Vᴴ) := by rw [hint, Matrix.mul_assoc]
      _ = codeProj C := by
            rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hV, Matrix.mul_one]
  let S' : EncodingIsometry (κ := κ) C := ⟨V * S.mat * Wᴴ, hS'_iso, hS'_proj⟩
  let Wtilde : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ := W * (S.matᴴ * Vᴴ * S.mat)
  have hVL : logicalOp S V ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ :=
    logicalOp_mem_unitaryGroup S hV hVpres
  have hVL_dag : S.matᴴ * Vᴴ * S.mat = (logicalOp S V)ᴴ := by
    simp [logicalOp_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hWtilde_unit : Wtilde ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ := by
    refine Submonoid.mul_mem _ hW ?_
    rw [hVL_dag, Matrix.mem_unitaryGroup_iff]
    change (logicalOp S V)ᴴ * ((logicalOp S V)ᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hVL
  have hVS : V * S.mat = S.mat * logicalOp S V :=
    logicalOpBetween_intertwine_right S S hV hVpres
  have hfactor : S'.mat = S.mat * Wtildeᴴ := by
    calc S'.mat
        = (V * S.mat) * Wᴴ := rfl
      _ = (S.mat * logicalOp S V) * Wᴴ := by rw [hVS]
      _ = S.mat * (W * (logicalOp S V)ᴴ)ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = S.mat * Wtildeᴴ := by rw [← hVL_dag]
  exact ⟨S', Wtilde, rfl, hWtilde_unit, rfl, hfactor⟩

/-- Any two encoding isometries `S, S'` of the same stabilizer code `C` differ by a unique logical
unitary change of basis `S' = S Wᴴ` (`main.tex` lines 301–306 and 332). -/
theorem encodingIsometry_eq_mul_unitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : StabilizerCode ι} (S S' : EncodingIsometry (κ := κ) C) :
    ∃ W ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ, S'.mat = S.mat * Wᴴ := by
  let W : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ := S'.matᴴ * S.mat
  have hW_unit : W ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    calc W * Wᴴ
        = S'.matᴴ * (S.mat * S.matᴴ) * S'.mat := by
            simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = S'.matᴴ * (S'.mat * S'.matᴴ) * S'.mat := by rw [S.proj, ← S'.proj]
      _ = (S'.matᴴ * S'.mat) * (S'.matᴴ * S'.mat) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S'.isometry, Matrix.mul_one]
  refine ⟨W, hW_unit, ?_⟩
  calc S'.mat
      = (S'.mat * S'.matᴴ) * S'.mat := by rw [Matrix.mul_assoc, S'.isometry, Matrix.mul_one]
    _ = (S.mat * S.matᴴ) * S'.mat := by rw [S'.proj, ← S.proj]
    _ = S.mat * Wᴴ := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]

end CodeProj

/-! ### 2. Classical bit-flip stabilizer codes -/

section ClassicalCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Classical bit-flip (`X`-error) CSS code defined by a binary parity-check matrix `H` with no
`X`-stabilizers (`rowX = Empty`). -/
def classicalCSSCode {σ : Type*} [Fintype σ] (H : Matrix σ ι (ZMod 2)) :
    CSSCode Empty σ ι where
  hX := Matrix.of fun e _ ↦ e.elim
  hZ := H
  orth := by ext e; exact e.elim

/-- Classical bit-flip stabilizer code associated to a binary linear code `L ≤ (ι → ZMod 2)`: its
stabilizer subgroup consists of all pure-`Z` Pauli operators `Z_z` with `z ∈ L.euclideanDual`. -/
def classicalStabilizerCode (L : LinearCode (ZMod 2) ι) : StabilizerCode ι where
  stabilizer :=
    { carrier := {P | P.phase = 0 ∧ P.xVec = 0 ∧ P.zVec ∈ L.euclideanDual}
      mul_mem' := by
        rintro P Q ⟨hp, hxP, hzP⟩ ⟨hq, hxQ, hzQ⟩
        refine ⟨?_, ?_, L.euclideanDual.add_mem hzP hzQ⟩
        · simp [hp, hq, hxQ]
        · simp [hxP, hxQ]
      one_mem' := ⟨rfl, rfl, L.euclideanDual.zero_mem⟩
      inv_mem' := by
        rintro P ⟨hp, hxP, hzP⟩
        exact ⟨by simp [hp, hxP], hxP, hzP⟩ }
  comm_stabilizer := by
    rintro P Q ⟨_, hxP, _⟩ ⟨_, hxQ, _⟩
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [hxP, hxQ]
  negOne_notMem := by
    rintro ⟨hph, -, -⟩
    rw [PauliOp.phase_negOne] at hph
    exact absurd hph (by decide)

@[simp] theorem mem_stabilizer_classicalStabilizerCode_iff {L : LinearCode (ZMod 2) ι}
    {P : PauliOp ι} :
    P ∈ (classicalStabilizerCode L).stabilizer ↔
      P.phase = 0 ∧ P.xVec = 0 ∧ P.zVec ∈ L.euclideanDual := Iff.rfl

theorem classicalCSSCode_toStabilizerCode_eq {σ : Type*} [Fintype σ]
    (H : Matrix σ ι (ZMod 2)) :
    (classicalCSSCode H).toStabilizerCode = classicalStabilizerCode H.checkedBy := by
  ext P
  simp only [CSSCode.mem_stabilizer_toStabilizerCode_iff,
    mem_stabilizer_classicalStabilizerCode_iff, classicalCSSCode]
  have hXbot : (Matrix.of (fun (e : Empty) (_ : ι) ↦ (e.elim : ZMod 2))).generatedBy = ⊥ := by
    rw [Matrix.generatedBy_eq_span_rows]
    simp only [Set.range_eq_empty, Submodule.span_empty]
  have hZdual : H.checkedBy.euclideanDual = H.generatedBy := by
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  rw [hXbot, Submodule.mem_bot, hZdual]

theorem numLogicalQubits_classicalStabilizerCode (L : LinearCode (ZMod 2) ι) :
    (classicalStabilizerCode L).numLogicalQubits = Module.finrank (ZMod 2) L := by
  rw [StabilizerCode.numLogicalQubits_def]
  let e : (classicalStabilizerCode L).symplecticSubspace ≃ₗ[ZMod 2] L.euclideanDual :=
    { toFun := fun v ↦ ⟨fun q ↦ (v.1 q).2, by
        obtain ⟨P, hP, hPv⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp v.2
        have hz : (fun q ↦ (v.1 q).2) = P.zVec := by
          funext q; rw [← hPv, PauliOp.symplecticVec_apply]
        rw [hz]; exact hP.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨fun q ↦ (0, z.1 q),
        StabilizerCode.mem_symplecticSubspace_iff.mpr
          ⟨PauliOp.pauliZ z.1,
            ⟨PauliOp.phase_pauliZ _, PauliOp.xVec_pauliZ _, by simp [z.2]⟩,
            by ext q <;> simp⟩⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        obtain ⟨P, hP, hPv⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp v.2
        funext q
        change (0, (v.1 q).2) = v.1 q
        rw [← hPv, PauliOp.symplecticVec_apply, hP.2.1, Pi.zero_apply]
      right_inv := fun _ ↦ rfl }
  have hsum := Submodule.finrank_add_finrank_euclideanDual L
  rw [e.finrank_eq]
  omega

/-- Dimension formula `k = n - ς` (`main.tex` line 82) when the `ς` parity-check rows are linearly
independent. -/
theorem numLogicalQubits_classicalCSSCode_of_linearIndependent {σ : Type*} [Fintype σ]
    (H : Matrix σ ι (ZMod 2)) (hli : LinearIndependent (ZMod 2) H.row) :
    (classicalCSSCode H).toStabilizerCode.numLogicalQubits =
      Fintype.card ι - Fintype.card σ := by
  rw [classicalCSSCode_toStabilizerCode_eq, numLogicalQubits_classicalStabilizerCode]
  have hcard :=
    TauCeti.LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
      (Matrix.isParityCheckMatrix_checkedBy H) hli
  have hle : Module.finrank (ZMod 2) H.checkedBy ≤ Fintype.card ι := by
    calc Module.finrank (ZMod 2) H.checkedBy
        ≤ Module.finrank (ZMod 2) (ι → ZMod 2) := Submodule.finrank_le _
      _ = Fintype.card ι := by simp
  omega

/-- For a classical CSS code, `CSSCode.distZ` (the `X`-error distance) equals the classical
Hamming minimum distance of `H.checkedBy`. -/
theorem distZ_classicalCSSCode {σ : Type*} [Fintype σ] (H : Matrix σ ι (ZMod 2)) :
    (classicalCSSCode H).distZ = Set.hammingMinDist (H.checkedBy : Set (ι → ZMod 2)) := by
  have hcoe : (H.checkedBy : Set (ι → ZMod 2)) = (H.checkedBy.toAddSubgroup : Set (ι → ZMod 2)) :=
    rfl
  rw [CSSCode.distZ_def, hcoe, Set.hammingMinDist_eq_sInf_hammingNorm]
  congr 1; ext w
  have hXbot : (classicalCSSCode H).hX.generatedBy = ⊥ := by
    rw [Matrix.generatedBy_eq_span_rows]
    simp [classicalCSSCode]
  simp only [Set.mem_ofPred_eq, hXbot, Submodule.mem_bot,
    Submodule.mem_toAddSubgroup, Matrix.mem_checkedBy_iff]
  rfl

private lemma prod_neg_one_pow_val_eq_dot {α : Type*} [Fintype α] (z v : α → ZMod 2) :
    (∏ q : α, (-1 : ℂ) ^ (z q * v q).val) = (-1 : ℂ) ^ (z ⬝ᵥ v).val := by
  classical
  have hadd : ∀ a b : ZMod 2, (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
    intro a b
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b with rfl | rfl <;>
      simp [hv1, (by decide : (1 : ZMod 2) + 1 = 0)]
  change (∏ q ∈ Finset.univ, (-1 : ℂ) ^ (z q * v q).val) =
    (-1 : ℂ) ^ (∑ q ∈ Finset.univ, z q * v q).val
  induction (Finset.univ : Finset α) using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, hadd, ih]

/-- For a classical stabilizer code `classicalStabilizerCode L`, the codespace projector is the
diagonal computational-basis projector onto `L`. -/
theorem codeProj_classicalStabilizerCode (L : LinearCode (ZMod 2) ι)
    [DecidablePred (· ∈ L)] :
    codeProj (classicalStabilizerCode L) =
      Matrix.diagonal (fun v : ι → ZMod 2 ↦ if v ∈ L then (1 : ℂ) else 0) := by
  let _ : Fintype (classicalStabilizerCode L).stabilizer :=
    Fintype.ofFinite (classicalStabilizerCode L).stabilizer
  let _ : Fintype L.euclideanDual := Fintype.ofFinite L.euclideanDual
  let e : L.euclideanDual ≃ (classicalStabilizerCode L).stabilizer :=
    { toFun := fun z ↦ ⟨PauliOp.pauliZ z.1,
        ⟨PauliOp.phase_pauliZ _, PauliOp.xVec_pauliZ _, by simp [z.2]⟩⟩
      invFun := fun P ↦ ⟨P.1.zVec, P.2.2.2⟩
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun P ↦ by
        apply Subtype.ext; ext q
        · simp [P.2.1]
        · simp [P.2.2.1]
        · simp }
  have hcard : Nat.card (classicalStabilizerCode L).stabilizer =
      Nat.card L.euclideanDual := (Nat.card_congr e).symm
  have hne : (Nat.card L.euclideanDual : ℂ) ≠ 0 := by
    rw [← hcard]; exact natCard_stabilizer_ne_zero (classicalStabilizerCode L)
  ext u v
  simp only [codeProj, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.diagonal_apply]
  have hsum_eq : (∑ P : (classicalStabilizerCode L).stabilizer, P.1.toMatrix u v) =
      ∑ z : L.euclideanDual, (PauliOp.pauliZ z.1).toMatrix u v :=
    (Fintype.sum_equiv e (fun z : L.euclideanDual ↦ (PauliOp.pauliZ z.1).toMatrix u v)
      (fun P : (classicalStabilizerCode L).stabilizer ↦ P.1.toMatrix u v) (fun _ ↦ rfl)).symm
  rw [hsum_eq, hcard]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ, add_zero,
      PauliOp.phase_pauliZ, ZMod.val_zero, pow_zero, one_mul, PauliOp.zVec_pauliZ]
    simp_rw [prod_neg_one_pow_val_eq_dot]
    by_cases hu : u ∈ L
    · simp only [hu, ↓reduceIte]
      have hterm : ∀ z : L.euclideanDual, (-1 : ℂ) ^ (z.1 ⬝ᵥ u).val = 1 := fun z ↦ by
        have hdot : z.1 ⬝ᵥ u = 0 := (Submodule.mem_euclideanDual'.mp z.2) u hu
        simp [hdot]
      rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hne]
    · simp only [hu, ↓reduceIte]
      have hnot : u ∉ L.euclideanDual.euclideanDual := by
        rwa [Submodule.euclideanDual_euclideanDual]
      rw [Submodule.mem_euclideanDual] at hnot
      push Not at hnot
      obtain ⟨z₀, hz₀, hdot0⟩ := hnot
      have hdot1 : z₀ ⬝ᵥ u = 1 :=
        ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (z₀ ⬝ᵥ u)).resolve_left hdot0
      set S : ℂ := ∑ z : L.euclideanDual, (-1 : ℂ) ^ (z.1 ⬝ᵥ u).val
      have hshift : S = -S := by
        symm; rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.addLeft (⟨z₀, hz₀⟩ : L.euclideanDual)) _ _ fun z ↦ ?_
        change -((-1 : ℂ) ^ (z.1 ⬝ᵥ u).val) = (-1 : ℂ) ^ ((z₀ + z.1) ⬝ᵥ u).val
        rw [add_dotProduct, hdot1]
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (z.1 ⬝ᵥ u) with h0 | h1
        · rw [h0, add_zero]; simp [ZMod.val_one]
        · rw [h1, (by decide : (1 : ZMod 2) + 1 = 0)]; simp [ZMod.val_one]
      have hS0 : S = 0 := by linear_combination (1 / 2 : ℂ) * hshift
      rw [hS0, mul_zero]
  · simp only [huv, ↓reduceIte, PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ, add_zero,
      Finset.sum_const_zero, mul_zero]

end ClassicalCode

/-! ### 3. End Matter A & B: canonical isometry and logical Pauli `Z` / `X` -/

section EncodeWordBasic

variable {ι : Type*}

/-- **End Matter A, Eq. (6)** (`eq:orthogonality`, `main.tex` lines 259–261): the standard-form
generator matrix `G = [I_k | P]` and parity-check matrix `H = [-Pᵀ | I_{n-k}]` associated to an
information set `s` are orthogonal: `∑ i, (g_r)_i (h_t)_i = 0`. -/
theorem generatorMatrix_mul_parityCheckMatrix_transpose [Fintype ι]
    {L : LinearCode (ZMod 2) ι} {s : Finset ι} (h : IsInformationSet L (s : Set ι)) :
    h.generatorMatrix * h.parityCheckMatrixᵀ = 0 := by
  have hG : L.IsGeneratorMatrix h.generatorMatrix :=
    (TauCeti.LinearCode.isGeneratorMatrix_def L _).mpr h.generatedBy_generatorMatrix
  have hH : L.IsParityCheckMatrix h.parityCheckMatrix :=
    (TauCeti.LinearCode.isParityCheckMatrix_def L _).mpr h.checkedBy_parityCheckMatrix
  have h1 := TauCeti.LinearCode.IsGeneratorMatrix.mul_transpose_eq_zero hG hH
  have h2 := congrArg Matrix.transpose h1
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h2

/-- **End Matter A, Eqs. (7)–(8)** (`Gepsilon`, `Gepsilonbis`, `main.tex` lines 270–277): classical
codeword `G_ε = ε G` associated to logical bitstring `ε : s → ZMod 2`. -/
def encodeWord {L : LinearCode (ZMod 2) ι} {s : Finset ι} (h : IsInformationSet L (s : Set ι))
    (ε : s → ZMod 2) : ι → ZMod 2 :=
  ε ᵥ* h.generatorMatrix

theorem encodeWord_eq_equiv_symm {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) (ε : s → ZMod 2) :
    encodeWord h ε = (h.equiv.symm ε : ι → ZMod 2) :=
  h.vecMul_generatorMatrix ε

theorem encodeWord_mem {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) (ε : s → ZMod 2) :
    encodeWord h ε ∈ L := by
  rw [encodeWord_eq_equiv_symm]; exact (h.equiv.symm ε).2

/-- Eq. (8) (`Gepsilonbis`): on the information-set qubits `j ∈ s`, `(G_ε)_j = ε_j`. -/
@[simp] theorem encodeWord_apply_mem {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) (ε : s → ZMod 2) (j : s) :
    encodeWord h ε j.1 = ε j := by
  rw [encodeWord_eq_equiv_symm]
  exact h.equiv_symm_apply ε j

theorem encodeWord_injective {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) :
    Function.Injective (encodeWord h) := by
  intro ε₁ ε₂ heq
  funext j
  rw [← encodeWord_apply_mem h ε₁ j, ← encodeWord_apply_mem h ε₂ j, heq]

theorem mem_code_iff_exists_encodeWord {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) {v : ι → ZMod 2} :
    v ∈ L ↔ ∃ ε : s → ZMod 2, encodeWord h ε = v := by
  constructor
  · intro hv
    refine ⟨h.equiv ⟨v, hv⟩, ?_⟩
    rw [encodeWord_eq_equiv_symm, LinearEquiv.symm_apply_apply]
  · rintro ⟨ε, rfl⟩
    exact encodeWord_mem h ε

end EncodeWordBasic

section CanonicalIsometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **End Matter A, Eq. (9)** (`eq:isometry`, `main.tex` lines 294–297): the canonical encoding
isometry `S = ∑_ε |G_ε⟩⟨ε|` from `QubitHilbert s` onto `classicalStabilizerCode L`. -/
def canonicalIsometry {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) :
    EncodingIsometry (κ := s) (classicalStabilizerCode L) where
  mat := Matrix.of fun u ε ↦ if u = encodeWord h ε then 1 else 0
  isometry := by
    ext ε₁ ε₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (encodeWord h ε₁)]
    · by_cases heq : ε₁ = ε₂
      · subst heq; simp
      · have hne : encodeWord h ε₁ ≠ encodeWord h ε₂ := fun h' ↦ heq (encodeWord_injective h h')
        simp [heq, hne]
    · intro u _ hu; simp [hu]
    · intro hmem; exact (hmem (mem_univ _)).elim
  proj := by
    classical
    rw [codeProj_classicalStabilizerCode]
    ext u v
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      by_cases hu : u ∈ L
      · simp only [hu, ↓reduceIte]
        obtain ⟨ε₀, hε₀⟩ := (mem_code_iff_exists_encodeWord h).mp hu
        rw [Finset.sum_eq_single ε₀]
        · simp [hε₀]
        · intro ε _ hne
          have hne' : u ≠ encodeWord h ε := by
            rw [← hε₀]; exact fun h' ↦ hne (encodeWord_injective h h').symm
          simp [hne']
        · intro hmem; exact (hmem (mem_univ _)).elim
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun ε _ ↦ ?_
        have hne : u ≠ encodeWord h ε := fun h' ↦ hu (h' ▸ encodeWord_mem h ε)
        simp [hne]
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun ε _ ↦ ?_
      by_cases hu : u = encodeWord h ε
      · have hv : v ≠ encodeWord h ε := fun h' ↦ huv (hu.trans h'.symm)
        simp [hv]
      · simp [hu]

theorem canonicalIsometry_apply {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) (u : ι → ZMod 2) (ε : s → ZMod 2) :
    (canonicalIsometry h).mat u ε = if u = encodeWord h ε then 1 else 0 := by rfl

/-- Every classical binary linear code admits an information set and canonical isometry. -/
theorem exists_canonicalIsometry (L : LinearCode (ZMod 2) ι) :
    ∃ (s : Finset ι) (_h : IsInformationSet L (s : Set ι)),
      s.card = Module.finrank (ZMod 2) L ∧
        Nonempty (EncodingIsometry (κ := s) (classicalStabilizerCode L)) := by
  obtain ⟨t, ht_fin, ht⟩ := TauCeti.exists_isInformationSet L
  let s : Finset ι := ht_fin.toFinset
  have hs_coe : (s : Set ι) = t := ht_fin.coe_toFinset
  have hs : IsInformationSet L (s : Set ι) := hs_coe ▸ ht
  have hcard : s.card = Module.finrank (ZMod 2) L := by
    have hnc := hs.ncard_eq_finrank
    rwa [Set.ncard_coe_finset] at hnc
  exact ⟨s, hs, hcard, ⟨canonicalIsometry hs⟩⟩

private lemma singlePauliZ_eq_pauliZ {α : Type*} [DecidableEq α] (q : α) :
    singlePauliZ q = PauliOp.pauliZ (Pi.single q 1) := by
  ext <;> simp

/-- **End Matter B** (`main.tex` lines 310–325): under the canonical isometry, any physical
`PauliOp.pauliZ z` projects to the logical `PauliOp.pauliZ (h.generatorMatrix *ᵥ z)`. -/
theorem canonicalIsometry_conj_pauliZ {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) (z : ι → ZMod 2) :
    (canonicalIsometry h).matᴴ * (PauliOp.pauliZ z).toMatrix * (canonicalIsometry h).mat =
      (PauliOp.pauliZ (h.generatorMatrix *ᵥ z)).toMatrix := by
  ext ε₁ ε₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, canonicalIsometry_apply]
  rw [Finset.sum_eq_single (encodeWord h ε₂)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (encodeWord h ε₁)]
    · simp only [↓reduceIte, star_one, one_mul, PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ,
        add_zero, PauliOp.phase_pauliZ, ZMod.val_zero, pow_zero, PauliOp.zVec_pauliZ]
      by_cases heq : ε₁ = ε₂
      · subst heq
        simp only [↓reduceIte, prod_neg_one_pow_val_eq_dot]
        have hdot : z ⬝ᵥ encodeWord h ε₁ = (h.generatorMatrix *ᵥ z) ⬝ᵥ ε₁ := by
          rw [encodeWord, dotProduct_comm z, ← Matrix.dotProduct_mulVec, dotProduct_comm]
        rw [hdot]
      · have hne : encodeWord h ε₁ ≠ encodeWord h ε₂ :=
          fun h' ↦ heq (encodeWord_injective h h')
        simp [heq, hne]
    · intro u _ hu; simp [hu]
    · intro hmem; exact (hmem (mem_univ _)).elim
  · intro v _ hv; simp [hv]
  · intro hmem; exact (hmem (mem_univ _)).elim

/-- **End Matter B** (`main.tex` lines 310–322): for `j ∈ s`, a single physical `Z^(j)` implements
the logical Pauli `Z` operator on logical qubit `j`. -/
theorem canonicalIsometry_conj_singlePauliZ {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) (j : s) :
    (canonicalIsometry h).matᴴ * (singlePauliZ j.1).toMatrix * (canonicalIsometry h).mat =
      (singlePauliZ j).toMatrix := by
  rw [singlePauliZ_eq_pauliZ, canonicalIsometry_conj_pauliZ, singlePauliZ_eq_pauliZ]
  congr 2
  ext r
  rw [Matrix.mulVec_single_one]
  have hsub := congrFun₂ h.generatorMatrix_submatrix r j
  simpa [Matrix.submatrix_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hsub

/-- **End Matter B** (`main.tex` line 324): reciprocally, a single physical `Z^(i)` on any qubit
`i ∈ ι` implements `⨂_{j ∈ s} (Z_L^(j))^(G_{j, i})`. -/
theorem canonicalIsometry_conj_singlePauliZ_physical {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) (i : ι) :
    (canonicalIsometry h).matᴴ * (singlePauliZ i).toMatrix * (canonicalIsometry h).mat =
      (PauliOp.pauliZ (fun j : s ↦ h.generatorMatrix j i)).toMatrix := by
  rw [singlePauliZ_eq_pauliZ, canonicalIsometry_conj_pauliZ]
  congr 2
  ext j
  rw [Matrix.mulVec_single_one]
  rfl

/-- **End Matter B** (`main.tex` line 323): every logical `Z_α` (`α : s → ZMod 2`) is implemented by
a physical `Z` string supported inside `s` (weight at most `k = s.card`). -/
theorem canonicalIsometry_exists_physical_pauliZ {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) (α : s → ZMod 2) :
    ∃ z : ι → ZMod 2,
      (PauliOp.pauliZ z).support ⊆ s ∧
      (canonicalIsometry h).matᴴ * (PauliOp.pauliZ z).toMatrix * (canonicalIsometry h).mat =
        (PauliOp.pauliZ α).toMatrix := by
  let z : ι → ZMod 2 := fun i ↦ if hi : i ∈ s then α ⟨i, hi⟩ else 0
  refine ⟨z, ?_, ?_⟩
  · intro q hq
    rw [PauliOp.mem_support_iff, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply] at hq
    by_contra hqs
    simp [z, hqs] at hq
  · rw [canonicalIsometry_conj_pauliZ]
    congr 2
    ext r
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single r.1]
    · have hsub : h.generatorMatrix r r.1 = 1 := by
        simpa [Matrix.submatrix_apply, Matrix.one_apply] using
          congrFun₂ h.generatorMatrix_submatrix r r
      rw [hsub, one_mul]
      simp [z]
    · intro i _ hi
      by_cases his : i ∈ s
      · have hne : (⟨i, his⟩ : (s : Set ι)) ≠ r := fun heq ↦ hi (congrArg Subtype.val heq)
        have hsub : h.generatorMatrix r i = 0 := by
          rw [h.generatorMatrix_apply]
          change (h.equiv.symm _ : ι → ZMod 2) (⟨i, his⟩ : (s : Set ι)).1 = 0
          rw [h.equiv_symm_apply]
          simp [hne]
        rw [hsub, zero_mul]
      · simp [z, his]
    · intro hmem; exact (hmem (mem_univ _)).elim

/-- **End Matter B** (`main.tex` line 328): the `j`-th row `g_j` of the generator matrix `G`
defines a physical `X`-string preserving `classicalStabilizerCode L` and implementing logical
Pauli `X` on logical qubit `j`. -/
theorem canonicalIsometry_conj_logicalX {L : LinearCode (ZMod 2) ι} {s : Finset ι}
    (h : IsInformationSet L (s : Set ι)) (j : s) :
    PreservesCode (classicalStabilizerCode L) (PauliOp.pauliX (h.generatorMatrix j)).toMatrix ∧
    (canonicalIsometry h).matᴴ * (PauliOp.pauliX (h.generatorMatrix j)).toMatrix *
        (canonicalIsometry h).mat =
      (singlePauliX j).toMatrix := by
  have hgj_mem : h.generatorMatrix j ∈ L := by
    have hmem : h.generatorMatrix j ∈ h.generatorMatrix.generatedBy :=
      h.generatorMatrix.row_mem_generatedBy j
    rwa [h.generatedBy_generatorMatrix] at hmem
  have hpres : PreservesCode (classicalStabilizerCode L)
      (PauliOp.pauliX (h.generatorMatrix j)).toMatrix := by
    classical
    rw [PreservesCode, mapsCode_iff_codeProj_mul, codeProj_classicalStabilizerCode]
    ext u v
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, PauliOp.toMatrix_apply,
      PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, PauliOp.phase_pauliX, ZMod.val_zero, pow_zero,
      Pi.zero_apply, zero_mul, prod_const_one, mul_one]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      mem_univ, ↓reduceIte]
    by_cases hv : v ∈ L
    · by_cases huv : u = v + h.generatorMatrix j
      · subst huv
        simp [hv, L.add_mem hv hgj_mem]
      · simp [huv]
    · simp [hv]
  refine ⟨hpres, ?_⟩
  have hrow_add : ∀ ε : s → ZMod 2,
      encodeWord h ε + h.generatorMatrix j = encodeWord h (ε + Pi.single j 1) := fun ε ↦ by
    rw [encodeWord, encodeWord, Matrix.add_vecMul]
    congr 1
    ext i
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  ext ε₁ ε₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, canonicalIsometry_apply]
  rw [Finset.sum_eq_single (encodeWord h ε₂)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (encodeWord h ε₁)]
    · simp only [↓reduceIte, star_one, one_mul, PauliOp.toMatrix_apply, PauliOp.xVec_pauliX,
        PauliOp.zVec_pauliX, PauliOp.phase_pauliX, singlePauliX_xVec, singlePauliX_zVec,
        singlePauliX_phase, ZMod.val_zero, pow_zero, Pi.zero_apply, zero_mul, prod_const_one,
        mul_one, hrow_add]
      by_cases heq : ε₁ = ε₂ + Pi.single j 1
      · simp [heq]
      · have hne : encodeWord h ε₁ ≠ encodeWord h (ε₂ + Pi.single j 1) :=
          fun h' ↦ heq (encodeWord_injective h h')
        simp [heq, hne]
    · intro u _ hu; simp [hu]
    · intro hmem; exact (hmem (mem_univ _)).elim
  · intro v _ hv; simp [hv]
  · intro hmem; exact (hmem (mem_univ _)).elim

end CanonicalIsometry

/-! ### 4. Eq. (1) (`eq:Xrule`) and multi-block classical stabilizer codes -/

section XRule

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Core vanishing lemma underlying **Eq. (1)** (`eq:Xrule`, `main.tex` lines 106–109): for any
classical code `L` and any Pauli operator `P` whose `X`-vector `P.xVec` is not a codeword of `L`,
`codeProj (classicalStabilizerCode L) * P.toMatrix * codeProj (classicalStabilizerCode L) = 0`. -/
theorem codeProj_mul_pauli_mul_codeProj_eq_zero {L : LinearCode (ZMod 2) ι}
    {P : PauliOp ι} (hx : P.xVec ∉ L) :
    codeProj (classicalStabilizerCode L) * P.toMatrix *
      codeProj (classicalStabilizerCode L) = 0 := by
  classical
  rw [codeProj_classicalStabilizerCode]
  ext u v
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.zero_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  by_cases hu : u ∈ L
  · by_cases hv : v ∈ L
    · simp only [hu, hv, ↓reduceIte, one_mul, mul_one, PauliOp.toMatrix_apply]
      have hne : u ≠ v + P.xVec := by
        intro heq
        apply hx
        have hsum : u + v = P.xVec := by
          rw [heq, add_comm v, add_assoc]
          have hv2 : v + v = 0 := funext fun q ↦ (by decide : ∀ a : ZMod 2, a + a = 0) (v q)
          rw [hv2, add_zero]
        rw [← hsum]
        exact L.add_mem hu hv
      simp [hne]
    · simp [hv]
  · simp [hu]

/-- For any encoding isometry `S` of `classicalStabilizerCode L` and any Pauli operator `P` with
`P.xVec ∉ L`, `Sᴴ P S = 0`. -/
theorem pauli_sandwich_eq_zero_of_xVec_notMem {κ : Type*} [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι} (S : EncodingIsometry (κ := κ) (classicalStabilizerCode L))
    {P : PauliOp ι} (hx : P.xVec ∉ L) :
    S.matᴴ * P.toMatrix * S.mat = 0 := by
  have hS_left : S.matᴴ * codeProj (classicalStabilizerCode L) = S.matᴴ := by
    rw [← S.proj, ← Matrix.mul_assoc, S.isometry, Matrix.one_mul]
  have hS_right : codeProj (classicalStabilizerCode L) * S.mat = S.mat := by
    rw [← S.proj, Matrix.mul_assoc, S.isometry, Matrix.mul_one]
  calc S.matᴴ * P.toMatrix * S.mat
      = (S.matᴴ * codeProj (classicalStabilizerCode L)) * P.toMatrix *
          (codeProj (classicalStabilizerCode L) * S.mat) := by rw [hS_left, hS_right]
    _ = S.matᴴ * (codeProj (classicalStabilizerCode L) * P.toMatrix *
          codeProj (classicalStabilizerCode L)) * S.mat := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [codeProj_mul_pauli_mul_codeProj_eq_zero hx, Matrix.mul_zero, Matrix.zero_mul]

/-- Any Pauli operator with `P.xVec ≠ 0` and `hammingNorm P.xVec < hammingMinDist L` has vanishing
projection `Sᴴ P S = 0` under any encoding isometry `S`. -/
theorem pauli_sandwich_eq_zero_of_xVec_weight_lt {κ : Type*} [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι} (S : EncodingIsometry (κ := κ) (classicalStabilizerCode L))
    {P : PauliOp ι} (hx0 : P.xVec ≠ 0)
    (hwt : hammingNorm P.xVec < Set.hammingMinDist (L : Set (ι → ZMod 2))) :
    S.matᴴ * P.toMatrix * S.mat = 0 := by
  refine pauli_sandwich_eq_zero_of_xVec_notMem S fun hmem ↦ ?_
  have hle := Set.hammingMinDist_le_hammingNorm (C := (L : Set (ι → ZMod 2)))
    L.zero_mem hmem hx0
  omega

/-- **Eq. (1)** (`eq:Xrule`, `main.tex` lines 106–109): for any nonempty subset `I ⊆ ι` of size
strictly less than the classical code distance `d`, `Sᴴ (⨂_{i ∈ I} X^(i)) S = 0` for every
encoding isometry `S`. -/
theorem pauliX_subset_sandwich_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι} (S : EncodingIsometry (κ := κ) (classicalStabilizerCode L))
    {I : Finset ι} (hIne : I.Nonempty)
    (hIcard : I.card < Set.hammingMinDist (L : Set (ι → ZMod 2))) :
    S.matᴴ * (PauliOp.pauliX (fun i ↦ if i ∈ I then 1 else 0)).toMatrix * S.mat = 0 := by
  let x : ι → ZMod 2 := fun i ↦ if i ∈ I then 1 else 0
  have hx0 : x ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hIne
    intro h0
    have := congrFun h0 i₀
    simp [x, hi₀] at this
  have hnorm : hammingNorm x = I.card := by
    rw [hammingNorm]
    congr 1; ext i
    by_cases hi : i ∈ I <;> simp [x, hi]
  exact pauli_sandwich_eq_zero_of_xVec_weight_lt S (by simpa [x] using hx0)
    (by simpa [x, hnorm] using hIcard)

/-- Counterexample showing that `I.Nonempty` (`0 < |I|`) is necessary in **Eq. (1)** (`main.tex`
line 107): for `I = ∅`, `⨂_{i ∈ ∅} X^(i) = I`, so `Sᴴ (⨂_{i ∈ ∅} X^(i)) S = 1 ≠ 0`. -/
theorem pauliX_empty_sandwich_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι} (S : EncodingIsometry (κ := κ) (classicalStabilizerCode L)) :
    S.matᴴ * (PauliOp.pauliX (fun i : ι ↦ if i ∈ (∅ : Finset ι) then 1 else 0)).toMatrix *
        S.mat ≠ 0 := by
  have hx0 : (fun i : ι ↦ if i ∈ (∅ : Finset ι) then (1 : ZMod 2) else 0) = 0 := by
    funext i; simp
  rw [hx0, PauliOp.pauliX_zero, PauliOp.toMatrix_one, Matrix.mul_one, S.isometry]
  intro h
  have h00 := congrFun₂ h 0 0
  simp at h00

end XRule

section MultiBlockClassical

/-- Direct product of heterogeneous classical codes `L m` across codeblocks `m : β`
(`main.tex` line 131). -/
def heteroClassicalCode {β : Type*} {ι : β → Type*}
    (L : ∀ m : β, LinearCode (ZMod 2) (ι m)) : LinearCode (ZMod 2) (Σ m : β, ι m) where
  carrier := {v | ∀ m : β, (fun q ↦ v ⟨m, q⟩) ∈ L m}
  add_mem' ha hb m := (L m).add_mem (ha m) (hb m)
  zero_mem' m := (L m).zero_mem
  smul_mem' c _ hv m := (L m).smul_mem c (hv m)

/-- Direct product of `c` identical codeblocks (`β × ι`) of a classical linear code `L`
(`main.tex` lines 113–114). -/
def blockClassicalCode (β : Type*) {ι : Type*} (L : LinearCode (ZMod 2) ι) :
    LinearCode (ZMod 2) (β × ι) where
  carrier := {v | ∀ m : β, (fun q ↦ v (m, q)) ∈ L}
  add_mem' ha hb m := L.add_mem (ha m) (hb m)
  zero_mem' _m := L.zero_mem
  smul_mem' c _ hv m := L.smul_mem c (hv m)

theorem mem_blockClassicalCode_iff {β ι : Type*} {L : LinearCode (ZMod 2) ι}
    {v : β × ι → ZMod 2} :
    v ∈ blockClassicalCode β L ↔ ∀ m : β, (fun q ↦ v (m, q)) ∈ L := by
  exact Iff.rfl

theorem blockClassicalCode_eq_replicate_checkedBy {β σ ι : Type*} [Fintype β] [DecidableEq β]
    [Fintype σ] [Fintype ι] [DecidableEq ι] (H : Matrix σ ι (ZMod 2)) :
    ((classicalCSSCode H).replicate β).toStabilizerCode =
      classicalStabilizerCode (blockClassicalCode β H.checkedBy) := by
  have hrep : ((classicalCSSCode H).replicate β).hZ.checkedBy =
      blockClassicalCode β H.checkedBy := by
    ext v
    rw [Matrix.mem_checkedBy_iff]
    change ((classicalCSSCode H).replicate β).hZ *ᵥ v = 0 ↔
      ∀ m : β, (fun q ↦ v (m, q)) ∈ H.checkedBy
    simp_rw [Matrix.mem_checkedBy_iff]
    constructor
    · intro hv m
      ext r
      have hmr := congrFun hv (m, r)
      simp only [CSSCode.hZ_replicate, classicalCSSCode, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Pi.zero_apply, Fintype.sum_prod_type] at hmr ⊢
      rw [Finset.sum_eq_single m] at hmr
      · simpa using hmr
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact (hmem (mem_univ m)).elim
    · intro hv
      ext ⟨m, r⟩
      have hmr := congrFun (hv m) r
      simp only [CSSCode.hZ_replicate, classicalCSSCode, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Pi.zero_apply, Fintype.sum_prod_type] at hmr ⊢
      rw [Finset.sum_eq_single m]
      · simpa using hmr
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact (hmem (mem_univ m)).elim
  ext P
  simp only [CSSCode.mem_stabilizer_toStabilizerCode_iff,
    mem_stabilizer_classicalStabilizerCode_iff]
  have hXbot : ((classicalCSSCode H).replicate β).hX.generatedBy = ⊥ := by
    rw [Matrix.generatedBy_eq_span_rows]
    have hempty : Set.range ((classicalCSSCode H).replicate β).hX.row = ∅ := by
      ext x; simp [Set.mem_range]
    rw [hempty, Submodule.span_empty]
  have hZdual : (blockClassicalCode β H.checkedBy).euclideanDual =
      ((classicalCSSCode H).replicate β).hZ.generatedBy := by
    rw [← hrep, Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Submodule.euclideanDual_euclideanDual]
  rw [hXbot, Submodule.mem_bot, hZdual]

/-- Multi-block Eq. (1) for heterogeneous classical codeblocks (`main.tex` lines 123 and 131): if
`P.xVec ≠ 0` and the support of `P` on every codeblock `m` is strictly smaller than the block's
code distance `d_m`, then `Sᴴ P S = 0`. -/
theorem pauli_sandwich_eq_zero_of_hetero_block_support_lt {β κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    {ι : β → Type*} [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)]
    {L : ∀ m : β, LinearCode (ZMod 2) (ι m)}
    (S : EncodingIsometry (κ := κ) (classicalStabilizerCode (heteroClassicalCode L)))
    {P : PauliOp (Σ m : β, ι m)} (hx0 : P.xVec ≠ 0)
    (hsupp : ∀ m : β, (P.support ∩ blockFinset Sigma.fst m).card <
      Set.hammingMinDist (L m : Set (ι m → ZMod 2))) :
    S.matᴴ * P.toMatrix * S.mat = 0 := by
  refine pauli_sandwich_eq_zero_of_xVec_notMem S fun hmem ↦ ?_
  obtain ⟨⟨m₀, q₀⟩, hq₀⟩ := Function.ne_iff.mp hx0
  have hblock_ne : (fun q : ι m₀ ↦ P.xVec ⟨m₀, q⟩) ≠ 0 := fun h0 ↦ hq₀ (congrFun h0 q₀)
  have hle := Set.hammingMinDist_le_hammingNorm (C := (L m₀ : Set (ι m₀ → ZMod 2)))
    (L m₀).zero_mem (hmem m₀) hblock_ne
  have hwt_le : hammingNorm (fun q : ι m₀ ↦ P.xVec ⟨m₀, q⟩) ≤
      (P.support ∩ blockFinset Sigma.fst m₀).card := by
    rw [hammingNorm]
    let f : ι m₀ → Σ m : β, ι m := fun q ↦ ⟨m₀, q⟩
    have hinj : Function.Injective f := fun _ _ h ↦ by cases h; rfl
    calc (Finset.univ.filter fun q : ι m₀ ↦ P.xVec ⟨m₀, q⟩ ≠ 0).card
        = ((Finset.univ.filter fun q : ι m₀ ↦ P.xVec ⟨m₀, q⟩ ≠ 0).image f).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (P.support ∩ blockFinset Sigma.fst m₀).card := by
            refine Finset.card_le_card fun x hx ↦ ?_
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
            rw [mem_filter] at hq
            exact mem_inter.mpr ⟨PauliOp.mem_support_iff.mpr (.inl hq.2),
              mem_blockFinset_iff.mpr rfl⟩
  have hm₀ := hsupp m₀
  omega

/-- Multi-block Eq. (1) for `c` identical codeblocks (`β × ι`) of a classical linear code `L`. -/
theorem pauli_sandwich_eq_zero_of_block_support_lt {β ι κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι}
    (S : EncodingIsometry (κ := κ) (classicalStabilizerCode (blockClassicalCode β L)))
    {P : PauliOp (β × ι)} (hx0 : P.xVec ≠ 0)
    (hsupp : ∀ m : β, (P.support ∩ blockFinset Prod.fst m).card <
      Set.hammingMinDist (L : Set (ι → ZMod 2))) :
    S.matᴴ * P.toMatrix * S.mat = 0 := by
  refine pauli_sandwich_eq_zero_of_xVec_notMem S fun hmem ↦ ?_
  obtain ⟨⟨m₀, q₀⟩, hq₀⟩ := Function.ne_iff.mp hx0
  have hblock_ne : (fun q : ι ↦ P.xVec (m₀, q)) ≠ 0 := fun h0 ↦ hq₀ (congrFun h0 q₀)
  have hle := Set.hammingMinDist_le_hammingNorm (C := (L : Set (ι → ZMod 2)))
    L.zero_mem (hmem m₀) hblock_ne
  have hwt_le : hammingNorm (fun q : ι ↦ P.xVec (m₀, q)) ≤
      (P.support ∩ blockFinset Prod.fst m₀).card := by
    rw [hammingNorm]
    let f : ι → β × ι := fun q ↦ (m₀, q)
    have hinj : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj h).2
    calc (Finset.univ.filter fun q : ι ↦ P.xVec (m₀, q) ≠ 0).card
        = ((Finset.univ.filter fun q : ι ↦ P.xVec (m₀, q) ≠ 0).image f).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (P.support ∩ blockFinset Prod.fst m₀).card := by
            refine Finset.card_le_card fun x hx ↦ ?_
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
            rw [mem_filter] at hq
            exact mem_inter.mpr ⟨PauliOp.mem_support_iff.mpr (.inl hq.2),
              mem_blockFinset_iff.mpr rfl⟩
  have hm₀ := hsupp m₀
  omega

/-- Counterexample showing that the un-conjugated formula `W * (Sᴴ * V * S)` in `main.tex`
line 306 does not satisfy `V S Wᴴ = S W̃ᴴ` for non-Hermitian `V`: on the trivial `[1, 1, 1]` code
with `S = I`, `W = I`, and the phase gate `V = diag(1, i)`, `S (W (Sᴴ V S))ᴴ = diag(1, -i) ≠ V`. -/
theorem changeOfBasis_missing_adjoint_counterexample :
    ∃ (S : EncodingIsometry (κ := Fin 1)
        (classicalStabilizerCode (⊤ : LinearCode (ZMod 2) (Fin 1))))
      (V W : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ),
      V ∈ Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ ∧
      PreservesCode (classicalStabilizerCode (⊤ : LinearCode (ZMod 2) (Fin 1))) V ∧
      W ∈ Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ ∧
      V * S.mat * Wᴴ ≠ S.mat * (W * (S.matᴴ * V * S.mat))ᴴ := by
  classical
  let L : LinearCode (ZMod 2) (Fin 1) := ⊤
  have hproj1 : codeProj (classicalStabilizerCode L) = 1 := by
    rw [codeProj_classicalStabilizerCode]
    ext u v
    by_cases huv : u = v
    · subst huv; simp [L]
    · simp [huv]
  let S : EncodingIsometry (κ := Fin 1) (classicalStabilizerCode L) :=
    ⟨1, by simp, by simp [hproj1]⟩
  let V : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
    Matrix.diagonal fun u ↦ if u 0 = 0 then 1 else Complex.I
  have hVunit : V ∈ Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext u v
    by_cases huv : u = v
    · subst huv
      by_cases hu : u 0 = 0 <;> simp [V, hu, Matrix.mul_apply, Matrix.diagonal_apply]
    · have hvu : v ≠ u := Ne.symm huv
      simp [V, huv, hvu, Matrix.mul_apply, Matrix.diagonal_apply]
  have hVpres : PreservesCode (classicalStabilizerCode L) V := by
    rw [PreservesCode, mapsCode_iff_codeProj_mul, hproj1, Matrix.one_mul]
  refine ⟨S, V, 1, hVunit, hVpres, Submonoid.one_mem _, ?_⟩
  intro heq
  have h11 := congrFun₂ heq (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [S, V, Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte, one_ne_zero,
    Complex.star_def, Complex.conj_I] at h11
  have him := congrArg Complex.im h11
  norm_num at him

end MultiBlockClassical

end Papers.arxiv_2507_05408
