module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_15025.QuantumInfo
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Relative Entropy of Resource and Winter's Continuity (`arXiv:2504.15025`, Lemma 2.15, Section 4)

This module formalizes Definition `def:RE-res` (`main.tex:561–569`), the largest variation `κ`
(`main.tex:387`), and Winter's Fannes-type continuity inequality for the quantum relative entropy of
resource (Lemma 2.15, `eq:FanResource`, `main.tex:384–396`). All proofs use standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `relativeEntropyOfResource`, `resourceVariation`

## Main results

* `winter_relativeEntropyOfResource_continuity`,
  `winter_relativeEntropyOfResource_continuity_of_isCompact`,
  `winter_relativeEntropyOfResource_continuity_of_density`
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Relative entropy of resource and Winter's continuity (Lemma 2.15, `def:RE-res`) -/

section RelativeEntropyResource

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Relative entropy of resource** (Definition `def:RE-res`, `main.tex:561–569`; also denoted
`D_C(τ)` in Lemma 2.15, `main.tex:389`): `R_rel(ρ) = inf_{σ ∈ F} D(ρ ‖ σ)` in bits. -/
noncomputable def relativeEntropyOfResource (F : Set (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) : ℝ :=
  sInf {r : ℝ | ∃ σ ∈ F, relativeEntropyBits ρ σ = (r : WithTop ℝ)}

/-- Equation lemma for `relativeEntropyOfResource`. -/
theorem relativeEntropyOfResource_eq (F : Set (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) :
    relativeEntropyOfResource F ρ =
      sInf {r : ℝ | ∃ σ ∈ F, relativeEntropyBits ρ σ = (r : WithTop ℝ)} := by
  rfl

/-- **Largest variation** `κ = sup_{τ, τ'} (D_F(τ) - D_F(τ'))` over all density matrices `τ, τ'`
(Lemma 2.15, `main.tex:387`; Theorem `th:PREFI`, `main.tex:602`). -/
noncomputable def resourceVariation (F : Set (Matrix ι ι ℂ)) : ℝ :=
  sSup {r : ℝ | ∃ τ τ' : Matrix ι ι ℂ,
    IsDensityMatrix τ ∧ IsDensityMatrix τ' ∧
      r = relativeEntropyOfResource F τ - relativeEntropyOfResource F τ'}

omit [DecidableEq ι] in
/-- Every full-rank positive definite operator dominates the support of every matrix. -/
theorem supportLE_of_posDef (ρ : Matrix ι ι ℂ) {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) :
    SupportLE ρ σ := by
  intro v hv
  have hv0 : v = 0 := by
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hσ).2 (x := v) hne
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  rw [hv0, mulVec_zero]

/-- Every positive definite matrix dominates a positive scalar multiple of the identity. -/
theorem exists_smul_one_le_of_posDef {α : Type*} [Finite α] [DecidableEq α] [Nonempty α]
    {σ : Matrix α α ℂ} (hσ : σ.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (c • (1 : Matrix α α ℂ)) ≤ σ := by
  have : Fintype α := Fintype.ofFinite α
  let hH := hσ.1
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hσ.eigenvalues_pos i
  refine ⟨c, hc_pos, ?_⟩
  rw [Matrix.le_iff]
  let U : Matrix α α ℂ := hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hσ_eq : σ = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have hsub : σ - c • (1 : Matrix α α ℂ) =
      U * diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ)) * Uᴴ := by
    have h1 : c • (1 : Matrix α α ℂ) = U * diagonal (fun _ : α => (c : ℂ)) * Uᴴ := by
      have hdiag : diagonal (fun _ : α => (c : ℂ)) = c • (1 : Matrix α α ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
      rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
    conv_lhs => rw [hσ_eq, h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp [Complex.ofReal_sub]
    · simp [h]
  rw [hsub]
  refine (posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
  exact_mod_cast sub_nonneg.mpr (Finset.inf'_le hH.eigenvalues (Finset.mem_univ i))

/-- Relative entropy against a full-rank operator `σ₀` is uniformly bounded above over all density
matrices. -/
theorem exists_relativeEntropyBits_le_of_posDef [Nonempty ι] {σ₀ : Matrix ι ι ℂ}
    (hσ₀ : σ₀.PosDef) :
    ∃ B : ℝ, ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ →
      relativeEntropyBitsReal ρ σ₀ ≤ B := by
  obtain ⟨c, hc_pos, hle⟩ := exists_smul_one_le_of_posDef hσ₀
  refine ⟨-Real.logb 2 c, fun ρ hρ => ?_⟩
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let μ : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
  have hμ_psd : μ.PosSemidef := by
    have h1 : μ = ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by
      ext i j; simp [μ, Complex.real_smul]
    rw [h1]
    exact PosSemidef.one.smul (inv_nonneg.mpr hd_pos.le)
  have hc1_eq : c • (1 : Matrix ι ι ℂ) = (c * Fintype.card ι) • μ := by
    ext i j
    simp only [μ, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    have hne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    by_cases h : i = j
    · subst h; simp [hne]
    · simp [h]
  have hant := relativeEntropyBits_antitone_reference hρ.posSemidef
    (PosSemidef.one.smul hc_pos.le) hσ₀.posSemidef hle
  rw [hc1_eq, relativeEntropyBits_smul_right hρ.posSemidef.isHermitian hμ_psd.isHermitian
      (mul_pos hc_pos hd_pos),
    relativeEntropyBits_maximallyMixed hρ, hρ.trace_eq_one, Complex.one_re, mul_one,
    relativeEntropyBits_of_supportLE (supportLE_of_posDef ρ hσ₀), ← WithTop.coe_add,
    WithTop.coe_le_coe] at hant
  have hlog : Real.logb 2 (c * Fintype.card ι) = Real.logb 2 c + Real.logb 2 (Fintype.card ι) :=
    Real.logb_mul hc_pos.ne' hd_pos.ne'
  have hS_nn : 0 ≤ Cslib.Quantum.vonNeumannEntropy ρ := by
    rw [vonNeumannEntropy_eq_matrix_div_log_two hρ.posSemidef.isHermitian]
    exact div_nonneg (hρ.posSemidef.vonNeumannEntropy_nonneg (by rw [hρ.trace_eq_one]; simp))
      (Real.log_pos (by norm_num)).le
  linarith

/-- Lower bound on `relativeEntropyBitsReal ρ σ` when `σ` is positive semidefinite with bounded
trace `σ.trace.re ≤ M`. -/
theorem neg_logb_le_relativeEntropyBitsReal_of_trace_le {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : σ.PosSemidef) (hsupp : SupportLE ρ σ)
    {M : ℝ} (htrM : σ.trace.re ≤ M) :
    -Real.logb 2 M ≤ relativeEntropyBitsReal ρ σ := by
  have htr_im : σ.trace.im = 0 := (Complex.nonneg_iff.mp hσ.trace_nonneg).2.symm
  have htr_nn : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  have htr_pos : 0 < σ.trace.re := by
    rcases htr_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hH := hσ.isHermitian
      have hsum : ∑ i : ι, hH.eigenvalues i = 0 := by
        have h1 := congrArg Complex.re hH.trace_eq_sum_eigenvalues
        simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at h1
        linarith
      have hall : ∀ i : ι, hH.eigenvalues i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hσ.eigenvalues_nonneg j)).mp hsum i
          (Finset.mem_univ i)
      have hσ0 : σ = 0 := by
        rw [hH.spectral_theorem]
        have hD0 : (diagonal fun i : ι => (hH.eigenvalues i : ℂ)) = 0 := by
          ext i j; by_cases h : i = j <;> simp [h, hall]
        change (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
            (diagonal fun i : ι => (hH.eigenvalues i : ℂ)) *
            (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 0
        rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
      have hρ0 : ρ = 0 := by
        ext i j
        have hv : ρ *ᵥ Pi.single j 1 = 0 := hsupp _ (by rw [hσ0, zero_mulVec])
        simpa [mulVec_single] using congrFun hv i
      have htr1 := hρ.trace_eq_one
      rw [hρ0, trace_zero] at htr1
      exact zero_ne_one htr1
    · exact hpos
  let t : ℝ := σ.trace.re
  let σ' : Matrix ι ι ℂ := t⁻¹ • σ
  have hσ'_dens : IsDensityMatrix σ' := by
    refine ⟨hσ.smul (inv_nonneg.mpr htr_pos.le), ?_⟩
    rw [trace_smul, Complex.real_smul]
    have htr_eq : σ.trace = (t : ℂ) := Complex.ext rfl htr_im
    rw [htr_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ htr_pos.ne', Complex.ofReal_one]
  have hσ_eq : σ = t • σ' := by
    dsimp only [σ']
    rw [smul_smul, mul_inv_cancel₀ htr_pos.ne', one_smul]
  have hsmul := relativeEntropyBits_smul_right hρ.posSemidef.isHermitian
    hσ'_dens.posSemidef.isHermitian htr_pos
  rw [← hσ_eq, hρ.trace_eq_one, Complex.one_re, mul_one,
    relativeEntropyBits_of_supportLE hsupp] at hsmul
  have hsupp' : SupportLE ρ σ' := by
    intro v hv
    apply hsupp v
    rw [hσ_eq, smul_mulVec, hv, smul_zero]
  rw [relativeEntropyBits_of_supportLE hsupp', ← WithTop.coe_add] at hsmul
  have hreal : relativeEntropyBitsReal ρ σ = relativeEntropyBitsReal ρ σ' + (-Real.logb 2 t) :=
    WithTop.coe_injective hsmul
  have hnn : 0 ≤ relativeEntropyBitsReal ρ σ' := by
    have h0 := relativeEntropyBits_nonneg hρ hσ'_dens
    rw [relativeEntropyBits_of_supportLE hsupp'] at h0
    exact WithTop.coe_le_coe.mp h0
  have hlog_le : Real.logb 2 t ≤ Real.logb 2 M :=
    Real.logb_le_logb_of_le (by norm_num) htr_pos htrM
  linarith

theorem relativeEntropyOfResource_nonempty {F : Set (Matrix ι ι ℂ)}
    (hF_full : ∃ σ₀ ∈ F, σ₀.PosDef) (ρ : Matrix ι ι ℂ) :
    {r : ℝ | ∃ σ ∈ F, relativeEntropyBits ρ σ = (r : WithTop ℝ)}.Nonempty := by
  obtain ⟨σ₀, hσ₀F, hσ₀⟩ := hF_full
  exact ⟨relativeEntropyBitsReal ρ σ₀, σ₀, hσ₀F,
    relativeEntropyBits_of_supportLE (supportLE_of_posDef ρ hσ₀)⟩

theorem relativeEntropyOfResource_bddBelow {F : Set (Matrix ι ι ℂ)}
    (hF_psd : ∀ σ ∈ F, σ.PosSemidef) (hF_bdd : ∃ M : ℝ, ∀ σ ∈ F, σ.trace.re ≤ M)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    BddBelow {r : ℝ | ∃ σ ∈ F, relativeEntropyBits ρ σ = (r : WithTop ℝ)} := by
  obtain ⟨M, hM⟩ := hF_bdd
  let M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨-Real.logb 2 M', ?_⟩
  rintro r ⟨σ, hσF, hEq⟩
  have hsupp : SupportLE ρ σ := by
    by_contra hns
    rw [relativeEntropyBits_of_not_supportLE hns] at hEq
    exact WithTop.top_ne_coe hEq
  rw [relativeEntropyBits_of_supportLE hsupp] at hEq
  have hr : r = relativeEntropyBitsReal ρ σ := (WithTop.coe_injective hEq).symm
  rw [hr]
  exact neg_logb_le_relativeEntropyBitsReal_of_trace_le hρ (hF_psd σ hσF) hsupp
    ((hM σ hσF).trans (le_max_left M 1))

/-- Upper bound on `relativeEntropyOfResource F ρ` from any witness `σ ∈ F`. -/
theorem relativeEntropyOfResource_le {F : Set (Matrix ι ι ℂ)}
    (hF_psd : ∀ σ ∈ F, σ.PosSemidef) (hF_bdd : ∃ M : ℝ, ∀ σ ∈ F, σ.trace.re ≤ M)
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσF : σ ∈ F) {r : ℝ}
    (hr : relativeEntropyBits ρ σ = (r : WithTop ℝ)) :
    relativeEntropyOfResource F ρ ≤ r :=
  csInf_le (relativeEntropyOfResource_bddBelow hF_psd hF_bdd hρ) ⟨σ, hσF, hr⟩

/-- If `F` consists of density matrices, then `0 ≤ relativeEntropyOfResource F ρ`. -/
theorem relativeEntropyOfResource_nonneg {F : Set (Matrix ι ι ℂ)}
    (hF_dens : ∀ σ ∈ F, IsDensityMatrix σ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ relativeEntropyOfResource F ρ := by
  by_cases hne : {r : ℝ | ∃ σ ∈ F, relativeEntropyBits ρ σ = (r : WithTop ℝ)}.Nonempty
  · refine le_csInf hne ?_
    rintro r ⟨σ, hσF, hEq⟩
    have h0 := relativeEntropyBits_nonneg hρ (hF_dens σ hσF)
    rw [hEq] at h0
    exact WithTop.coe_le_coe.mp h0
  · rw [relativeEntropyOfResource, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Any free state `ρ ∈ F` has zero relative entropy of resource. -/
theorem relativeEntropyOfResource_eq_zero_of_mem {F : Set (Matrix ι ι ℂ)}
    (hF_dens : ∀ σ ∈ F, IsDensityMatrix σ) {ρ : Matrix ι ι ℂ} (hρF : ρ ∈ F) :
    relativeEntropyOfResource F ρ = 0 := by
  have hρ := hF_dens ρ hρF
  have hle : relativeEntropyOfResource F ρ ≤ 0 :=
    relativeEntropyOfResource_le (fun σ h => (hF_dens σ h).posSemidef)
      ⟨1, fun σ h => by rw [(hF_dens σ h).trace_eq_one]; simp⟩ hρ hρF
      (relativeEntropyBits_self ρ)
  linarith [relativeEntropyOfResource_nonneg hF_dens hρ]

/-- `resourceVariation F` is bounded above whenever `F` is a trace-bounded set of PSD operators
containing a full-rank operator. -/
theorem resourceVariation_bddAbove [Nonempty ι] {F : Set (Matrix ι ι ℂ)}
    (hF_psd : ∀ σ ∈ F, σ.PosSemidef) (hF_bdd : ∃ M : ℝ, ∀ σ ∈ F, σ.trace.re ≤ M)
    (hF_full : ∃ σ₀ ∈ F, σ₀.PosDef) :
    BddAbove {r : ℝ | ∃ τ τ' : Matrix ι ι ℂ,
      IsDensityMatrix τ ∧ IsDensityMatrix τ' ∧
        r = relativeEntropyOfResource F τ - relativeEntropyOfResource F τ'} := by
  obtain ⟨σ₀, hσ₀F, hσ₀⟩ := hF_full
  obtain ⟨B, hB⟩ := exists_relativeEntropyBits_le_of_posDef hσ₀
  obtain ⟨M, hM⟩ := hF_bdd
  let M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨B + Real.logb 2 M', ?_⟩
  rintro r ⟨τ, τ', hτ, hτ', rfl⟩
  have hup : relativeEntropyOfResource F τ ≤ B :=
    (relativeEntropyOfResource_le hF_psd ⟨M, hM⟩ hτ hσ₀F
      (relativeEntropyBits_of_supportLE (supportLE_of_posDef τ hσ₀))).trans (hB τ hτ)
  have hlow : -Real.logb 2 M' ≤ relativeEntropyOfResource F τ' := by
    refine le_csInf (relativeEntropyOfResource_nonempty ⟨σ₀, hσ₀F, hσ₀⟩ τ') ?_
    rintro x ⟨σ, hσF, hEq⟩
    have hsupp : SupportLE τ' σ := by
      by_contra hns
      rw [relativeEntropyBits_of_not_supportLE hns] at hEq
      exact WithTop.top_ne_coe hEq
    rw [relativeEntropyBits_of_supportLE hsupp] at hEq
    have hx : x = relativeEntropyBitsReal τ' σ := (WithTop.coe_injective hEq).symm
    rw [hx]
    exact neg_logb_le_relativeEntropyBitsReal_of_trace_le hτ' (hF_psd σ hσF) hsupp
      ((hM σ hσF).trans (le_max_left M 1))
  linarith

/-- For any two density matrices `τ, τ'`, `D_F(τ) - D_F(τ') ≤ resourceVariation F`. -/
theorem sub_le_resourceVariation [Nonempty ι] {F : Set (Matrix ι ι ℂ)}
    (hF_psd : ∀ σ ∈ F, σ.PosSemidef) (hF_bdd : ∃ M : ℝ, ∀ σ ∈ F, σ.trace.re ≤ M)
    (hF_full : ∃ σ₀ ∈ F, σ₀.PosDef) {τ τ' : Matrix ι ι ℂ}
    (hτ : IsDensityMatrix τ) (hτ' : IsDensityMatrix τ') :
    relativeEntropyOfResource F τ - relativeEntropyOfResource F τ' ≤ resourceVariation F :=
  le_csSup (resourceVariation_bddAbove hF_psd hF_bdd hF_full) ⟨τ, τ', hτ, hτ', rfl⟩

/-- `resourceVariation F` is nonnegative. -/
theorem resourceVariation_nonneg [Nonempty ι] {F : Set (Matrix ι ι ℂ)}
    (hF_psd : ∀ σ ∈ F, σ.PosSemidef) (hF_bdd : ∃ M : ℝ, ∀ σ ∈ F, σ.trace.re ≤ M)
    (hF_full : ∃ σ₀ ∈ F, σ₀.PosDef) :
    0 ≤ resourceVariation F := by
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let μ : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
  have hμ : IsDensityMatrix μ := by
    refine ⟨?_, ?_⟩
    · have h1 : μ = ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [μ, Complex.real_smul]
      rw [h1]
      exact PosSemidef.one.smul (inv_nonneg.mpr hd_pos.le)
    · rw [trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀]
      exact_mod_cast hd_pos.ne'
  have h := sub_le_resourceVariation hF_psd hF_bdd hF_full hμ hμ
  rwa [sub_self] at h

/-- Upper bound on `resourceVariation F`: if `D_F(τ) - D_F(τ') ≤ B` for all density matrices
`τ, τ'`, then `resourceVariation F ≤ B`. -/
theorem resourceVariation_le [Nonempty ι] {F : Set (Matrix ι ι ℂ)} {B : ℝ}
    (hB : ∀ τ τ' : Matrix ι ι ℂ, IsDensityMatrix τ → IsDensityMatrix τ' →
      relativeEntropyOfResource F τ - relativeEntropyOfResource F τ' ≤ B) :
    resourceVariation F ≤ B := by
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let μ : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
  have hμ : IsDensityMatrix μ := by
    refine ⟨?_, ?_⟩
    · have h1 : μ = ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [μ, Complex.real_smul]
      rw [h1]; exact PosSemidef.one.smul (inv_nonneg.mpr hd_pos.le)
    · rw [trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀]
      exact_mod_cast hd_pos.ne'
  refine csSup_le ⟨0, μ, μ, hμ, hμ, by simp⟩ ?_
  rintro _ ⟨τ, τ', hτ, hτ', rfl⟩
  exact hB τ τ' hτ hτ'

/-- **Winter's lower mixture bound**: for any convex combination `ω = (1 - p) ρ + p τ` (`0 < p < 1`)
of density matrices,
`(1 - p) D_F(ρ) + p D_F(τ) - binEntropyBits p ≤ D_F(ω)`. -/
theorem relativeEntropyOfResource_mixture_ge {F : Set (Matrix ι ι ℂ)}
    (hF_psd : ∀ σ ∈ F, σ.PosSemidef) (hF_bdd : ∃ M : ℝ, ∀ σ ∈ F, σ.trace.re ≤ M)
    (hF_full : ∃ σ₀ ∈ F, σ₀.PosDef) {ρ τ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * relativeEntropyOfResource F ρ + p * relativeEntropyOfResource F τ -
        binEntropyBits p ≤
      relativeEntropyOfResource F ((1 - p) • ρ + p • τ) := by
  let ω := (1 - p) • ρ + p • τ
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hω : IsDensityMatrix ω := by
    refine ⟨(hρ.posSemidef.smul h1p.le).add (hτ.posSemidef.smul hp0.le), ?_⟩
    rw [trace_add, trace_smul, trace_smul, hρ.trace_eq_one, hτ.trace_eq_one, Complex.real_smul,
      Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add]
    norm_num
  refine le_csInf (relativeEntropyOfResource_nonempty hF_full ω) ?_
  rintro r ⟨γ, hγF, hEq⟩
  have hsupp_ω : SupportLE ω γ := by
    by_contra hns
    rw [relativeEntropyBits_of_not_supportLE hns] at hEq
    exact WithTop.top_ne_coe hEq
  rw [relativeEntropyBits_of_supportLE hsupp_ω] at hEq
  have hr : r = relativeEntropyBitsReal ω γ := (WithTop.coe_injective hEq).symm
  have hsupp_ρ : SupportLE ρ γ := by
    have hle : (1 - p) • ρ ≤ ω := by
      rw [Matrix.le_iff]
      have hdiff : ω - (1 - p) • ρ = p • τ := by dsimp only [ω]; abel
      rw [hdiff]
      exact hτ.posSemidef.smul hp0.le
    have hs1 : SupportLE ((1 - p) • ρ) ω := SupportLE.of_le (hρ.posSemidef.smul h1p.le) hle
    intro v hv
    have h0 := hs1 v (hsupp_ω v hv)
    rw [smul_mulVec, smul_eq_zero] at h0
    exact h0.resolve_left (by exact_mod_cast h1p.ne')
  have hsupp_τ : SupportLE τ γ := by
    have hle : p • τ ≤ ω := by
      rw [Matrix.le_iff]
      have hdiff : ω - p • τ = (1 - p) • ρ := by dsimp only [ω]; abel
      rw [hdiff]
      exact hρ.posSemidef.smul h1p.le
    have hs1 : SupportLE (p • τ) ω := SupportLE.of_le (hτ.posSemidef.smul hp0.le) hle
    intro v hv
    have h0 := hs1 v (hsupp_ω v hv)
    rw [smul_mulVec, smul_eq_zero] at h0
    exact h0.resolve_left (by exact_mod_cast hp0.ne')
  have hD_ρ : relativeEntropyOfResource F ρ ≤ relativeEntropyBitsReal ρ γ :=
    relativeEntropyOfResource_le hF_psd hF_bdd hρ hγF (relativeEntropyBits_of_supportLE hsupp_ρ)
  have hD_τ : relativeEntropyOfResource F τ ≤ relativeEntropyBitsReal τ γ :=
    relativeEntropyOfResource_le hF_psd hF_bdd hτ hγF (relativeEntropyBits_of_supportLE hsupp_τ)
  have hdecomp : ∀ A : Matrix ι ι ℂ,
      relativeEntropyBitsReal A γ =
        -Cslib.Quantum.vonNeumannEntropy A - (A * cfc Real.log γ).trace.re / Real.log 2 := by
    intro A
    rw [relativeEntropyBitsReal_eq, relativeEntropyReal, Matrix.mul_sub, trace_sub, Complex.sub_re,
      sub_div, Cslib.Quantum.vonNeumannEntropy]
    ring
  have hlin : (ω * cfc Real.log γ).trace.re =
      (1 - p) * (ρ * cfc Real.log γ).trace.re + p * (τ * cfc Real.log γ).trace.re := by
    dsimp only [ω]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have hS := vonNeumannEntropy_convex_le_add_binEntropyBits hρ hτ hp0.le hp1.le
  rw [hr, hdecomp ω, hlin]
  have h1 := hdecomp ρ
  have h2 := hdecomp τ
  have hmul_div : ((1 - p) * (ρ * cfc Real.log γ).trace.re +
        p * (τ * cfc Real.log γ).trace.re) / Real.log 2 =
      (1 - p) * ((ρ * cfc Real.log γ).trace.re / Real.log 2) +
        p * ((τ * cfc Real.log γ).trace.re / Real.log 2) := by ring
  rw [hmul_div]
  nlinarith

/-- **Convexity of `relativeEntropyOfResource`** when `F` is convex:
`D_F((1 - p) σ + p τ) ≤ (1 - p) D_F(σ) + p D_F(τ)`. -/
theorem relativeEntropyOfResource_mixture_le {F : Set (Matrix ι ι ℂ)}
    (hF_psd : ∀ γ ∈ F, γ.PosSemidef) (hF_conv : Convex ℝ F)
    (hF_bdd : ∃ M : ℝ, ∀ γ ∈ F, γ.trace.re ≤ M) (hF_full : ∃ σ₀ ∈ F, σ₀.PosDef)
    {σ τ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) (hτ : IsDensityMatrix τ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    relativeEntropyOfResource F ((1 - p) • σ + p • τ) ≤
      (1 - p) * relativeEntropyOfResource F σ + p * relativeEntropyOfResource F τ := by
  let ω := (1 - p) • σ + p • τ
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hω : IsDensityMatrix ω := by
    refine ⟨(hσ.posSemidef.smul h1p).add (hτ.posSemidef.smul hp0), ?_⟩
    rw [trace_add, trace_smul, trace_smul, hσ.trace_eq_one, hτ.trace_eq_one, Complex.real_smul,
      Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add]
    norm_num
  have hpair : ∀ (r₁ r₂ : ℝ),
      (∃ γ₁ ∈ F, relativeEntropyBits σ γ₁ = (r₁ : WithTop ℝ)) →
      (∃ γ₂ ∈ F, relativeEntropyBits τ γ₂ = (r₂ : WithTop ℝ)) →
      relativeEntropyOfResource F ω ≤ (1 - p) * r₁ + p * r₂ := by
    rintro r₁ r₂ ⟨γ₁, hγ₁F, hEq₁⟩ ⟨γ₂, hγ₂F, hEq₂⟩
    let γ := (1 - p) • γ₁ + p • γ₂
    have hγF : γ ∈ F := hF_conv hγ₁F hγ₂F h1p hp0 (by ring)
    have hjoint := relativeEntropyBits_sum_smul_le (κ := Bool)
      (w := fun b => if b then p else 1 - p)
      (fun b => by cases b <;> simp [hp0, h1p])
      (ρ := fun b => if b then τ else σ)
      (σ := fun b => if b then γ₂ else γ₁)
      (fun b => by cases b <;> simp [hσ.posSemidef, hτ.posSemidef])
      (fun b => by cases b <;> simp [hF_psd γ₁ hγ₁F, hF_psd γ₂ hγ₂F])
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_comm (p • τ),
      add_comm (p • γ₂), hEq₁, hEq₂] at hjoint
    rw [← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add] at hjoint
    have hne_top : relativeEntropyBits ω γ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hjoint
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne_top
    rw [← hr, WithTop.coe_le_coe] at hjoint
    have hle := relativeEntropyOfResource_le hF_psd hF_bdd hω hγF hr.symm
    linarith
  have hfix₁ : ∀ r₁ : ℝ, (∃ γ₁ ∈ F, relativeEntropyBits σ γ₁ = (r₁ : WithTop ℝ)) →
      relativeEntropyOfResource F ω ≤ (1 - p) * r₁ + p * relativeEntropyOfResource F τ := by
    intro r₁ hr₁
    rcases hp0.eq_or_lt with rfl | hp_pos
    · obtain ⟨r₂, hr₂⟩ := relativeEntropyOfResource_nonempty hF_full τ
      simpa using hpair r₁ r₂ hr₁ hr₂
    · have hle : (relativeEntropyOfResource F ω - (1 - p) * r₁) / p ≤
          relativeEntropyOfResource F τ := by
        refine le_csInf (relativeEntropyOfResource_nonempty hF_full τ) ?_
        intro r₂ hr₂
        rw [div_le_iff₀ hp_pos]
        linarith [hpair r₁ r₂ hr₁ hr₂]
      rw [div_le_iff₀ hp_pos] at hle
      linarith
  rcases h1p.eq_or_lt with h1p0 | h1p_pos
  · obtain ⟨r₁, hr₁⟩ := relativeEntropyOfResource_nonempty hF_full σ
    have h := hfix₁ r₁ hr₁
    dsimp only [ω] at h
    rw [← h1p0, zero_mul, zero_add] at h ⊢
    exact h
  · have hle : (relativeEntropyOfResource F ω - p * relativeEntropyOfResource F τ) / (1 - p) ≤
        relativeEntropyOfResource F σ := by
      refine le_csInf (relativeEntropyOfResource_nonempty hF_full σ) ?_
      intro r₁ hr₁
      rw [div_le_iff₀ h1p_pos]
      linarith [hfix₁ r₁ hr₁]
    rw [div_le_iff₀ h1p_pos] at hle
    linarith

/-- Jordan decomposition of the difference of two distinct density matrices: when `δ = Δ(ρ, σ) > 0`,
there exist density matrices `τp, τm` such that `ρ + δ • τm = σ + δ • τp`. -/
theorem exists_jordan_density_diff {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hδ : 0 < traceDistance ρ σ) :
    ∃ τp τm : Matrix ι ι ℂ,
      IsDensityMatrix τp ∧ IsDensityMatrix τm ∧
        ρ + traceDistance ρ σ • τm = σ + traceDistance ρ σ • τp := by
  let Δ := ρ - σ
  have hΔ : Δ.IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hΔ.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hΔ.eigenvectorUnitary
  let e := hΔ.eigenvalues
  let P : Matrix ι ι ℂ := U * diagonal (fun i => ((max (e i) 0 : ℝ) : ℂ)) * Uᴴ
  let Q : Matrix ι ι ℂ := U * diagonal (fun i => ((max (-e i) 0 : ℝ) : ℂ)) * Uᴴ
  have hP : P.PosSemidef :=
    (posSemidef_diagonal_iff.mpr fun i =>
      by exact_mod_cast le_max_right (e i) 0).mul_mul_conjTranspose_same U
  have hQ : Q.PosSemidef :=
    (posSemidef_diagonal_iff.mpr fun i =>
      by exact_mod_cast le_max_right (-e i) 0).mul_mul_conjTranspose_same U
  have hPQ_sub : P - Q = Δ := by
    dsimp only [P, Q]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have hdiag : (diagonal fun i => ((max (e i) 0 : ℝ) : ℂ)) -
        (diagonal fun i => ((max (-e i) 0 : ℝ) : ℂ)) =
        diagonal fun i => (e i : ℂ) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.sub_apply, diagonal_apply_eq, ← Complex.ofReal_sub]
        congr 1
        rcases le_total (e i) 0 with hi | hi
        · rw [max_eq_right hi, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hi, max_eq_right (by linarith)]; ring
      · simp [h]
    rw [hdiag]
    exact hΔ.spectral_theorem.symm
  have htr_sub : P.trace - Q.trace = 0 := by
    have h1 := congrArg Matrix.trace hPQ_sub
    simpa only [Δ, trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self] using h1
  have htr_add : P.trace.re + Q.trace.re = Δ.traceNorm := by
    have hPQ_add : P + Q = U * diagonal (fun i => ((|e i| : ℝ) : ℂ)) * Uᴴ := by
      dsimp only [P, Q]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.add_apply, diagonal_apply_eq, ← Complex.ofReal_add]
        congr 1
        rcases le_total (e i) 0 with hi | hi
        · rw [max_eq_right hi, max_eq_left (by linarith), abs_of_nonpos hi]; ring
        · rw [max_eq_left hi, max_eq_right (by linarith), abs_of_nonneg hi]; ring
      · simp [h]
    have h1 := congrArg (fun M : Matrix ι ι ℂ => M.trace.re) hPQ_add
    rw [trace_add, Complex.add_re] at h1
    have h2 : (U * diagonal (fun i => ((|e i| : ℝ) : ℂ)) * Uᴴ).trace.re = ∑ i : ι, |e i| := by
      rw [trace_mul_cycle, hU_star, Matrix.one_mul, trace_diagonal, Complex.re_sum]
      simp only [Complex.ofReal_re]
    rw [h1, h2, hΔ.traceNorm_eq_sum_abs_eigenvalues]
  have htrP_re : P.trace.re = traceDistance ρ σ := by
    have hsub_re := congrArg Complex.re htr_sub
    rw [Complex.sub_re, Complex.zero_re] at hsub_re
    rw [traceDistance]
    linarith
  have htrQ_re : Q.trace.re = traceDistance ρ σ := by
    have hsub_re := congrArg Complex.re htr_sub
    rw [Complex.sub_re, Complex.zero_re] at hsub_re
    linarith
  have htrP : P.trace = (traceDistance ρ σ : ℂ) :=
    Complex.ext htrP_re (Complex.nonneg_iff.mp hP.trace_nonneg).2.symm
  have htrQ : Q.trace = (traceDistance ρ σ : ℂ) :=
    Complex.ext htrQ_re (Complex.nonneg_iff.mp hQ.trace_nonneg).2.symm
  let δ := traceDistance ρ σ
  refine ⟨δ⁻¹ • P, δ⁻¹ • Q, ?_, ?_, ?_⟩
  · refine ⟨hP.smul (inv_nonneg.mpr hδ.le), ?_⟩
    rw [trace_smul, Complex.real_smul, htrP, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ.ne',
      Complex.ofReal_one]
  · refine ⟨hQ.smul (inv_nonneg.mpr hδ.le), ?_⟩
    rw [trace_smul, Complex.real_smul, htrQ, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ.ne',
      Complex.ofReal_one]
  · rw [smul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, one_smul]
    have hPQ' : P - Q = ρ - σ := hPQ_sub
    calc ρ + Q = σ + (ρ - σ) + Q := by abel
      _ = σ + (P - Q) + Q := by rw [← hPQ']
      _ = σ + P := by abel

/-- **Lemma 2.15 (Winter's Fannes-type continuity for quantum relative entropy, `eq:FanResource`,
`main.tex:384–396`)**: for any convex, trace-bounded set `F` of positive semidefinite operators
containing a full-rank operator, and any density matrices `ρ, σ` with `Δ(ρ, σ) ≤ ε`,
`|D_F(ρ) - D_F(σ)| ≤ ε * κ + (1 + ε) * h₂(ε / (1 + ε))`. -/
theorem winter_relativeEntropyOfResource_continuity [Nonempty ι] {F : Set (Matrix ι ι ℂ)}
    (hF_psd : ∀ σ ∈ F, σ.PosSemidef) (hF_conv : Convex ℝ F)
    (hF_bdd : ∃ M : ℝ, ∀ σ ∈ F, σ.trace.re ≤ M) (hF_full : ∃ σ₀ ∈ F, σ₀.PosDef)
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : traceDistance ρ σ ≤ ε) :
    |relativeEntropyOfResource F ρ - relativeEntropyOfResource F σ| ≤
      ε * resourceVariation F + (1 + ε) * binEntropyBits (ε / (1 + ε)) := by
  have hone : ∀ {A B : Matrix ι ι ℂ}, IsDensityMatrix A → IsDensityMatrix B →
      traceDistance A B ≤ ε →
      relativeEntropyOfResource F A - relativeEntropyOfResource F B ≤
        ε * resourceVariation F + (1 + ε) * binEntropyBits (ε / (1 + ε)) := by
    intro A B hA hB hAB
    let δ := traceDistance A B
    have hδ0 : 0 ≤ δ := traceDistance_nonneg A B
    have hκ0 : 0 ≤ resourceVariation F := resourceVariation_nonneg hF_psd hF_bdd hF_full
    rcases hδ0.eq_or_lt with hδ_zero | hδ_pos
    · have hEq : A = B := (traceDistance_eq_zero_iff A B).mp hδ_zero.symm
      rw [hEq, sub_self]
      have hε0 : 0 ≤ ε := hδ0.trans hAB
      have h1ε : 0 < 1 + ε := by linarith
      have hterm : 0 ≤ (1 + ε) * binEntropyBits (ε / (1 + ε)) :=
        mul_nonneg h1ε.le (binEntropyBits_nonneg (div_nonneg hε0 h1ε.le)
          ((div_le_one h1ε).mpr (by linarith)))
      nlinarith
    · obtain ⟨τp, τm, hτp, hτm, hdiff⟩ := exists_jordan_density_diff hA hB hδ_pos
      let p : ℝ := δ / (1 + δ)
      have h1δ : 0 < 1 + δ := by linarith
      have hp0 : 0 < p := div_pos hδ_pos h1δ
      have hp1 : p < 1 := (div_lt_one h1δ).mpr (by linarith)
      have h1p : 1 - p = 1 / (1 + δ) := by dsimp only [p]; field_simp [h1δ.ne']; ring
      have hω_eq : (1 - p) • A + p • τm = (1 - p) • B + p • τp := by
        have h1 : (1 + δ)⁻¹ • (A + δ • τm) = (1 + δ)⁻¹ • (B + δ • τp) :=
          congrArg ((1 + δ)⁻¹ • ·) hdiff
        rw [smul_add, smul_add, smul_smul, smul_smul] at h1
        have hp_eq : (1 + δ)⁻¹ * δ = p := by dsimp only [p]; ring
        have h1p_eq : (1 + δ)⁻¹ = 1 - p := by rw [h1p, one_div]
        rwa [hp_eq, h1p_eq] at h1
      have hlow := relativeEntropyOfResource_mixture_ge hF_psd hF_bdd hF_full hA hτm hp0 hp1
      have hup := relativeEntropyOfResource_mixture_le hF_psd hF_conv hF_bdd hF_full hB hτp
        hp0.le hp1.le
      rw [← hω_eq] at hup
      have hstep : (1 - p) * (relativeEntropyOfResource F A - relativeEntropyOfResource F B) ≤
          p * (relativeEntropyOfResource F τp - relativeEntropyOfResource F τm) +
            binEntropyBits p := by linarith
      have hmul := mul_le_mul_of_nonneg_left hstep h1δ.le
      have hlhs : (1 + δ) * ((1 - p) *
          (relativeEntropyOfResource F A - relativeEntropyOfResource F B)) =
          relativeEntropyOfResource F A - relativeEntropyOfResource F B := by
        rw [h1p]; field_simp [h1δ.ne']
      have hrhs : (1 + δ) * (p * (relativeEntropyOfResource F τp -
            relativeEntropyOfResource F τm) + binEntropyBits p) =
          δ * (relativeEntropyOfResource F τp - relativeEntropyOfResource F τm) +
            (1 + δ) * binEntropyBits (δ / (1 + δ)) := by
        dsimp only [p]; field_simp [h1δ.ne']
      rw [hlhs, hrhs] at hmul
      have hvar := sub_le_resourceVariation hF_psd hF_bdd hF_full hτp hτm
      have hmono := winter_binEntropyBits_term_mono hδ0 hAB
      nlinarith
  rw [abs_le]
  exact ⟨by linarith [hone hσ hρ (by rwa [traceDistance_comm])], hone hρ hσ hε⟩

/-- **Lemma 2.15 (compact/closed-bounded form, `main.tex:384–396`)**: in finite dimensions, a
compact convex set `F` of positive semidefinite operators containing a full-rank operator satisfies
Winter's continuity inequality. -/
theorem winter_relativeEntropyOfResource_continuity_of_isCompact [Nonempty ι]
    {F : Set (Matrix ι ι ℂ)} (hF_comp : IsCompact F)
    (hF_psd : ∀ σ ∈ F, σ.PosSemidef) (hF_conv : Convex ℝ F)
    (hF_full : ∃ σ₀ ∈ F, σ₀.PosDef) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {ε : ℝ} (hε : traceDistance ρ σ ≤ ε) :
    |relativeEntropyOfResource F ρ - relativeEntropyOfResource F σ| ≤
      ε * resourceVariation F + (1 + ε) * binEntropyBits (ε / (1 + ε)) := by
  have hcont : Continuous fun M : Matrix ι ι ℂ => M.trace.re :=
    Complex.continuous_re.comp (by unfold Matrix.trace Matrix.diag; fun_prop)
  have hbdd : ∃ M : ℝ, ∀ σ ∈ F, σ.trace.re ≤ M := by
    obtain ⟨M, hM⟩ := (hF_comp.image hcont).bddAbove
    exact ⟨M, fun σ hσF => hM ⟨σ, hσF, rfl⟩⟩
  exact winter_relativeEntropyOfResource_continuity hF_psd hF_conv hbdd hF_full hρ hσ hε

/-- **Lemma 2.15 for resource theories of density matrices (`main.tex:548–569`)**: every convex set
`F` of density matrices containing a full-rank state satisfies Winter's continuity inequality and
the simplified `2`-bit bound `|D_F(ρ) - D_F(σ)| ≤ Δ(ρ, σ) * κ + 2` used in Theorem `th:PREFI`
(`main.tex:611`). -/
theorem winter_relativeEntropyOfResource_continuity_of_density [Nonempty ι]
    {F : Set (Matrix ι ι ℂ)} (hF_dens : ∀ σ ∈ F, IsDensityMatrix σ) (hF_conv : Convex ℝ F)
    (hF_full : ∃ σ₀ ∈ F, σ₀.PosDef) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |relativeEntropyOfResource F ρ - relativeEntropyOfResource F σ| ≤
      traceDistance ρ σ * resourceVariation F + 2 := by
  have hbdd : ∃ M : ℝ, ∀ γ ∈ F, γ.trace.re ≤ M :=
    ⟨1, fun γ hγ => by rw [(hF_dens γ hγ).trace_eq_one]; simp⟩
  have hwin := winter_relativeEntropyOfResource_continuity
    (fun γ h => (hF_dens γ h).posSemidef) hF_conv hbdd hF_full hρ hσ le_rfl
  have htwo := winter_binEntropyBits_term_le_two (traceDistance_nonneg ρ σ)
    (traceDistance_le_one hρ hσ)
  linarith

end RelativeEntropyResource

end Papers.arxiv_2504_15025
