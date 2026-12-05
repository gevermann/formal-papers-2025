module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "$SL(2, \mathbb{Z})$, les
   tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$", arXiv:2506.19371 (v1),
   https://arxiv.org/abs/2506.19371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.Basic
public import Papers.arxiv_2506_19371.BraidArtinPresentation

/-!
# Action of the Derived Subgroup `SL(2, ℤ)'` on the Poincaré Upper Half-Plane

This module formalizes Section 2 (*Action du groupe dérivé $SL(2, \mathbb{Z})'$ sur le demi-plan de
Poincaré*, lines 546–673) of Alexis Marin, *"$SL(2, \mathbb{Z})$, les tresses à trois brins, le
tore modulaire et $Aut^{+}(F_{2})$"* (`arXiv:2506.19371v1`):

1. **Poincaré upper half-plane translates `ℬ_n` and ideal hexagon**: defines the standard
   fundamental domain `standardFundDomain`, its `matA ^ (-n)` translates `fundDomainTranslate n`,
   their union `upperHalfUnion` (`H̃ = ⋃_{n ∈ ℤ} ℬ_n`), and the 6-tile union
   `modularTorusHexagon` (`⋃_{n=0}^5 ℬ_n`), establishing explicit coordinate descriptions and
   `SL(2, ℤ)`-orbit coverage via `ModularGroup.exists_smul_mem_fd`.
2. **Sequence `f_n` in `SL(2, ℤ)` and cusp commutator identities**: defines
   `derivedSeq n = matA ^ (-n) * matA ^ (-3) * matS * matA ^ n`, proves
   `derivedSeq n = matA ^ (-(n + 3)) * matS * matA ^ n` and
   `derivedSeq n = matA ^ (-(n + 1)) * matA⁻¹ * matB * matA ^ (n + 1)`, evaluates
   `derivedSeq (-2) = matB * matA⁻¹ = [[1, 1], [1, 2]]` and
   `derivedSeq (-1) = matA⁻¹ * matB = [[2, 1], [1, 1]]`, proves
   `derivedSeq n ∈ commutator SL(2, ℤ)`, establishes the recurrence
   `derivedSeq (n + 1) * derivedSeq (n - 1) = derivedSeq n`, and proves the cusp parabolic
   identities `matA ^ (-6) * matS ^ 2 = derivedSeq n * derivedSeq (n - 3)` and
   `[f_{n-1}⁻¹, f_{n-2}] = matA ^ (-6) * matS ^ 2` under Bourbaki's commutator
   `[a, b] = a⁻¹ b⁻¹ a b`.
3. **Generation and index of `PSL(2, ℤ)'`, fundamental domain of the modular torus, and freeness
   of `SL(2, ℤ)'`**: proves
   `Subgroup.closure (Set.range derivedSeq) = Subgroup.closure {derivedSeq (-2), derivedSeq (-1)}`,
   identifies `commutator PSL(2, ℤ)` with the image of `{derivedSeq (-2), derivedSeq (-1)}` of
   index `6`, shows that every point of `UpperHalfPlane` has a `commutator PSL(2, ℤ)`-translate in
   `modularTorusHexagon`, proves `-1 ∉ commutator SL(2, ℤ)` so `SL(2, ℤ) →* PSL(2, ℤ)` is
   injective on `commutator SL(2, ℤ)`, and proves via the Ping-Pong lemma on `ℝ × ℝ` that
   `FreeGroup (Fin 2) ≃* commutator SL(2, ℤ)`.

## Main declarations

- `Papers.arxiv_2506_19371.standardFundDomain`,
  `Papers.arxiv_2506_19371.standardFundDomain_eq_modularGroup_fd`,
  `Papers.arxiv_2506_19371.fundDomainTranslate`,
  `Papers.arxiv_2506_19371.fundDomainTranslate_eq`,
  `Papers.arxiv_2506_19371.upperHalfUnion`,
  `Papers.arxiv_2506_19371.upperHalfUnion_eq`,
  `Papers.arxiv_2506_19371.exists_smul_mem_upperHalfUnion`,
  `Papers.arxiv_2506_19371.iUnion_sl2z_smul_standardFundDomain`,
  `Papers.arxiv_2506_19371.modularTorusHexagon`.
- `Papers.arxiv_2506_19371.derivedSeq`,
  `Papers.arxiv_2506_19371.derivedSeq_eq_alt`,
  `Papers.arxiv_2506_19371.derivedSeq_eq_conj_B`,
  `Papers.arxiv_2506_19371.derivedSeq_neg_two`,
  `Papers.arxiv_2506_19371.derivedSeq_neg_one`,
  `Papers.arxiv_2506_19371.derivedSeq_mem_commutator`,
  `Papers.arxiv_2506_19371.derivedSeq_succ_mul_pred`,
  `Papers.arxiv_2506_19371.matA_pow_neg_six_mul_matS_sq`,
  `Papers.arxiv_2506_19371.derivedSeq_mul_sub_three_eq`,
  `Papers.arxiv_2506_19371.bourbaki_commutator_derivedSeq`.
- `Papers.arxiv_2506_19371.closure_range_derivedSeq`,
  `Papers.arxiv_2506_19371.projPSL`,
  `Papers.arxiv_2506_19371.commutator_psl2z_eq_closure`,
  `Papers.arxiv_2506_19371.index_commutator_psl2z`,
  `Papers.arxiv_2506_19371.exists_smul_mem_modularTorusHexagon`,
  `Papers.arxiv_2506_19371.neg_one_notMem_commutator_sl2z`,
  `Papers.arxiv_2506_19371.projPSL_injOn_commutator`,
  `Papers.arxiv_2506_19371.commutator_sl2z_eq_closure`,
  `Papers.arxiv_2506_19371.freeGroupTwoMulEquivCommutatorSL2Z`.

## Source correspondence

- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`
  (`arXiv:2506.19371v1`):
  - Lines 548–565 & 615–626 (`ℬ_n`, `H̃ = ⋃ ℬ_n`, and `⋃_{n=0}^5 ℬ_n`):
    `standardFundDomain`, `fundDomainTranslate`, `fundDomainTranslate_eq`, `upperHalfUnion`,
    `upperHalfUnion_eq`, `exists_smul_mem_upperHalfUnion`,
    `iUnion_sl2z_smul_standardFundDomain`, `modularTorusHexagon`.
  - Lines 585–595 & 669–672 (`f_n` identities, recurrence, cusp commutator, matrices):
    `derivedSeq`, `derivedSeq_eq_alt`, `derivedSeq_eq_conj_B`, `derivedSeq_neg_two`,
    `derivedSeq_neg_one`, `derivedSeq_mem_commutator`, `derivedSeq_succ_mul_pred`,
    `matA_pow_neg_six_mul_matS_sq`, `derivedSeq_mul_sub_three_eq`,
    `bourbaki_commutator_derivedSeq`.
  - Lines 614–673 (`G' = ⟨f_{-2}, f_{-1}⟩`, index `6`, fundamental domain, `-I ∉ SL(2, ℤ)'`,
    freeness of `SL(2, ℤ)'`):
    `closure_range_derivedSeq`, `projPSL`, `commutator_psl2z_eq_closure`,
    `index_commutator_psl2z`, `exists_smul_mem_modularTorusHexagon`,
    `neg_one_notMem_commutator_sl2z`, `projPSL_injOn_commutator`,
    `commutator_sl2z_eq_closure`, `freeGroupTwoMulEquivCommutatorSL2Z`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_19371

open Complex UpperHalfPlane
open scoped MatrixGroups Pointwise

/-! ### 1. Poincaré Upper Half-Plane Fundamental Domain Translates and Ideal Hexagon -/

section UpperHalfPlaneTiles

/-- The standard closed fundamental domain
`ℬ₀ = {τ : UpperHalfPlane | -1/2 ≤ τ.re ≤ 1/2 ∧ 1 ≤ Complex.normSq (τ : ℂ)}` of `PSL(2, ℤ)`. -/
def standardFundDomain : Set UpperHalfPlane :=
  {τ : UpperHalfPlane | -(1 / 2 : ℝ) ≤ τ.re ∧ τ.re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq (τ : ℂ)}

/-- Definitional unfolding of `standardFundDomain`. -/
theorem standardFundDomain_def :
    standardFundDomain =
      {τ : UpperHalfPlane | -(1 / 2 : ℝ) ≤ τ.re ∧ τ.re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq (τ : ℂ)} :=
  rfl

/-- Membership characterization for `standardFundDomain`. -/
@[simp, grind =] theorem mem_standardFundDomain_iff {τ : UpperHalfPlane} :
    τ ∈ standardFundDomain ↔ -(1 / 2 : ℝ) ≤ τ.re ∧ τ.re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq (τ : ℂ) :=
  Iff.rfl

/-- `standardFundDomain` coincides with Mathlib's `ModularGroup.fd`. -/
theorem standardFundDomain_eq_modularGroup_fd : standardFundDomain = ModularGroup.fd := by
  ext τ
  simp only [standardFundDomain, ModularGroup.fd, Set.mem_ofPred_eq, abs_le]
  tauto

/-- The `n`-th parabolic translate `ℬ_n = matA ^ (-n) • standardFundDomain` of the standard
fundamental domain. -/
noncomputable def fundDomainTranslate (n : ℤ) : Set UpperHalfPlane :=
  (matA ^ (-n)) • standardFundDomain

/-- Definitional unfolding of `fundDomainTranslate`. -/
theorem fundDomainTranslate_def (n : ℤ) :
    fundDomainTranslate n = (matA ^ (-n)) • standardFundDomain :=
  rfl

/-- At `n = 0`, `fundDomainTranslate 0` is `standardFundDomain`. -/
@[simp, grind =] theorem fundDomainTranslate_zero :
    fundDomainTranslate 0 = standardFundDomain := by
  simp [fundDomainTranslate]

/-- Action of `matA ^ n` on `UpperHalfPlane`: horizontal shift by `-n`. -/
theorem matA_zpow_smul (n : ℤ) (τ : UpperHalfPlane) :
    (matA ^ n) • τ = (-n : ℝ) +ᵥ τ := by
  rw [matA_eq_T_inv, inv_zpow, ← zpow_neg, UpperHalfPlane.modular_T_zpow_smul, Int.cast_neg]

/-- Action of `matA ^ (-n)` on `UpperHalfPlane`: horizontal shift `τ ↦ τ + n`. -/
theorem matA_neg_zpow_smul (n : ℤ) (τ : UpperHalfPlane) :
    (matA ^ (-n)) • τ = (n : ℝ) +ᵥ τ := by
  rw [matA_zpow_smul, Int.cast_neg, neg_neg]

/-- Explicit coordinate formula for `fundDomainTranslate n`. -/
theorem fundDomainTranslate_eq (n : ℤ) :
    fundDomainTranslate n =
      {τ : UpperHalfPlane |
        (n : ℝ) - 1 / 2 ≤ τ.re ∧ τ.re ≤ (n : ℝ) + 1 / 2 ∧ 1 ≤ Complex.normSq ((τ : ℂ) - n)} := by
  ext τ
  rw [fundDomainTranslate_def, Set.mem_smul_set_iff_inv_smul_mem, ← zpow_neg, neg_neg,
    matA_zpow_smul, mem_standardFundDomain_iff, Set.mem_ofPred_eq, UpperHalfPlane.vadd_re]
  simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_neg, Complex.ofReal_intCast, neg_add_eq_sub]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h3⟩

/-- Membership characterization for `fundDomainTranslate n`. -/
@[simp, grind =] theorem mem_fundDomainTranslate_iff {n : ℤ} {τ : UpperHalfPlane} :
    τ ∈ fundDomainTranslate n ↔
      (n : ℝ) - 1 / 2 ≤ τ.re ∧ τ.re ≤ (n : ℝ) + 1 / 2 ∧ 1 ≤ Complex.normSq ((τ : ℂ) - n) := by
  rw [fundDomainTranslate_eq, Set.mem_ofPred_eq]

/-- The union `H̃ = ⋃_{n ∈ ℤ} ℬ_n` of all `matA`-translates of the standard fundamental domain. -/
noncomputable def upperHalfUnion : Set UpperHalfPlane :=
  ⋃ n : ℤ, fundDomainTranslate n

/-- Definitional unfolding of `upperHalfUnion`. -/
theorem upperHalfUnion_def : upperHalfUnion = ⋃ n : ℤ, fundDomainTranslate n :=
  rfl

/-- `upperHalfUnion` consists of all points in `UpperHalfPlane` outside the open Euclidean discs
of radius `1` centered at integers. -/
theorem upperHalfUnion_eq :
    upperHalfUnion = {τ : UpperHalfPlane | ∀ n : ℤ, 1 ≤ Complex.normSq ((τ : ℂ) - n)} := by
  ext τ
  simp only [upperHalfUnion, Set.mem_iUnion, mem_fundDomainTranslate_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn1, hn2, hn3⟩ m
    rcases eq_or_ne m n with rfl | hne
    · exact hn3
    · have hdist : (1 : ℝ) ≤ |(n : ℝ) - m| := by
        have hpos : (1 : ℤ) ≤ |n - m| := by
          have := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
          omega
        exact_mod_cast hpos
      have habs_n : |τ.re - n| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have habs_m : 1 / 2 ≤ |τ.re - m| := by
        have htri : |(n : ℝ) - m| ≤ |τ.re - n| + |τ.re - m| := by
          calc
            |(n : ℝ) - m| = |(τ.re - m) - (τ.re - n)| := by ring_nf
            _ ≤ |τ.re - m| + |τ.re - n| := abs_sub _ _
            _ = |τ.re - n| + |τ.re - m| := add_comm _ _
        linarith
      have hsq : (τ.re - n) ^ 2 ≤ (τ.re - m) ^ 2 := by
        nlinarith [abs_nonneg (τ.re - n), abs_nonneg (τ.re - m), sq_abs (τ.re - n),
          sq_abs (τ.re - m)]
      have hns_n : Complex.normSq ((τ : ℂ) - n) = (τ.re - n) ^ 2 + τ.im ^ 2 := by
        simp [Complex.normSq_apply, sq]
      have hns_m : Complex.normSq ((τ : ℂ) - m) = (τ.re - m) ^ 2 + τ.im ^ 2 := by
        simp [Complex.normSq_apply, sq]
      linarith
  · intro hall
    have hlt : τ.re + 1 / 2 < (⌊τ.re + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (τ.re + 1 / 2)
    have hle : (⌊τ.re + 1 / 2⌋ : ℝ) ≤ τ.re + 1 / 2 := Int.floor_le (τ.re + 1 / 2)
    refine ⟨⌊τ.re + 1 / 2⌋, ?_, ?_, hall _⟩
    · linarith
    · linarith

/-- `upperHalfUnion` is a proper subset of `UpperHalfPlane` (for instance `I / 2 ∉ upperHalfUnion`).
-/
theorem upperHalfUnion_ne_univ : upperHalfUnion ≠ Set.univ := by
  intro h
  have hmem : UpperHalfPlane.mk (Complex.I / 2) (by norm_num) ∈ upperHalfUnion := by
    rw [h]
    exact Set.mem_univ _
  rw [upperHalfUnion_eq, Set.mem_ofPred_eq] at hmem
  have h0 := hmem 0
  norm_num [Complex.normSq_apply] at h0

/-- Every point of `UpperHalfPlane` is `SL(2, ℤ)`-equivalent to a point of `upperHalfUnion`. -/
theorem exists_smul_mem_upperHalfUnion (τ : UpperHalfPlane) :
    ∃ γ : SL(2, ℤ), γ • τ ∈ upperHalfUnion := by
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨γ, ?_⟩
  rw [← standardFundDomain_eq_modularGroup_fd, ← fundDomainTranslate_zero] at hγ
  exact Set.mem_iUnion.mpr ⟨0, hγ⟩

/-- The `SL(2, ℤ)`-translates of `standardFundDomain` cover all of `UpperHalfPlane`. -/
theorem iUnion_sl2z_smul_standardFundDomain :
    (⋃ γ : SL(2, ℤ), γ • standardFundDomain) = Set.univ := by
  ext τ
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  rw [← standardFundDomain_eq_modularGroup_fd] at hγ
  exact ⟨γ⁻¹, Set.mem_smul_set_iff_inv_smul_mem.mpr (by simpa using hγ)⟩

/-- The ideal hyperbolic hexagon `⋃_{n=0}^5 ℬ_n` forming a fundamental domain for `PSL(2, ℤ)'`. -/
noncomputable def modularTorusHexagon : Set UpperHalfPlane :=
  ⋃ n ∈ Finset.Icc (0 : ℤ) 5, fundDomainTranslate n

/-- Definitional unfolding of `modularTorusHexagon`. -/
theorem modularTorusHexagon_def :
    modularTorusHexagon = ⋃ n ∈ Finset.Icc (0 : ℤ) 5, fundDomainTranslate n :=
  rfl

/-- Membership characterization for `modularTorusHexagon`. -/
@[simp, grind =] theorem mem_modularTorusHexagon_iff {τ : UpperHalfPlane} :
    τ ∈ modularTorusHexagon ↔ ∃ n ∈ Finset.Icc (0 : ℤ) 5, τ ∈ fundDomainTranslate n := by
  simp only [modularTorusHexagon, Set.mem_iUnion, exists_prop]

/-- `modularTorusHexagon` is contained in `upperHalfUnion`. -/
theorem modularTorusHexagon_subset_upperHalfUnion :
    modularTorusHexagon ⊆ upperHalfUnion := by
  intro τ hτ
  obtain ⟨n, _, hn⟩ := mem_modularTorusHexagon_iff.mp hτ
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

end UpperHalfPlaneTiles

/-! ### 2. Sequence `f_n` in `SL(2, ℤ)` and Cusp Commutator Identities -/

section DerivedSequence

private lemma matA_mul_matA_inv_coe :
    (matA : Matrix (Fin 2) (Fin 2) ℤ) * ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  calc
    (matA : Matrix (Fin 2) (Fin 2) ℤ) * ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      = ((matA * matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
          (Matrix.SpecialLinearGroup.coe_mul matA matA⁻¹).symm
    _ = 1 := by rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma matA_inv_zero_zero :
    ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 0 0) matA_mul_matA_inv_coe
  have h10 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 1 0) matA_mul_matA_inv_coe
  generalize ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Ainv at h00 h10 ⊢
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matA_zero_zero, matA_zero_one, matA_one_zero,
    matA_one_one, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    at h00 h10
  omega

private lemma matA_inv_zero_one :
    ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := by
  have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 0 1) matA_mul_matA_inv_coe
  have h11 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 1 1) matA_mul_matA_inv_coe
  generalize ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Ainv at h01 h11 ⊢
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matA_zero_zero, matA_zero_one, matA_one_zero,
    matA_one_one, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    at h01 h11
  omega

private lemma matA_inv_one_zero :
    ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  have h10 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 1 0) matA_mul_matA_inv_coe
  generalize ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Ainv at h10 ⊢
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matA_one_zero, matA_one_one,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
  omega

private lemma matA_inv_one_one :
    ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
  have h11 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 1 1) matA_mul_matA_inv_coe
  generalize ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Ainv at h11 ⊢
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matA_one_zero, matA_one_one,
    Matrix.one_apply_eq] at h11
  omega

/-- The side-pairing sequence `f_n = A^{-n} A^{-3} S A^n` in `SL(2, ℤ)`. -/
def derivedSeq (n : ℤ) : SL(2, ℤ) :=
  matA ^ (-n) * matA ^ (-3 : ℤ) * matS * matA ^ n

/-- Definitional unfolding of `derivedSeq`. -/
theorem derivedSeq_def (n : ℤ) :
    derivedSeq n = matA ^ (-n) * matA ^ (-3 : ℤ) * matS * matA ^ n :=
  rfl

/-- Alternative exponent form `f_n = A^{-(n + 3)} S A^n`. -/
theorem derivedSeq_eq_alt (n : ℤ) :
    derivedSeq n = matA ^ (-(n + 3)) * matS * matA ^ n := by
  rw [derivedSeq_def, ← zpow_add]
  congr 2
  ring_nf

/-- Conjugate parabolic form `f_n = A^{-(n + 1)} A^{-1} B A^{n + 1}`. -/
theorem derivedSeq_eq_conj_B (n : ℤ) :
    derivedSeq n = matA ^ (-(n + 1)) * matA⁻¹ * matB * matA ^ (n + 1) := by
  rw [derivedSeq_eq_alt, ← matA_mul_matB_mul_matA]
  have hL : matA ^ (-(n + 3)) * matA = matA ^ (-(n + 1)) * matA⁻¹ := by
    rw [← zpow_add_one, ← zpow_neg_one, ← zpow_add]
    congr 1
    ring
  have hR : matA * matA ^ n = matA ^ (n + 1) := by
    rw [← zpow_one_add]
    congr 1
    ring
  calc
    matA ^ (-(n + 3)) * (matA * matB * matA) * matA ^ n
      = (matA ^ (-(n + 3)) * matA) * matB * (matA * matA ^ n) := by simp only [mul_assoc]
    _ = matA ^ (-(n + 1)) * matA⁻¹ * matB * matA ^ (n + 1) := by rw [hL, hR]

/-- Explicit parabolic factorization `f_{-2} = B A^{-1}`. -/
theorem derivedSeq_neg_two : derivedSeq (-2) = matB * matA⁻¹ := by
  rw [derivedSeq_eq_conj_B (-2)]
  have h1 : -((-2 : ℤ) + 1) = 1 := by norm_num
  have h2 : (-2 : ℤ) + 1 = -1 := by norm_num
  rw [h1, h2, zpow_one, zpow_neg_one, mul_inv_cancel, one_mul]

private lemma coe_matA_inv_zero_zero :
    ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 0 0) matA_mul_matA_inv_coe
  have h10 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 1 0) matA_mul_matA_inv_coe
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matA_zero_zero, matA_zero_one, matA_one_zero,
    matA_one_one, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    at h00 h10
  generalize ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Ainv at h00 h10 ⊢
  omega

private lemma coe_matA_inv_zero_one :
    ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := by
  have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 0 1) matA_mul_matA_inv_coe
  have h11 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 1 1) matA_mul_matA_inv_coe
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matA_zero_zero, matA_zero_one, matA_one_zero,
    matA_one_one, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    at h01 h11
  generalize ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Ainv at h01 h11 ⊢
  omega

private lemma coe_matA_inv_one_zero :
    ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  have h10 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 1 0) matA_mul_matA_inv_coe
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matA_one_zero, matA_one_one,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
  generalize ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Ainv at h10 ⊢
  omega

private lemma coe_matA_inv_one_one :
    ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
  have h11 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m 1 1) matA_mul_matA_inv_coe
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matA_one_zero, matA_one_one,
    Matrix.one_apply_eq] at h11
  generalize ((matA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Ainv at h11 ⊢
  omega

/-- Explicit matrix entries `f_{-2} = [[1, 1], [1, 2]]`. -/
theorem derivedSeq_neg_two_entries :
    (derivedSeq (-2) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧
      (derivedSeq (-2) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 ∧
      (derivedSeq (-2) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 ∧
      (derivedSeq (-2) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 2 := by
  rw [derivedSeq_neg_two, Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matB_zero_zero, matB_zero_one, matB_one_zero,
    matB_one_one, coe_matA_inv_zero_zero, coe_matA_inv_zero_one, coe_matA_inv_one_zero,
    coe_matA_inv_one_one]
  decide

/-- Explicit parabolic factorization `f_{-1} = A^{-1} B`. -/
theorem derivedSeq_neg_one : derivedSeq (-1) = matA⁻¹ * matB := by
  rw [derivedSeq_eq_conj_B (-1)]
  have h0 : (-1 : ℤ) + 1 = 0 := by norm_num
  rw [h0, neg_zero, zpow_zero, one_mul, mul_one]

/-- Explicit matrix entries `f_{-1} = [[2, 1], [1, 1]]`. -/
theorem derivedSeq_neg_one_entries :
    (derivedSeq (-1) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 2 ∧
      (derivedSeq (-1) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 ∧
      (derivedSeq (-1) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 ∧
      (derivedSeq (-1) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
  rw [derivedSeq_neg_one, Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matB_zero_zero, matB_zero_one, matB_one_zero,
    matB_one_one, coe_matA_inv_zero_zero, coe_matA_inv_zero_one, coe_matA_inv_one_zero,
    coe_matA_inv_one_one]
  decide

/-- Every element `f_n` lies in the derived subgroup `commutator SL(2, ℤ)`. -/
theorem derivedSeq_mem_commutator (n : ℤ) : derivedSeq n ∈ commutator SL(2, ℤ) := by
  rw [← Group.Abelianization.ker_of SL(2, ℤ), MonoidHom.mem_ker, derivedSeq_eq_conj_B n, map_mul,
    map_mul, map_mul, map_zpow, map_zpow, map_inv, ← abel_of_matA_eq_of_matB, inv_mul_cancel_right,
    ← zpow_add, neg_add_cancel, zpow_zero]

/-- In `Abelianization SL(2, ℤ)`, `Abelianization.of matS = (Abelianization.of matA) ^ 3`. -/
theorem abel_of_matS_eq :
    Group.Abelianization.of matS = (Group.Abelianization.of matA) ^ 3 := by
  rw [← matA_mul_matB_mul_matA, map_mul, map_mul, ← abel_of_matA_eq_of_matB, pow_three, mul_assoc]

/-- The cusp parabolic element `matA ^ (-6) * matS ^ 2` lies in `commutator SL(2, ℤ)`. -/
theorem matA_pow_neg_six_mul_matS_sq_mem_commutator :
    matA ^ (-6 : ℤ) * matS ^ 2 ∈ commutator SL(2, ℤ) := by
  rw [← Group.Abelianization.ker_of SL(2, ℤ), MonoidHom.mem_ker, map_mul, map_zpow, map_pow,
    abel_of_matS_eq, ← pow_mul, ← zpow_natCast, ← zpow_add]
  norm_num

private lemma matA_inv_mul_matS : matA⁻¹ * matS = matB * matA := by
  rw [← matA_mul_matB_mul_matA, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]

private lemma matB_mul_matS : matB * matS = matS * matA := by
  calc
    matB * matS = matB * (matA * matB * matA) := by rw [matA_mul_matB_mul_matA]
    _ = (matB * matA * matB) * matA := by simp only [mul_assoc]
    _ = matS * matA := by rw [matB_mul_matA_mul_matB]

/-- Multiplicative recurrence `f_{n+1} f_{n-1} = f_n` in `SL(2, ℤ)`. -/
theorem derivedSeq_succ_mul_pred (n : ℤ) :
    derivedSeq (n + 1) * derivedSeq (n - 1) = derivedSeq n := by
  rw [derivedSeq_eq_alt (n + 1), derivedSeq_eq_alt (n - 1), derivedSeq_eq_alt n]
  have h1 : matA ^ (-(n + 1 + 3)) = matA ^ (-(n + 3)) * matA⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add]
    congr 1
    ring
  have h2 : matA ^ (n + 1) * matA ^ (-(n - 1 + 3)) = matA⁻¹ := by
    rw [← zpow_add, ← zpow_neg_one]
    congr 1
    ring
  have h3 : matA * matA ^ (n - 1) = matA ^ n := by
    rw [← zpow_one_add]
    congr 1
    ring
  calc
    matA ^ (-(n + 1 + 3)) * matS * matA ^ (n + 1) * (matA ^ (-(n - 1 + 3)) * matS * matA ^ (n - 1))
      = matA ^ (-(n + 3)) * (matA⁻¹ * matS) * (matA ^ (n + 1) * matA ^ (-(n - 1 + 3))) * matS *
          matA ^ (n - 1) := by rw [h1]; simp only [mul_assoc]
    _ = matA ^ (-(n + 3)) * (matB * matA) * matA⁻¹ * matS * matA ^ (n - 1) := by
          rw [matA_inv_mul_matS, h2]
    _ = matA ^ (-(n + 3)) * (matB * matS) * matA ^ (n - 1) := by
          simp only [mul_assoc, mul_inv_cancel_left]
    _ = matA ^ (-(n + 3)) * (matS * matA) * matA ^ (n - 1) := by rw [matB_mul_matS]
    _ = matA ^ (-(n + 3)) * matS * (matA * matA ^ (n - 1)) := by simp only [mul_assoc]
    _ = matA ^ (-(n + 3)) * matS * matA ^ n := by rw [h3]

/-- Cusp parabolic factorization `matA ^ (-6) * matS ^ 2 = f_n * f_{n-3}`. -/
theorem matA_pow_neg_six_mul_matS_sq (n : ℤ) :
    matA ^ (-6 : ℤ) * matS ^ 2 = derivedSeq n * derivedSeq (n - 3) := by
  rw [derivedSeq_eq_alt n, derivedSeq_eq_alt (n - 3)]
  have hmid : matA ^ n * matA ^ (-(n - 3 + 3)) = 1 := by
    rw [← zpow_add]
    have hzero : n + -(n - 3 + 3) = 0 := by ring
    rw [hzero, zpow_zero]
  have hcomm : matS ^ 2 * matA ^ (n - 3) = matA ^ (n - 3) * matS ^ 2 := by
    rw [matS_sq, neg_one_mul, mul_neg_one]
  have hexp : matA ^ (-(n + 3)) * matA ^ (n - 3) = matA ^ (-6 : ℤ) := by
    rw [← zpow_add]
    congr 1
    ring
  calc
    matA ^ (-6 : ℤ) * matS ^ 2
      = (matA ^ (-(n + 3)) * matA ^ (n - 3)) * matS ^ 2 := by rw [hexp]
    _ = matA ^ (-(n + 3)) * (matS ^ 2 * matA ^ (n - 3)) := by rw [mul_assoc, hcomm]
    _ = matA ^ (-(n + 3)) * matS * 1 * matS * matA ^ (n - 3) := by
          rw [sq]; simp only [mul_assoc, mul_one]
    _ = matA ^ (-(n + 3)) * matS * (matA ^ n * matA ^ (-(n - 3 + 3))) * matS * matA ^ (n - 3) := by
          rw [hmid]
    _ = matA ^ (-(n + 3)) * matS * matA ^ n * (matA ^ (-(n - 3 + 3)) * matS * matA ^ (n - 3)) := by
          simp only [mul_assoc]

/-- Decomposition `f_n * f_{n-3} = (f_{n-1} f_{n-2}⁻¹) * (f_{n-1}⁻¹ f_{n-2})`. -/
theorem derivedSeq_mul_sub_three_eq (n : ℤ) :
    derivedSeq n * derivedSeq (n - 3) =
      (derivedSeq (n - 1) * (derivedSeq (n - 2))⁻¹) *
        ((derivedSeq (n - 1))⁻¹ * derivedSeq (n - 2)) := by
  have h1 : derivedSeq n = derivedSeq (n - 1) * (derivedSeq (n - 2))⁻¹ := by
    have h := derivedSeq_succ_mul_pred (n - 1)
    have hsub : n - 1 + 1 = n := by ring
    have hsub2 : n - 1 - 1 = n - 2 := by ring
    rw [hsub, hsub2] at h
    exact eq_mul_inv_of_mul_eq h
  have h2 : derivedSeq (n - 3) = (derivedSeq (n - 1))⁻¹ * derivedSeq (n - 2) := by
    have h := derivedSeq_succ_mul_pred (n - 2)
    have hsub : n - 2 + 1 = n - 1 := by ring
    have hsub3 : n - 2 - 1 = n - 3 := by ring
    rw [hsub, hsub3] at h
    exact (inv_mul_eq_of_eq_mul h.symm).symm
  rw [h1, h2]

/-- Bourbaki commutator identity `[f_{n-1}⁻¹, f_{n-2}] = matA ^ (-6) * matS ^ 2`. -/
theorem bourbaki_commutator_derivedSeq (n : ℤ) :
    (derivedSeq (n - 1))⁻¹⁻¹ * (derivedSeq (n - 2))⁻¹ *
        (derivedSeq (n - 1))⁻¹ * derivedSeq (n - 2) =
      matA ^ (-6 : ℤ) * matS ^ 2 := by
  rw [inv_inv, mul_assoc (derivedSeq (n - 1) * (derivedSeq (n - 2))⁻¹),
    ← derivedSeq_mul_sub_three_eq n, ← matA_pow_neg_six_mul_matS_sq n]

end DerivedSequence

/-! ### 3. Generation of `PSL(2, ℤ)'`, Index 6, Fundamental Domain, and Freeness of `SL(2, ℤ)'` -/

section DerivedGroupStructure

private lemma derivedSeq_mem_pair_closure (n : ℤ) :
    derivedSeq n ∈ Subgroup.closure ({derivedSeq (-2), derivedSeq (-1)} : Set SL(2, ℤ)) := by
  set K := Subgroup.closure ({derivedSeq (-2), derivedSeq (-1)} : Set SL(2, ℤ))
  have hm2 : derivedSeq (-2) ∈ K := Subgroup.subset_closure (by simp)
  have hm1 : derivedSeq (-1) ∈ K := Subgroup.subset_closure (by simp)
  have hfwd : ∀ k : ℕ, derivedSeq (-2 + (k : ℤ)) ∈ K := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simpa using hm2
      · norm_num; exact hm1
      · have hk1 : derivedSeq (-2 + ((k + 1 : ℕ) : ℤ)) ∈ K := ih (k + 1) (by omega)
        have hk0 : derivedSeq (-2 + (k : ℤ)) ∈ K := ih k (by omega)
        have hrec := derivedSeq_succ_mul_pred (-2 + ((k + 1 : ℕ) : ℤ))
        have heq1 : -2 + ((k + 1 : ℕ) : ℤ) + 1 = -2 + ((k + 2 : ℕ) : ℤ) := by push_cast; ring
        have heq2 : -2 + ((k + 1 : ℕ) : ℤ) - 1 = -2 + (k : ℤ) := by push_cast; ring
        rw [heq1, heq2] at hrec
        have hstep : derivedSeq (-2 + ((k + 2 : ℕ) : ℤ)) =
            derivedSeq (-2 + ((k + 1 : ℕ) : ℤ)) * (derivedSeq (-2 + (k : ℤ)))⁻¹ :=
          eq_mul_inv_of_mul_eq hrec
        rw [hstep]
        exact K.mul_mem hk1 (K.inv_mem hk0)
  have hbwd : ∀ k : ℕ, derivedSeq (-1 - (k : ℤ)) ∈ K := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simpa using hm1
      · norm_num; exact hm2
      · have hk1 : derivedSeq (-1 - ((k + 1 : ℕ) : ℤ)) ∈ K := ih (k + 1) (by omega)
        have hk0 : derivedSeq (-1 - (k : ℤ)) ∈ K := ih k (by omega)
        have hrec := derivedSeq_succ_mul_pred (-1 - ((k + 1 : ℕ) : ℤ))
        have heq1 : -1 - ((k + 1 : ℕ) : ℤ) + 1 = -1 - (k : ℤ) := by push_cast; ring
        have heq2 : -1 - ((k + 1 : ℕ) : ℤ) - 1 = -1 - ((k + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [heq1, heq2] at hrec
        have hstep : derivedSeq (-1 - ((k + 2 : ℕ) : ℤ)) =
            (derivedSeq (-1 - (k : ℤ)))⁻¹ * derivedSeq (-1 - ((k + 1 : ℕ) : ℤ)) :=
          (inv_mul_eq_of_eq_mul hrec.symm).symm
        rw [hstep]
        exact K.mul_mem (K.inv_mem hk0) hk1
  rcases le_or_gt (-2 : ℤ) n with hge | hlt
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -2 + (k : ℤ) :=
      ⟨(n + 2).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    rw [hk]
    exact hfwd k
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -1 - (k : ℤ) :=
      ⟨(-1 - n).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    rw [hk]
    exact hbwd k

/-- The subgroup generated by `{f_n : n ∈ ℤ}` equals `⟨f_{-2}, f_{-1}⟩`. -/
theorem closure_range_derivedSeq :
    Subgroup.closure (Set.range derivedSeq) =
      Subgroup.closure ({derivedSeq (-2), derivedSeq (-1)} : Set SL(2, ℤ)) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    exact derivedSeq_mem_pair_closure n
  · apply Subgroup.closure_mono
    rintro x (rfl | rfl)
    · exact ⟨-2, rfl⟩
    · exact ⟨-1, rfl⟩

/-- The canonical quotient homomorphism `SL(2, ℤ) →* PSL(2, ℤ)`. -/
def projPSL : SL(2, ℤ) →* PSL(2, ℤ) :=
  QuotientGroup.mk' (Subgroup.center SL(2, ℤ))

/-- Definitional unfolding of `projPSL`. -/
theorem projPSL_def : projPSL = QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) :=
  rfl

/-- Evaluation of `projPSL` on `g : SL(2, ℤ)`. -/
@[simp, grind =] theorem projPSL_apply (g : SL(2, ℤ)) : projPSL g = (g : PSL(2, ℤ)) :=
  rfl

/-- `projPSL : SL(2, ℤ) →* PSL(2, ℤ)` is surjective. -/
theorem projPSL_surjective : Function.Surjective projPSL :=
  QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℤ))

private lemma matA_conj_derivedSeq (n : ℤ) :
    matA * derivedSeq n * matA⁻¹ = derivedSeq (n - 1) := by
  rw [derivedSeq_eq_alt n, derivedSeq_eq_alt (n - 1)]
  have h1 : matA * matA ^ (-(n + 3)) = matA ^ (-(n - 1 + 3)) := by
    rw [← zpow_one_add]
    congr 1
    ring
  have h2 : matA ^ n * matA⁻¹ = matA ^ (n - 1) := by
    rw [← zpow_neg_one, ← zpow_add, sub_eq_add_neg]
  calc
    matA * (matA ^ (-(n + 3)) * matS * matA ^ n) * matA⁻¹
      = (matA * matA ^ (-(n + 3))) * matS * (matA ^ n * matA⁻¹) := by simp only [mul_assoc]
    _ = matA ^ (-(n - 1 + 3)) * matS * matA ^ (n - 1) := by rw [h1, h2]

private lemma matA_inv_conj_derivedSeq (n : ℤ) :
    matA⁻¹ * derivedSeq n * matA = derivedSeq (n + 1) := by
  have h := congrArg (fun x ↦ matA⁻¹ * x * matA) (matA_conj_derivedSeq (n + 1))
  have hsub : n + 1 - 1 = n := by ring
  rw [hsub] at h
  calc
    matA⁻¹ * derivedSeq n * matA
      = matA⁻¹ * (matA * derivedSeq (n + 1) * matA⁻¹) * matA := h.symm
    _ = (matA⁻¹ * matA) * derivedSeq (n + 1) * (matA⁻¹ * matA) := by simp only [mul_assoc]
    _ = derivedSeq (n + 1) := by simp only [inv_mul_cancel, one_mul, mul_one]

private lemma conj_mul_eq {G : Type*} [Group G] (g y z : G) :
    g * (y * z) * g⁻¹ = (g * y * g⁻¹) * (g * z * g⁻¹) := by
  calc
    g * (y * z) * g⁻¹
      = g * y * 1 * z * g⁻¹ := by simp only [mul_one, mul_assoc]
    _ = g * y * (g⁻¹ * g) * z * g⁻¹ := by rw [inv_mul_cancel]
    _ = (g * y * g⁻¹) * (g * z * g⁻¹) := by simp only [mul_assoc]

private lemma conj_by_mul_eq {G : Type*} [Group G] (a b x : G) :
    (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by
  simp only [mul_inv_rev, mul_assoc]

private lemma conj_inv_eq {G : Type*} [Group G] (g y : G) :
    g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ := by
  simp only [mul_inv_rev, inv_inv, mul_assoc]

private lemma normal_closure_derivedSeq_pair :
    (Subgroup.closure ({derivedSeq (-2), derivedSeq (-1)} : Set SL(2, ℤ))).Normal := by
  set K := Subgroup.closure ({derivedSeq (-2), derivedSeq (-1)} : Set SL(2, ℤ))
  have hm2 : matB * matA⁻¹ ∈ K := derivedSeq_neg_two ▸ Subgroup.subset_closure (by simp)
  have hm1 : matA⁻¹ * matB ∈ K := derivedSeq_neg_one ▸ Subgroup.subset_closure (by simp)
  have hconjA : ∀ x ∈ K, matA * x * matA⁻¹ ∈ K := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | one => simp
    | mem y hy =>
      rcases hy with rfl | rfl
      · rw [matA_conj_derivedSeq]; exact derivedSeq_mem_pair_closure _
      · rw [matA_conj_derivedSeq]; exact derivedSeq_mem_pair_closure _
    | mul y z _ _ ihy ihz =>
      rw [conj_mul_eq]
      exact K.mul_mem ihy ihz
    | inv y _ ihy =>
      rw [conj_inv_eq]
      exact K.inv_mem ihy
  have hconjAinv : ∀ x ∈ K, matA⁻¹ * x * matA ∈ K := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | one => simp
    | mem y hy =>
      rcases hy with rfl | rfl
      · rw [matA_inv_conj_derivedSeq]; exact derivedSeq_mem_pair_closure _
      · rw [matA_inv_conj_derivedSeq]; exact derivedSeq_mem_pair_closure _
    | mul y z _ _ ihy ihz =>
      have heq : matA⁻¹ * (y * z) * matA = (matA⁻¹ * y * matA) * (matA⁻¹ * z * matA) := by
        simpa only [inv_inv] using conj_mul_eq matA⁻¹ y z
      rw [heq]
      exact K.mul_mem ihy ihz
    | inv y _ ihy =>
      have heq : matA⁻¹ * y⁻¹ * matA = (matA⁻¹ * y * matA)⁻¹ := by
        simpa only [inv_inv] using conj_inv_eq matA⁻¹ y
      rw [heq]
      exact K.inv_mem ihy
  have hconjB : ∀ x ∈ K, matB * x * matB⁻¹ ∈ K := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | one => simp
    | mem y hy =>
      rcases hy with rfl | rfl
      · rw [derivedSeq_neg_two]
        have hbraid : matB * matA⁻¹ * matB⁻¹ = matA⁻¹ * matB⁻¹ * matA := by
          apply mul_left_cancel (a := matB * matA)
          calc
            (matB * matA) * (matB * matA⁻¹ * matB⁻¹)
              = (matB * matA * matB) * matA⁻¹ * matB⁻¹ := by simp only [mul_assoc]
            _ = (matA * matB * matA) * matA⁻¹ * matB⁻¹ := by rw [matA_braid_matB]
            _ = matA * matB * (matA * matA⁻¹) * matB⁻¹ := by simp only [mul_assoc]
            _ = matA := by simp only [mul_inv_cancel, mul_one, mul_assoc]
            _ = matB * (matA * matA⁻¹) * matB⁻¹ * matA := by
                simp only [mul_inv_cancel, mul_one, one_mul]
            _ = (matB * matA) * (matA⁻¹ * matB⁻¹ * matA) := by simp only [mul_assoc]
        have heq : matB * (matB * matA⁻¹) * matB⁻¹ =
            (matB * matA⁻¹) * (matA⁻¹ * matB)⁻¹ := by
          calc
            matB * (matB * matA⁻¹) * matB⁻¹
              = matB * (matB * matA⁻¹ * matB⁻¹) := by simp only [mul_assoc]
            _ = matB * (matA⁻¹ * matB⁻¹ * matA) := by rw [hbraid]
            _ = (matB * matA⁻¹) * (matA⁻¹ * matB)⁻¹ := by
                simp only [mul_inv_rev, inv_inv, mul_assoc]
        rw [heq]
        exact K.mul_mem hm2 (K.inv_mem hm1)
      · rw [derivedSeq_neg_one]
        have heq : matB * (matA⁻¹ * matB) * matB⁻¹ = matB * matA⁻¹ := by
          calc
            matB * (matA⁻¹ * matB) * matB⁻¹
              = matB * matA⁻¹ * (matB * matB⁻¹) := by simp only [mul_assoc]
            _ = matB * matA⁻¹ := by rw [mul_inv_cancel, mul_one]
        rw [heq]
        exact hm2
    | mul y z _ _ ihy ihz =>
      rw [conj_mul_eq]
      exact K.mul_mem ihy ihz
    | inv y _ ihy =>
      rw [conj_inv_eq]
      exact K.inv_mem ihy
  have hconjBinv : ∀ x ∈ K, matB⁻¹ * x * matB ∈ K := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | one => simp
    | mem y hy =>
      rcases hy with rfl | rfl
      · rw [derivedSeq_neg_two]
        have heq : matB⁻¹ * (matB * matA⁻¹) * matB = matA⁻¹ * matB := by
          calc
            matB⁻¹ * (matB * matA⁻¹) * matB
              = (matB⁻¹ * matB) * matA⁻¹ * matB := by simp only [mul_assoc]
            _ = matA⁻¹ * matB := by rw [inv_mul_cancel, one_mul]
        rw [heq]
        exact hm1
      · rw [derivedSeq_neg_one]
        have heq : matB⁻¹ * (matA⁻¹ * matB) * matB =
            (matB * matA⁻¹)⁻¹ * (matA⁻¹ * matB) := by
          apply mul_right_cancel (b := matB⁻¹ * matA * matB)
          calc
            (matB⁻¹ * (matA⁻¹ * matB) * matB) * (matB⁻¹ * matA * matB)
              = matB⁻¹ * matA⁻¹ * matB * (matB * matB⁻¹) * matA * matB := by
                  simp only [mul_assoc]
            _ = matB⁻¹ * matA⁻¹ * (matB * matA * matB) := by
                  simp only [mul_inv_cancel, mul_one, mul_assoc]
            _ = matB⁻¹ * matA⁻¹ * (matA * matB * matA) := by rw [matA_braid_matB]
            _ = matB⁻¹ * (matA⁻¹ * matA) * matB * matA := by simp only [mul_assoc]
            _ = matA := by simp only [inv_mul_cancel, mul_one, one_mul]
            _ = matA * (matB⁻¹ * (matA⁻¹ * matA) * matB) := by
                simp only [inv_mul_cancel, mul_one]
            _ = ((matB * matA⁻¹)⁻¹ * (matA⁻¹ * matB)) * (matB⁻¹ * matA * matB) := by
                simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left, mul_assoc]
        rw [heq]
        exact K.mul_mem (K.inv_mem hm2) hm1
    | mul y z _ _ ihy ihz =>
      have heq : matB⁻¹ * (y * z) * matB = (matB⁻¹ * y * matB) * (matB⁻¹ * z * matB) := by
        simpa only [inv_inv] using conj_mul_eq matB⁻¹ y z
      rw [heq]
      exact K.mul_mem ihy ihz
    | inv y _ ihy =>
      have heq : matB⁻¹ * y⁻¹ * matB = (matB⁻¹ * y * matB)⁻¹ := by
        simpa only [inv_inv] using conj_inv_eq matB⁻¹ y
      rw [heq]
      exact K.inv_mem ihy
  let φ : FreeGroup (Fin 2) →* SL(2, ℤ) :=
    presentedSL2ZEquiv.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.normalClosure relsSL2Z))
  have hφ0 : φ (FreeGroup.of (0 : Fin 2)) = matA := presentedSL2ZEquiv_of_zero
  have hφ1 : φ (FreeGroup.of (1 : Fin 2)) = matB := presentedSL2ZEquiv_of_one
  refine ⟨fun x hx g ↦ ?_⟩
  obtain ⟨q, rfl⟩ := presentedSL2ZEquiv.surjective g
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  change φ w * x * (φ w)⁻¹ ∈ K
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp [hx]
  | of i =>
    fin_cases i
    · dsimp only [Fin.zero_eta]; rw [hφ0]; exact hconjA x hx
    · dsimp only [Fin.mk_one]; rw [hφ1]; exact hconjB x hx
  | inv_of i _ =>
    fin_cases i
    · dsimp only [Fin.zero_eta]; rw [map_inv, inv_inv, hφ0]; exact hconjAinv x hx
    · dsimp only [Fin.mk_one]; rw [map_inv, inv_inv, hφ1]; exact hconjBinv x hx
  | mul u v ihu ihv =>
    rw [map_mul, conj_by_mul_eq]
    exact ihu _ (ihv x hx)

/-- The derived subgroup `SL(2, ℤ)'` is generated by `f_{-2} = B A^{-1}` and `f_{-1} = A^{-1} B`.
-/
theorem commutator_sl2z_eq_closure :
    commutator SL(2, ℤ) =
      Subgroup.closure ({derivedSeq (-2), derivedSeq (-1)} : Set SL(2, ℤ)) := by
  set K := Subgroup.closure ({derivedSeq (-2), derivedSeq (-1)} : Set SL(2, ℤ))
  have hnorm : K.Normal := normal_closure_derivedSeq_pair
  let φ : FreeGroup (Fin 2) →* SL(2, ℤ) :=
    presentedSL2ZEquiv.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.normalClosure relsSL2Z))
  have hφ0 : φ (FreeGroup.of (0 : Fin 2)) = matA := presentedSL2ZEquiv_of_zero
  have hφ1 : φ (FreeGroup.of (1 : Fin 2)) = matB := presentedSL2ZEquiv_of_one
  apply le_antisymm
  · rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
    have hAB : (QuotientGroup.mk matA : SL(2, ℤ) ⧸ K) = QuotientGroup.mk matB := by
      rw [← inv_mul_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
        QuotientGroup.eq_one_iff, ← derivedSeq_neg_one]
      exact Subgroup.subset_closure (by simp)
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨qg, rfl⟩ := presentedSL2ZEquiv.surjective g
    obtain ⟨qh, rfl⟩ := presentedSL2ZEquiv.surjective h
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective qg
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective qh
    have hgen : ∀ w : FreeGroup (Fin 2),
        ∃ k : ℤ, (QuotientGroup.mk (φ w) : SL(2, ℤ) ⧸ K) =
          (QuotientGroup.mk matA : SL(2, ℤ) ⧸ K) ^ k := by
      intro w
      induction w using FreeGroup.induction_on with
      | one => exact ⟨0, by simp⟩
      | of i =>
        fin_cases i
        · exact ⟨1, by dsimp only [Fin.zero_eta]; rw [hφ0, zpow_one]⟩
        · exact ⟨1, by dsimp only [Fin.mk_one]; rw [hφ1, hAB, zpow_one]⟩
      | inv_of i _ =>
        fin_cases i
        · refine ⟨-1, ?_⟩
          dsimp only [Fin.zero_eta]
          rw [map_inv, hφ0, QuotientGroup.mk_inv, zpow_neg_one]
        · refine ⟨-1, ?_⟩
          dsimp only [Fin.mk_one]
          rw [map_inv, hφ1, QuotientGroup.mk_inv, hAB, zpow_neg_one]
      | mul x y ihx ihy =>
        obtain ⟨kx, hkx⟩ := ihx
        obtain ⟨ky, hky⟩ := ihy
        refine ⟨kx + ky, ?_⟩
        rw [map_mul, QuotientGroup.mk_mul, hkx, hky, zpow_add]
    obtain ⟨ku, hku⟩ := hgen u
    obtain ⟨kv, hkv⟩ := hgen v
    change (QuotientGroup.mk (φ u) : SL(2, ℤ) ⧸ K) * QuotientGroup.mk (φ v) =
      QuotientGroup.mk (φ v) * QuotientGroup.mk (φ u)
    rw [hku, hkv, ← zpow_add, add_comm ku kv, zpow_add]
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl) <;> exact derivedSeq_mem_commutator _

/-- The derived subgroup `PSL(2, ℤ)'` is generated by the projective images of `f_{-2}` and
`f_{-1}`. -/
theorem commutator_psl2z_eq_closure :
    commutator PSL(2, ℤ) =
      Subgroup.closure
        ({projPSL (derivedSeq (-2)), projPSL (derivedSeq (-1))} : Set PSL(2, ℤ)) := by
  rw [← map_commutator_of_surjective projPSL_surjective, commutator_sl2z_eq_closure,
    MonoidHom.map_closure, Set.image_pair]

/-- The derived subgroup `PSL(2, ℤ)'` has index `6` in `PSL(2, ℤ)`. -/
theorem index_commutator_psl2z : (commutator PSL(2, ℤ)).index = 6 := by
  rw [Subgroup.index_eq_card]
  exact card_abelianization_PSL2Z

/-- The derived subgroup `SL(2, ℤ)'` has index `12` in `SL(2, ℤ)`. -/
theorem index_commutator_sl2z : (commutator SL(2, ℤ)).index = 12 := by
  rw [Subgroup.index_eq_card]
  exact card_abelianization_SL2Z

/-- `-1 = S^2` does not belong to `commutator SL(2, ℤ)`. -/
theorem neg_one_notMem_commutator_sl2z : (-1 : SL(2, ℤ)) ∉ commutator SL(2, ℤ) := by
  intro hmem
  rw [← Group.Abelianization.ker_of SL(2, ℤ), MonoidHom.mem_ker, ← matS_sq, map_pow,
    abel_of_matS_eq, ← pow_mul] at hmem
  have happ : abelianizationSL2ZEquiv ((Group.Abelianization.of matA) ^ (3 * 2)) = 1 :=
    (congrArg abelianizationSL2ZEquiv hmem).trans (map_one abelianizationSL2ZEquiv)
  rw [map_pow, abelianizationSL2ZEquiv_of_matA] at happ
  have happ' : (3 * 2) • (1 : ZMod 12) = 0 := congrArg Multiplicative.toAdd happ
  exact (by decide : (3 * 2) • (1 : ZMod 12) ≠ 0) happ'

private lemma mem_center_SL2Z_eq_one_or_neg_one {g : SL(2, ℤ)}
    (hg : g ∈ Subgroup.center SL(2, ℤ)) : g = 1 ∨ g = -1 := by
  have hA : matA * g = g * matA := Subgroup.mem_center_iff.mp hg matA
  have hB : matB * g = g * matB := Subgroup.mem_center_iff.mp hg matB
  have hA00 := congrArg (fun m : SL(2, ℤ) ↦ (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hA
  have hA01 := congrArg (fun m : SL(2, ℤ) ↦ (m : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hA
  have hB00 := congrArg (fun m : SL(2, ℤ) ↦ (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hB
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    matA_zero_zero, matA_zero_one, matA_one_zero, matA_one_one,
    matB_zero_zero, matB_zero_one, matB_one_zero] at hA00 hA01 hB00
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by omega
  have h01 : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by omega
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by omega
  have hdet := g.prop
  rw [Matrix.det_fin_two, h10, h01, h11] at hdet
  have hsq : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    omega
  rcases mul_self_eq_one_iff.mp hsq with h1 | hm1
  · left
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h11, h1]
  · right
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h11, hm1]

/-- The quotient map `projPSL : SL(2, ℤ) →* PSL(2, ℤ)` is injective on `commutator SL(2, ℤ)`. -/
theorem projPSL_injOn_commutator :
    Set.InjOn projPSL (commutator SL(2, ℤ) : Set SL(2, ℤ)) := by
  intro x hx y hy hxy
  have hker : x * y⁻¹ ∈ projPSL.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  rw [projPSL_def, QuotientGroup.ker_mk'] at hker
  rcases mem_center_SL2Z_eq_one_or_neg_one hker with h1 | hm1
  · exact mul_inv_eq_one.mp h1
  · exfalso
    apply neg_one_notMem_commutator_sl2z
    rw [← hm1]
    exact (commutator SL(2, ℤ)).mul_mem hx ((commutator SL(2, ℤ)).inv_mem hy)

/-- The canonical Möbius action of `PSL(2, ℤ)` on `UpperHalfPlane`, descended from `SL(2, ℤ)`. -/
noncomputable scoped instance instMulActionPSL2ZUpperHalfPlane :
    MulAction PSL(2, ℤ) UpperHalfPlane where
  smul γ τ :=
    Quotient.liftOn' γ (fun g : SL(2, ℤ) ↦ g • τ) fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab
      rcases mem_center_SL2Z_eq_one_or_neg_one hab with h1 | hm1
      · have hab' : a = b := inv_mul_eq_one.mp h1
        rw [hab']
      · have hab' : b = a * (-1) := eq_mul_of_inv_mul_eq hm1
        rw [hab', mul_smul, ModularGroup.SL_neg_smul, one_smul]
  one_smul τ := one_smul SL(2, ℤ) τ
  mul_smul γ₁ γ₂ τ := by
    induction γ₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction γ₂ using QuotientGroup.induction_on with
      | H g₂ => exact mul_smul g₁ g₂ τ

/-- Evaluation of the `PSL(2, ℤ)` action on `projPSL g`. -/
theorem projPSL_smul (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
    projPSL g • τ = g • τ :=
  rfl

/-- `modularTorusHexagon = ⋃_{n=0}^5 ℬ_n` is a fundamental domain for `commutator PSL(2, ℤ)` on
`UpperHalfPlane`: every `τ : UpperHalfPlane` has a `commutator PSL(2, ℤ)`-translate in
`modularTorusHexagon`. -/
theorem exists_smul_mem_modularTorusHexagon (τ : UpperHalfPlane) :
    ∃ γ ∈ commutator PSL(2, ℤ), γ • τ ∈ modularTorusHexagon := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  rw [← standardFundDomain_eq_modularGroup_fd] at hg
  let z : ZMod 6 :=
    Multiplicative.toAdd (abelianizationPSL2ZEquiv (Group.Abelianization.of (projPSL g)))
  let k : ℤ := (z.val : ℤ)
  have hk_mem : k ∈ Finset.Icc (0 : ℤ) 5 := by
    rw [Finset.mem_Icc]
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hlt : z.val < 6 := ZMod.val_lt z
    omega
  have hab_g : Group.Abelianization.of (projPSL g) =
    (Group.Abelianization.of (projPSL matA)) ^ k := by
    have h1 := abelianizationPSL2ZEquiv.symm_apply_apply (Group.Abelianization.of (projPSL g))
    rw [← ofAdd_toAdd (abelianizationPSL2ZEquiv (Group.Abelianization.of (projPSL g)))] at h1
    change abelianizationPSL2ZEquiv.symm (Multiplicative.ofAdd z) =
      Group.Abelianization.of (projPSL g)
      at h1
    rw [abelianizationPSL2ZEquiv_symm_ofAdd] at h1
    exact h1.symm.trans (zpow_natCast _ _).symm
  refine ⟨projPSL (matA ^ (-k) * g), ?_, ?_⟩
  · rw [← Group.Abelianization.ker_of PSL(2, ℤ), MonoidHom.mem_ker, map_mul, map_mul, map_zpow,
      map_zpow, hab_g, ← zpow_add, neg_add_cancel, zpow_zero]
  · rw [projPSL_smul, mul_smul, mem_modularTorusHexagon_iff]
    exact ⟨k, hk_mem, Set.smul_mem_smul_set hg⟩

/-- `matA ^ (-6)` pairs the left boundary `Re(τ) = -1/2` of `ℬ₀` with the right boundary
`Re(τ) = 5 + 1/2` of `ℬ₅`. -/
theorem matA_neg_six_smul_left_side {τ : UpperHalfPlane} (hτ : τ ∈ fundDomainTranslate 0)
    (hre : τ.re = -(1 / 2 : ℝ)) :
    (matA ^ (-6 : ℤ)) • τ ∈ fundDomainTranslate 5 ∧
      ((matA ^ (-6 : ℤ)) • τ).re = (5 : ℝ) + 1 / 2 := by
  rcases mem_fundDomainTranslate_iff.mp hτ with ⟨_, _, hns⟩
  rw [matA_neg_zpow_smul]
  have hre' : (((6 : ℤ) : ℝ) +ᵥ τ).re = (5 : ℝ) + 1 / 2 := by
    rw [UpperHalfPlane.vadd_re]; norm_num [hre]
  refine ⟨mem_fundDomainTranslate_iff.mpr ⟨by linarith, by linarith, ?_⟩, hre'⟩
  have hdiff :
      Complex.normSq (((((6 : ℤ) : ℝ) +ᵥ τ : UpperHalfPlane) : ℂ) - (5 : ℤ)) =
        Complex.normSq ((τ : ℂ) - (0 : ℤ)) := by
    simp [Complex.normSq_apply, hre]; norm_num
  linarith

/-- `f_n = A^{-(n+3)} S A^n` pairs the bottom circular arc `|τ - n| = 1` of `ℬ_n` with the bottom
circular arc `|τ' - (n + 3)| = 1` of `ℬ_{n + 3}`. -/
theorem derivedSeq_smul_arc (n : ℤ) {τ : UpperHalfPlane} (hτ : τ ∈ fundDomainTranslate n)
    (harc : Complex.normSq ((τ : ℂ) - n) = 1) :
    derivedSeq n • τ ∈ fundDomainTranslate (n + 3) ∧
      Complex.normSq (((derivedSeq n • τ : UpperHalfPlane) : ℂ) - (n + 3 : ℤ)) = 1 := by
  rcases mem_fundDomainTranslate_iff.mp hτ with ⟨hlo, hhi, _⟩
  let z : UpperHalfPlane := (matA ^ n) • τ
  have hz_coe : (z : ℂ) = (τ : ℂ) - n := by
    dsimp only [z]; rw [matA_zpow_smul]; simp [sub_eq_neg_add]
  have hz_re : z.re = τ.re - n := by
    simpa [sub_eq_neg_add] using congrArg Complex.re hz_coe
  have hz_ns : Complex.normSq (z : ℂ) = 1 := by rwa [hz_coe]
  let w : UpperHalfPlane := ModularGroup.S • z
  have hw_coe : (w : ℂ) = -starRingEnd ℂ (z : ℂ) := by
    dsimp only [w]; rw [UpperHalfPlane.modular_S_smul]
    change (-(z : ℂ))⁻¹ = -starRingEnd ℂ (z : ℂ)
    rw [inv_neg, Complex.inv_def, hz_ns]; simp
  have hw_re : w.re = -z.re := by simpa using congrArg Complex.re hw_coe
  have hw_ns : Complex.normSq (w : ℂ) = 1 := by
    rw [hw_coe, Complex.normSq_neg, Complex.normSq_conj, hz_ns]
  have hact : derivedSeq n • τ = ((n + 3 : ℤ) : ℝ) +ᵥ w := by
    rw [derivedSeq_eq_alt, mul_smul, mul_smul, matS_eq_S]
    exact matA_neg_zpow_smul (n + 3) w
  have hshift_ns :
      Complex.normSq (((derivedSeq n • τ : UpperHalfPlane) : ℂ) - (n + 3 : ℤ)) = 1 := by
    have : (((derivedSeq n • τ : UpperHalfPlane) : ℂ) - (n + 3 : ℤ)) = (w : ℂ) := by simp [hact]
    rw [this, hw_ns]
  have hshift_re : (derivedSeq n • τ).re = ((n + 3 : ℤ) : ℝ) + w.re := by simp [hact]
  refine ⟨mem_fundDomainTranslate_iff.mpr ⟨?_, ?_, le_of_eq hshift_ns.symm⟩, hshift_ns⟩ <;> linarith

/-! ### 4. Ping-Pong Proof That `SL(2, ℤ)'` Is Free on `{f_{-2}, f_{-1}}` -/

private def sl2Act (g : SL(2, ℤ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((g 0 0 : ℝ) * p.1 + (g 0 1 : ℝ) * p.2, (g 1 0 : ℝ) * p.1 + (g 1 1 : ℝ) * p.2)

private lemma sl2Act_one (p : ℝ × ℝ) : sl2Act 1 p = p := by
  simp [sl2Act]

private lemma sl2Act_mul (g h : SL(2, ℤ)) (p : ℝ × ℝ) :
    sl2Act (g * h) p = sl2Act g (sl2Act h p) := by
  simp only [sl2Act, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul]
  exact Prod.ext (by ring) (by ring)

private def pingCone₀Pos : Set (ℝ × ℝ) := {p | 0 < p.1 * p.2 ∧ |p.1| < |p.2|}
private def pingCone₀Neg : Set (ℝ × ℝ) := {p | p.1 * p.2 < 0 ∧ |p.2| < |p.1|}
private def pingCone₁Pos : Set (ℝ × ℝ) := {p | 0 < p.1 * p.2 ∧ |p.2| < |p.1|}
private def pingCone₁Neg : Set (ℝ × ℝ) := {p | p.1 * p.2 < 0 ∧ |p.1| < |p.2|}

private def pingAllCones : Set (ℝ × ℝ) :=
  pingCone₀Pos ∪ pingCone₀Neg ∪ pingCone₁Pos ∪ pingCone₁Neg

private lemma start_pos_notMem_pingAllCones : (1, 1) ∉ pingAllCones := by
  simp [pingAllCones, pingCone₀Pos, pingCone₀Neg, pingCone₁Pos, pingCone₁Neg]

private lemma start_neg_notMem_pingAllCones : (1, -1) ∉ pingAllCones := by
  simp [pingAllCones, pingCone₀Pos, pingCone₀Neg, pingCone₁Pos, pingCone₁Neg]

private lemma sl2Act_f0 (p : ℝ × ℝ) :
    sl2Act (derivedSeq (-2)) p = (p.1 + p.2, p.1 + 2 * p.2) := by
  obtain ⟨h00, h01, h10, h11⟩ := derivedSeq_neg_two_entries
  simp only [sl2Act, h00, h01, h10, h11, Int.cast_one, Int.cast_ofNat, one_mul]

private lemma sl2Act_f0_inv (p : ℝ × ℝ) :
    sl2Act (derivedSeq (-2))⁻¹ p = (2 * p.1 - p.2, -p.1 + p.2) := by
  have h := sl2Act_mul (derivedSeq (-2)) (derivedSeq (-2))⁻¹ p
  rw [mul_inv_cancel, sl2Act_one, sl2Act_f0] at h
  have h1 : (sl2Act (derivedSeq (-2))⁻¹ p).1 + (sl2Act (derivedSeq (-2))⁻¹ p).2 = p.1 :=
    (congrArg Prod.fst h).symm
  have h2 : (sl2Act (derivedSeq (-2))⁻¹ p).1 + 2 * (sl2Act (derivedSeq (-2))⁻¹ p).2 = p.2 :=
    (congrArg Prod.snd h).symm
  refine Prod.ext ?_ ?_ <;> linarith

private lemma sl2Act_f1 (p : ℝ × ℝ) :
    sl2Act (derivedSeq (-1)) p = (2 * p.1 + p.2, p.1 + p.2) := by
  obtain ⟨h00, h01, h10, h11⟩ := derivedSeq_neg_one_entries
  simp only [sl2Act, h00, h01, h10, h11, Int.cast_one, Int.cast_ofNat, one_mul]

private lemma sl2Act_f1_inv (p : ℝ × ℝ) :
    sl2Act (derivedSeq (-1))⁻¹ p = (p.1 - p.2, -p.1 + 2 * p.2) := by
  have h := sl2Act_mul (derivedSeq (-1)) (derivedSeq (-1))⁻¹ p
  rw [mul_inv_cancel, sl2Act_one, sl2Act_f1] at h
  have h1 : 2 * (sl2Act (derivedSeq (-1))⁻¹ p).1 + (sl2Act (derivedSeq (-1))⁻¹ p).2 = p.1 :=
    (congrArg Prod.fst h).symm
  have h2 : (sl2Act (derivedSeq (-1))⁻¹ p).1 + (sl2Act (derivedSeq (-1))⁻¹ p).2 = p.2 :=
    (congrArg Prod.snd h).symm
  refine Prod.ext ?_ ?_ <;> linarith

private def swapPair (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)

private lemma swapPair_mem_cone₀Pos {p : ℝ × ℝ} :
    swapPair p ∈ pingCone₀Pos ↔ p ∈ pingCone₁Pos := by
  simp [swapPair, pingCone₀Pos, pingCone₁Pos, mul_comm]

private lemma swapPair_mem_cone₁Pos {p : ℝ × ℝ} :
    swapPair p ∈ pingCone₁Pos ↔ p ∈ pingCone₀Pos := by
  simp [swapPair, pingCone₀Pos, pingCone₁Pos, mul_comm]

private lemma swapPair_mem_cone₀Neg {p : ℝ × ℝ} :
    swapPair p ∈ pingCone₀Neg ↔ p ∈ pingCone₁Neg := by
  simp [swapPair, pingCone₀Neg, pingCone₁Neg, mul_comm]

private lemma swapPair_mem_cone₁Neg {p : ℝ × ℝ} :
    swapPair p ∈ pingCone₁Neg ↔ p ∈ pingCone₀Neg := by
  simp [swapPair, pingCone₀Neg, pingCone₁Neg, mul_comm]

private lemma sl2Act_f1_eq_swap (p : ℝ × ℝ) :
    sl2Act (derivedSeq (-1)) p = swapPair (sl2Act (derivedSeq (-2)) (swapPair p)) := by
  simp [sl2Act_f1, sl2Act_f0, swapPair, add_comm]

private lemma sl2Act_f1_inv_eq_swap (p : ℝ × ℝ) :
    sl2Act (derivedSeq (-1))⁻¹ p = swapPair (sl2Act (derivedSeq (-2))⁻¹ (swapPair p)) := by
  simp only [sl2Act_f1_inv, sl2Act_f0_inv, swapPair]
  exact Prod.ext (by ring) (by ring)

private lemma f0_maps_to_cone₀Pos {p : ℝ × ℝ}
    (hp : p ∈ pingCone₀Pos ∪ pingCone₁Pos ∪ pingCone₁Neg) :
    sl2Act (derivedSeq (-2)) p ∈ pingCone₀Pos := by
  rw [sl2Act_f0]
  rcases hp with (⟨hmul, habs⟩ | ⟨hmul, habs⟩) | ⟨hmul, habs⟩
  · rcases mul_pos_iff.mp hmul with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_pos hx, abs_of_pos hy] at habs
      refine ⟨mul_pos (by linarith) (by linarith), ?_⟩
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg hx, abs_of_neg hy] at habs
      refine ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith), ?_⟩
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
  · rcases mul_pos_iff.mp hmul with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_pos hx, abs_of_pos hy] at habs
      refine ⟨mul_pos (by linarith) (by linarith), ?_⟩
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg hx, abs_of_neg hy] at habs
      refine ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith), ?_⟩
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
  · rcases mul_neg_iff.mp hmul with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_pos hx, abs_of_neg hy] at habs
      refine ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith), ?_⟩
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_neg hx, abs_of_pos hy] at habs
      refine ⟨mul_pos (by linarith) (by linarith), ?_⟩
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith

private lemma f0_inv_maps_to_cone₀Neg {p : ℝ × ℝ}
    (hp : p ∈ pingCone₀Neg ∪ pingCone₁Pos ∪ pingCone₁Neg) :
    sl2Act (derivedSeq (-2))⁻¹ p ∈ pingCone₀Neg := by
  rw [sl2Act_f0_inv]
  rcases hp with (⟨hmul, habs⟩ | ⟨hmul, habs⟩) | ⟨hmul, habs⟩
  · rcases mul_neg_iff.mp hmul with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_pos hx, abs_of_neg hy] at habs
      refine ⟨mul_neg_of_pos_of_neg (by linarith) (by linarith), ?_⟩
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg hx, abs_of_pos hy] at habs
      refine ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith), ?_⟩
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
      linarith
  · rcases mul_pos_iff.mp hmul with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_pos hx, abs_of_pos hy] at habs
      refine ⟨mul_neg_of_pos_of_neg (by linarith) (by linarith), ?_⟩
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg hx, abs_of_neg hy] at habs
      refine ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith), ?_⟩
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
      linarith
  · rcases mul_neg_iff.mp hmul with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_pos hx, abs_of_neg hy] at habs
      refine ⟨mul_neg_of_pos_of_neg (by linarith) (by linarith), ?_⟩
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg hx, abs_of_pos hy] at habs
      refine ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith), ?_⟩
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
      linarith

private lemma f1_maps_to_cone₁Pos {p : ℝ × ℝ}
    (hp : p ∈ pingCone₁Pos ∪ pingCone₀Pos ∪ pingCone₀Neg) :
    sl2Act (derivedSeq (-1)) p ∈ pingCone₁Pos := by
  rw [sl2Act_f1_eq_swap, swapPair_mem_cone₁Pos]
  refine f0_maps_to_cone₀Pos ?_
  rcases hp with (h | h) | h
  · exact Or.inl (Or.inl (swapPair_mem_cone₀Pos.mpr h))
  · exact Or.inl (Or.inr (swapPair_mem_cone₁Pos.mpr h))
  · exact Or.inr (swapPair_mem_cone₁Neg.mpr h)

private lemma f1_inv_maps_to_cone₁Neg {p : ℝ × ℝ}
    (hp : p ∈ pingCone₁Neg ∪ pingCone₀Pos ∪ pingCone₀Neg) :
    sl2Act (derivedSeq (-1))⁻¹ p ∈ pingCone₁Neg := by
  rw [sl2Act_f1_inv_eq_swap, swapPair_mem_cone₁Neg]
  refine f0_inv_maps_to_cone₀Neg ?_
  rcases hp with (h | h) | h
  · exact Or.inl (Or.inl (swapPair_mem_cone₀Neg.mpr h))
  · exact Or.inl (Or.inr (swapPair_mem_cone₁Pos.mpr h))
  · exact Or.inr (swapPair_mem_cone₁Neg.mpr h)

private def reduceCons (p : Fin 2 × Bool) : List (Fin 2 × Bool) → List (Fin 2 × Bool)
  | [] => [p]
  | q :: L => if p.1 = q.1 ∧ p.2 = !q.2 then L else p :: q :: L

private def reduceWord : List (Fin 2 × Bool) → List (Fin 2 × Bool)
  | [] => []
  | p :: L => reduceCons p (reduceWord L)

private lemma mk_reduceCons (p : Fin 2 × Bool) (L : List (Fin 2 × Bool)) :
    FreeGroup.mk (reduceCons p L) = FreeGroup.mk (p :: L) := by
  cases L with
  | nil => rfl
  | cons q L =>
    simp only [reduceCons]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      rcases p with ⟨i, b⟩
      rcases q with ⟨j, c⟩
      simp only at h1 h2
      subst h1 h2
      symm
      exact Quot.sound FreeGroup.Red.Step.cons_not_rev
    · rfl

private lemma mk_reduceWord (L : List (Fin 2 × Bool)) :
    FreeGroup.mk (reduceWord L) = FreeGroup.mk L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have h1 : FreeGroup.mk (p :: reduceWord L) = FreeGroup.mk [p] * FreeGroup.mk (reduceWord L) :=
      rfl
    have h2 : FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L := rfl
    rw [reduceWord, mk_reduceCons, h1, ih, ← h2]

private lemma isReduced_tail {q : Fin 2 × Bool} {L : List (Fin 2 × Bool)}
    (hL : FreeGroup.IsReduced (q :: L)) : FreeGroup.IsReduced L := by
  cases L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons r L => exact (FreeGroup.isReduced_cons_cons.mp hL).2

private lemma isReduced_reduceCons (p : Fin 2 × Bool) {L : List (Fin 2 × Bool)}
    (hL : FreeGroup.IsReduced L) : FreeGroup.IsReduced (reduceCons p L) := by
  cases L with
  | nil => exact FreeGroup.IsReduced.singleton
  | cons q L =>
    simp only [reduceCons]
    split_ifs with h
    · exact isReduced_tail hL
    · rw [FreeGroup.isReduced_cons_cons]
      refine ⟨fun h1 ↦ ?_, hL⟩
      by_contra h2
      apply h
      refine ⟨h1, ?_⟩
      cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp_all

private lemma isReduced_reduceWord (L : List (Fin 2 × Bool)) :
    FreeGroup.IsReduced (reduceWord L) := by
  induction L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons p L ih => exact isReduced_reduceCons p ih

private def evalWord : List (Fin 2 × Bool) → SL(2, ℤ)
  | [] => 1
  | (i, b) :: L =>
    let g := if i = 0 then derivedSeq (-2) else derivedSeq (-1)
    (if b then g else g⁻¹) * evalWord L

private def letterCone (a : Fin 2 × Bool) : Set (ℝ × ℝ) :=
  match a.1, a.2 with
  | ⟨0, _⟩, true => pingCone₀Pos
  | ⟨0, _⟩, false => pingCone₀Neg
  | ⟨1, _⟩, true => pingCone₁Pos
  | ⟨1, _⟩, false => pingCone₁Neg

private lemma letterCone_subset_pingAllCones (a : Fin 2 × Bool) :
    letterCone a ⊆ pingAllCones := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b <;> intro p hp <;> simp [pingAllCones, letterCone] at hp ⊢ <;> tauto

private lemma base_letter_maps (a : Fin 2 × Bool) :
    ∃ p₀ ∉ pingAllCones, sl2Act (evalWord [a]) p₀ ∈ letterCone a := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · refine ⟨(1, -1), start_neg_notMem_pingAllCones, ?_⟩
    change sl2Act ((derivedSeq (-2))⁻¹ * 1) (1, -1) ∈ pingCone₀Neg
    rw [mul_one, sl2Act_f0_inv]
    norm_num [pingCone₀Neg]
  · refine ⟨(1, 1), start_pos_notMem_pingAllCones, ?_⟩
    change sl2Act (derivedSeq (-2) * 1) (1, 1) ∈ pingCone₀Pos
    rw [mul_one, sl2Act_f0]
    norm_num [pingCone₀Pos]
  · refine ⟨(1, -1), start_neg_notMem_pingAllCones, ?_⟩
    change sl2Act ((derivedSeq (-1))⁻¹ * 1) (1, -1) ∈ pingCone₁Neg
    rw [mul_one, sl2Act_f1_inv]
    norm_num [pingCone₁Neg]
  · refine ⟨(1, 1), start_pos_notMem_pingAllCones, ?_⟩
    change sl2Act (derivedSeq (-1) * 1) (1, 1) ∈ pingCone₁Pos
    rw [mul_one, sl2Act_f1]
    norm_num [pingCone₁Pos]

private lemma step_letter_maps_zero_true {c : Fin 2 × Bool} (hac : (0 : Fin 2) = c.1 → true = c.2)
    {p : ℝ × ℝ} (hp : p ∈ letterCone c) :
    sl2Act (derivedSeq (-2)) p ∈ pingCone₀Pos := by
  rcases c with ⟨ic, bc⟩
  fin_cases ic <;> cases bc
  · exact absurd (hac rfl) (by decide)
  · exact f0_maps_to_cone₀Pos (Or.inl (Or.inl hp))
  · exact f0_maps_to_cone₀Pos (Or.inr hp)
  · exact f0_maps_to_cone₀Pos (Or.inl (Or.inr hp))

private lemma step_letter_maps_zero_false {c : Fin 2 × Bool} (hac : (0 : Fin 2) = c.1 → false = c.2)
    {p : ℝ × ℝ} (hp : p ∈ letterCone c) :
    sl2Act (derivedSeq (-2))⁻¹ p ∈ pingCone₀Neg := by
  rcases c with ⟨ic, bc⟩
  fin_cases ic <;> cases bc
  · exact f0_inv_maps_to_cone₀Neg (Or.inl (Or.inl hp))
  · exact absurd (hac rfl) (by decide)
  · exact f0_inv_maps_to_cone₀Neg (Or.inr hp)
  · exact f0_inv_maps_to_cone₀Neg (Or.inl (Or.inr hp))

private lemma step_letter_maps_one_true {c : Fin 2 × Bool} (hac : (1 : Fin 2) = c.1 → true = c.2)
    {p : ℝ × ℝ} (hp : p ∈ letterCone c) :
    sl2Act (derivedSeq (-1)) p ∈ pingCone₁Pos := by
  rcases c with ⟨ic, bc⟩
  fin_cases ic <;> cases bc
  · exact f1_maps_to_cone₁Pos (Or.inr hp)
  · exact f1_maps_to_cone₁Pos (Or.inl (Or.inr hp))
  · exact absurd (hac rfl) (by decide)
  · exact f1_maps_to_cone₁Pos (Or.inl (Or.inl hp))

private lemma step_letter_maps_one_false {c : Fin 2 × Bool} (hac : (1 : Fin 2) = c.1 → false = c.2)
    {p : ℝ × ℝ} (hp : p ∈ letterCone c) :
    sl2Act (derivedSeq (-1))⁻¹ p ∈ pingCone₁Neg := by
  rcases c with ⟨ic, bc⟩
  fin_cases ic <;> cases bc
  · exact f1_inv_maps_to_cone₁Neg (Or.inr hp)
  · exact f1_inv_maps_to_cone₁Neg (Or.inl (Or.inr hp))
  · exact f1_inv_maps_to_cone₁Neg (Or.inl (Or.inl hp))
  · exact absurd (hac rfl) (by decide)

private lemma step_letter_maps {a c : Fin 2 × Bool} (hac : a.1 = c.1 → a.2 = c.2)
    {p : ℝ × ℝ} (hp : p ∈ letterCone c) :
    sl2Act (if a.2 then (if a.1 = 0 then derivedSeq (-2) else derivedSeq (-1))
      else (if a.1 = 0 then derivedSeq (-2) else derivedSeq (-1))⁻¹) p ∈ letterCone a := by
  rcases a with ⟨ia, ba⟩
  fin_cases ia <;> cases ba
  · exact step_letter_maps_zero_false hac hp
  · exact step_letter_maps_zero_true hac hp
  · exact step_letter_maps_one_false hac hp
  · exact step_letter_maps_one_true hac hp

private lemma pingPong_reduced_word :
    ∀ {L : List (Fin 2 × Bool)}, FreeGroup.IsReduced L → ∀ (a : Fin 2 × Bool),
      FreeGroup.IsReduced (a :: L) →
        ∃ p₀ ∉ pingAllCones, sl2Act (evalWord (a :: L)) p₀ ∈ letterCone a
  | [], _, a, _ => base_letter_maps a
  | c :: L, hred_cL, a, hred_acL => by
    obtain ⟨p₀, hp₀, hmem⟩ := pingPong_reduced_word (isReduced_tail hred_cL) c hred_cL
    refine ⟨p₀, hp₀, ?_⟩
    have heq : evalWord (a :: c :: L) =
        (if a.2 then (if a.1 = 0 then derivedSeq (-2) else derivedSeq (-1))
          else (if a.1 = 0 then derivedSeq (-2) else derivedSeq (-1))⁻¹) * evalWord (c :: L) := by
      rcases a with ⟨ia, ba⟩
      cases ba <;> rfl
    rw [heq, sl2Act_mul]
    exact step_letter_maps (FreeGroup.isReduced_cons_cons.mp hred_acL).1 hmem

/-- The canonical group homomorphism `FreeGroup (Fin 2) →* commutator SL(2, ℤ)` sending the two
generators to `f_{-2}` and `f_{-1}`. -/
def derivedGeneratorsHom : FreeGroup (Fin 2) →* commutator SL(2, ℤ) :=
  FreeGroup.lift fun i : Fin 2 ↦
    if i = 0 then ⟨derivedSeq (-2), derivedSeq_mem_commutator (-2)⟩
    else ⟨derivedSeq (-1), derivedSeq_mem_commutator (-1)⟩

/-- Definitional unfolding of `derivedGeneratorsHom`. -/
theorem derivedGeneratorsHom_def :
    derivedGeneratorsHom =
      FreeGroup.lift fun i : Fin 2 ↦
        if i = 0 then ⟨derivedSeq (-2), derivedSeq_mem_commutator (-2)⟩
        else ⟨derivedSeq (-1), derivedSeq_mem_commutator (-1)⟩ :=
  rfl

/-- `derivedGeneratorsHom` sends `FreeGroup.of 0` to `f_{-2}`. -/
@[simp, grind =] theorem derivedGeneratorsHom_of_zero :
    (derivedGeneratorsHom (FreeGroup.of (0 : Fin 2)) : SL(2, ℤ)) = derivedSeq (-2) := by
  simp [derivedGeneratorsHom]

/-- `derivedGeneratorsHom` sends `FreeGroup.of 1` to `f_{-1}`. -/
@[simp, grind =] theorem derivedGeneratorsHom_of_one :
    (derivedGeneratorsHom (FreeGroup.of (1 : Fin 2)) : SL(2, ℤ)) = derivedSeq (-1) := by
  simp [derivedGeneratorsHom]

private lemma coe_derivedGeneratorsHom_mk (L : List (Fin 2 × Bool)) :
    ((derivedGeneratorsHom (FreeGroup.mk L) : commutator SL(2, ℤ)) : SL(2, ℤ)) = evalWord L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨i, b⟩
    have hcons : FreeGroup.mk ((i, b) :: L) = FreeGroup.mk [(i, b)] * FreeGroup.mk L := rfl
    rw [hcons, map_mul, Subgroup.coe_mul, ih]
    cases b <;> fin_cases i <;> simp [derivedGeneratorsHom, evalWord]

/-- `derivedGeneratorsHom` is surjective onto `commutator SL(2, ℤ)`. -/
theorem derivedGeneratorsHom_surjective : Function.Surjective derivedGeneratorsHom := by
  rw [← MonoidHom.range_eq_top, ← Subgroup.map_subtype_inj, Subgroup.map_top,
    Subgroup.range_subtype, ← MonoidHom.range_comp]
  have hcomp :
      (commutator SL(2, ℤ)).subtype.comp derivedGeneratorsHom =
        FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then derivedSeq (-2) else derivedSeq (-1) := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    fin_cases i <;> simp [derivedGeneratorsHom]
  rw [hcomp, FreeGroup.range_lift_eq_closure, commutator_sl2z_eq_closure]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- `derivedGeneratorsHom` is injective (by Ping-Pong on `ℝ × ℝ`). -/
theorem derivedGeneratorsHom_injective : Function.Injective derivedGeneratorsHom := by
  rw [injective_iff_map_eq_one]
  intro w hw
  rcases w with ⟨L⟩
  change derivedGeneratorsHom (FreeGroup.mk L) = 1 at hw
  change FreeGroup.mk L = 1
  rw [← mk_reduceWord L] at hw ⊢
  generalize hR : reduceWord L = R at hw ⊢
  have hred : FreeGroup.IsReduced R := hR ▸ isReduced_reduceWord L
  cases R with
  | nil => rfl
  | cons a R' =>
    exfalso
    obtain ⟨p₀, hp₀, hmem⟩ :=
      pingPong_reduced_word (isReduced_tail hred) a hred
    have h1 : ((derivedGeneratorsHom (FreeGroup.mk (a :: R')) : commutator SL(2, ℤ)) : SL(2, ℤ)) =
        1 := congrArg Subtype.val hw
    rw [coe_derivedGeneratorsHom_mk] at h1
    rw [h1, sl2Act_one] at hmem
    exact hp₀ (letterCone_subset_pingAllCones a hmem)

/-- The derived subgroup `SL(2, ℤ)'` is freely generated by `f_{-2} = B A^{-1}` and
`f_{-1} = A^{-1} B`. -/
noncomputable def freeGroupTwoMulEquivCommutatorSL2Z :
    FreeGroup (Fin 2) ≃* commutator SL(2, ℤ) :=
  MulEquiv.ofBijective derivedGeneratorsHom
    ⟨derivedGeneratorsHom_injective, derivedGeneratorsHom_surjective⟩

/-- Definitional unfolding of `freeGroupTwoMulEquivCommutatorSL2Z.toMonoidHom`. -/
theorem freeGroupTwoMulEquivCommutatorSL2Z_def :
    freeGroupTwoMulEquivCommutatorSL2Z.toMonoidHom = derivedGeneratorsHom :=
  rfl

/-- `freeGroupTwoMulEquivCommutatorSL2Z` maps `FreeGroup.of 0` to `f_{-2}`. -/
@[simp, grind =] theorem freeGroupTwoMulEquivCommutatorSL2Z_of_zero :
    (freeGroupTwoMulEquivCommutatorSL2Z (FreeGroup.of (0 : Fin 2)) : SL(2, ℤ)) =
      derivedSeq (-2) :=
  derivedGeneratorsHom_of_zero

/-- `freeGroupTwoMulEquivCommutatorSL2Z` maps `FreeGroup.of 1` to `f_{-1}`. -/
@[simp, grind =] theorem freeGroupTwoMulEquivCommutatorSL2Z_of_one :
    (freeGroupTwoMulEquivCommutatorSL2Z (FreeGroup.of (1 : Fin 2)) : SL(2, ℤ)) =
      derivedSeq (-1) :=
  derivedGeneratorsHom_of_one

end DerivedGroupStructure

end Papers.arxiv_2506_19371
