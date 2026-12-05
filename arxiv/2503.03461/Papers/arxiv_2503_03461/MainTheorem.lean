

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Peterzil, Guy Sapire, "Irrationality
   of the Length Spectrum", arXiv:2503.03461v2, https://arxiv.org/abs/2503.03461v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.Fuchsian.LengthSpectrum
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.FieldTheory.IntermediateField.FinGenExtension
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.StdBasis
import Papers.arxiv_2503_03461.Radicals

/-!
# Irrationality of the Length Spectrum of Non-Elementary Fuchsian Groups

Formalization of Sections 1 and 2 of Peterzil and Sapire,
*Irrationality of the Length Spectrum* (`Main.tex`):

1. **Definitions and spectral bridges (Definition 1.1)**: bridges `Fuchsian.IsNonElementary` for
   discrete subgroups of `PSL(2, ℝ)` to the absence of finite-index cyclic subgroups, bridges
   `Fuchsian.IsHyperbolic` to real diagonalizability of nontrivial elements, and characterizes
   `translationLength` and `Fuchsian.lengthSpectrum Γ` in terms of `2 * Real.log |λ|` for the
   eigenvalue `λ` with `1 ≤ |λ|`.
2. **Dal'Bo's non-arithmeticity theorem (Theorem 1.2)**: every non-elementary Fuchsian group has
   a length spectrum generating a dense additive subgroup of `ℝ` (and likewise without discreteness
   for `IsNonElementary Γ`).
3. **Main theorem (Theorem 1.3)**: every non-elementary Fuchsian group `Γ` contains two
   translation lengths in `Fuchsian.lengthSpectrum Γ` that are linearly independent over `ℚ`, proved
   via the paper's trace-field and radical-degree argument (`K = kΔ(exp (ℓ₀ / 2))`, fractional
   parts, denominator clearing, and non-arithmeticity).
4. **Joint intended-domain witness and sharpness**: `Fuchsian.sanovSubgroup` jointly satisfies all
   hypotheses and conclusions of the main theorem (`DiscreteTopology`, no finite-index cyclic
   subgroup, `Group.FG`, `traceField = ⊥`, explicit length `2 * log (3 + 2√2)`, dense additive
   length group, and `ℚ`-linearly independent pair), while the elementary discrete group
   `Subgroup.zpowers (dilation 1)` witnesses necessity of non-elementarity.

## Main declarations

- `Papers.arxiv_2503_03461.Fuchsian.isNonElementary_fuchsian_iff_not_exists_isCyclic_finiteIndex`
- `Papers.arxiv_2503_03461.Fuchsian.isHyperbolic_iff_ne_one_and_diagonalizable`,
  `Papers.arxiv_2503_03461.Fuchsian.translationLength_eq_two_mul_log_abs_eigenvalue`,
  `Papers.arxiv_2503_03461.Fuchsian.mem_lengthSpectrum_iff_spectral`
- `Papers.arxiv_2503_03461.Fuchsian.nonArithmetic_lengthSpectrum`,
  `Papers.arxiv_2503_03461.Fuchsian.nonArithmetic_lengthSpectrum_of_isNonElementary`
- `Papers.arxiv_2503_03461.Fuchsian.exists_linearIndependent_mem_lengthSpectrum_of_isNonElementary`,
  `Papers.arxiv_2503_03461.Fuchsian.exists_linearIndependent_mem_lengthSpectrum`,
  `Papers.arxiv_2503_03461.Fuchsian.exists_two_mem_lengthSpectrum_rat_relations`
- `Papers.arxiv_2503_03461.Fuchsian.sanovSubgroup_joint_main_theorem_witness`,
  `Fuchsian.not_exists_linearIndependent_mem_lengthSpectrum_zpowers_dilation_one`

## Source correspondence

- `Main.tex`:
  - Non-elementary Fuchsian group (`Main.tex:86`):
    `Papers.arxiv_2503_03461.Fuchsian.isNonElementary_fuchsian_iff_not_exists_isCyclic_finiteIndex`.
  - Definition 1.1 (`Main.tex:88-90`):
    `Papers.arxiv_2503_03461.Fuchsian.isHyperbolic_iff_ne_one_and_diagonalizable`,
    `Papers.arxiv_2503_03461.Fuchsian.translationLength_eq_two_mul_log_abs_eigenvalue`,
    `Papers.arxiv_2503_03461.Fuchsian.mem_lengthSpectrum_iff_spectral`.
  - Theorem 1.2 (`Main.tex:97-100`):
    `Papers.arxiv_2503_03461.Fuchsian.nonArithmetic_lengthSpectrum`,
    `Papers.arxiv_2503_03461.Fuchsian.nonArithmetic_lengthSpectrum_of_isNonElementary`.
  - Theorem 1.3 (`Main.tex:106-109`):
    `Papers.arxiv_2503_03461.Fuchsian.exists_linearIndependent_mem_lengthSpectrum`,
    `Fuchsian.exists_linearIndependent_mem_lengthSpectrum_of_isNonElementary`,
    `Papers.arxiv_2503_03461.Fuchsian.exists_two_mem_lengthSpectrum_rat_relations`.
-/

@[expose] public section

open Matrix.ProjectiveSpecialLinearGroup
open Matrix.SpecialLinearGroup (dilation)
open Fuchsian
open scoped IntermediateField MatrixGroups

namespace Papers.arxiv_2503_03461
namespace Fuchsian

/-! ### 1. Non-elementary Fuchsian groups, hyperbolicity, and length spectrum -/

/-- Definition bridge (`Main.tex:86`): a discrete subgroup `Γ ≤ PSL(2, ℝ)` is non-elementary if and
only if it contains no finite-index cyclic subgroup. -/
theorem isNonElementary_fuchsian_iff_not_exists_isCyclic_finiteIndex (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] :
    IsNonElementary Γ ↔ ¬ ∃ H : Subgroup Γ, IsCyclic H ∧ H.FiniteIndex :=
  isNonElementary_iff_not_exists_isCyclic_finiteIndex Γ

/-- Spectral/diagonalizability characterization of hyperbolic elements (`Main.tex:88-90`): an
element `g : PSL(2, ℝ)` is hyperbolic if and only if `g ≠ 1` and some lift `A : SL(2, ℝ)` is
diagonalizable over `ℝ`. -/
theorem isHyperbolic_iff_ne_one_and_diagonalizable (g : PSL(2, ℝ)) :
    IsHyperbolic g ↔
      g ≠ 1 ∧ ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = g ∧
        ∃ P : GL (Fin 2) ℝ,
          Matrix.IsDiag ((P : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) *
            ((P⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) :=
  isHyperbolic_iff_ne_one_and_exists_conj_diagonal

/-- Spectral formula for hyperbolic translation length (`Main.tex:88-90`): for a hyperbolic
element `g : PSL(2, ℝ)` with lift `A : SL(2, ℝ)` and eigenvalue `lam : ℝ` satisfying `1 ≤ |lam|`,
`translationLength g = 2 * Real.log |lam|`. -/
theorem translationLength_eq_two_mul_log_abs_eigenvalue {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) = g) {lam : ℝ}
    (hroot : Polynomial.IsRoot (A : Matrix (Fin 2) (Fin 2) ℝ).charpoly lam)
    (hlam : 1 ≤ |lam|) :
    translationLength g = 2 * Real.log |lam| :=
  translationLength_eq_two_mul_log_abs_of_isRoot_charpoly hg hA hroot hlam

/-- Characterization of `Fuchsian.lengthSpectrum Γ` directly in terms of nontrivial diagonalizable
elements `γ ∈ Γ` and their larger real eigenvalue `|λ| ≥ 1` (`Main.tex:88-90`). -/
theorem mem_lengthSpectrum_iff_spectral (Γ : Subgroup PSL(2, ℝ)) (ℓ : ℝ) :
    ℓ ∈ lengthSpectrum Γ ↔
      ∃ (g : PSL(2, ℝ)) (A : SL(2, ℝ)) (P : GL (Fin 2) ℝ) (lam : ℝ),
        g ∈ Γ ∧ g ≠ 1 ∧ (A : PSL(2, ℝ)) = g ∧
          Matrix.IsDiag ((P : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) *
            ((P⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) ∧
          Polynomial.IsRoot (A : Matrix (Fin 2) (Fin 2) ℝ).charpoly lam ∧
          1 ≤ |lam| ∧ 2 * Real.log |lam| = ℓ := by
  constructor
  · rintro ⟨g, hgΓ, hg_hyp, rfl⟩
    obtain ⟨hne, A, hA, P, hdiag⟩ := isHyperbolic_iff_ne_one_and_diagonalizable g |>.mp hg_hyp
    obtain ⟨lam, hlam_gt, hroot, hlen⟩ := exists_isRoot_charpoly_translationLength_eq hg_hyp hA
    exact ⟨g, A, P, lam, hgΓ, hne, hA, hdiag, hroot, hlam_gt.le, hlen.symm⟩
  · rintro ⟨g, A, P, lam, hgΓ, hne, hA, hdiag, hroot, hlam, rfl⟩
    have hg_hyp : IsHyperbolic g :=
      (isHyperbolic_iff_ne_one_and_diagonalizable g).mpr ⟨hne, A, hA, P, hdiag⟩
    have hlen := translationLength_eq_two_mul_log_abs_eigenvalue hg_hyp hA hroot hlam
    exact ⟨g, hgΓ, hg_hyp, hlen⟩

/-! ### 2. Dal'Bo's non-arithmeticity theorem -/

/-- **Dal'Bo's non-arithmeticity theorem (Theorem 1.2)**: for every discrete subgroup
`Γ ≤ PSL(2, ℝ)` with no finite-index cyclic subgroup, `Fuchsian.lengthSpectrum Γ` generates a dense
additive subgroup of `ℝ`. -/
theorem nonArithmetic_lengthSpectrum (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hΓ : ¬ ∃ H : Subgroup Γ, IsCyclic H ∧ H.FiniteIndex) :
    Dense (AddSubgroup.closure (lengthSpectrum Γ) : Set ℝ) :=
  dense_addSubgroup_closure_lengthSpectrum
    ((isNonElementary_fuchsian_iff_not_exists_isCyclic_finiteIndex Γ).mpr hΓ)

/-- Generalization of Dal'Bo's non-arithmeticity theorem (Theorem 1.2) to any non-elementary
subgroup `Γ ≤ PSL(2, ℝ)`, without assuming discreteness. -/
theorem nonArithmetic_lengthSpectrum_of_isNonElementary (Γ : Subgroup PSL(2, ℝ))
    (hΓ : IsNonElementary Γ) :
    Dense (AddSubgroup.closure (lengthSpectrum Γ) : Set ℝ) :=
  dense_addSubgroup_closure_lengthSpectrum hΓ

/-! ### 3. Main theorem: Q-linear independence in the length spectrum -/

private lemma field_fg_adjoin_simple_subfield {F : Subfield ℝ} [Field.FG F] (r : ℝ) :
    Field.FG ((IntermediateField.adjoin F ({r} : Set ℝ)).toSubfield : Subfield ℝ) := by
  classical
  let E : IntermediateField F ℝ := IntermediateField.adjoin F ({r} : Set ℝ)
  have hE_fg : E.FG := ⟨{r}, by simp [E]⟩
  have hE_ess : Algebra.EssFiniteType F E := IntermediateField.essFiniteType_iff.mpr hE_fg
  have hfgE : Field.FG E := Field.fg_of_essFiniteType_of_fg F E
  obtain ⟨S, hS⟩ := (Field.fg_iff E).mp hfgE
  let e : E ≃+* E.toSubfield :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  refine (Field.fg_iff E.toSubfield).mpr ⟨S.image e, eq_top_iff.mpr fun y _ ↦ ?_⟩
  have hle : (⊤ : Subfield E) ≤
      (Subfield.closure ((S.image e : Finset _) : Set _)).comap e.toRingHom := by
    rw [← hS, Subfield.closure_le]
    intro x hx
    exact Subfield.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hx))
  simpa using hle (show e.symm y ∈ (⊤ : Subfield E) from trivial)

private lemma adjoin_simple_mul_unit_eq (K : Subfield ℝ) {x c : ℝ} (hcK : c ∈ K) (hc0 : c ≠ 0) :
    K⟮x * c⟯ = K⟮x⟯ := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.mul_mem K⟮x⟯
      (IntermediateField.mem_adjoin_simple_self K x)
      (IntermediateField.algebraMap_mem K⟮x⟯ ⟨c, hcK⟩)
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hmem : (x * c) * c⁻¹ ∈ K⟮x * c⟯ :=
      IntermediateField.mul_mem K⟮x * c⟯
        (IntermediateField.mem_adjoin_simple_self K (x * c))
        (IntermediateField.algebraMap_mem K⟮x * c⟯ ⟨c⁻¹, K.inv_mem hcK⟩)
    rwa [mul_assoc, mul_inv_cancel₀ hc0, mul_one] at hmem

private lemma not_exists_lengthSpectrum_subset_zmultiples_of_rat_multiple
    (Δ : Subgroup PSL(2, ℝ)) (hΔ_ne : IsNonElementary Δ)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hrat_all : ∀ ℓ ∈ lengthSpectrum Δ, ∃ q : ℚ, ℓ = (q : ℝ) * ℓ₀)
    (K : Subfield ℝ) [Field.FG K] (hrK : Real.exp (ℓ₀ / 2) ∈ K)
    (htrace_le : traceField Δ ≤ K) : False := by
  classical
  let r : ℝ := Real.exp (ℓ₀ / 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_one_lt : 1 < r := Real.one_lt_exp_iff.mpr (by linarith)
  have hr_ne : r ≠ 1 := hr_one_lt.ne'
  let S : Set ℚ :=
    { q : ℚ | 0 < q ∧ q < 1 ∧ FiniteDimensional K K⟮r ^ (q : ℝ)⟯ ∧
      Module.finrank K K⟮r ^ (q : ℝ)⟯ ≤ 2 }
  have hS_fin : S.Finite := Real.finite_rpow_rat_finrank_le_of_fg hr_pos hr_ne hrK 2
  let M : ℕ := hS_fin.toFinset.sup Rat.den
  let N : ℕ := Nat.factorial M
  have hN_pos : 0 < N := Nat.factorial_pos M
  have hN_dvd : ∀ q ∈ S, q.den ∣ N := fun q hq ↦
    Nat.dvd_factorial q.pos (Finset.le_sup (hS_fin.mem_toFinset.mpr hq))
  have hquad_fract : ∀ ℓ ∈ lengthSpectrum Δ, ∀ q : ℚ, ℓ = (q : ℝ) * ℓ₀ →
      Int.fract q = 0 ∨ Int.fract q ∈ S := by
    intro ℓ hℓ_mem q hℓ_eq
    rcases (Int.fract_nonneg q).eq_or_lt with hf0 | hf_pos
    · exact Or.inl hf0.symm
    · right
      refine ⟨hf_pos, Int.fract_lt_one q,
        Real.finiteDimensional_adjoin_rat_rpow hr_pos ⟨⟨r, hrK⟩, rfl⟩ hf_pos, ?_⟩
      obtain ⟨g, hgΔ, hg_hyp, hlen_g⟩ := (mem_lengthSpectrum_iff Δ ℓ).mp hℓ_mem
      have hfin_g := finrank_adjoin_exp_half_translationLength_le_two (K := K)
        (fun x hx ↦ ⟨⟨x, htrace_le hx⟩, rfl⟩) hgΔ hg_hyp
      have hpow_eq : r ^ ((Int.fract q : ℚ) : ℝ) =
          Real.exp (translationLength g / 2) * r ^ (-⌊q⌋) := by
        rw [Real.rpow_def_of_pos hr_pos, Real.log_exp, ← Real.rpow_intCast r (-⌊q⌋),
          Real.rpow_def_of_pos hr_pos, Real.log_exp, ← Real.exp_add, hlen_g, hℓ_eq]
        have hq_split : ((Int.fract q : ℚ) : ℝ) = (q : ℝ) - (⌊q⌋ : ℝ) := by
          have h := congrArg ((↑) : ℚ → ℝ) (Int.floor_add_fract q)
          rw [Rat.cast_add, Rat.cast_intCast] at h
          linarith
        rw [hq_split]
        congr 1
        push_cast
        ring
      have hK_eq : K⟮r ^ ((Int.fract q : ℚ) : ℝ)⟯ = K⟮Real.exp (translationLength g / 2)⟯ := by
        rw [hpow_eq]
        exact adjoin_simple_mul_unit_eq K (K.zpow_mem hrK (-⌊q⌋))
          (zpow_ne_zero (-⌊q⌋) hr_pos.ne')
      rw [hK_eq]
      exact hfin_g
  have hsub_zmult : lengthSpectrum Δ ⊆ AddSubgroup.zmultiples (ℓ₀ / (N : ℝ)) := by
    intro ℓ hℓ_mem
    obtain ⟨q, hq⟩ := hrat_all ℓ hℓ_mem
    have hmul_int : ∃ k : ℤ, q * (N : ℚ) = k := by
      rcases hquad_fract ℓ hℓ_mem q hq with hf0 | hf_mem
      · refine ⟨⌊q⌋ * (N : ℤ), ?_⟩
        have hq_floor : q = (⌊q⌋ : ℚ) := by linarith [Int.floor_add_fract q]
        rw [hq_floor]
        push_cast
        rfl
      · obtain ⟨m, hm⟩ := hN_dvd (Int.fract q) hf_mem
        let f := Int.fract q
        have hq_eq : q = (⌊q⌋ : ℚ) + f := (Int.floor_add_fract q).symm
        have hf_den : (f.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f.pos.ne'
        have hf_mul : f * (N : ℚ) = (f.num * (m : ℤ) : ℤ) := by
          have hmQ : (N : ℚ) = (f.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
          conv_lhs => rw [← Rat.num_div_den f, hmQ]
          push_cast
          field_simp [hf_den]
        refine ⟨⌊q⌋ * (N : ℤ) + f.num * (m : ℤ), ?_⟩
        conv_lhs => rw [hq_eq, add_mul, hf_mul]
        push_cast
        ring
    obtain ⟨k, hk⟩ := hmul_int
    refine (AddSubgroup.mem_zmultiples_iff).mpr ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    have hkR : (q : ℝ) * (N : ℝ) = (k : ℝ) := by exact_mod_cast hk
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    calc (k : ℝ) * (ℓ₀ / (N : ℝ))
        = ((q : ℝ) * (N : ℝ)) * (ℓ₀ / (N : ℝ)) := by rw [hkR]
      _ = (q : ℝ) * ℓ₀ := by field_simp [hNR]
      _ = ℓ := hq.symm
  exact not_exists_lengthSpectrum_subset_zmultiples hΔ_ne ⟨ℓ₀ / (N : ℝ), hsub_zmult⟩

/-- **Main theorem (Theorem 1.3, general non-elementary form)**: every non-elementary subgroup
`Γ ≤ PSL(2, ℝ)` contains two translation lengths in `Fuchsian.lengthSpectrum Γ` that are linearly
independent over `ℚ`. Generalizes the source theorem by not requiring discreteness of `Γ`. -/
theorem exists_linearIndependent_mem_lengthSpectrum_of_isNonElementary (Γ : Subgroup PSL(2, ℝ))
    (hΓ : IsNonElementary Γ) :
    ∃ ℓ₁ ∈ lengthSpectrum Γ, ∃ ℓ₂ ∈ lengthSpectrum Γ, LinearIndependent ℚ ![ℓ₁, ℓ₂] := by
  classical
  obtain ⟨Δ, hΔ_le, hΔ_fg, hΔ_ne⟩ := hΓ.exists_fg_le
  by_contra hnone
  obtain ⟨ℓ₀, hℓ₀_mem⟩ := nonempty_lengthSpectrum_of_isNonElementary hΔ_ne
  have hℓ₀_pos : 0 < ℓ₀ := pos_of_mem_lengthSpectrum hℓ₀_mem
  have hrat_all : ∀ ℓ ∈ lengthSpectrum Δ, ∃ q : ℚ, ℓ = (q : ℝ) * ℓ₀ := by
    intro ℓ hℓ_mem
    have hnot_ind : ¬ LinearIndependent ℚ ![ℓ₀, ℓ] := fun hind ↦
      hnone ⟨ℓ₀, lengthSpectrum_mono hΔ_le hℓ₀_mem, ℓ, lengthSpectrum_mono hΔ_le hℓ_mem, hind⟩
    rw [Fintype.linearIndependent_iff] at hnot_ind
    push Not at hnot_ind
    obtain ⟨f, hsum, i, hi⟩ := hnot_ind
    have hsum' : (f 0 : ℝ) * ℓ₀ + (f 1 : ℝ) * ℓ = 0 := by
      simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def] using hsum
    have hf1 : f 1 ≠ 0 := by
      intro hf1_eq
      have hf0 : f 0 ≠ 0 := by
        fin_cases i
        · exact hi
        · exact absurd hf1_eq hi
      rw [hf1_eq, Rat.cast_zero, zero_mul, add_zero, mul_eq_zero, Rat.cast_eq_zero] at hsum'
      exact hℓ₀_pos.ne' (hsum'.resolve_left hf0)
    refine ⟨-(f 0 / f 1), ?_⟩
    have hf1R : (f 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hf1
    push_cast
    field_simp [hf1R]
    linarith
  have hfg_tr : Field.FG (traceField Δ) := @field_fg_traceField_of_fg ℝ _ Δ hΔ_fg
  let K : Subfield ℝ :=
    (IntermediateField.adjoin (traceField Δ) ({Real.exp (ℓ₀ / 2)} : Set ℝ)).toSubfield
  have hfgK : Field.FG K := field_fg_adjoin_simple_subfield (Real.exp (ℓ₀ / 2))
  have hrK : Real.exp (ℓ₀ / 2) ∈ K :=
    IntermediateField.mem_adjoin_simple_self (traceField Δ) (Real.exp (ℓ₀ / 2))
  have htrace_le : traceField Δ ≤ K := fun x hx ↦
    IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (traceField Δ) ({Real.exp (ℓ₀ / 2)} : Set ℝ)) ⟨x, hx⟩
  exact not_exists_lengthSpectrum_subset_zmultiples_of_rat_multiple
    Δ hΔ_ne hℓ₀_pos hrat_all K hrK htrace_le

/-- **Main theorem (Theorem 1.3)**: every discrete subgroup `Γ ≤ PSL(2, ℝ)` without a finite-index
cyclic subgroup contains two elements of `Fuchsian.lengthSpectrum Γ` that are linearly independent
over `ℚ`. -/
theorem exists_linearIndependent_mem_lengthSpectrum (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hΓ : ¬ ∃ H : Subgroup Γ, IsCyclic H ∧ H.FiniteIndex) :
    ∃ ℓ₁ ∈ lengthSpectrum Γ, ∃ ℓ₂ ∈ lengthSpectrum Γ, LinearIndependent ℚ ![ℓ₁, ℓ₂] :=
  exists_linearIndependent_mem_lengthSpectrum_of_isNonElementary Γ
    ((isNonElementary_fuchsian_iff_not_exists_isCyclic_finiteIndex Γ).mpr hΓ)

/-- Explicit relation-free pair formulation of
`Fuchsian.exists_linearIndependent_mem_lengthSpectrum`: every non-elementary Fuchsian group `Γ` has
two distinct lengths `ℓ₁, ℓ₂ ∈ lengthSpectrum Γ` such that `a * ℓ₁ + b * ℓ₂ = 0` (`a, b : ℚ`)
forces `a = 0` and `b = 0`. -/
theorem exists_two_mem_lengthSpectrum_rat_relations (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hΓ : ¬ ∃ H : Subgroup Γ, IsCyclic H ∧ H.FiniteIndex) :
    ∃ ℓ₁ ∈ lengthSpectrum Γ, ∃ ℓ₂ ∈ lengthSpectrum Γ,
      ℓ₁ ≠ ℓ₂ ∧ ∀ a b : ℚ, (a : ℝ) * ℓ₁ + (b : ℝ) * ℓ₂ = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hind⟩ := exists_linearIndependent_mem_lengthSpectrum Γ hΓ
  have hrel : ∀ a b : ℚ, (a : ℝ) * ℓ₁ + (b : ℝ) * ℓ₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hsum := (Fintype.linearIndependent_iff.mp hind) ![a, b] (by
      simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def] using hab)
    exact ⟨by simpa using hsum 0, by simpa using hsum 1⟩
  have hne : ℓ₁ ≠ ℓ₂ := by
    intro heq
    have h0 := hrel 1 (-1) (by rw [heq]; push_cast; ring)
    norm_num at h0
  exact ⟨ℓ₁, h₁, ℓ₂, h₂, hne, hrel⟩

/-! ### 4. Joint intended-domain witness and sharpness -/

private lemma group_fg_closure_of_finite {G : Type*} [Group G] (s : Set G) [Finite s] :
    Group.FG (Subgroup.closure s) := by
  classical
  have hs : s.Finite := Set.toFinite s
  let S₀ : Finset (Subgroup.closure s) :=
    hs.toFinset.attach.image fun x ↦ ⟨x.1, Subgroup.subset_closure (hs.mem_toFinset.mp x.2)⟩
  let S : Finset (Subgroup.closure s) := insert 1 (S₀ ∪ S₀.image (·⁻¹))
  refine ⟨⟨S, eq_top_iff.mpr fun y _ ↦ ?_⟩⟩
  let T : Subsemigroup (Subgroup.closure s) :=
    Subsemigroup.closure (S : Set (Subgroup.closure s))
  let Tinv : Subsemigroup (Subgroup.closure s) :=
    { carrier := {x | x⁻¹ ∈ T}
      mul_mem' := fun {a b} ha hb ↦ by
        have ha' : a⁻¹ ∈ T := ha
        have hb' : b⁻¹ ∈ T := hb
        change (a * b)⁻¹ ∈ T
        rw [mul_inv_rev]
        exact T.mul_mem hb' ha' }
  have hle_inv : T ≤ Tinv := Subsemigroup.closure_le.mpr fun u hu ↦ by
    change u⁻¹ ∈ T
    refine Subsemigroup.subset_closure ?_
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hu ⊢
    rcases hu with rfl | hu | ⟨a, ha, rfl⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
    · exact Or.inr (Or.inl (by rw [inv_inv]; exact ha))
  let K : Subgroup (Subgroup.closure s) :=
    { carrier := (T : Set (Subgroup.closure s))
      mul_mem' := T.mul_mem'
      one_mem' := Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self 1 _))
      inv_mem' := fun hx ↦ hle_inv hx }
  have hle : Subgroup.closure s ≤ K.map (Subgroup.closure s).subtype := by
    rw [Subgroup.closure_le]
    intro x hx
    refine Subgroup.mem_map.mpr ⟨⟨x, Subgroup.subset_closure hx⟩, ?_, rfl⟩
    change (⟨x, Subgroup.subset_closure hx⟩ : Subgroup.closure s) ∈ T
    refine Subsemigroup.subset_closure ?_
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Finset.mem_image.mpr
      ⟨⟨x, hs.mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩))
  obtain ⟨z, hz, hzy⟩ := Subgroup.mem_map.mp (hle y.2)
  exact (Subtype.ext hzy) ▸ (hz : z ∈ Subsemigroup.closure (S : Set (Subgroup.closure s)))

/-- **Joint intended-domain witness on `Fuchsian.sanovSubgroup`**: the Sanov subgroup simultaneously
satisfies all hypotheses (`DiscreteTopology`, no finite-index cyclic subgroup, `Group.FG`, finitely
generated trace field `⊥`) and all conclusions (`2 * log (3 + 2√2) ∈ lengthSpectrum`, dense additive
length group, and existence of two `ℚ`-linearly independent lengths in `lengthSpectrum`). -/
theorem sanovSubgroup_joint_main_theorem_witness :
    DiscreteTopology sanovSubgroup ∧
      (¬ ∃ H : Subgroup sanovSubgroup, IsCyclic H ∧ H.FiniteIndex) ∧
      Group.FG sanovSubgroup ∧
      traceField sanovSubgroup = ⊥ ∧
      2 * Real.log (3 + 2 * Real.sqrt 2) ∈ lengthSpectrum sanovSubgroup ∧
      Dense (AddSubgroup.closure (lengthSpectrum sanovSubgroup) : Set ℝ) ∧
      ∃ ℓ₁ ∈ lengthSpectrum sanovSubgroup, ∃ ℓ₂ ∈ lengthSpectrum sanovSubgroup,
        LinearIndependent ℚ ![ℓ₁, ℓ₂] := by
  have hdisc : DiscreteTopology sanovSubgroup := sanovSubgroup_discreteTopology
  have hne : ¬ ∃ H : Subgroup sanovSubgroup, IsCyclic H ∧ H.FiniteIndex :=
    (isNonElementary_fuchsian_iff_not_exists_isCyclic_finiteIndex sanovSubgroup).mp
      sanovSubgroup_isNonElementary
  have hfg : Group.FG sanovSubgroup := by
    rw [sanovSubgroup_eq_closure]
    exact group_fg_closure_of_finite _
  exact ⟨hdisc, hne, hfg, sanovSubgroup_traceField_eq_bot,
    two_mul_log_mem_lengthSpectrum_sanovSubgroup,
    nonArithmetic_lengthSpectrum sanovSubgroup hne,
    exists_linearIndependent_mem_lengthSpectrum sanovSubgroup hne⟩

/-- **Sharpness witness for non-elementarity**: the elementary discrete hyperbolic cyclic group
`Subgroup.zpowers ((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ))` is discrete in `PSL(2, ℝ)`, yet its
length spectrum `{1, 2, 3, ...}` contains no `ℚ`-linearly independent pair. -/
theorem not_exists_linearIndependent_mem_lengthSpectrum_zpowers_dilation_one :
    DiscreteTopology (Subgroup.zpowers ((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ))) ∧
      ¬ ∃ ℓ₁ ∈ lengthSpectrum (Subgroup.zpowers ((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ))),
        ∃ ℓ₂ ∈ lengthSpectrum (Subgroup.zpowers ((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ))),
          LinearIndependent ℚ ![ℓ₁, ℓ₂] := by
  let d : PSL(2, ℝ) := (dilation 1 : SL(2, ℝ))
  let Γ : Subgroup PSL(2, ℝ) := Subgroup.zpowers d
  have hdisc : DiscreteTopology Γ := by
    let W : Set PSL(2, ℝ) := QuotientGroup.mk '' {A : SL(2, ℝ) | |A 0 0 - 1| < 1 / 3}
    have hcont00 : Continuous fun A : SL(2, ℝ) ↦ A 0 0 :=
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
    have hopen_PSL : IsOpen W := QuotientGroup.isOpenQuotientMap_mk.isOpenMap _
      (isOpen_Iio.preimage ((hcont00.sub continuous_const).abs))
    have hpre : (Subtype.val ⁻¹' W : Set Γ) = {1} := by
      ext ⟨g, hg⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one]
      constructor
      · rintro ⟨A, h00, hAg⟩
        have h00' : |A 0 0 - 1| < 1 / 3 := h00
        obtain ⟨k, hgk⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hA_eq : (A : PSL(2, ℝ)) = (dilation (k : ℝ) : PSL(2, ℝ)) := by
          rw [hAg, ← hgk, ← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow]
          simp
        rcases mk_eq_mk_iff.mp hA_eq with hpos | hneg
        · have hA00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) hpos
          simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply,
            Matrix.cons_val_zero] at hA00
          have hk0 : k = 0 := by
            by_contra hk_ne
            have hexp_ge : 3 / 2 ≤ Real.exp (1 / 2 : ℝ) := by
              linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
            have hexp_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
              rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
              linarith
            rw [← hA00, abs_lt] at h00'
            rcases Int.lt_or_lt_of_ne hk_ne with hneg_k | hpos_k
            · have hk_le : (k : ℝ) / 2 ≤ -(1 / 2) := by
                linarith [(by exact_mod_cast (by omega : k ≤ -1) : (k : ℝ) ≤ -1)]
              linarith [(Real.exp_le_exp.mpr hk_le).trans hexp_le]
            · have hk_ge : (1 / 2 : ℝ) ≤ (k : ℝ) / 2 := by
                linarith [(by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ k)]
              linarith [hexp_ge.trans (Real.exp_le_exp.mpr hk_ge)]
          rw [← hgk, hk0, _root_.zpow_zero]
        · have hA00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) hneg
          simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
            Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply,
            Matrix.cons_val_zero] at hA00
          rw [show A 0 0 = -Real.exp ((k : ℝ) / 2) by linarith, abs_lt] at h00'
          linarith [Real.exp_pos ((k : ℝ) / 2)]
      · rintro rfl
        exact ⟨1, by simp, rfl⟩
    exact discreteTopology_of_isOpen_singleton_one
      (hpre ▸ (isOpen_induced_iff.mpr ⟨W, hopen_PSL, rfl⟩))
  refine ⟨hdisc, ?_⟩
  rintro ⟨ℓ₁, h₁, ℓ₂, h₂, hind⟩
  rw [lengthSpectrum_zpowers_dilation_one] at h₁ h₂
  obtain ⟨n₁, hn₁, rfl⟩ := h₁
  obtain ⟨n₂, hn₂, rfl⟩ := h₂
  have hsum : ∑ i : Fin 2, ![((n₂ : ℚ)), -(n₁ : ℚ)] i • ![(n₁ : ℝ), (n₂ : ℝ)] i = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def]
    push_cast
    ring
  have h0 := (Fintype.linearIndependent_iff.mp hind) ![((n₂ : ℚ)), -(n₁ : ℚ)] hsum 0
  have hn₂_ne : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
  exact hn₂_ne (by simpa using h0)

end Fuchsian
end Papers.arxiv_2503_03461
